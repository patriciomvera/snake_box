import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s24660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837768495663366196) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 9298113875234985246772) (lf 12416524453) (lf 12416524453)) (node (lf 121510599237843) (lf 891817189354029070) (lf 121510599237843) (lf 121510599237843)) (lf 8523800631)) (node (node (lf 9597722763) (lf 1035953267547095140) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298239994716249522262) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441811996) (lf 1153042460952985622) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1157564759124345056)) (node (node (lf 810731505810817156) (lf 1144013269854748700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139650796044446) (lf 124806919012374) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 972891881472720976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162439)) (node (node (lf 10551960965571011592206) (lf 9297996769550045495326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14832672909) (lf 124807723860036) (lf 14832672909) (lf 14832672909)) (lf 17114718439) (lf 95666437472284))) (node (node (node (lf 1597579) (lf 125353251864630) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 1135030259721961526) (lf 12550758539) (lf 12550758539)) (node (lf 9003002018649834291348) (lf 8117243013746342936596) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248985305)) (node (node (lf 1171471) (lf 783713199668314140) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 9372081028500401651824) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825498701855) (lf 936845490657034278) (lf 69825498701855) (lf 69825498701855)) (lf 3260685)) (node (node (lf 1253401) (lf 1080966172666970140) (lf 1253401) (lf 1253401)) (node (lf 14295834821) (lf 1022438072027676698) (lf 14295834821) (lf 14295834821)) (node (lf 15638241449) (lf 1153042464174211142) (lf 15638241449) (lf 15638241449)) (lf 3342681)) (node (node (lf 6509797401) (lf 8855464062964560855070) (lf 6509797401) (lf 6509797401)) (node (lf 100949364644899552838074382) (lf 1044959922616074328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507057856689) (lf 131950321729564))) (node (node (node (lf 319495) (lf 1144016568860000314) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 9371909862027747311674) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108004270018969750) (lf 972878684514615316) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1040507)) (node (node (lf 139279) (lf 837764092583575580) (lf 139279) (lf 139279)) (node (lf 105015911276699) (lf 1044959917515800588) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961617) (lf 12752126046) (lf 123709890961617) (lf 123709890961617)) (lf 3162395)) (node (node (lf 102815008776339) (lf 1008923970718318620) (lf 102815008776339) (lf 102815008776339)) (node (lf 127008023109831) (lf 1022424878693253158) (lf 127008023109831) (lf 127008023109831)) (lf 130857723248810) (lf 3359083)) (node (node (lf 88255274414891845003001860) (lf 1135001672419295276) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12396716473473078722576) (lf 8117243009348296425484) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 679987) (lf 954849991481524254))) (node (node (node (lf 1646727) (lf 1035945571099918422) (lf 1646727) (lf 1646727)) (node (lf 131404458745999) (lf 9298185947122674466894) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564368585) (lf 990888685111836694) (lf 14564368585) (lf 14564368585)) (lf 141304358953151)) (node (node (lf 10403094675) (lf 1008901980485435420) (lf 10403094675) (lf 10403094675)) (node (lf 8389091357) (lf 1022407285298987028) (lf 8389091357) (lf 8389091357)) (node (lf 1876069) (lf 140753059053672) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 6241361941) (lf 1144040757645852700) (lf 6241361941) (lf 6241361941)) (node (lf 7047159881) (lf 15235268792) (lf 7047159881) (lf 7047159881)) (lf 1941677) (lf 3391869)) (node (node (lf 127005338443943) (lf 1080959575597170734) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295916739) (lf 828744804337893390) (lf 14295916739) (lf 14295916739)) (lf 8389566517) (lf 927836090298646572)))) (node (node (node (node (lf 548875) (lf 963869285229969460) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 9371954894725486215220) (lf 15637881001) (lf 15637881001)) (node (lf 121510599237829) (lf 8117459183229922230286) (lf 121510599237829) (lf 121510599237829)) (lf 2089207)) (node (node (lf 11476787339) (lf 1144039658738401380) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 9298185957018279116896) (lf 12148170915) (lf 12148170915)) (node (lf 1810645) (lf 140749300776986) (lf 1810645) (lf 1810645)) (lf 3482023)) (node (node (lf 954862087250813060) (lf 117653515976732) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 13356277955) (lf 1022435872735952918) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 118760007254104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663)) (node (node (lf 105014031999119) (lf 9298086841542593069086) (lf 105014031999119) (lf 105014031999119)) (node (lf 120960239304844) (lf 1022435875957178438) (lf 120960239304844) (lf 120960239304844)) (lf 17114718383) (lf 8925921308))) (node (node (node (lf 7158066364012550996100) (lf 138547391594550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1135039055815114806) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 8117261028144852451348) (lf 48934106488855) (lf 48934106488855)) (lf 16443449529)) (node (node (lf 81605370723237347941498886) (lf 927828389891653660) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098977826827436180) (lf 1022401787203895308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825364353055) (lf 936853187238428710) (lf 69825364353055) (lf 69825364353055)) (lf 3244303)) (node (node (lf 204821) (lf 963883575726948380) (lf 204821) (lf 204821)) (node (lf 1630279) (lf 124806382256164) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 972891875030270032) (lf 909421) (lf 909421)) (lf 3375457)) (node (node (lf 10625756948515482959888) (lf 9298194927933650157598) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 114363102445710) (lf 140752723869788) (lf 114363102445710) (lf 114363102445710)) (lf 141303419314353) (lf 138547525812252))) (node (node (node (lf 1368199) (lf 1008919575289135182) (lf 1368199) (lf 1368199)) (node (lf 1360147563759878158) (lf 8855464078357723643962) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 103971162662587912732344344) (lf 1153029266679037972) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1153060609204256988)) (node (node (lf 663569) (lf 1008900880973791260) (lf 663569) (lf 663569)) (node (lf 104466155454618) (lf 1022401787338113038) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214430691536) (lf 972886382975057990) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3178785)) (node (node (lf 12550660251) (lf 1135024762163740700) (lf 12550660251) (lf 12550660251)) (node (lf 8486466157489772093574) (lf 1022438072832983078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7584194605) (lf 3408241)) (node (node (lf 125906229436579) (lf 9371900847131911159852) (lf 125906229436579) (lf 125906229436579)) (node (lf 123709085573321) (lf 972874285931233292) (lf 123709085573321) (lf 123709085573321)) (lf 2007251) (lf 1026907585519583262))) (node (node (node (lf 1646725) (lf 1135024762902249558) (lf 1646725) (lf 1646725)) (node (lf 97318524526761) (lf 9372081009808703979598) (lf 97318524526761) (lf 97318524526761)) (node (lf 8265118743802991411352) (lf 101165136855062) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 140754603131070)) (node (node (lf 12013723795) (lf 1135002771930857500) (lf 12013723795) (lf 12013723795)) (node (lf 368669) (lf 124807321649172) (lf 368669) (lf 368669)) (node (lf 107598382910851810972958756) (lf 1044942878038360132) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424567)) (node (node (lf 1946329101) (lf 6420241643651337650206) (lf 1946329101) (lf 1946329101)) (node (lf 15638012103) (lf 124809335210076) (lf 15638012103) (lf 15638012103)) (lf 7584211023) (lf 3506557)) (node (node (lf 1035920284480454790) (lf 9297996778346138517550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134419) (lf 8117243010447808053262) (lf 14430134419) (lf 14430134419)) (lf 2007269) (lf 1080958477495304236)))) (node (node (node (node (lf 1335429) (lf 1035926879268028468) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1026922976333217846) (lf 11745468587) (lf 11745468587)) (node (lf 119311307415701) (lf 1153035863346249742) (lf 119311307415701) (lf 119311307415701)) (lf 17114783959)) (node (node (lf 80999653353768227677749252) (lf 1144040758250029158) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837768498751226002) (lf 9298240000213807661152) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 139103322218709) (lf 1153042461221421082) (lf 139103322218709) (lf 139103322218709)) (lf 3178761)) (node (node (lf 84022336846697872777953286) (lf 138546787041308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 140752723296278) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 8560226106682844512324) (lf 62129454243881) (lf 62129454243881)) (lf 3375445)) (node (node (lf 104464276209806) (lf 9298113863140357341214) (lf 104464276209806) (lf 104464276209806)) (node (lf 1062970472298741900) (lf 140752723689542) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1657386792662171752) (lf 113258757996572))) (node (node (node (lf 565253) (lf 954865384644313146) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 9298086856935755857978) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038389123694614) (lf 8117306064141126238228) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 15638143161)) (node (node (lf 113811198828687) (lf 1026907583170199580) (lf 113811198828687) (lf 113811198828687)) (node (lf 1396180759362289686) (lf 124806918930444) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6510338141) (lf 1153030367398641702) (lf 6510338141) (lf 6510338141)) (lf 3227925)) (node (node (lf 12416393367) (lf 1144027563506122780) (lf 12416393367) (lf 12416393367)) (node (lf 98531217785703672605851654) (lf 1022431475628900388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 140751447769168) (lf 909355) (lf 909355)) (lf 3391845)) (node (node (lf 12013838499) (lf 9372080983420424912926) (lf 12013838499) (lf 12013838499)) (node (lf 130855776862350) (lf 7674485122781442850828) (lf 130855776862350) (lf 130855776862350)) (lf 9445818464107210014896) (lf 774706006386376734))) (node (node (node (lf 598033) (lf 1144027564110495822) (lf 598033) (lf 598033)) (node (lf 105015240155303) (lf 9372026955618059157562) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564384981) (lf 140747421237268) (lf 14564384981) (lf 14564384981)) (lf 139104597410012)) (node (node (lf 11879456909) (lf 1135001672419213340) (lf 11879456909) (lf 11879456909)) (node (lf 483381) (lf 1022425976594284558) (lf 483381) (lf 483381)) (node (lf 140752589619408) (lf 114361021218896) (lf 140752589619408) (lf 140752589619408)) (lf 3326241)) (node (node (lf 1946378261) (lf 1080987063388209180) (lf 1946378261) (lf 1946378261)) (node (lf 5436416071) (lf 15235219632) (lf 5436416071) (lf 5436416071)) (lf 16980517101) (lf 3391859)) (node (node (lf 8412490009117514285188) (lf 9298185928430976794668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16175079633) (lf 1153040261258608652) (lf 16175079633) (lf 16175079633)) (lf 2023603) (lf 1134993976442454046))) (node (node (node (lf 1384601) (lf 1035951068658057312) (lf 1384601) (lf 1384601)) (node (lf 132503030833321) (lf 9371972926716181774420) (lf 132503030833321) (lf 132503030833321)) (node (lf 1802394) (lf 891795195900248086) (lf 1802394) (lf 1802394)) (lf 141304359002353)) (node (node (lf 7748434236364146507923) (lf 927840484519739420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8388976669) (lf 1022435872601735188) (lf 8388976669) (lf 8388976669)) (node (lf 9003074085041039229092) (lf 990910677626093656) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473723)) (node (node (lf 2080595991) (lf 9297942726354516951070) (lf 2080595991) (lf 2080595991)) (node (lf 14564335817) (lf 124808529952848) (lf 14564335817) (lf 14564335817)) (lf 7449927727) (lf 3441023)) (node (node (lf 2751782949) (lf 9298167915131978907694) (lf 2751782949) (lf 2751782949)) (node (lf 51132995625029) (lf 693632414249074702) (lf 51132995625029) (lf 51132995625029)) (lf 16980549845) (lf 95666437537838)))) (node (node (node (node (lf 1335431) (lf 1144013270325116980) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 1080980466318344246) (lf 11745452195) (lf 11745452195)) (node (lf 8117540287063797563540) (lf 1153042460416114702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17249001657)) (node (node (lf 9731940491) (lf 1144046255808168048) (lf 9731940491) (lf 9731940491)) (node (lf 101716973740181) (lf 9298240002412830916708) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701911) (lf 882806693040783396) (lf 69825498701911) (lf 69825498701911)) (lf 3326217)) (node (node (lf 7895918115861830975622) (lf 963872580610506780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11953940565910847266820) (lf 1022424877887946778) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257865) (lf 8560226107782356140102) (lf 15638257865) (lf 15638257865)) (lf 3178841)) (node (node (lf 6509813789) (lf 9371909846634584522782) (lf 6509813789) (lf 6509813789)) (node (lf 44535523106831) (lf 1044959922079203408) (lf 44535523106831) (lf 44535523106831)) (lf 132507192074417) (lf 123154362794012))) (node (node (node (lf 1613957) (lf 1035930177802911802) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 8855392020763685584954) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108004270019068102) (lf 990888684977618964) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1108019664322756792)) (node (node (lf 7600842271574581174406) (lf 1144001175226662940) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416622745) (lf 1022431474018287628) (lf 12416622745) (lf 12416622745)) (node (lf 6510321753) (lf 114361558761552) (lf 6510321753) (lf 6510321753)) (lf 3211543)) (node (node (lf 14564139161) (lf 1035944469373550620) (lf 14564139161) (lf 14564139161)) (node (lf 127008023060679) (lf 140752723410980) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941675) (lf 140751984640088) (lf 1941675) (lf 1941675)) (lf 3424615)) (node (node (lf 1351717) (lf 6862999537914772619308) (lf 1351717) (lf 1351717)) (node (lf 62128917192721) (lf 7969660049559096819724) (lf 62128917192721) (lf 62128917192721)) (lf 9445818463007429755056) (lf 810734803405406238))) (node (node (node (lf 1106053) (lf 1135023663390621780) (lf 1106053) (lf 1106053)) (node (lf 131403519221903) (lf 8855401038958056620110) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564384921) (lf 1153006177068728342) (lf 14564384921) (lf 14564384921)) (lf 1720444884832141406)) (node (node (lf 1543675923) (lf 837765192095219740) (lf 1543675923) (lf 1543675923)) (node (lf 3959857181) (lf 124804099981326) (lf 3959857181) (lf 3959857181)) (node (lf 1876195) (lf 140751985311832) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 1946378261) (lf 1135032458745249820) (lf 1946378261) (lf 1946378261)) (node (lf 5973286981) (lf 124809066709080) (lf 5973286981) (lf 5973286981)) (lf 1941733) (lf 3449251)) (node (node (lf 30239724199971) (lf 9372080991117006307372) (lf 30239724199971) (lf 30239724199971)) (node (lf 1728595) (lf 666610816484802574) (lf 1728595) (lf 1728595)) (lf 1108019663920054450) (lf 783720902088310828))) (node (node (node (lf 1138699) (lf 1135030260460388448) (lf 1138699) (lf 1138699)) (node (lf 8855234388183685070992) (lf 8412724221582542372950) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725987057749) (lf 8117540252421261557782) (lf 68725987057749) (lf 68725987057749)) (lf 141304358904033)) (node (node (lf 83418980840614172431630340) (lf 1026919677798285340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 140200551866527) (lf 140752723279892) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 17181376606) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 6375596055) (lf 1080950779504148510) (lf 6375596055) (lf 6375596055)) (node (lf 14027366541) (lf 1022425980218163268) (lf 14027366541) (lf 14027366541)) (lf 16175194343) (lf 86870478536732)) (node (node (lf 11879653543) (lf 8412553066105004310580) (lf 11879653543) (lf 11879653543)) (node (lf 51133264076821) (lf 972874286065451022) (lf 51133264076821) (lf 51133264076821)) (lf 16443416757) (lf 1080959577141149742))))) (node (node (node (node (node (lf 548869) (lf 927840488210939956) (lf 548869) (lf 548869)) (node (lf 15637749925) (lf 9371900851529957670964) (lf 15637749925) (lf 15637749925)) (node (lf 119311307530437) (lf 936853185627815950) (lf 119311307530437) (lf 119311307530437)) (lf 7986798679)) (node (node (lf 10403029131) (lf 1035953267681312868) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 9372026971011221946454) (lf 3691421747) (lf 3691421747)) (node (lf 15101305045) (lf 140747555454998) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 954846693886673028) (lf 102258474139676) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650795946142) (lf 1022424877619511318) (lf 139650795946142) (lf 139650795946142)) (node (lf 9076870068535266394278) (lf 990906279982235728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211591)) (node (node (lf 87421577519247) (lf 7896134291938117009438) (lf 87421577519247) (lf 87421577519247)) (node (lf 15906414733) (lf 1044959921273897028) (lf 15906414733) (lf 15906414733)) (lf 16040911055) (lf 95666571690012))) (node (node (node (lf 1335443) (lf 126452763508790) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1144037459110920246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761367) (lf 675621314274443284) (lf 1761367) (lf 1761367)) (lf 17248985273)) (node (node (lf 43433863667727) (lf 810734797835190300) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098979476296319140) (lf 1022395190134030348) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825364418639) (lf 1044931881714122790) (lf 69825364418639) (lf 69825364418639)) (lf 3326221)) (node (node (lf 1677910037) (lf 1135009369000722460) (lf 1677910037) (lf 1677910037)) (node (lf 15369576645) (lf 124804905287706) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 140750776680518) (lf 16175145161) (lf 16175145161)) (lf 3342685)) (node (node (lf 794653) (lf 9298185920734395400222) (lf 794653) (lf 794653)) (node (lf 131405666967751) (lf 140752723837016) (lf 131405666967751) (lf 131405666967751)) (lf 141303419347153) (lf 131950455947292))) (node (node (node (lf 581639) (lf 1144016568994218042) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 8486511182484352008250) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 990893083024130068) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007675)) (node (node (lf 5435957263) (lf 927836086473162780) (lf 5435957263) (lf 5435957263)) (node (lf 105015911211163) (lf 140752723214348) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345474265) (lf 17181425840) (lf 141302345474265) (lf 141302345474265)) (lf 3195163)) (node (node (lf 10671579283) (lf 1026938369496236060) (lf 10671579283) (lf 10671579283)) (node (lf 7896134315035445444742) (lf 1022425978204897318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941613) (lf 3457387)) (node (node (lf 99517145063587) (lf 7822257251347178405932) (lf 99517145063587) (lf 99517145063587)) (node (lf 15101206735) (lf 101166882062348) (lf 15101206735) (lf 15101206735)) (lf 111830139851395718072385586) (lf 963857190736281630))) (node (node (node (lf 1187973) (lf 1080981567239487574) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 9298194954321929224270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564368537) (lf 96767090343958) (lf 14564368537) (lf 14564368537)) (lf 141304358887615)) (node (node (lf 12013707411) (lf 1026916379263352860) (lf 12013707411) (lf 12013707411)) (node (lf 434221) (lf 1022408384810631188) (lf 434221) (lf 434221)) (node (lf 57731139018789) (lf 114361961480272) (lf 57731139018789) (lf 57731139018789)) (lf 3457327)) (node (node (lf 237581) (lf 1135039055815114780) (lf 237581) (lf 237581)) (node (lf 13490512069) (lf 124807724597316) (lf 13490512069) (lf 13490512069)) (lf 1957999) (lf 3416479)) (node (node (lf 127005338427555) (lf 7822257252446690033710) (lf 127005338427555) (lf 127005338427555)) (node (lf 14295916691) (lf 855766402102116366) (lf 14295916691) (lf 14295916691)) (lf 7852564565) (lf 954857687928700972)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281503756340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9371972909123995729972) (lf 1400875) (lf 1400875)) (node (lf 134705007239381) (lf 891790797853736974) (lf 134705007239381) (lf 134705007239381)) (lf 2023655)) (node (node (lf 11476885643) (lf 1080990363466727526) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 9371972933313251541088) (lf 12148170899) (lf 12148170899)) (node (lf 16980353237) (lf 104463940173850) (lf 16980353237) (lf 16980353237)) (lf 3514795)) (node (node (lf 1237015) (lf 123151745204252) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1022438071759241238) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 17181425758) (lf 1908841) (lf 1908841)) (lf 3457359)) (node (node (lf 855771350710796430) (lf 9371873817837565493278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 129756332327052) (lf 1022438074980466758) (lf 129756332327052) (lf 129756332327052)) (lf 16040714415) (lf 9060139036))) (node (node (node (lf 106501) (lf 139647037456438) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 1144046255204073526) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1153006176934510612) (lf 52232641372183) (lf 52232641372183)) (lf 17248887001)) (node (node (lf 113810124972175) (lf 954849988058529820) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098979476296204436) (lf 1022407284762116108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12913153249393488019486) (lf 140750240399398) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260687)) (node (node (lf 5972893717) (lf 1035941170838618140) (lf 5972893717) (lf 5972893717)) (node (lf 47834058006599) (lf 124806919127076) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 1153040265822011472) (lf 893027) (lf 893027)) (lf 3408225)) (node (node (lf 2617548835) (lf 9371981904228622581790) (lf 2617548835) (lf 2617548835)) (node (lf 1071971074416623758) (lf 127558583386206) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132506789224625) (lf 139646903238684))) (node (node (node (lf 1630343) (lf 1080977169192976462) (lf 1630343) (lf 1630343)) (node (lf 1360147563759845390) (lf 9298185936127558189114) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12691760790363645214744) (lf 1153030366190682132) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 140754468897004)) (node (node (lf 9731956877) (lf 1026915279751708700) (lf 9731956877) (lf 9731956877)) (node (lf 104466155389082) (lf 1022407284896333838) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709823844560) (lf 1044943977013116998) (lf 123709823844560) (lf 123709823844560)) (lf 3211553)) (node (node (lf 12550627475) (lf 1144031961552699420) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 124805710594086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8389501029) (lf 3441009)) (node (node (lf 99517413531813) (lf 8412724198492798189612) (lf 99517413531813) (lf 99517413531813)) (node (lf 132506252353743) (lf 96766419255308) (lf 132506252353743) (lf 132506252353743)) (lf 2007219) (lf 1035914784640122910))) (node (node (node (lf 1253521) (lf 1144031962157006934) (lf 1253521) (lf 1253521)) (node (lf 97318524526737) (lf 8265105231896812109908) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832787611) (lf 104463671738390) (lf 14832787611) (lf 14832787611)) (lf 140754603065534)) (node (node (lf 14161207443) (lf 1144009971319816220) (lf 14161207443) (lf 14161207443)) (node (lf 1024045) (lf 1022424877485293588) (lf 1024045) (lf 1024045)) (node (lf 107598678076771388835266596) (lf 140750643200068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473719)) (node (node (lf 51129237020685) (lf 8264916051025648255006) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027399365) (lf 127558584041576) (lf 14027399365) (lf 14027399365)) (lf 7584210991) (lf 3359103)) (node (node (lf 1035923583082487942) (lf 9371783754641110941742) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728707) (lf 675618015739559950) (lf 1728707) (lf 1728707)) (lf 2007253) (lf 1135001673023848492)))) (node (node (node (node (lf 1597573) (lf 1035926879402246196) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 1080966172666970166) (lf 11611234467) (lf 11611234467)) (node (lf 134704738771093) (lf 972855591146553358) (lf 134704738771093) (lf 134704738771093)) (lf 16577781975)) (node (node (lf 9887580933094851559428) (lf 1135039056419192944) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1482805) (lf 9372026976508780085344) (lf 1482805) (lf 1482805)) (node (lf 16980386013) (lf 140747823890458) (lf 16980386013) (lf 16980386013)) (lf 3211529)) (node (node (lf 84023517438318590189256710) (lf 139646432886812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042021443) (lf 1022407285701640218) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454227529) (lf 140750642462788) (lf 62129454227529) (lf 62129454227529)) (lf 3424597)) (node (node (lf 104464276177038) (lf 8265105202209998159902) (lf 104464276177038) (lf 104464276177038)) (node (lf 1695823) (lf 1022435876628267088) (lf 1695823) (lf 1695823)) (lf 1657386792662171728) (lf 117656804573212))) (node (node (node (lf 1155205) (lf 963872583899070522) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 9371873833230728282170) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748119) (lf 101166882127892) (lf 119311441748119) (lf 119311441748119)) (lf 1153056760913527000)) (node (node (lf 6420178585566483398790) (lf 1035914782559158300) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1396180759362191382) (lf 124807321583628) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332690018385) (lf 972868785286086694) (lf 53332690018385) (lf 53332690018385)) (lf 3277077)) (node (node (lf 14563877015) (lf 963886874261880860) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 1022435873675477028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 1153049061915164752) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381)) (node (node (lf 11476983971) (lf 6862972516317008347180) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (lf 8892402629997261095088) (lf 783713205506916382))) (node (node (node (lf 335897) (lf 1026937272199315540) (lf 335897) (lf 335897)) (node (lf 97318524477583) (lf 9372080998813587701818) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709622509769) (lf 792718206879088662) (lf 123709622509769) (lf 123709622509769)) (lf 2089087)) (node (node (lf 14026940557) (lf 1144008871808172060) (lf 14026940557) (lf 14026940557)) (node (lf 483373) (lf 1022431474152505358) (lf 483373) (lf 483373)) (node (lf 1153045214430691536) (lf 140751448440912) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3178789)) (node (node (lf 1946378253) (lf 1135030259721961500) (lf 1946378253) (lf 1946378253)) (node (lf 5973286983) (lf 124807724531780) (lf 5973286983) (lf 5973286983)) (lf 1974509) (lf 3424627)) (node (node (lf 8412526037914533249156) (lf 9371972904725949218860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15101206673) (lf 140746884366348) (lf 15101206673) (lf 15101206673)) (lf 1859795) (lf 1134993976576671774))) (node (node (node (lf 1646745) (lf 1080987064797626464) (lf 1646745) (lf 1646745)) (node (lf 132503030833297) (lf 9371981933915436531796) (lf 132503030833297) (lf 132503030833297)) (node (lf 14765670554) (lf 8117504223624242528278) (lf 14765670554) (lf 14765670554)) (lf 141304359002337)) (node (node (lf 1220629) (lf 954862082686615580) (lf 1220629) (lf 1220629)) (node (lf 11658900732827557789724) (lf 1022438071625023508) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 8707908163813707907236) (lf 120958627856476) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244349)) (node (node (lf 2080595983) (lf 8264952079822667284510) (lf 2080595983) (lf 2080595983)) (node (lf 15638077641) (lf 124809066823768) (lf 15638077641) (lf 15638077641)) (lf 8523735119) (lf 3473791)) (node (node (lf 7046766631) (lf 9371954891426951331886) (lf 7046766631) (lf 7046766631)) (node (lf 51132995624981) (lf 1153006176531857422) (lf 51132995624981) (lf 51132995624981)) (lf 16980549813) (lf 837765197128482862)))) (node (node (node (node (lf 1597575) (lf 102263507337270) (lf 1597575) (lf 1597575)) (node (lf 12550791339) (lf 1144030862041055286) (lf 12550791339) (lf 12550791339)) (node (lf 9003002018649834406036) (lf 140747018584078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577798361)) (node (node (lf 11610988683) (lf 1144052852743716988) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 9372081021903331885156) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690001951) (lf 140749837729828) (lf 53332690001951) (lf 53332690001951)) (lf 3178765)) (node (node (lf 963853893275631750) (lf 1008908577555300380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14295802051) (lf 1022425977399590938) (lf 14295802051) (lf 14295802051)) (node (lf 15638257833) (lf 1153035867104346182) (lf 15638257833) (lf 15638257833)) (lf 3211609)) (node (node (lf 253977) (lf 8855446048566051340318) (lf 253977) (lf 253977)) (node (lf 52232238784527) (lf 140752723771472) (lf 52232238784527) (lf 52232238784527)) (lf 141303419363537) (lf 125353386082332))) (node (node (node (lf 1105927) (lf 1080966174210916410) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 9371900854828492554298) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 972895731106496662) (lf 96766956126228) (lf 972895731106496662) (lf 972895731106496662)) (lf 1153056760108089528)) (node (node (lf 7600842271574514024582) (lf 783720896249823260) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716906541208) (lf 1022435872064864268) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321745) (lf 127555698294888) (lf 6510321745) (lf 6510321745)) (lf 3227927)) (node (node (lf 1269787) (lf 1080980466318344220) (lf 1269787) (lf 1269787)) (node (lf 118211393151171) (lf 124806382272550) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958115) (lf 140752253075548) (lf 1958115) (lf 1958115)) (lf 3457383)) (node (node (lf 55528894341157) (lf 8264952087519248678956) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396644407632502259728) (lf 8117234002149041668108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974965) (lf 86870344515614))) (node (node (node (lf 1187975) (lf 1144030862511161428) (lf 1187975) (lf 1187975)) (node (lf 105015105904807) (lf 9371909873022863589454) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709622493385) (lf 8117306065240637866006) (lf 123709622493385) (lf 123709622493385)) (lf 1720444884832075870)) (node (node (lf 1812111379) (lf 927837185984806940) (lf 1812111379) (lf 1812111379)) (node (lf 8389091381) (lf 1044959917650018318) (lf 8389091381) (lf 8389091381)) (node (lf 1892579) (lf 120958090985564) (lf 1892579) (lf 1892579)) (lf 3162407)) (node (node (lf 1946378253) (lf 1144039658134208540) (lf 1946378253) (lf 1946378253)) (node (lf 7047028805) (lf 124809335144540) (lf 7047028805) (lf 7047028805)) (lf 15906676909) (lf 3187075)) (node (node (lf 56628540203047) (lf 6862999539014284247086) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839167571) (lf 5682272792713718054926) (lf 5839167571) (lf 5839167571)) (lf 2007157) (lf 810742499852582956))) (node (node (node (lf 1006739467) (lf 1144037459110920197) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026328720) (lf 8855446079352376918102) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332555767837) (lf 972859989193064470) (lf 53332555767837) (lf 53332555767837)) (lf 17249050865)) (node (node (lf 83418980840616371656237060) (lf 1035926877187244060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 140200551768223) (lf 1022401787874983958) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798918) (lf 140753059119208) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 6375596047) (lf 1134993975837900830) (lf 6375596047) (lf 6375596047)) (node (lf 15906611409) (lf 1022431477776384068) (lf 15906611409) (lf 15906611409)) (lf 17114734831) (lf 94560953008133)) (node (node (lf 12416524455) (lf 8855274923874838855732) (lf 12416524455) (lf 12416524455)) (node (lf 48933972254741) (lf 96766553473038) (lf 48933972254741) (lf 48933972254741)) (lf 2023543) (lf 1135002772535476270))))) (node (node (node (node (node (lf 90119) (lf 927840488345157684) (lf 90119) (lf 90119)) (node (lf 12416589993) (lf 8855446060660679245876) (lf 12416589993) (lf 12416589993)) (node (lf 119311307530389) (lf 104463134867470) (lf 119311307530389) (lf 119311307530389)) (lf 7986798647)) (node (node (lf 11476770955) (lf 1135032459349426276) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 9372081014206750490710) (lf 3959873587) (lf 3959873587)) (node (lf 1843421) (lf 990888685380272154) (lf 1843421) (lf 1843421)) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 113254932594716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 114361960742992) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227975)) (node (node (lf 105014032031895) (lf 8265069173412979130398) (lf 105014032031895) (lf 105014032031895)) (node (lf 15906611341) (lf 140752723673156) (lf 15906611341) (lf 15906611341)) (lf 16040911023) (lf 98964972404764))) (node (node (node (lf 1597587) (lf 131950321729590) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1144039658134208566) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 792718206744870932) (lf 52232775721031) (lf 52232775721031)) (lf 16443580633)) (node (node (lf 81604190059559036492267526) (lf 86865042718748) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098979476296319124) (lf 1022398488668962828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641437727) (lf 140749300875302) (lf 52232641437727) (lf 52232641437727)) (lf 3162383)) (node (node (lf 204823) (lf 1144016568389681180) (lf 204823) (lf 204823)) (node (lf 15369674949) (lf 1044959918455324698) (lf 15369674949) (lf 15369674949)) (node (lf 16175145129) (lf 1153049061244076102) (lf 16175145129) (lf 16175145129)) (lf 3277151)) (node (node (lf 794649) (lf 9371972897029367824414) (lf 794649) (lf 794649)) (node (lf 114912858267791) (lf 124809334472796) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347121) (lf 138546786828293))) (node (node (node (lf 1171591) (lf 963883575726948357) (lf 1171591) (lf 1171591)) (node (lf 1360112928808026126) (lf 8855446063959214129210) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1777753) (lf 1044936278552674324) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 139277) (lf 954857684640038940) (lf 139277) (lf 139277)) (node (lf 102816351084699) (lf 1022398488803180558) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345474257) (lf 936856486444400708) (lf 141302345474257) (lf 141302345474257)) (lf 3244315)) (node (node (lf 102815008776331) (lf 1035945568885194780) (lf 102815008776331) (lf 102815008776331)) (node (lf 8486430125394151096454) (lf 1022431475763118118) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194661) (lf 3285391)) (node (node (lf 99517413499043) (lf 9297996777246626889772) (lf 99517413499043) (lf 99517413499043)) (node (lf 16174948559) (lf 891809492638416908) (lf 16174948559) (lf 16174948559)) (lf 2023669) (lf 1008893186875850782))) (node (node (node (lf 1253509) (lf 1080981567373705302) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 9298239990318203011150) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101272265) (lf 140749300744214) (lf 15101272265) (lf 15101272265)) (lf 140754603131118)) (node (node (lf 14161191059) (lf 1035923578652311580) (lf 14161191059) (lf 14161191059)) (node (lf 434205) (lf 124806382125076) (lf 434205) (lf 434205)) (node (lf 107598678076773038304280644) (lf 972885284000301124) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522863)) (node (node (lf 6241361933) (lf 1144046255204073500) (lf 6241361933) (lf 6241361933)) (node (lf 14027399367) (lf 124807858815046) (lf 14027399367) (lf 14027399367)) (lf 7584211047) (lf 3441021)) (node (node (lf 783718705347707014) (lf 8412553062806469427246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1761491) (lf 7305586271203111387150) (lf 1761491) (lf 1761491)) (lf 7852433461) (lf 1026915281966759980)))) (node (node (node (node (lf 1138821) (lf 1026919680013271092) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 9298239976024551850036) (lf 3154485291) (lf 3154485291)) (node (lf 121510599237781) (lf 1153030365788028942) (lf 121510599237781) (lf 121510599237781)) (lf 2023639)) (node (node (lf 765696608578928779) (lf 1135033558861054054) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12550824099) (lf 9298194964217533874272) (lf 12550824099) (lf 12550824099)) (node (lf 2072797) (lf 140750240301082) (lf 2072797) (lf 2072797)) (lf 3547567)) (node (node (lf 47832447000599) (lf 126450682740764) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161600707) (lf 124804636852246) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7674737355146901635140) (lf 62129454243941) (lf 62129454243941)) (lf 3244369)) (node (node (lf 87421510402190) (lf 8265096195010743402526) (lf 87421510402190) (lf 87421510402190)) (node (lf 129757137731724) (lf 124807858077766) (lf 129757137731724) (lf 129757137731724)) (lf 1974385) (lf 102263507337244))) (node (node (node (lf 172037) (lf 927843786880041018) (lf 172037) (lf 172037)) (node (lf 95119232770189) (lf 1144052852273938486) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 828752501322055700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248886969)) (node (node (lf 113810124955787) (lf 963857187447488540) (lf 113810124955787) (lf 113810124955787)) (node (lf 30239992635415) (lf 1022408384273760268) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 1153029267886997542) (lf 1843297) (lf 1843297)) (lf 3178773)) (node (node (lf 729113) (lf 1080977167783411740) (lf 729113) (lf 729113)) (node (lf 56630687948871) (lf 1022424878559035428) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 990906273539784784) (lf 893003) (lf 893003)) (lf 3490145)) (node (node (lf 11208532131) (lf 9298239963929923944478) (lf 11208532131) (lf 11208532131)) (node (lf 130855844044942) (lf 17181728862) (lf 130855844044942) (lf 130855844044942)) (lf 141303419117745) (lf 139647037456412))) (node (node (node (lf 204817) (lf 1080977169327194190) (lf 204817) (lf 204817)) (node (lf 11142328842320922066958) (lf 9298194943326812946490) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12691792317210438467608) (lf 1153035863748902932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140754468896988)) (node (node (lf 11879456911) (lf 1035922479140667420) (lf 11879456911) (lf 11879456911)) (node (lf 102816283967642) (lf 1022408384407977998) (lf 102816283967642) (lf 102816283967642)) (node (lf 140752589652184) (lf 140750777352262) (lf 140752589652184) (lf 140752589652184)) (lf 3244321)) (node (node (lf 12550627467) (lf 1026943867054456860) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 1044959919260631078) (lf 1646665) (lf 1646665)) (lf 8389500973) (lf 3457393)) (node (node (lf 125906229502117) (lf 9298167914032467279916) (lf 125906229502117) (lf 125906229502117)) (node (lf 15101206729) (lf 140749300662284) (lf 15101206729) (lf 15101206729)) (lf 2023651) (lf 1080950780913909790))) (node (node (node (lf 1384593) (lf 1026943869403299936) (lf 1384593) (lf 1384593)) (node (lf 132503030849709) (lf 9298167936022699835476) (lf 132503030849709) (lf 132503030849709)) (node (lf 1802450) (lf 140750240268310) (lf 1802450) (lf 1802450)) (lf 140204243271870)) (node (node (lf 12013756563) (lf 98959670804508) (lf 12013756563) (lf 12013756563)) (node (lf 1024029) (lf 1022425976996937748) (lf 1024029) (lf 1024029)) (node (lf 128108474179749) (lf 114361558089808) (lf 128108474179749) (lf 128108474179749)) (lf 3391803)) (node (node (lf 6241361941) (lf 9297933719155262193694) (lf 6241361941) (lf 6241361941)) (node (lf 14564270277) (lf 17181728952) (lf 14564270277) (lf 14564270277)) (lf 8523735143) (lf 3383707)) (node (node (lf 1035923583015338118) (lf 9298086850338686091310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728659) (lf 1153003977508569102) (lf 1728659) (lf 1728659)) (lf 2007221) (lf 1144008872278605868)))) (node (node (node (node (lf 1138823) (lf 1080962875541815348) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 1080977167783411766) (lf 12550774955) (lf 12550774955)) (node (lf 121510330671253) (lf 1153040261392826382) (lf 121510330671253) (lf 121510330671253)) (lf 17249001705)) (node (node (lf 9887652990688889487364) (lf 1135039056553410672) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557072917) (lf 9372081019704308629600) (lf 3557072917) (lf 3557072917)) (node (lf 16980353237) (lf 1153012775078117412) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 84023517546408279848181766) (lf 927843783054671900) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953868501719538221060) (lf 1022408385213284378) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257893) (lf 8117504250012521594950) (lf 15638257893) (lf 15638257893)) (lf 3424599)) (node (node (lf 855771350710796430) (lf 8855401012569777553438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535523139599) (lf 1022438075651555408) (lf 44535523139599) (lf 44535523139599)) (lf 1657386792662138960) (lf 123154228576284))) (node (node (node (lf 1220741) (lf 1008908580038639674) (lf 1220741) (lf 1220741)) (node (lf 130303739076749) (lf 7896161328929044070458) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 891809493175287828) (lf 119311441649815) (lf 119311441649815)) (lf 1153056760913526968)) (node (node (lf 7600770206283894702214) (lf 1080950779503951900) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512780695877238806) (lf 1022424876948422668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338137) (lf 140748629196838) (lf 6510338137) (lf 6510338137)) (lf 3326229)) (node (node (lf 12416393365) (lf 1008922871206674460) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821735768226848774) (lf 1022438072698765348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 990910671586295896) (lf 1958125) (lf 1958125)) (lf 3359079)) (node (node (lf 12013887651) (lf 7822203208151649861676) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192783) (lf 6051198665889813790732) (lf 62128917192783) (lf 62128917192783)) (lf 9445818464107209818288) (lf 783713205641134110))) (node (node (node (lf 598041) (lf 1080980467862077524) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 9371900865823608832078) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101272279) (lf 855768601662275606) (lf 15101272279) (lf 15101272279)) (lf 14093884496544902529118)) (node (node (lf 14027202705) (lf 810743593928343580) (lf 14027202705) (lf 14027202705)) (node (lf 483357) (lf 1022435872199081998) (lf 483357) (lf 483357)) (node (lf 827491) (lf 990910677089222744) (lf 827491) (lf 827491)) (lf 3195173)) (node (node (lf 237595) (lf 1144037459110920220) (lf 237595) (lf 237595)) (node (lf 7047028807) (lf 124807858749510) (lf 7047028807) (lf 7047028807)) (lf 16175177901) (lf 3473779)) (node (node (lf 1368103) (lf 9371981911925203976236) (lf 1368103) (lf 1368103)) (node (lf 16174948497) (lf 5534689832924518449166) (lf 16174948497) (lf 16174948497)) (lf 1859763) (lf 1144001175697211422))) (node (node (node (lf 1646761) (lf 1080987064931844192) (lf 1646761) (lf 1646761)) (node (lf 797232803100295312) (lf 9372026969911710318676) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1720474) (lf 936831192174034966) (lf 1720474) (lf 1720474)) (lf 17249067249)) (node (node (lf 83417800140907063963435012) (lf 963869282075574300) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911243935) (lf 124804502634516) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 1044956072177893468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3350935)) (node (node (lf 6375596059) (lf 8855247890182446678046) (lf 6375596059) (lf 6375596059)) (node (lf 15638143177) (lf 127558584090728) (lf 15638143177) (lf 15638143177)) (lf 8523735087) (lf 3506559)) (node (node (lf 7046766629) (lf 9371972905825460846638) (lf 7046766629) (lf 7046766629)) (node (lf 46734814781461) (lf 7305658328797149446158) (lf 46734814781461) (lf 46734814781461)) (lf 16443547861) (lf 954858787440328750)))) (node (node (node (node (lf 1204363) (lf 116557158711350) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 1080981565829988406) (lf 11745452171) (lf 11745452171)) (node (lf 9002984002601856041108) (lf 828744804740546580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577798329)) (node (node (lf 11611021453) (lf 1144052852877934716) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025317) (lf 9372026979807314968678) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825498701903) (lf 101166882275366) (lf 69825498701903) (lf 69825498701903)) (lf 3195149)) (node (node (lf 963857191877664902) (lf 1026922976333217820) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 15369543875) (lf 1022431474957811738) (lf 15369543875) (lf 15369543875)) (node (lf 16175145189) (lf 972886377472131142) (lf 16175145189) (lf 16175145189)) (lf 3227993)) (node (node (lf 253969) (lf 9298167906335885885470) (lf 253969) (lf 253969)) (node (lf 52232104534031) (lf 1022438076188426328) (lf 52232104534031) (lf 52232104534031)) (lf 141303419363505) (lf 126452763508764))) (node (node (node (lf 122887) (lf 1135009369605242938) (lf 122887) (lf 122887)) (node (lf 1062946280693907596) (lf 8855401027962940342330) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1108004270019068054) (lf 140749300727828) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1153055660596461752)) (node (node (lf 1187857) (lf 810742494416699420) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1022438071088152588) (lf 1531963) (lf 1531963)) (node (lf 6510288977) (lf 17181376688) (lf 6510288977) (lf 6510288977)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 1135023662652096540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127007486173379) (lf 124806919143462) (lf 127007486173379) (lf 127007486173379)) (lf 1958059) (lf 3506535)) (node (node (lf 88253503491431971867082756) (lf 9297969755648862617644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12396716465226540187664) (lf 666609716973174796) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 958547) (lf 86870478733342))) (node (node (node (lf 1253511) (lf 1144030862645379156) (lf 1253511) (lf 1253511)) (node (lf 105015105904783) (lf 8855446074954330406990) (lf 105015105904783) (lf 105015105904783)) (node (lf 15101272277) (lf 7305658333195195957270) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118)) (node (node (lf 1812127763) (lf 954858784151683100) (lf 1812127763) (lf 1812127763)) (node (lf 3959791645) (lf 1022399588717477908) (lf 3959791645) (lf 3959791645)) (node (lf 1859779) (lf 140752253747292) (lf 1859779) (lf 1859779)) (lf 3309863)) (node (node (lf 1946329101) (lf 1080990361923141660) (lf 1946329101) (lf 1946329101)) (node (lf 5973352521) (lf 127558583976040) (lf 5973352521) (lf 5973352521)) (lf 2072813) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 7822230230848925761582) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430150867) (lf 6124994650483552600078) (lf 14430150867) (lf 14430150867)) (lf 8389566565) (lf 94566925910060))) (node (node (node (lf 1812045835) (lf 1144037459580928096) (lf 1812045835) (lf 1812045835)) (node (lf 1080961229026295952) (lf 9298167937122211463254) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 68725987057693) (lf 990874387702579222) (lf 68725987057693) (lf 68725987057693)) (lf 17249050849)) (node (node (lf 117110136283283) (lf 1080962874132037660) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015844126878) (lf 1022407285433204758) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 936857586895552582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293509)) (node (node (lf 17044242358287) (lf 8264979101420431556638) (lf 17044242358287) (lf 17044242358287)) (node (lf 14832771213) (lf 1022435875822960708) (lf 14832771213) (lf 14832771213)) (lf 16175194319) (lf 94566925828124)) (node (node (lf 15637749927) (lf 9297996781644673400884) (lf 15637749927) (lf 15637749927)) (node (lf 51132995510293) (lf 140749300678670) (lf 51132995510293) (lf 51132995510293)) (lf 8523800679) (lf 1144009971924451374))))) (node (node (node (node (node (lf 155659) (lf 954862085975212084) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 9298167918430513791028) (lf 15637815465) (lf 15637815465)) (node (lf 121510330785941) (lf 140750240202766) (lf 121510330785941) (lf 121510330785941)) (lf 7986667575)) (node (node (lf 10403045515) (lf 1144039658604183652) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 8486529217773582450784) (lf 12550840499) (lf 12550840499)) (node (lf 16980386013) (lf 96767358779418) (lf 16980386013) (lf 16980386013)) (lf 3449251)) (node (node (lf 954862087049461892) (lf 116553870131228) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4765294659) (lf 1022431474689376278) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 990910678028746840) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260743)) (node (node (lf 105014032031887) (lf 8855364983772758523934) (lf 105014032031887) (lf 105014032031887)) (node (lf 129757137731780) (lf 1022431477910601798) (lf 129757137731780) (lf 129757137731780)) (lf 17114718415) (lf 98965106622492))) (node (node (node (lf 1597603) (lf 131950455947318) (lf 1597603) (lf 1597603)) (node (lf 3020201997) (lf 1080990361923141686) (lf 3020201997) (lf 3020201997)) (node (lf 52232775720983) (lf 855768601528057876) (lf 52232775720983) (lf 52232775720983)) (lf 16443580601)) (node (node (lf 81605370651179753903570950) (lf 837756396002066460) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9002839869819446395028) (lf 1022399588180606988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418591) (lf 101166210596902) (lf 69825364418591) (lf 69825364418591)) (lf 3211535)) (node (node (lf 5972893719) (lf 954876376337989660) (lf 5972893719) (lf 5972893719)) (node (lf 8412670170696942895236) (lf 1022408385884373028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 8117540284307098763344) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3318163)) (node (node (lf 794641) (lf 8855473070163815612446) (lf 794641) (lf 794641)) (node (lf 130855844044998) (lf 1044959922884509788) (lf 130855844044998) (lf 130855844044998)) (lf 141303419314385) (lf 138547391594524))) (node (node (node (lf 1237127) (lf 963883579015348302) (lf 1237127) (lf 1237127)) (node (lf 1360147563759878182) (lf 9298167921729048674362) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 53332287348821) (lf 140750240251924) (lf 53332287348821) (lf 53332287348821)) (lf 14020088513050675347548)) (node (node (lf 5435957261) (lf 963864884028997660) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454634) (lf 1022399588314824718) (lf 104466155454634) (lf 104466155454634)) (node (lf 141302345441489) (lf 140750643134532) (lf 141302345441489) (lf 141302345441489)) (lf 3490079)) (node (node (lf 10671579275) (lf 1080981565829988380) (lf 10671579275) (lf 10671579275)) (node (lf 8486466154191170060422) (lf 1022435873809694758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389533805) (lf 3375473)) (node (node (lf 125905692565667) (lf 8265096202707324796972) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448465) (lf 936845488912203788) (lf 14027448465) (lf 14027448465)) (lf 2007267) (lf 1008893187010068510))) (node (node (node (lf 1384581) (lf 1135024762768031830) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 9372026966613175435342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272217) (lf 990893083158347798) (lf 15101272217) (lf 15101272217)) (lf 1153061708850118846)) (node (node (lf 10403111059) (lf 1080959575597105180) (lf 10403111059) (lf 10403111059)) (node (lf 1024053) (lf 124806918995988) (lf 1024053) (lf 1024053)) (node (lf 107598678076773038304280612) (lf 990899682509815876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183)) (node (node (lf 761885) (lf 1144052852273938460) (lf 761885) (lf 761885)) (node (lf 14564270279) (lf 124808529903696) (lf 14564270279) (lf 14564270279)) (lf 8523751535) (lf 3473789)) (node (node (lf 8486285992611741450374) (lf 8855274920576303972398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134467) (lf 7969669057857863204878) (lf 14430134467) (lf 14430134467)) (lf 2072821) (lf 1035922481221517356)))) (node (node (node (node (lf 1204357) (lf 1026919680147488820) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 9372080995515052818484) (lf 3959808043) (lf 3959808043)) (node (lf 134704738771141) (lf 8117504219226196017166) (lf 134704738771141) (lf 134704738771141)) (lf 17114783975)) (node (node (lf 1155085) (lf 1144040758115811430) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 9371981940512506298464) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 1153030366593335322) (lf 15101305045) (lf 15101305045)) (lf 3383707)) (node (node (lf 47832447049751) (lf 131948911968284) (lf 47832447049751) (lf 47832447049751)) (node (lf 1017928977795809475) (lf 1044959918186889238) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 62129454243913) (lf 8560181070686570725444) (lf 62129454243913) (lf 62129454243913)) (lf 3342673)) (node (node (lf 104464276209814) (lf 8855392005370522796062) (lf 104464276209814) (lf 104464276209814)) (node (lf 129757137633420) (lf 1044959921408114758) (lf 129757137633420) (lf 129757137633420)) (lf 13577312605488510992464) (lf 102263641554972))) (node (node (node (lf 303109) (lf 954865384510095418) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 8855364999165921312826) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 7231862348601457147924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248755897)) (node (node (lf 113811198697611) (lf 1008893184392282140) (lf 113811198697611) (lf 113811198697611)) (node (lf 1396180759362289702) (lf 124806382059532) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 53332690051161) (lf 891803991993270310) (lf 53332690051161) (lf 53332690051161)) (lf 3195157)) (node (node (lf 10268893333) (lf 1135020364117164060) (lf 10268893333) (lf 10268893333)) (node (lf 98530627489893313900199942) (lf 1022425978070679588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 1153042464845299792) (lf 892971) (lf 892971)) (lf 3514795)) (node (node (lf 11476967587) (lf 9372026940224896368670) (lf 11476967587) (lf 11476967587)) (node (lf 1071971074416623758) (lf 140753059471464) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9445818464107210014928) (lf 774706006252159006))) (node (node (node (lf 335889) (lf 1135020364721520718) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 9298239979323086733370) (lf 105015240155307) (lf 105015240155307)) (node (lf 12691792317210304249880) (lf 1153042460818767892) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 140754468831452)) (node (node (lf 14026940559) (lf 1080958476085461020) (lf 14026940559) (lf 14026940559)) (node (lf 855786745484361882) (lf 1022424877082640398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140752589652176) (lf 972891880533196880) (lf 140752589652176) (lf 140752589652176)) (lf 3277089)) (node (node (lf 837756402512576650) (lf 1035951066443415580) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4899528773) (lf 140752723427366) (lf 4899528773) (lf 4899528773)) (lf 16175177957) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 9371954890327439704108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16174948553) (lf 1153035863212032012) (lf 16174948553) (lf 16174948553)) (lf 2023635) (lf 1080950781048127518))) (node (node (node (lf 1646737) (lf 1035951068523839584) (lf 1646737) (lf 1646737)) (node (lf 132503030849681) (lf 9371954912317672259668) (lf 132503030849681) (lf 132503030849681)) (node (lf 14765670554) (lf 8117459187627968741398) (lf 14765670554) (lf 14765670554)) (lf 17249067261)) (node (node (lf 14161240211) (lf 837768490630152220) (lf 14161240211) (lf 14161240211)) (node (lf 8389042205) (lf 1022431474555158548) (lf 8389042205) (lf 8389042205)) (node (lf 9003074085041039229124) (lf 140751448506448) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440955)) (node (node (lf 1302559) (lf 7822203200455068467230) (lf 1302559) (lf 1302559)) (node (lf 15638012101) (lf 124807724646468) (lf 15638012101) (lf 15638012101)) (lf 7449927759) (lf 3408255)) (node (node (lf 1384489) (lf 9371900848231422787630) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 855768601125404686) (lf 1744981) (lf 1744981)) (lf 16980549861) (lf 810743599364210734)))) (node (node (node (node (lf 1204359) (lf 1135006071070359604) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 1135020364117164086) (lf 11611234443) (lf 11611234443)) (node (lf 9003002018649834406084) (lf 990869989656068110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17249001689)) (node (node (lf 9887652997286160605188) (lf 1144046255673950320) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101716973740197) (lf 9371981942711529554020) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690001999) (lf 140749300858916) (lf 53332690001999) (lf 53332690001999)) (lf 3260681)) (node (node (lf 711652314142883974) (lf 954865381221548060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11953940559313576148996) (lf 124806382174234) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175145191) (lf 936857580453101638) (lf 16175145191) (lf 16175145191)) (lf 3490135)) (node (node (lf 253981) (lf 9298122870339612098590) (lf 253981) (lf 253981)) (node (lf 52232238784583) (lf 124808529166416) (lf 52232238784583) (lf 52232238784583)) (lf 1657386792527921232) (lf 123151744991239))) (node (node (node (lf 1351813) (lf 1008908580172857402) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 8412670162993851039802) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415255) (lf 936845489449074708) (lf 135804250415255) (lf 135804250415255)) (lf 1153056760913395896)) (node (node (lf 7600842263877932630150) (lf 1134993975837704220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622761) (lf 1022425976460066828) (lf 12416622761) (lf 12416622761)) (node (lf 6510338129) (lf 12752191664) (lf 6510338129) (lf 6510338129)) (lf 3162391)) (node (node (lf 14563877013) (lf 1026937269984591900) (lf 14563877013) (lf 14563877013)) (node (lf 127007486189767) (lf 1044959919126413348) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941731) (lf 1153042465382170712) (lf 1941731) (lf 1941731)) (lf 3408231)) (node (node (lf 8338730055520019054755) (lf 9297942734051098345516) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192777) (lf 792714907673067532) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464106941382832) (lf 810734803271188510))) (node (node (node (lf 79791760605869320014184452) (lf 1135023663256404052) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458762415) (lf 8265105228598277226574) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384969) (lf 693636812295585814) (lf 14564384969) (lf 14564384969)) (lf 1720444884832141422)) (node (node (lf 1204243) (lf 95661135872028) (lf 1204243) (lf 1204243)) (node (lf 1024059) (lf 1022438071222370318) (lf 1024059) (lf 1024059)) (node (lf 843875) (lf 118759067730008) (lf 843875) (lf 843875)) (lf 3227941)) (node (node (lf 6241361947) (lf 1035953265466703900) (lf 6241361947) (lf 6241361947)) (node (lf 5436416069) (lf 124808529838160) (lf 5436416069) (lf 5436416069)) (lf 16980484325) (lf 3252619)) (node (node (lf 30239724216359) (lf 9298239971626505338924) (lf 30239724216359) (lf 30239724216359)) (node (lf 8855446076609906933904) (lf 792714907807285262) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1728691) (lf 1144001175831429150))) (node (node (node (lf 7379454317793767374980) (lf 1135030260326170720) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1080961229026328744) (lf 9372081013107238862932) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1810525) (lf 1153035863883120662) (lf 1810525) (lf 1810525)) (lf 17249067233)) (node (node (lf 83418980732527781374738436) (lf 1008905279020367900) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140200551866543) (lf 1044959918052671508) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 140752253812828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)) (node (node (lf 2080563215) (lf 9297969747952281223198) (lf 2080563215) (lf 2080563215)) (node (lf 14832771269) (lf 17181728958) (lf 14832771269) (lf 14832771269)) (lf 7449731119) (lf 86870344319004)) (node (node (lf 11342766245) (lf 9372080992216517935150) (lf 11342766245) (lf 11342766245)) (node (lf 51133264076869) (lf 104465416962062) (lf 51133264076869) (lf 51133264076869)) (lf 16443547829) (lf 963865986829303854)))) (node (node (node (node (lf 1335435) (lf 117656804573238) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 1080987063388209206) (lf 12550758563) (lf 12550758563)) (node (lf 9003002017000365523092) (lf 7969669061156398088212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577667257)) (node (node (lf 774698310208405636) (lf 774706000279355420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025301) (lf 9372081023002843512934) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332689936415) (lf 104465417158694) (lf 53332689936415) (lf 53332689936415)) (lf 3244301)) (node (node (lf 963857191810515078) (lf 1035930175722176540) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 125908377182403) (lf 1022435873004388378) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241481) (lf 990900775981645894) (lf 15638241481) (lf 15638241481)) (lf 3277145)) (node (node (lf 794655) (lf 8486529181489698734110) (lf 794655) (lf 794655)) (node (lf 52232104501263) (lf 124809066037336) (lf 52232104501263) (lf 52232104501263)) (lf 132507191877809) (lf 126452897726492))) (node (node (node (lf 188423) (lf 1135009369739460666) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 9298122885732774887482) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 882806691967041556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024123)) (node (node (lf 1140973581) (lf 94561624227868) (lf 1140973581) (lf 1140973581)) (node (lf 11585104749883086422042) (lf 124803965763596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517712) (lf 120959031181404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326231)) (node (node (lf 10404098780955983101962) (lf 1144030862041055260) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 127008023044291) (lf 124807321796646) (lf 127008023044291) (lf 127008023044291)) (lf 1859755) (lf 3539303)) (node (node (lf 88255274378863047984037892) (lf 9371756731943835041836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101553901350691461298454544) (lf 792716007184711692) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974947) (lf 927828393717252126))) (node (node (node (lf 1384583) (lf 1008923973335646294) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 9298167932724164952142) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709622493337) (lf 104465417027606) (lf 123709622493337) (lf 123709622493337)) (lf 141304358953199)) (node (node (lf 10134659219) (lf 963865983540641820) (lf 10134659219) (lf 10134659219)) (node (lf 8389091373) (lf 1022401787740766228) (lf 8389091373) (lf 8389091373)) (node (lf 1859747) (lf 17181311070) (lf 1859747) (lf 1859747)) (lf 3359023)) (node (node (lf 237589) (lf 1135033558256893980) (lf 237589) (lf 237589)) (node (lf 7047094345) (lf 17181728944) (lf 7047094345) (lf 7047094345)) (lf 16980484269) (lf 3375485)) (node (node (lf 127004935774371) (lf 8412526041208705155118) (lf 127004935774371) (lf 127004935774371)) (node (lf 1745107) (lf 792716007318929422) (lf 1745107) (lf 1745107)) (lf 8389566549) (lf 837764097616855084))) (node (node (node (lf 1812062219) (lf 1144037459715145824) (lf 1812062219) (lf 1812062219)) (node (lf 1080961228892078224) (lf 8855473100950141190230) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68725718556701) (lf 8560280124589605617686) (lf 68725718556701) (lf 68725718556701)) (lf 17248952545)) (node (node (lf 117110136316053) (lf 1135006070465789980) (lf 117110136316053) (lf 117110136316053)) (node (lf 139650796044462) (lf 1022408384944848918) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563297027211302) (lf 108864402604102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 52228882882575) (lf 8855274911780210950174) (lf 52228882882575) (lf 52228882882575)) (node (lf 15906513037) (lf 1022438074846249028) (lf 15906513037) (lf 15906513037)) (lf 16175194287) (lf 94567060045852)) (node (node (lf 11879653541) (lf 8265096207105371308084) (lf 11879653541) (lf 11879653541)) (node (lf 102762974726248130400632900) (lf 101164599984142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523800663) (lf 98964972421172))))))
set_option maxRecDepth 524288 in
private def p24660 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb5c4204e7d8e2a39ea3ddc7bb032e1e2273dc035006e206473bc5ed1ac133ee17384fe875f15f41e583ae992b145c3058c9495d3075412347d18a2e15e42d8470b8e9e1c2a27fccfb09fe1b843f582d3107a1f4457487a68fa30bd43d381970fa12ba601a803315d205745594e2f9c5e39a267dc4ff0dc215fc3f58e010e730b4c41e46e1806600dc1368211047513fe27f8517111a1fec2b8850b007239e444284d5105218140ed84fd0e721d643708e7719f61b8c3f54e778ff6018c019803700ce09d4123820b047d39a614182ae8dbf1db436f4cfb806600dc1204ceb83e22d32656ce6900ad326e02b8e69012d219e2bd866689ff13fc01c8e7910ce221264ac5790a05219e2f68065006e00e403382bb19f6326c2718cea89ff13fc44d87158c12384227fc4ff109e15f41e285ae8cbb135401b8039192a13f42718cac89ff13fc24e84a310ee219c30684550c6513fe73b88770ae6190401c8e79110a135474085790afe22343fd85fd0cba1dcc3b8874f0eb21cec38a84ff0c66115473d8e7e89ff39f441481db09fd3a0673b887707a216ba73fc44508aa117443388570bfe36ca73ec60b0c1a223473dc32d10cd39e626c85e90a3a13ba73bc1a30f4d1cce3a787329ceb117420e4e738ada13ea34ac7570d2a015a368c70f03521bd436843bf877e392e72580569ce309440f34e6f886a064a736c7190d6f1d6c35b4e6b88ce01da3a8c7630ea2170a72fc1a91cbe1aea357c75d0d5d39a672d86929ccf03640894da38266045a34ecda30d39399615887710dd31d6437449bd85ca0ba44de47538eb21d4c2e14e638d521c763ab871c8d4b1d6c3524e618e3a397e3ab86cc9cbb38b43784e5b8eba1a7272cc3710c6527e617382d713f1395e02b81bf0daa1a4a72ac44f0d2f015c34b871e9ca704b425e8e5180ae0f04725ce4b0d29393e1ae812d097a113c1e08e4d8e3a392e3ab870c9c9309cc03b4e47808a099a36bc7570dad3916443888900ed390e06780769c8304e403b4e3f88aa10f2210c3e5061a0d0a20cc4190b92108271ec5870cda38ee2e7846c9c73387c239854107da0fac10b82130051376e2c48dda9c6f183c2c086669c6b1d6438a4e3382720814718c0d500ed38be3758e2d8e9e1cea715c3410a0138a623a85cf0cd9389e6e885409c4b15242c94e238ec61caa344c4d70d1138862fe856d0ca9387e2e984729c3b0cb427d4e1b8b960a3420b831b0051386628685909c2f0f141d54e1586de01da6a3c3df091211ca6a1cd431a8d1b063ad86c09c271a5c02b4d43843e08846a1424d855a09323a1c5670ca914ce3a185329c2315ec3324de78aaa379a707c5c908d9383630886649c170cb46914e098c7e17fc32c4e079ad20b3a702c3eb0051380e1ef846c8d0b1a143b04e01843615026ffc21b05ee162433685d1059d37f605883ac9bf7086c17b8589058e37e62e8866c9bef05346b48df48cb7190432d4df5844205341664df38ae6196a6f8c57b0cd537be2be8d968e5b180432c468b8d161cb26f6c5890cd937ae073811e87c7111c21743e187c20f8c014427b85f219b213bc27b00da09da220c0a1075910ee22085cf087537a62ba86578c82180432b4de78afa15026f2c6410c8e378e3728de18c8217f42b686569bbf135c27f4ddd89b6160c1a086130a11376e17b86669bb307f40fb84f08e83136c26f81e68d1f1a3c3a085329baf157c11c4dd584a209f26e9cdbb0ee1374626e84df0051373e2ff84a30ca9193e2ae864e9b9b16443b087630e91372e6a587469b93152437185911b8f1b7c3b687469b8b15846cb4dc38ace370632086569b7f15642a04dad89b217bc2ab84f08ed713642ad8d968dcb36b43b5468d8d1a1b926dec6e11b771d6439c4db9841e091a371c20d048d1a2619684fe8d0f135c2b186570ed61dc43b9868f0d0e1a243a387390dc613fc123824b065214bc05083a90766164a6dbc0d104f936d61078285057d36ce1ed842c9a7f0f7c69f46558c8219526d8c47708d936be24885f10c9136b63b6875e9b571d3c3714da98dc61d3c3b94da783ca16140f446978e8a1a5a155c30906890a8615085cb055536963578da38eba1b2a072c0e501c617626d0c287058d367e01a85eb0bda04226cec5d10bae10e26cdc035026a01da6ccc1ad03a1096e2f682a48367096c16181b30445365e10a85409b2b160c2a04d93809207ec03b4d9181c204026c7c2fd0b120c026c6c0e1026a04026c5c2110ac215026c4c4db0c1e17626c3c2bb1b0b17b41544d8381c20a6c0804d81813e35fe2b08238813f00cc04f46d58eba1b526bec1f7009206b40f44001801200140008057065e1a44380c75b0e0135ee1e680769af3155c2f7864a9aef0dcc03b4d7587be120c2364d7380d611a26b8c3db088e10b26b7c58b076135b63068457087135ae0a1814700511bb632082850c020afc37686569aaf355c25f4d698bae11d26b3c21f044235066a084749acb0cec0144d63814206426b0c2870551357e22384be9abb13642774d5b8aba19442e484729ab30db43194d579a961ca26aac5e70aba19426a9c1cd09b20c9427b4d5187be11ca376c76f0ec61bb26a7c1491a9b0f9423a4d4b8eda1daa6a4c5f10ca1351e23985d7059935161f2846c9a8711cc6a0c3eb07da00a269fc48b08d934f6035807104fd) (q (ReplayFast.packedGroup 6 0x382e04380ba9927156474b43e992f20fa47058c93085a28742538c0b1455324e51383e91d3210b450e86031c16119c605863b1a7228ac285856d1c421dcc71684fb0852320c0978deb18a2324c0a8890e9d6f121c6a24eb5839a0a8a705ce9907d225e475a842d1c153ad650a84a51cce2872756c3df09120c9420b4e1d8bde3572216c60d00e2116431d8e1d0c6d0fa6513897907d23a647548a2b1d5a28742538e0b1c42162c6ba8a1907b610b41948eaa9d5b3ab474c4eb3890e1922758c55d0c913abe04380b49d5b115473e811701ce3532755c3c3074d3aa62c48e949d4f117431d442d8c061dcc3b88e2d1c6a1d14216850b088a18ea752c4891c053a8e2c48e0c9c1728545138a1d0692382a74fc5890cd53a6e2ac85f51d2f0c946ae4e939452179c6854d5f890e11b2685c55d0c95287e2c38e0c93c3157424a86488ec711e46af43e992f21d8c685861113c219942c38a15093e0fa450f49e18ec6342c30889e112f219942c38a150146306c05d801d010e045c649817119053a2e2f386349ce7081c2934e7187ca11d42ec844301da368a1f4c61108aa19941f48e7d0b0e0d1401281169a171d8c4bc8a2b1a16128450f8e6787ca3a82727c0e7022d0fa621d843907d2045a70ec5e90a4d1d8e50e89790ec6386e25384a514562854605c6090ed91d8e3b18d0b0c1228744f08a2712f219942c38349142a0cb40518c0b1b07033405c4c9b86120d1a3b6c5870cc91d8e4138e9a8ebb15744bc8649090e3a5c50f46878c821a1a147c28f1c351d6e0158c9a8eb3011474944ef89b213ba3abc0c91c9d1d563018e1c8e9f135c745474d807e399a3a2c4d71ce51cd60248e708e6304c415d472f8ad61b8a396c6410e591c9e09a8d8289cb135427240f5805a03d227dc4d709f506fe01781be838300bc0e041bd805e06f218bc031062d0c560188314812b00ac04a409180560242049c02b0125025e0158096822700fc0894115807e0452088c03f022103e601680f8814b00f405240a9807a02a2053c03d014d077602081dc81f700b407d431980620c6207bc02d01ed0cc602183308667010c199432f80860cba19ac04306691966320865889fb135c27e47238ec61cc2390c76d0e69002e3a2800a8db31d1436c46a18e8a1a82355c7450d551c1e3a287068df71d5c37d46bb8eae1aea358c7570d611c163ab87048e2f1cbc38b46c78e5e1b1a299c74f0a651c4e3a7874c8e1f1d6438946f58dea1c8a37fc6f50dfd1c2637a87208df31bd438746dd8dea1c2236dc7270db91b0e3ae86f88d331d7436146938eb61b6a2e1c7550b85015e34c80568d231a4c02b46838d22015a005c683001537ce3208df2857f190c15f46478c7e191a273c4d509cd13a626a84e889d713542754e6b89ba39aa6d1c0471b4532ae1e28caa903b154c40e43918aa60e42210c04b0841369e0248da69bb313646ec42ab80960aaa6ebc2151bad37ae0238dea9b9f15cc6e74d9983ee36620d9c08b0365363601a8d8c9b2300d46c841e5809207920f3c04903cd07a602481e883db01240f6434780960d1a1a5c04b06950d1602583448687012c1a1434980960d220f5c04903d5074601b81d09ab712346ad41b789be06da187c4dd061d041e01a8106820700d40814101806a040205bc045016d02ee02280ba8a13136c2844119808e046208dc0470235047e023811e823b011c08e40b9808a02e2059c045016502d602280b4820b00d40824117808e045a084c035021113c626c84f089eb136427a450789b6141a282c4db0a09140e26d85028a03136c28041cf806e073a0e9c03703a50c9e01c832689e7136427944f789b213da5bbc03716ed39e62a78e788dc31554370474180921d0274dce9b143a3a7c4bc8a2b094e342e1818d0a9d4312142364e9f943a289c4bc8587069228542528e0a9d3b11dc1c34e9b9d2a0c0c6614e99943e25e474bc199121d3a5630486649d2702cc04485409d230d1c26e830d0bb13a3e1f383e900513a3629f808d1ba13a2e2b684fc9d13171c2e686329d0f011402482649d0b17a426c84f10c6a080467d4e2b8bd214743194d598c1a15f426d85171c5513be2f48d5909dd3a0e6448153179939f6306843d0b9218da73ac60d0bd6114431b463d8bd639d231dc63b0b8a18f273dce2309a539ae1b3836d061d388e2328e6a99f718cc31a8139057532ae2be83ac992b17ac1ef85d896ef017c00c81d290cf3014682839919fd20e641c8197033e254a41cc99d034622da40ec57d078a16d23d9c4d70ae218143d947cb8f1211fc40e47619c461d823d9c1db09f913fe26d8c9480b3016437084ff0f661eee17582d70fbd1ece67d805909fe086c3dd473b8b9a150232ec6091bb50e46019803907a20e4202cc73b00b22ddc2e68e1105fd016639d85cd09b600e473c8cfb0cba39ec43382f900b21ecc0cb87808f7700cc01b82eb1d0220e202cc4db0cba39ec17c805900ce1d0426d87bb169e076c3e581970f3920e611f87da90230cb45c6473b89fe33ec73e873b0ca60164008806703ca0bfc64a8cab10220b5c3f9481185ae20e40ed881a8e7739f401c8e7900b2004403381e5192a197602c80670022079432e8e810fdd197632e8e81102119762ba85fd1bc21dcc3a7873b1d0220343ff81db0cb93a0601a80371ced39f673e87151cff) (ReplayFast.packedGroup 6 0x337a5e9c1a7034616342568d31097a0edc25d8d391a76337c13b8c15044a11a41f785eb08123e2c6898bd3060e025c18a86ff0d452f3e2c68bcf076a33bc7548f1c99df2f3c1c980950e561634256834919de0f5c06a80cf199a0e7c5fe4cef979e0ed42c68cd31a360e7c60880cd1f1e09f41028cee9e3b01bc03a827d19a612d41b88cd8979f02542c684ad179e12dc25a84b11d523c747c8806f00ea0dc413e8cd29f233e44038806b04fa33741be8cd29e3b33646958ba31e393e4623485eb0c12302c7c58cd31f1b034c1eb4f8b81a209f410382050c693c7613b8f79046608ac7c94bcf834e2f3c7c64c1580e23c725e7cf910b1a12b40cf81a3096e12d45e74bd19d5209f25e7cbcf1eb230447c58c14979f2f3c5e88f8b81aa0dc47c54f938b0e15027c8c0cd0b1a3e3c13e8205040e01c403a8095095a12dc25a8c0b1ef234ac23485eb0c1218d27c7c58904aa19aa7c6c58d095a2f340cf81a3096e12d46698cd906e23d645fe80cf1f17302c1eb4f8984fa0814103863a9f0f1a7c0494f858b0e0eb27bec58905f619aa751c5350719395e017850f0a1a395a50fc3e50871079e2868316812b3a8c50f84230e56163425680951ef2337c25a8cd906e20f5c03680bd019e034c5fe8bcd033e06940d1807b01261a7c34d86bb0d4a029c052839f199a0d1421a802718ca079c7be8114812b3a8c50f872b01293e0e0738da29f0310347bfcf2b020617b40724dcd8a8e373204ac09519f3337c25b8cd2812b069c0d181a5033e163413b8225012a09f41028cf9096e33ba626c3550d290256037806b01a203346268d3117a6306c1da807b012a029a626c423096e12c425a8bcf182234bc695807b01221a7c34d86bb0d4a029c1cf8d1b068a10d40128c770e9a3d446264f7d8b1a12b47bc8ca50082075c25a8cd906e20f5c05e80cf01a62ff45e681a5034612c403d802b0126337434f83770d2a331c1ad8ce11ef718c465e4f7981aa0f5c7bbc07504f93dd62af85f30ca13dce1bf8540881f100c20785d89ee303441c64f6f881a10142364f6d89da0c9a7b5c0ed0bb13da606c80f69ecf06c40e94f6583ee07927b1c41102053d8607a800701213d7e21a811a9ebb17a4278461b8c3617627adc42308d13d5e0708102812b3d5c04a47258d561c927acc07b014e024c7abce5b0d4d3d562ad8541045a13c27a9c0f51e4a044a054c07b01513d4620681029e9f037409f81130d761b127a6c081019602d27a5c1ff03a537366e686469e9308040e84e15807238521dfc35d097a03241df4f4785fe02c418045f98bf20f8420e411181ba04427a2c07f014d3d0e1ae8b989e832e245a384f917413cfe5838427172d3cf61f2843c99370d8c64d4f3b842615020dec1ab03793ce611781d09e6f0b4417182e511813cd66ae8e9319353cce12a80cd04e93cc617582d705ce26e2797c03900660e2a796c2511d7928ae1668a2b05913cae09b81089e5308541654f27873210c2792c6af0d713c8e2f982870c9614e41664f2183ea384a78fc6a10d653c76035827c8897384c22542b1821e181c158444b8e3e112a78dc5e70c653c660ea824a9e2f039c08c42b185060ac278ac2d512c53c4e2af864a9e2317e42ec4f0f8b06184c1a085009e1b152c3234f0b8aea196a784c5f30c953c1e2f386369e0b084411e4f0384221502780c58905ee19b277fc1cd05513bf60ff827c9df7067c0cb89509d6b17dc75a4ef98c8e1b9432c4ef7847e0e0427b4e998cd219ac2e88e989deb184c2ec4ef38bee35726ecc5e91bb13bc630486689ddf15343234a7f8c0a181c53f4eed825e045a775c28705993ba62fb8ee7839a13c2772c1db048d3b8e28585029dc317d46a943e387b60f8a76fc13302393af60fd81ea9d3314f41634e27829a052c1618e2687930f2475e867d1d313b762f5841a9db70a1c1524ed98c2219b26f9c4a91be53af675e8a2898f731ec0bb8c129daf073476ac55b09ed39c62c58540851f0f7c6a38489029a0a3a725c2870bb128ae10d8302877b392c1de4a1d8ede1a143234a158a9617743234979842a36823aec085013d0f261e485c91d423a621e4c3c90e5628ac4bc8a150eb928660e28238921f1214238475d9d321d746ba8a188ebb3a643ae890f1451285625484a7142a39c450e4dd98c163762738c6131ce13b4e28a8c929ce3136c1f283411ce210e2395c60f0b021992394c72b0e521a146a58ecf8c8e14a432a4dd98a2a140428385350b0a376476781e49da306c40e74ecf835a13c2766c3090685124e2498eb09adb1604307836706ea1402513c4650a3218ca264c1fd03c9114e07283e9853204021e4ce9908a60fa41e4846509a1114e74c83e900e625e450a84c9094a12a450e8a2b07ca114c3088ecc8993285474c83e900e6289c6b68a1d065a348c1b3836506960d8c69c84c9004a344c241810314320fec6284d6d9d320fa422983e51ada0d942684ecd887a393c23a4ecb862a1bfc02b4ec98aae17bc3244ec786ce0da43194ec587be0c84244841689df147c2774e938ab20c8c6ae4e1d8aae387270dc08701650fa674c83e91d2635d450c890f890a34ec23f890e87d325e41f48e1b14390fa674c83e90c1a11541f28d4d087a3b0e0738ec18262045a75fc2090a4d3af6176890e9d77081415d4eb983e61a5274bc21b058d))) (q (ReplayFast.packedGroup 6 0x3f1e13685b09f8b04ec7e1c5d308e93f0607080831ba13e9626c84db1ebf01cc03885269e23174c2364f0d881a3caa338c6711c213ba606a83d69dcf17bc3284d598bee3b9a34bc697089135262ad8d5c93c304cc7af48e781be0402472c309064d238e36586af01e9237e0fd81e891bb037c097811a91b706b40e748bb8be22782450c0d1013d1d56146821f058d132628484c90a011c5608b8d4f02350a3e6a38489051d0c6e2b0823e851f004c14385d70b960a3c18d841f0e1704dc6c8452d81a203541c545218c32188c2ec4195808e01140ca4495829235a446a43a1843e381423643258e2a228419288e908323f0a192c49511d61c54450832511be17fc253865905d622ec3b88e350ee638b4385852111ce1d54294852d0a96238c26c8dc50af215f447288db065a17ec1d0850b1d3623741ed8177086133fe6b382cc91c3052448748d58292359c16747158f021e0c0a485439ace35a416644958a42239c2bd84951f8a182413d44958a42239c19cc6790e290c961f283251d422382192c32511aa3c4417388e8864b12544758d491e2223a429088e7050e18342f68cff11ba0c943af8d4b1c42239426d85791ab2145c28085d906721082192c479064a3c347ce88e30a8614747744cff8c1a0a1c24a88eb1a923c444748cff11ae239426c8e2111c6152c3aa4ee9864a11e47ce8f0d0a9a238c77488ba892b1484473867509293c4629088e71d67154433d85b88fa313fc3e88f1103f23aca789c5e71e253c462bc85170b5d33fe26d861311af0f7478845b98bce192a2dbc5b90a6a16da3aac76f0d0a0c947d245fb89ae1d52290c52111d633fc17c88a10bf60f9446f88d7021e0fb408f85cf1f82199433b8fc591423f0e0cf88e09f83161c33188db094a320a67fc5fb07ca237c1f585cf0bae1484475866d179e14f42c388e506960b3c46d832d029222842528cfe9f7f161c13d469383ea1a4a685c5e70cde342a7ddc32907660e9a7dbc13102393e8630486770cd117ee23a8ea10bf5186e33b86648bf723840a4819f114114862b3852111c2106447485471f423edc2fd8fbf0bae186a2fdc5fb0bfa17fc47288df0682115450f461b9f76186c46f4fbf9aea106447487810f0637d430d88df1f760fac1f6802905ce0bac46a88bb1f7b07144b7461b883223a419283e50c353eee20c88e9064a36c423a864702921d7c4508d4b094e19527dcc3410c2610e27dbc52111c21064474854711b63ee420c88e9064a0f9446f8fb71b9d3ee629088e1083223a42a388db0ace3ee420c88e9064a235c30086550ede1a146d886469f73128c73388de9f433e8429088e1083223a42b383250a8e172430dcdb10c8e186c3af4fb78ede1a147d2c64705ce3e9446a45219f42159c6a486550ede1a1429088e91f6b179c7d9c55d1f6312343284d4989323ec446f448b891635227d8c4a11a9e22826cac4db1b293ebe0a484749f5b17b414382a29f5714342b2851e9f4b0a1c3c1878108ee350c0a4865305d622ec770c21506060b1a769c8e90833179c20c4eb381aa09d228fc5490b2112562bd8e0c864b176c24a88e1064a238c2ee88e9083319f42494325892a23842ed87810f063acc47485df0bc2237446a845d091e0c9428f84189d67155c24a88e10bb63acc24a867d11c112562ed8ee111d2177c2ee88dd1f56125447586091da53b8624a88eb0c1219bc769ce11012a239a2ddc66f181512562ed84950ede16ec47485df0bba23744718ed311ca388424c88df08a23e922ddc4950ede16ec77085db1a153b8633d8dc311cd12563428fad11ba3b8424a88e89f57238c7d2862b1d3512562ae84951f553eb62ef88e90aba12347d5c5db0ca13ea628585909dc3177429088e311ce354e1928e7893bf0f0c1c349b58ac23b824d9c5d1054525be143896e8a3f03fc28f496f9ac20a8c09a81028e471c8c3a4461b9a963702290c61b0a8e3e744b789b48a3f15641c3838f1aba034c290851f00ed25be4d9861b8c36151c4b785eb1aa63ea432385dd0bc23ab44ef4fa99aa611f417388d49f4f14342724fa59d5a238a6a9c2ed1aa53e8630088d69aa70a1c32982eb117608546d082cd1927052418149e38292351a4edcdcb0ca9186e4b78e0313b625bc2a384770c8e17742f082ed080217ac46a88e3050e136430d8c9293b725bc4d9c5471f42191c2ee85e10bd6278c17082f113ca276c4d985611aa53e8623e89e385ae23624eec325083d25be2a38f9d12de26d616b89e292df151c7ce8fa10c8e17844ee8287136a052446e819912dd26d6166821511ba0bc44da4fa19f3a3e827d1c3e50bb13b9e2ad8ee69f4311f446e4f9f9b96163a7cec4790bbe191a30dc6250c353e6e1a38d9506853e6608d8f9781d603a42ec4f958102032c04f8f4d01663e4e2c58d8a81f30fec06c80f89f2314d41c54f8f870a1502368c0c90da20eea7c5c2890575077627c81dc9e3b0324366870d03520eec0b783931e991a86062802b025203ec35986a11c2600140494dbf9b7e0c9a72bc0c5005600fc06c86910d5e33ba689c15d012d33be0ae80f697a7036c0a880f697a30a6c08246bf8dba1afa5e7c5810cd902565e78cdf012a01d4037858d17a11a4e020802f0356395c0ee86930da61a0c28981be812b2f3c04a872b0b1a12b43048c0b1d520d246918bd31ef2) (q (ReplayFast.packedGroup 6 0x3c5a823c363208d40960f890249feb04947fa4cef825233ba7acc0bf1eb103e609380f883bb07cc0ee50c589421cb2513c60b144d3cb60688f2c886f04cc21b400f81fa003a825c2012095417e097905e8be304dc2f841bd83e206f2813c537204d40660a9901897a304d45e845fb8ade17ea054c0bf01513ce60ff8f389d5b17d4756474f8bfa1d3a3a6c1230e991d162fe87448e6b07e439a4db58c8636d2393c0350e4d236619288d8a16b032c86246c381021b0a472c36311c9400606590009fbf0db47ef4bcf8c1e2f3a76bc5f71dad3b361b18ecc85570d8c1554d99806e36625ffc17702f22ffa50eca1d0cad0a2e14590b4a193073476b838106353c161368f04a15b18248564f75891a3dd2720c2051c813cb60ff822f04fd073e0ff81ce8dcf182c7964437886e046a219c7510dce0aba14fc43302350a7609a8109053e0a72863c4f1064d43160408f4d0b1602ca861c425072e0cba779c1cf1de60742860c5550b6541ce2129072a17f034484c50bd84ba150281bc173206d42ee29a853d0471088e0da8222a173183422150b7819e02da6bbc2071aed022e0458540a16b0a240144f65835a3d92859c57d2163154c2a050af9a82052c01450ad8cea3842333c58905f6199a855c0cd0eb142a626e84db0ba6173421c90a786ca0d1239dc5890e761992852c56b0491428e23685c90ca13b9e2ab8ee6a12b42541c350a1838e06da84fc389071a1564472509d8ece1ccc275509b89ba13641934fa78a8a3e9a84cc083013d23562eb88d4a12f026c10b808c9a3b083c3764c13982634a41cc8d1ca12b158404f8388a127352c6e75091827e1b04356506186ae0c1c1cb90609ed3048c7b4508f8752326c2c183ac9b7f0c246df508d868641141a34f6b81de3daa845c07b017e024a278c55909e108b611685408d3b1a74049508986ce01da843c07f204142160a9807d005603240928171007e1a0c360813ea107187c31480e4a1030d941d28342a0ff384c38f844ca0fb182c2805073896611327c3ce130d9e06a2656c3ef1eb517e682c8f868483031c6569072846f08dc29c8240801f007400b800f004617e230ec61d0bb141ee35f8332a0f3007404f48e391c606a21b7c36f064d41de1b483469a93073c6a481d2a0eb0db42345073818e024a838c07d012541be0948179207141b630890409cbf04940b88e5f022541ae0fd82baa0d302fc05350678a3a153c2d850658272364a6f8c6751be140e606c9038a0c7039c08d506188560cba82fc0df031204623ebc0df13c11f563eb87d500ed41762c3866aa0b7020c6c04f5181c23d4282cc0431899415e007801700ed41560d88290a0a7003400a80769b3f367c081429d81ca040a14bc29d052e1762828c351072e0eea7b0ce5b1ec11cde3a887371bbd413e0808d9f9b3e0392765c043060e3b2a826cd3d04223052825c29703a504160828299053e1762824c1791fe1411e1848c9b068641162c1850297a704a45e94085810a1502821c39b02f6029a7b6c36f1ed9236e0fb88daa0430e640534f63805a408216dc91d11f20b6c4ac4f17860e13e4198464d830e386a2f8c0e11ec5124624885f10c991c0e0998f168d87032c04f4315869e0c1c19783150d861c0a820c5870cd940fe17d81e49cc306a47308448a07b01bc0368327004e074a7a8c1371ea135ce0378d72838307c40d581c09e4b0f7422885eb083903de79280f680071c1c7098003065d40ee1eb8553071d40e60b08da58352369407b4d7781aa35da81bc07f01492ece0af8155176540d60b18155155140ce2148b0e9a2703146894b7396e612f45b84fb18abe171c7d85031820e040c14d81370c7140be0438dd0a05b21c44a6502b82aa2c92813c53f204d2cae595829515cd40a60608ad2a04f08fc7a5823ca023103480a500fa01e2e0c1ab8b9899d740446758b36a04b0a540de5023825a04a457850219c261acc07b501f81960204059501d82c62ac280dc037006608fa80bc53f0baa136426f85c7047a08e47e09016a0330314048c07d01213d2e26c84df1e95405e15281d2a02b04bc06f8102a0270bec336501183ea07cc593500f86be0d6c5bd4adf82be055456f500d818a032455c4f618d5e3d82805c25504f93ffe0af8ffea0130a6c7f95007973212f45d04fd5809614fc26d84dd06ca0d1c1be823f047a00dc10080d51faa3fb403b50058082400e01e8acca003020405b4fff82c62a927fecb5d03e62cea5cfcb9f172612d45cb4b9f897a12dc5cf4ffb8d7a044a7fcc15116313fde2d58ebe9feb054c7fa48e7825e239a7fac0c500fa05c4048869d8d3a06a27f9c4d909be3f3a7f8c12502253fbe021803f16093fb60988feb8b9a174c21e4fe981560eb27f3c19f1fcb068c45a4fe389b2137c10181d29fc32e141fd8ba29fbf136426e8409064d38be30287b303b638ba3c2c7850f0e01da7eecba3097a2e6a7e0c0351f811bfe26c84db1fba24ea18cc0570dfe0c627eec9390a1a24da7edc4d909b629c453a850d14e53f6626c84db00c2017c2934fd79656138c5b14871929e14344a8486d89b2136c438886d0a1a21d27eac13900ee0814100823a9cb317342e383731cb13b1e2e685c71d8d3f4e25189849f9b051c7e64fd18952295a7e7c20103a53f360a18dd09f9704a40f98e569f932e345cf84291619) (ReplayFast.packedGroup 6 0x39028cbc0d104fd124e6348492a32b0b944b35193a256283a886c21b1ce13cbe16a8eb185a6234a71dc5531d6117de06c8f62851f0b5c886401b80360a3a1c8c3911e5d15b626c85f6853f17f42b640eb81d60a7a339c6731c75412e0d8904a8d0f17f43434e3b890e047c29a8e3b0cc944ee307913a9d630f442da45f38be63ac28c4c50b2311363e3328d8f0cd146460878c6c89e33d94278518f8aae44d28c6c0b11add462e38991898ad20ed42c751878aca163a7a7c07f1e9d3d4e06c8f5298930b5416b89668c27184c624518584da09928c1c26d2181460610981e4a2ff0b5416888fea2fb09b42d94fc78aaa15fc7e34f4f82fa3d3a8bdc57d075545e61da8592a2ef159c2c742b5808200fc15a4fa99f523562610c15f184114ce3218575041e14ca8bac55f1e11162e2c580b104c931261a0844287e715d48ba43f187e60fc4624513f890a44fa114c229046215028bac57313d944fe1e884ce9a3b15d468e4f038ab200a418e838684eb085413a4ef58b163c0a324c4db1de9047e707864881d303a408f4f2f8aa600e4019913f1e5d45ce2a38646a2e30a1c15480e112dd45be19d830e9deb0f9477a516d87ca3ee46a6516b9f2e047a8b4c47f143939766da8e5d0f6528762b38a1c9f73184c1a08fb91f06110a8b3c48d1a8945962468472a2c7022c0a751618a7a08f28afc555047515b62b68ddea2bb45048adc91b22b30b5c4a951578c2217628aac039006a2ffa772c20d1dc9454e01b80350551438609790e0939b454c4e682ed1191450617682d5148d281e8a08a0705ca254a8a9c2eb05d2254a8a8c14921d1453e0ed8ddea29b15f41e285b2a07715d46e04fd39c3e40ec2394fd19fa2129c7e94fd19fa2264a8a5c193031e021c05b49bb9376281c17189cc93770b9c17589ba9c0315fc70050cf8afe433a8a4c3690875451e0459112a28b18443344f7780de3dda8a1c5891b154506176911585ce23da167c2f902920b3a7a4c3c51e9140ee1f583ed222a1502797c069007200cc031903b1e5d44fe1e2838aa27b16b41c54e9785ee3a5a89dc5810a013c0e2af8fb11e0544e63089012a26f15ac2c95135807200dc27b51338c2210e2809c589202544c602d802891c70544471512f890a0e32896c57f060544ae17382ed120144061c69101071d44861b0907e98d331a416b91209b7b177c31f83db1b79438e1d984ca9e4f078c8714dbf9b7e0e9a0c0c10f0c0e3c9c0c0512198d219dc1f782ed090a4482894c3c31bf9449e17688d2a24b0a1c87449d393a614344ea51238b96174431c5121a1b624943d587ad1d42243c2e483ed029a42bc17382eb12023ef446945098092012c28445f78bee392a397c1db0e5d447e3088a1e9db3162476c469d80fa03140a9869ca23b15646ae511b81b603d288ccf9311b1238e06d812911c53c662c0860f1e32140a888cd59123931a66348677222219f416a8966a22f136c2c28d8a9b7b135c6de5115843a086401451139ed6053a888c67d14a5435648790db1ad536f6301875289fb091c6de84fc9dc736ac38982470b2207547714e05921e3a840a381431c09310e14490d498831604307850297ff31045ff8c42a1ab084c86a510f806e00cc11b510d85aa0b4c468510b804200940a74bf782f62fda880c3cd064d3bfe1e1838c99cb17dc77f4c698cee4402620cc4307f20ff46724bff987e0fdc6204be197fe31a40bd8be0a21304d47ab510785ca25da775c2151dd538a61e183ac9bf30ba44b642c985960b2429e8df8859f0b3c29e8e2887070e0c2a0510589ae1814881c1db086531161fe8c448e471c8c2c851018cfa259c4878197029226c287fc535070d43f61b68326a1eb15744ef4c3986da436c19349bfa1ea0ba417289be984b30e40b08c24a1f715ac2c850f98a2a43de3058502a1e70bd48794cff85ea33fa87ac90105c6234a879c1971361321602b86f9077530960ab8c24987330e40a88c8499e3034c84c4ce787660e22390c7210e8d310e6788c4307f6339a878c047008a064a877c0d504fd43b61b684ca9b470b3c2ec8f6b029a38126cecd9d1b46110a875c07103f6040c1534e079ace381a704c4a71c1137f62c58dfca1d3086c17a82ce9e93154c65586c307191a3e28f868f0e8d358614390e901c235847a482a4a1d30a1c4b781d100e2080408182a4a1cf15542da50e5841e0a140ed86eb855e091c6d586ea936717144d94a1984262862871c5851f52140a67fc21b1b4102ee0a48cfe8113382c05d80890599438606f8118a1bf3edc08e812f054943762a585dd09cd43362b590cca1b70fac23650d98ac20e3a86bc21b050e078c86ac1c5036d434e2a98ea10ba615026bdc3d31af5434610a823895d32ba427f50cf842215542a04def8aaa37ba71fc6091c7d40e628687b28e6f135c39b4fd58a6e3f5250ec54714393bde2ac8ef69b4b04a46d24ecb824a40e26dfc3631b7d0e861a78eca820b04d4082422184420e8280bc537202d000e02180028d4305743504f5589b23d521dfc12d077d3a460258e90a19317dc864507386a641ca866c5470b21397e06e8e5ea10b0374842506f896241ba72bc1251cad3bb606f8eec9e6b156479a442d80e610b26e4c56b1b91432e2b38656853f04cc14f50c386a6430a843c0c3210d40860619020a087030c8214f1786b6)))) (q (q (ReplayFast.packedGroup 6 0x1e84251842b108619dc69049a7808a012c4ba8837134220b441f84c7098226bc50288330946210c28489a7123e0cb46904a0592ea399c41b49af92ea20dc26084c7107e34ec4d3cea50f1e11fc41849a187860ea24cdcc11073e346a4cac04b008a477a4c7cd311a460e6460d49879a7618bc679497f8096011c4bf49758096011c4ba897f87ca42e24bac4ad00ba01847528468912f18441f2884a90eb15f402580451c2d21ce2a58e210a1a462c3b9486388fe1e3a3e6c50d123d14262c0860f0a111e860258045008e31bc639839917d115b61b38371074d14c686d8d6b08e1124e28b907c87931804734419983320f24298856d09263ed45408499094e2a4447089ac892715b45508a830f4226bc24d897f152629d46af85c9092515b61f2856d15423ebc2f3860d135e225c44c83e51d6e2a4c24f8a671a9a052c0a68dd1132a17622b6c3e51cce218c6a68d4f0296053443984a1135a18346a78d4d02961f340a687cf1ba20f942f3856c90e721cc43a8a911ba2179c306856d8ada1762431ce671a9e218c4cd849d130d218e25084a914b9212e023804b088515b64c7804b132914c64318199079214c473383e5109625d44cd849d130e35342b68fb9134d15b64258975116a351423b83e50c1a378c2b64995851a35944c749759096128443988751a9a052c0a689511ba225d41778a0492eb0f942f6860d1c95218e0cc85311096218c4ba8995094229ea4bac499094e266a431c53103320f244258a5110c626844878d75029605346e88a5912ea0a1c24290db044211b42e783c31b3a38fc6414d9d87123a8c6df4c8387863e5484c8e29075201bc2c1834692eb129c45a82ef12e929662988947032e2652528ca51094e128c4c34a51932a12a452c48638f9a129c43149a18f9e129c432498f8ba236724bfc49b1aea2a4a425c9af032e2592298c3c9033214c43d0c96503462384549464985da1e82298c3c911c20524298887310ea150a298c4990292353443188650a850f261e48530890f15844ef43c9833229441e4848721b6192451e84a3145e34fc425867d1d91212e87a8327078643b2324ce67079306645288a450932459c51e419983320f2417c908903320f2417c86730a63293c176892089e317a428a84f087930f24298897f033e2912298c3c912fe14c451784a5239d14c66ba864914710f261e485311fca266c6ba898f0c9346c460545319df610b630486770ed90f260cc83c91342212c24f84a50a6210b46a64531950219cc53d442d829a052c16086110a6219242f3842d1521192602583e50bb2192426e8dd100d20d12425c3c9135a19cc4cd9167109526864d08c829c7f37442f685d907d60f7c7de802899070bb445a49a18792129464183c9094a127c4d04c839df6320c17689469907052c216c6770e5610b24d0cd4d08e2121453d442d87ca38fc760842d022d0f264968197130d0666641916d079241b48c889a1093e066449649a19fca46422b6ca1505de26842b68974a3230f246a291452322266c8d88483131d46461e48efb1a8a451424191b123c50f261e4884b232212947d08a7aa3230f24425899b232235d44c75191a36246a4334484b893e125c4ca43c9879219ac4c3849b14b10f261e48a5d0cd7161c8d043c98cd621344258e0714b2261c33b83c91bd64642335c6530b0e35d433591e518d2263a8f2cc6923c7065c49d516d9906194c4bf916d147a126c2528a45145e161c6ba866b18d228e28b6cc8312fe41b43088a2f22da127c5224c83859e320c844ca4503462482641c2cf02de194c8b68611147a478c8448c82a3c70b3c24b8a450c1245b63298669211331a46ba8a38859f05246b482ce990719a433585cf0b0e11d44c38149145d1cfe212842919051a3602590888ca315dc0ed856f0e7e1a346dc46138abe1942298c61107ca447c22181851f05092e1f2861322d909161258531048910ce14185e5086547860b98c04a3bf161c1d851dd86ca0d1a2b7c6030add1a3e2a4868e8d13080c0e8456f8ade1a22672ceeb050e339475a89b52211476e0418028a1d7312449282ed14a53fa62f68037006a0a9a1e3c3c71fd134062f682a3053a0aa20fbc1f721d5140e25b8d0089e3183c2c084f10a0535fe10a8d7ea3b3162433251d78586359a782c5551e0947562428386a3a7331c2718c96a3a3068c4b046138b060d04309818307610cee19d83a6a39f399c51e51cd8a963e7233cc6791c21472e1ed91ca995711d40c18caaa397111c1ff51c98ace196a8e3c50d0bf51d861da8f9d0ec21d8a8e2c50d0e9643328c3c50d230d470e19e84c8a16315fc85851c182923baa8dfc5471f3916862d08540a37b0cec22151bb8a7a19b28dcc5531c0146de6348664a36b121423951b385f219a28d8c65318d146be22e85eb0c6d46b62f4857b0c1213ba8d1c587074d419e25385ff0ca93e7e1d38e3386ce0d1a715c5671f3e1d0a277c54f0a3a419c71584ef0b5e38cc31a4daf983605dc6414a438cfa36ba48fd1a31486106448f51ab893229362ff8742923f247c52644bf876a151c25f87610c8d46a62e78ea08ea30a0c2f28750923f0bb448f51a78cde02528d2c3dd08a210f2058c0b11ad60cec6b751a38346247a8d0c6090cd9467e03d80a4a33b11ac2ec519b823a045c3068f96a3330db401c8045019a) (q (ReplayFast.packedGroup 6 0x24fe1ad836116f9107626d84df11bd09be137893f12ce11e44aa426f84de29bc23f8a9484df11f423d8a76828b0d145bc400f939e17342e389c90c66051429f85d50a6e19ec20e81352012003c15d82051b1a08e41668d1e801f107480489f5006a051433d89c904de136c26f82b703d2282c59389ef113a2a7c516800f03b627dc4b3826d05d227624f7c53f0a6e0bac4ec823f13de39a2505c4d9140733cc54d49f587de107409a81450cf614fc2ea8f571c8910760a2867b139209bc2e985d509b2171c20e89f50552280c5058a09165a2bac14a91929413138c5044a0b95360b9c5054a0996660fec5704a0394ee0b9c50149f5828a136429b84df13ea16b479c838a93eb051433d84df09b208040e88ff3057200dc4e7853b0a7e14dc2d9823d01a621741e7807693e7273c74449c9828a273c29d85370c5e27241b885ae939304e41378145139e14ec29b84db09be13742e3862f0b5e16c4325820501aa07a482b905300b200a4346889110572d3c27c8b9084df273c5d7862f04dd0a6e0a090e884df27cc13780730576018441589cf17422e0c50489c9144a0a6c4fa4a258a7e175429b8d871cd208fa504c9cf13e609bc0398061105614fc2ea84d909be074459b8d8713b2089c7248ac093b3449c4ec49f3939e08145ae426f939e2e0c5d0814504de272426d84df03d2273c5a689ef13e604d44facaf702be0fec49f49f393a60aea4f7c53b0a7e136c02291850c79274e29b853f203614ec03b8273218234c411c49c99056174c29f85d50a6e171c20e813505760a6c875885d047e3f04166426f905614ec29f85d50a6e09bc01a90eb058e0b34713885d93e62272137c9cf09be13640e88b3709b607a45a68ba1170605142e985c715ee10741fd8a7110ba216c4e48a09037627bc50182b900ee09bc5ae482b939e2ebc33d81448c7b20ac44881db0ff9051626f84d9028a08040e88fb11fe60a6c4e7863d0d022ebc57c815f134b2b944b24931953e0bb44b0463d828a3fcc14d85d30c7a26940a28ff30536173429d85d509b6171c7ed8a59170a385c57c83fd1752119422a84c11d222e6c5d683a71722057c1cb8930934b05147f9829b139e174c5c18af7175e18bc31e8ba107f6269449f448b840a43ba0a2c1450ba6171c317848b082e274c247868093a734fc245c14513ea122c5728fdb18d21a047d882e913a5122e0a289cf1706289453a848b134b0ba41768a911391122e29b848b028a174c2e389a494eb05144e78b83144a24fc2e985c714ea26964d2868094eb14dc2454a25939e2cdc29f85d509b2137c2e383ef144a31a43408fb119063cbc48089251ac20b32512c9cf07de18bc5d083fb15ee442481549f593ea2a4c0d1896493eb05146348a750ba6171c4d2c62f091e105a443cbaf170a138c59c414596be051426d84df040a07a44e784d909ba2ebc5c28b39169e138c54b8a251516076c27c819f13ea2e444d28ec7110e37f41a2414596be136c26f820503d2273c2e685d509b2171c744846508aa3a445d78b8516722d3c5c884f909c62a5a0a0c141028a374268fcf311ac927ce17687ac939f14fc2ea84d90a6e136c2e382090c6218b44f98fd91f4a3afc5418e1500d20aec32589cf0536347c1f791091c89347e2e385370c96136c26f81e90a7e175429b800f04fe392411f400f8a7e14dc11c800f14ee0bac4e4400f8a7614fc2ea800f1ba243ac16382cd028a021c1328302939f171c31685370c9608244f98fa51fb22a0c70a89cf0c62174c31e8e1714ee0bb449f4a919f6229da539ca9116b127ce31689f31df6273c31884d0941329cc0ed8a1a93e7273c316853b1c75273e31684db09be08240f4853f0a6e27cc717887d10fe347c784852305723f8c50482e3139e09b411c4f098a7614fc29b826f04ca033c2da4d1f950608243168d1f04fe2d7a68fc2091f4a38bc26d8a8f1526159426c8ebf06e621fc5418e151516142c7d88a950bba347c6e64efb89b2136c1b98ff69d9304c482b8ec093e718b428589f31c5f18c431684d909b63f741b98ebf0b562d7a4f9c53709b627cc7848a9505da25524f9ca09151e27cc7178a229d6f414c04f4a7b89b2137c53d4e9d9cb6344a734c53f0baa39267e08e45859a43aa721c5370715385e7f08af89bc72b045878ff5164936fe26f84dd00c644c257dcafb02ee2b226cecb6b0b522db26b2c9d905a6294a2d3c5cd0b8e18e42d386369abf47445474d31806e14fc29b823d0396034c03b4d2f971612ec5c34d2b89b2137c01b81ff1c92074221ac4db09ba10d41a34b27964e138c5a04d1f8a6e3a72444c4111501221e26c8889110e035410285cd0baa136c2e383651c8a39047f68e9099e71364176895a9907234c0dd895a983702b41d64ae589b2136c4b0850d12b52a4657283fb16a52a0e26c84db00de01b429349d389b2136c4e94a8186da426a53dc1ff03a1299e073902e94bb0dd42934a5998d23f6a528c37107ad28162448d470aa60e1c1c783d5213126be22a8f1a934f0dc4721429f9c42374c14f49879a6e12f469749758ab614547ae4837897612e4695461b88a218ca292c6090c35148e291852500ed1e863d08975083220da3d0c975106e399c3d048639a5a305c1cc8d1e8f4320cc41f8ea5106225d441b848510c6269c022804b12ea20dc4d0882d130e) (ReplayFast.packedGroup 6 0x2046e880d7052a057c07a40c7808a08140548e5b09b2137c01b8ff303a23ce41498225156a05a47b0809102462c645338b0281872dec26c84df0186031c5a98acf156a3ce41df8b2d044a4092054c41d015102fe1a685cd0baa136c2e38b7d06a63fac35040a981522c0c09180d90d7202fc0bc8b80817f044c3ab8b8081531a9c0988b6f037a2d4c054811d156a02fc567818904aa02cc00e8116823b2d4c102813101e6175426c84df1e72361a05fc6a716de06f45a98145069a04c45a08041005a02fc8cf816f023a115c5be812b0b61051605482050262011c764807702de06240198acf156a16a48cf40a989b6137403780cd01aa03445678b7b156a02a41c98399028906f65a9824316de1a9c1028731052621741028b41005a173429d8665215a18b40de862f04fa2e0c5be80bd02561c8a42ec243001e0c0c0b78189030a2b3c5c08b190b523d1424e88e28b6316c43484811819206a22d8c1f30b622e0a3abc42309b61374213842b16fa38cc5bc4723808207cc34845b18c5a2e122d4c0c1018a2b3c55a818904aa020405e80b2837b136426d834d0b5206f45c145a9869a24fc1aa843516f10a962ea85c7054a3d2a1dfc081114106f610385a90a4d023e567808f02de2dbc2d8818516062e0406c8aeb0dae1aa40de83bf16811b5e03d84db09ba410c8348b7b07260e7c8538b78837b1b5c0de8b628d433a445bc45b181ae2c6406d80dd15d62c0c01a80471d1906f63938d8d165a0a4c11381bc877f10745b143bd87320efa1b5c17102e62b1a14dc49d10e5003e1b5800f0a6e171c325829b14590dae00789130346003c5118c691aea286a14dc2ed122505ae0b580490a7614fc17a8e4702d7175414d4141806a137c26e808701c200a2007c00f02823ec44df4141a2564654507400f8b8e003c2ea82a309b2137c0a0805f03a23ec442e41418baa0dac0b5853f02820b341de864521d50ef62ea853f02d60dac0a082cd0b8e003c15185b114a63ec453d8b5082830ef40a085b19e5e3ec46244141801e17547f4853f0b6227ac1638141060516c600785d51fd2171c15280e11ba2021c26d82a31afa14ec29f826504ce29ec7d88a5321e6259a1dec00f0baa171c1528fc1054606e426c82ed05d623ac4ad88d30a963c144b289a50aca1c8c86e436b89b624c426d8fb113aa136c174896082d7136c26f824303da0dac17f8b3f03b605ac16b82d3153e3ec44ea436b9f86136c26f824303da003c59e824309b618f40ed888f028226ac0cb89608377057c80e8fc115cd05ae48f81db13d50266302857121c9003e4e7800f02d602640dd845d1d1102660b589cf001e17342e984d901322a0484d88e506d619fc52c8ba1171e2e641de8439175610941cb8a5a877b14ec1d3409982d6174c2e380990c5e123c20d81350ba636448da432180e601d415d4099856e0ae4317809881fb2bd455f8e57161902661de816b001e00e42e985370b8e0c84247841b01fa16c41e98dbf01320e322d8c85d00ed0ef60b5800f139e14dc33e8a4303772a04744416b801e05ac1b183bc82d705ac7d8800f083a273c2e684d909b6171c1de806f00ea0dac1b686330cf609fc6af81bb1e8212f45458a930a1a2d721dec00f213634fc0b541bb93b22e1a0b5c16b152a068c4b3416b939e14ec29b81bb02d60ef431785ae877b003c0dd836d15023f7c20e89cf0b9a175426d85c70d022ebc5d484511d2220ac5478a9d08fa2b920b5c00f03760db44448fdf102200e44e78379077a1a045d78ba915f22b0c0b589a4877b14ec29b83d51c8218bc2d841bb939e3a24408841d139e2724675800f0a76136429b84db0d02163443d8363055623941c983ef078a16cc10289d3077a27bc20a83810eae2cc45a28ab915de0104062815d025a1a844ad81bb0eb527be10285d30a6e171c1c6841b01a2366a1dec0390a6e2ccc5a38b93005e010406483bd0242408c03b84151ee1274e4e9836106be2e4a4e9cf43174121ee43d84db1abd21ee340841d139e3d044e9887b13b216b459d84f916b921ee1a980430b1a10744e789c919d604b425e80c910f639424eccb9909f22d124e9c6810b1a10744e789c919d6003c5c78b43165e0d84020802f13a6426c1b58b8713b20e0455b80c71ca527661378b8a93a7274c1028b5493a72724597802f139e2e3c1b0868110221074675800f07de10745a1804113a60dac5c3812d097a032472a49d38ba614dc2e384891a8e106c7e08d9b07aa0e32408c41d139e17342e984db008e012c448887f105618bc340843f10ea21ac4288497102120ae4158bae939317342ea85c7001e274c1b684db150208042288e911392137c26c81d11f6210744e78baf169e2e4427c893093a727cc4e4c9c90cfe27243179009001e174c2e389d913a6426a4ecc00f1392273c63489d906c60dac29d83a706423f6c52a8b8f072e2eaa4ecc00f06c60dac4ec841d139e136c5cc8b45170e0bb427c8ae512b927664e482010c5e137c26c81d11f6240242e985c718d229dc4e9c48f08352726100862f09be13640e88fb11fe640240dc800f062210744e7853b0a6e136c34082b9139227644f7889d153e28b454a89d306d60d8c2d98f4104da27dc0ed8b4509662d2a4f7c54b0bba427450a49d99f62174c2e38477083609ba4e4c4df09b208040e88fb11405))) (q (q (ReplayFast.packedGroup 6 0x74414982251ec23fd43658b15035205dc5668117167d1096029804f03de136426f841d15c62ab46758ff303a20a4c1128ffd02ba3d8436581a90783107459f816f0a7e175426d84df0e6a3b0c1668b1505fa05cc12a8acc800703840008053009e07bc0b2808f1e220ddc4e9853f09b214dc26f900715ee000c7f981d1052608940af83c1158208f47b086cb0e3606a40b78b75084a3edc211844c884b2c3c6f1817715b6045e066811687830594000810b8006136426f8f39083a3ff2070c00102ca4024001c41d19d500060b2808f1e220ddc4e980011726000c20a8381026a2aec7ab8b1f210a40545844003800203845c481650232023c7888377172603245d089d320462bc401690590d221a7c357838100062aea070c757011e3c441bb8001172603244e984d909b60aac4728393082a123c1c0902315e20eec55d842502ba1c343cb869480031d5c00040bf8d22396c0a94001811e3c441bb810b1e22023c1bb89d302ca02fc0708001023204b42278697084a112434880571cb61be40a983c115da2c6c20a910887830ddc3508415201204d484d88451eae01bc03a83c107322c4c564858d162e09fc054827d044a2c5412186928d432bbc1cb8af488930464096842500ae1be422446978702023a227cf11011e0ddc4e9816501c20464096802d0d22015c72d86af0df2000c1c08449811e0ddc55c8ab720a22afa001c15d1a26024c00382e301e9000608c812d011e0ddc01c800307de426c030807307024034212869100ae396c37c83bb170e2ae40a98845163a0574049908b00022b4c2148a67160d054e0a99070884b00b4017802b0e4a2a9208cc41d0d41000e096808f06ee000c08c842507761c3438e844e884b023c1bb8425170d0466047837702170e048064003825a112438c8701000603242fb8b8716ae0cd405489d88007112438f86d100062e1a070c08f1e220ddc26c84db0556326c472839308460fbc20a8381091e1d5c806812d08921b443848ab915de00ac0ae879700ad02fe096808f1e220ddc26c84db1732401c06480bf0556326c472839308460fbc36840bf811e3c441bb8b990192401c09689d3171e010c0858ac1005602fc34880570d2a396c37c86cd035205bc070909b00de024c84583bb00f22b6c1c980b481c304b40478f1106ee401c0858ac1017e2e6406489d3171e010c01586950d9a06a40b786910d5e05941f784150d2e2bdc21183bf19de04c406b8118817f023c0ae815315ee2c9420a80e1017d21165778f5716391d5e0478f1106ee2e7a2fcc07d005617e22d3c4d909b6169a3a0c4d90a6e136c1e28eff2059169e2d385268e4b2aac8048ab0884b10945cb46d782aa059c59046d186ba0eec72684488d4f031455746a1808601045a145f7819240a22d8c4db09be1a446758b610e6a2d422d5cac515da2bbc1cc86d08b5300b40178ae0895714ec1d39000877f2e848198b8e86a72c3c1aa8b0484a7174c2e38489083507a61d282aa837b048c7a941698a760eb20b2c5cd0b8e18e20a2c1230bed045626c84db0b5639ca085c5d3011e0e042364097812e2e5c1cc8b8c81e73f240798425084e2c12079cb8908562c22063c04701ce030a05fd09b00e6040a052c5d31b61025e1cd839f170d023e2e9846d011e025c57585cd09b2136c26e8fc516323d445be80a5069a0d741b0835316f62e0c5bc84c5017e0d1480a83cb1d7e46ba052c08f014a05945bd40a5812e2bac7e28b191ea22df40a08acf01c2051404784ad07662e0407980c7014a2c0c02390151f820fbc55a84491cc61b5a052c09715d605045678b810736031c29d83b3075a2df407080f3018217342e984db09ba042c21e834b108a2de4839803d09b6137c38c871f0d4a1adc7098115022607bc00381e9014a075c5a04165898a2e120a2c097028a2baa047c5d3011e11b208ec4b102ca04940d4408f9702025c575808f1f863d4425a8b7c811f2e04047811d16fa06f404b8aeb0ba611d41be8ab5028205a45674141808a05020dec423084a05645bc41699702136c26e81692152295c1a5839f16f105a65c0839302f61b5c39284aa82b3136c26e91dc823b025c57585d302b1023e2e9847502d22dec5c0809715d600d40708f5116fa04b4079811d0e321a9435b808f008e299c6e88acf00f2410a047cb81018e025c57580e10b9a174c581843d011e3fc20b4cb7b1702025c57585d309662df40accf5108e9023e42f8993018605040478ab4828b04940968b0320222df208ecb7b1702025c575835d089a1d5c07980df160503ce5c0809715d600d429d84db09ba108c3ab842516062de402390e10696306c6e840c7812e2bac01a817902f62c0c567804714cd025e04b8b628187137c26e803323b502a60fc82530e81025e5a98097018605740b08ab506fa2dfa04bc0c701521abc26c84df012e2ad401980831e722cb414a812901ea035c06c8dd1008e2c0a04bc0c50152396c0798096822f095432640f38186089410280d504fe16b45c240c79632036c05486af1ff204a407a82931fe60a5459640c396a6030c56780c7156a02a472d815d2115031e26f84d91e722cb4102841d168202a436a86af01e617542e382a9052a409411288a101062c6406d815901ea048c3988b02818702a436a841d1682030c3578045018e2cb40948e430066) (ReplayFast.packedGroup 6 0x3740b8808f06661afc7f8408f80f22adc2158abe809f000403c8ab7060e05045528abf02f210ac83d874c800f03140268003201a001456080c1154602a45568079156e13e4027804514ce001a027c00109b2136c01b804f1101001e02680c50006030455180a9155a40340028ac100f22adc27c8045000217342e984d909b62aa40038035025e2acc0c4905f08722afc4d3817503fe267c027c4e31555001e062804d0006030455180bd15522a940a885d50b8e001c00e8ab303123b0455f82a505462cac0ba88a2800f001c559404d8192023c00084df0006136479c8b31009a138c5cc85f7010202f42e6853f0baa2dc45b382550c5a193405b876d059a3d1a026c0c9011e2dc400180a5040a032426f84d91e72023c59885f701522d140d58045006602046e880d7009a013c05e85d30baa09540038f330c9a02cc2558b0701e208940b78d9b037e2e5c1b386d317261adc2138112814b023c1b74079874a01e2047c37d1e2101e626d84dd214d001e0c48255016500161b98114800703243538b57014a0df45ad40018002000c5a84001800218bc5af8003811e00047ef888906da00e429b80e1071a035408a800515ee000c0f98ae720ca2b8a001c005011e00044448ae701c2023c0008889000a2a94062802b06da14dc7ef838d022a2bdc06a8003007246647208ac5008e00ec025908b15ba2bb434f812518990016047800101c2001406280c1154646645584005811e00041b685371fbe03841c6811501aa000c54083ef0072001434f86b11ed2001c5b58b0f008e3902003c003011e000454083ef000a1a7c3588007025203ec1498f4b1fbe00b429b80e1071a01e407e85ad17222ce40fa905881fb14dc04780011fbe03841c680d515020db422e83d680f3000c047800101fa14dc7ef80e10e820e32003c08f00022a0426d84511935001607e8537011e00047ef80e1071a000c26d83c10552001455b8741055500161e082a903e204a4085808f00020db429b8fdf01c20e3408a800315020fbc01c84252116024c03c8005000e3d8c227906f03d2011c21a8dd101ce2c6a0f4c4db06a607a4563444f811e2b6426d81e917190f06085808f00020db429b8fdf01c20e3408a800315020fbc01c8ac1084a422c5928adb008a299c5d5906f161d0aa602181290a6e023c0008fdf01c20e3406a800315020fbc1b6803906aa07c40a28f63000e024c55380471c822ac20f8c537011e00047ef80e1071a03541b6803903ea07cc0f88ab120ca2ab20f8c08f00020db429b8fdf01c20e3408a80032116344c1128a7b19d602a4565410b811e00041b685371fbe2224070838d022a000c54083ef15e62af45d3844f025203145c5804306aa042c84580931a262b5c003822501523d8c53d8cea8217023c0008fdf06da14dc44480e1071a04545d3844f17160d5455e80c515e604a401680fd00062a041f7869f1cb61ac436587231ed206a458583c116d103f6070808f00023f7c54083ef021603f455e80c5089e2e2c0f882a91641113e04780011fbe038455e8537071a000c1b684db055607a421a839315ae2e94585817f1eb107c604780011fbe038407e8abd018a0db429b838d022a2e9c0858129005a000c1aa81f115ae422c72d8723169210745b441f1811e00047ef836d0a6e03841c6811501fa2e9c55e810b15020fbc01c80450152299c5a48fcb161503f6047800106da14dc7ef888901c20e3408a8a8107de00e426d84b103e201140f480a923320a94675844f14ce2eac5c6835501f9113e047800106da14dc7ef888901c20e3408a81f1015246641528ceb09b607a4258810b0252000c5d58b23157e2e3406285f8884b0314154cbd31e3e054a0f8c4b1021612b429b808f00023f7c070838d01aa000c54083ef06da14ec56c8bad157e16b484583d70d3e0ec435884351ed22c32085c08f00023f7c4448af309622bd2070c0d109be136479c808f06f2000c000836d111200e429d85d50b8e0aa4070810b233239042fb80470092012c1d581f1084a113c5828ac715fa0e6414a8804889f023c0008fdf15020fbc06c8f691b4a1acc35a81770db21bd456b8acb159a40941758480884b17dc047800115020fbc7ef8b9515a62c1c0bb8eca83e314ec02583ab009200ec02385f70252023c00088890b8e17541548fdf09b634bc0f88b3115a62c1c14a81771ea6204c196880483e3023c0008a8107de3f7c25d8351166a2c2c5a481f10289042e04780011fbe042c21284bb096e2e92224c3511c251096047800102160de47ef8b9509622e5a085c08f06f2042c1b7c0c916cd042e047800115020fbc07080030252137c26c8f3911122cac07d86af0d620de41b684db16c21cd45b3810b0a163674739410b96d6023c00088890b520d7c39185b11e3a400a070c08f00022224068836d007203840238e4115cd0386047800111122b745738125011e0004444837915de3f7c57984bb01a2000c1b6803923323904562804b02ee2bb41a885aa8007023c0008fdf1112057c0b38af28003023c78884d909ba0004244836e800305940008003174207cc20e8b46800700040b2810b0005014e26c84df1ffa3ce467540038002000c0f980e102ca023c7888377084a2d1425e8052884b10740b24053884a014c02781ef09b2137c5718ffd155a33ac57f815d1fe6)) (q (ReplayFast.packedGroup 6 0x153c28e8f5c806704ac213817f089a39b43a640118a6a14f411f400d8066003416b8010801b003441a81a30f1900ce0198609001a004433b823b0f7500ce008800d048e39fa006ce810019004e33b91b2802312ac123889b001a17b40f480111126154c255867500b100462c6806500c6019c13e84ab048e226c30488850b1a0194008806700d200cc2938581099212ac123889b002600d43168c0a806b003401a80370541004e2558247113618242c68063006a004c01c8069109e0d0c7928857236e0f5c43b83b5198a30dc66983fb0c56333a019c4ab1052019c032801103ca1fec123889b1882223428681db1945003600684ab05ce123c032806300ce00cc212423b8cca14d411d44938ac20e2a006c493048e206400684ab102e18247df82d710010036019881500ca1fbc031806704fa12ac40b8547006a00e40348803001a202c1eb83b5226e1d2434291bf100e3c94404849719a10036401800d00c6019405b803300ce09f41238819002601a42a88bfd0e56337c1cf83451999124e01980650fde018c033827d001a02cc3db84931006028c5fd84a5093e2024733880a8927091c40c84e10aa2124c3b64551848e31a46ba880689c31edc0cf880a8927091c3048818806712ac0198247103219d42a98058806712ac1238033113619d402c8555091f0b8c3f54033807212ac1238033215a003c2a9805905d61fb416888411b2e166c1c5444f979a089c64b423b80ca018c019803700ce14f42bd823a886b076c2b742478956091a1a9c5450aea38646e58de0848f0d4c3d38353048e0194031806704fa00cc01b823705d21faa123c353086a113c1068575091e40ec3b98dab048e3acc0ea84ff111a076c414448f86a6180441485fd0c02113c11280650aa219ec3e88822889f0d4c75987eb0aaa406c22782151079113e75984350aea0d4c032801100ce079441484ff0c024394446443580ca0d4c25587fa86a73a94249835300ca10d43fa87f122d21e0221ac435089e206c1708788889f3a94249848e886b3a9424983530b1a10d422782eb091e1f72249c5db0bbe17740f48852891f0d4c2a38567006600e46f48773143a1c4c23b8ce70b25113e1a9858d086a019417587d8886b01940318033006e019c2b08215047709f411d43918bfe0e421fac57909250d4e17583530c9200e42a9864500660fd4887913d00b10fd61fa87e2884b09f488743f5807228121c8c4990ca90d4e1c883530bbe0fbc03280670022079401c8e7909fe2084411854b0f9637921c8c82506a719241a9806505ae0bac3f987d9042a155480d43539bd21dbc34280391cf2177c32280330aa60e2c1c8805908ee16b4323910f06a50fc60ed83c885531d0c14ac6e522e504563b9871322ed01960328211006600dc18d4065822a0a54032828709560bac39c4295884a01920f4c037007216a208ac06509561fac16b87df050e1df48a881970f5d019615483f100ca12ac3f5406587e207a40328067057616ac27087730ede1c4c2478295022a205a14ac4350c02113c26a8641006e00e43a885b107ea0a5464c45b18a8a00d401b8039185a30fc27184388b571b8408a889289c310d4865848f822a20a21f8c3f108ee0aa40f48435142a1d7c6a5848f09c2432c17387fe89c30b9c40a448f8dc213821f8c2a907e2123c270c2e70fb5123e019803921b110e62b3859087e30aa4032806300ce01a42d5848f05520fc488b87ea87e3113c01a803909c20fc42af811f0c5618b45ff43f189c20aa421c87e90552113c0f485e309aa10d43208065006a00e403382bb0fba18041418dc322aa1dc4315875307e233da270c5e7091e182c1548439089e0fbc0328063006600e40338069057633ec31c867d08d23c3c1eb8388891f0aa421c81e909c2019c0348527091e1f9c446855f0f3a047c33e81a310dd16ae3ed88170abe1e1408f867d0346202a247c2a9087207a42278065006a00e403382bb0b6216ac24745b1806a00e444985ab8a1a33d46228ce888731b843f583338aa20cca154c2e305d612ac40b41e9855220340f48439102e0bac3ed42a985c60aa43f282e7022a22122d4c55909ed147e2b3851e887300dc01c8438828b00fc0a2444f889e16a43f185b10b5620ba2d4c2d305c616a22d8c1151d02215c17388068b570b4c3f182d7022a215a2d4c8071d0220ba255c55d006600e4246838e891f04543f4424b8496353221ac44f0869120616b917e889f00e401a85eb07be122420f4435889e10d21b7c54706dd113e2c48525089e18243ca9013033e1dda227c5890a4a182480981a3032e1f1221ac4350f5610640d1887c886b10d43d544398bd23b5221ac43511360bbc40c443590b610d4634887d03461eaa21ac4390be610d444d4439886a123444d4435884a0a1c73f44258bda454a1e0c6111e790dbe24b876086a7152c2a687e4866719ec08f42a98ab217a489a41f18a8e37920f4c5ef231d06fe33e89ae822b08442af901a80af0c1c02b83a10dba0fbc7ad832e8217101420985d881fb08ac3ae40fb8dca4732070c601120502a68568920814b0b9c477408f8bda23bc2f3807985ce248a028ce111241013e00b8100809b00041888fd6800f00041888e428007014400080c50182000c026900d154600140548ac1155a01e455b830709f2001c553804f1552) (ReplayFast.packedGroup 6 0x308a341c125025a307a334c25f1ec91746099811a8ab7156c2f48d5c828b00fc01681450d060fbc35b846908461d322decc9d03e632ea2bdc163176513ee79b88ef05a622f2274cc5502ee2fba220c17302e22f8a1dcc17302e205d45f54009873e002219dc8af012a22d218fc31f12e6068c451431f833e065c47b431597fa0e6466642b5931e0e6c1cb8c0c821b161c19d40b180a23acc7ba80b105a6233a058cf7500a20c7c22087711c6a1ba43b987131c5a1ccc05885671eea17442ea85d7052e06e402882890502172c30082b50af61fa43448d9903a219f431c807500e207bc22282d30ef61eec4648545062a230c822810d11990c562b39178821b143427d917709ce13a43f5831507720edc2de805709320434217457b891a3b9a220cf7501620144865831e881f19bc8ba431f85a622fa058c5d10baa175c14b80511eea3ac43378d790fd1014614380511246175c246846c80a30a1c028891b0bae3a82028c5d7050e0a244818051124a02c43b786850ee61c4c6d882eb142a230448e8d590a3a24842b3831e8163180481d872d218a236424c88a70162246218fc54705d628544608fa91239014614385d70af6014448d831f122a36c420782fb11b242b44908547076a44dc3a4868505d646fc50a88c1122e26d448e440f850e014448d819f114d0c7e14380a9050e0c7c17588c0863f161c143878f081e17742ef891d122e3b5c37d831f042e0a2a207c5d7050e36c448185d5223215ac2a385871b9a45cc28587671ab236ac7168713123a103c89b891f0766110478c40518ca60a1c2e88051122a1db46348d75122d014633b85d100a2476446c4051850e1744028828712060a24395891f03b6181412181ed0aee0e4c2c68547196a329413b866919620e5c1cf91371b8e0912334c91f06520aac6ef8ed71b76471448e457b8ba237b446c82870ba2410448a8903051219a45e7866d123e07b42bd81db124219dc48d83b5193e3de465440b1a27224943c7849d122a02c423a47238bfe2422382c6750e451bee26c855b0a81103e2b286050a1a163c7dd84fa801b0114006433186da187c314904b0bb2103c19341e7860e1c1437d81e706611b760968e60885310a486186bf20911a8e36e86a28fe7036482447f1888e46ac24c8d568fdf3a4414883468fdb033403b47e59cfa183421d87e50c660d0475f47eb8bc6139a3f4c5d105121a247454227844e138c3e247e78c1a46923f2c60d229218ca157c601055d1f8e24f849b14b51f7e7e884a1093a12644c14291804a009c14847dd98ae05dc5f847db80ea01c423447d99422076c4f247c591961eec3e247d1989e3cac69b47cb851207420dac1b50a811f1617689d08f7710644e581a311951ede1f291568f5f176420b831100011eae30490128f4f01ac15d479d8ae2453a14ac29523551e5e10990a0864f0c2c193479580fa056c09e478d842246023c4c4d90bd217623c0c55b1eb9104609b841120e91df617c8e988eef23942644761805600bc018802d18622ed41c08c2e8bef185c2fb475d8a3a35623abc083029d1d0e10082ba8c77178c7d345fb8c7617ea3a0ce3507b636f415684308e1315842428f3b0e11003600689a682d700340b54523801a148a39cc00d1c7d1a36006868c8e6b00347034531801a14c2392c00d23ad1c8e00691ac81630034058471f801a3c0a2a1c00d0a851c760068d6a8e3700347e94719801a3812384c00d21a9125600684948e0f00346bd46f9801a368a05dc00d01750a2e006828a8deb003485746e5801a2352110c00d04411b860068d668db300347e646d3801a3a3a368c00d1cf51ad60068e228d67003471c46ab801a350a1f0c00d07c11a9e0068dd08d4300346a04697801a364a014c00d005101de00680768d27076c3244665847a085c10a814e8cab15ec89646498ade18ee6e98dce83fb07ac75e81fd0c75186e2e985cf0b9245aa2fcc3eb07ca0d2a1aec00d06e238c20bfc04302fd00ce1ae8032889b11347b245f7826e3dfa08ec0c50239176e504800083ef17b40fb45a78a8a176a123c889048d0dce1b985a681eb048c07a42a3819e0a8a009c609002517ce0609036894b17b476d44138bda392a082c5c70b9217142098104830312940c045ef8bda35822edc5651c3116c62f690de8b5717b48b843a180620e82259c5ed12dd03d606c80f4889308bc85f417f81921122004c17f0246036421580091ff500ce2598032865f0bb419745a987ba114476e45518582053a28bc04b008e10ea21fc3e50096011c228860d087d13be2148c1289c331c41cc8c7488433a84210836506ce132a264c3c31d560ea485a8ea289571c3c8e5448fa37e1b948d5444d801a15fc6be860b0a2e3f1c46d8d990bda13ba212c1371f010a9e2f682a6880b01fc0ba909087f710ac72f410b826e042c7bf40bf805602fa1f4c17102250cbe17382eb117900263558707014e002419743e7826a0fa21abc17b03510a8e1d280b4848f104409b836d08d218a430f8631210604145e883e7218d08ee1a0918c82a703140a9421d86ae0d7c68741e9826e10147bf412b8c1a17ac30d408d8bda0a8a034c00d0ba2175c425916f0051019e09887310bda466a032c1851d85018e0178f2080b30874057808c8073003403b8e41040e18d201bc00d01aa35dc7208634806b))))) (q (q (q (ReplayFast.packedGroup 6 0xb2e05c85871a8e0b2c2fbc13708e215b6261856d08d10b2e2c6866f017211c4261866b05f2064c31782ca8447176411185408927426404f801d092517462ac838c817319dc75280b9026e3d5c752833d017204dc30b8d9f0206137c2dec01d0d4102e67528d73032602e42e8827b21323a946b980b90ba21884337862f0c2e16f475785f717c2224a2fbc84f08d620e47ff85d9058222122dec1930ba23a9405c862f1ae61fd42c68a510fb609fc40186170c5605bc809818710ba07ac1a485bd1046215c65c8cbb18660d7c0168bc3106a12dc1da8f5917f51746752858d1ae6064c3ed862f04fe32da13dc1850e0502e631080b904f63f0c396427b88e2064c75280b90cc635cc13d8385013e11d42e9808484f73a9431781930c2e19bc05c86631ae616343ed827f04f615ec417889284f709ec165c4750bae15ec12d883d110102e60c98ea50cde185c8d0853d017202040c88edf0322110416588930346203205ccea50b1a35cc52891a10cde16247c8836d08d204cc0c780b9088215ec44944938ba206321ddc5650ad224aa1dbc2d505da0ba44e2422f8a6e0e1a0d3c1a704b508b619788d105c623fa0d3c7cb0541064e0d38ea50c5e064c79585f70baa02341178b508327069c752809d0cee0cf43ed86210c2e18bc315858d0326161c1db856d08d204cc1dd822d06fa124c80b81592016477a249c5611b8a3dac2a08757042614c2116c5870fb602747c2900b04590eee2c38561013603c4446854081e317542e980f0876f185c8204193834e3a9404e86770fb6188430b862f0c56163452881930cc60edc1168f2d1b6e0a8417d914305232cac18f422d867a1f6c2b0809b202e3dac11682a10472365c34a82130bb20a4401443b78326185c0d380810b1a3a9433b87db0cde18bc1db8db705f63b7c5f0889315be450a1dbc1930cc6185c0d380810b1a3a9433b833d0fb619bc310862f01360edc5a8872d17c2224c612888d1f1d064e30b81a701020eec2c68ea5013a19dc52887db0cde1884317862b0ac2026c8d08bcf0a7a14ec2c48db72176124c32f86650702064c235814f1b422082332cc3910e5124e3ed858d1b6e3ca40c88cbb08ea175c41c825b0f991046145825a8777069c752809d0cee0cf433786210c2e18bc315809b09b2156c3c0831d1d2608bc0e384691eaa00a409985890cc61c347b5900110ae226a1dbc18d20261cb46db8b50832720940c9433d80c2017423441a78cee3a940d38137082211a41b88492834f3a9431787db1ae616341db837114a211a40d3827d209a3e4c152831a834f3a946b9858d076e158411e8213042e08dc3ed88a114a2216c6e28d8b06e211a4099812100ba468433786210c2e18bc315822507763dac326814f0052477c81f8531067a0c2441485bd0d9a467479a885700a2456465d81a710fa1d6c40443bb8ac208f410982170d410ede752858d1ae61f6c45091a10c42185c317862b044a15841c58a8106da1cb46c5854108d21fd413e82170426017440186a11ed619340148665063a0c240b7903f227616f441183bb197230cc65d802d076e40b21ddc8030fea32e4619802d077522862c4827d10a5226e2208892911f04dc7ab4043807e010a41acbe11f0d1fce0bf88351f0d1c362c486630b0e452a34ac59708d621ca2cbc36d0616431a1dbc3b7111d0eee41185bd03460eec1a8835f19950eee70986950d7a1c341dd859702ba1fca0f2c1e5211921766b6885d2275224e45488ab115a22bc1b788b6911b084c350482f911a20ba447ce130d9e06a425b875b179522360bc8171190d143e2878513133d197e7b5865f0a812216170888491130b541768980910b068c0cb897c868f13741a3488191de0b5c47f487d8a26143c4ab487b916e21de17388a290e7026c04e90948f8f065c0d187c690df14dc29f823e90bb31041a1802703c908ae11582330a81216e29b853f0479215e0af8c3290a714d48b0484f82c6057c0b38bba908b0be40c9484182663e621a4c36706911cb6099872c907b3cc416882e3138908d651083b5142d08b611a822c906b0d6c1aa8d0c904b04cc83147cd93f20b5c3e648219a923d9c41246fb9a320d3c688404380861bea1a3c34723451fbe16085d88d4f000411b8aaf16ba089c59440f181e21a9a131c3711f1902de1318c410cc21fba040c0cb010202dc7a646cd807e208210ec17b17b505fe06481a90d9a1b3c34a817f0439208e01f8822905f314c0ba8c62902b05c40bc8c8a8feb04a43fa47ff902a1ffc0bd8c62823b05e408e48299a92009c0d6908c904b137c2ec4319805e138c1ad83189047010c0208c5c9043010401e8bdc903701240fc8076903300f45f4426784360bdc133481797fa05dc63245958b2a20563ff8bde902712dc25e8cd68fdb01143f644e99912054c5e64441888213a2406c96b05a625f2335c66b0d01202e4058d3306aa346a405c35f06a23492404cbcd0c5e2f0a403c1ff040a0a82402c5ed056e18e23f9cbbf17962f1421587f2900703140648bc69003031406480c11761070e0e182a68fff05dc0bc8bfa8ff730440bb8c768feb049460e47e985f6064a3ddc045019601da2cbcc3b17ae0e7c61a459582ee317a294c5970a5216523bdc4bb19a51cb608d86611f2d1bee01e8be4816f404c05b41318262418a344c17b02ee) (q (ReplayFast.packedGroup 6 0xe402c8e950a7618242128039026e11c47018f56807300e4099804700b23bc408d827b004616f201cc2cb0b1a02240a88059023e0e1413186090e560df4090901f1f0a0d2423b80d11e5a09f43b0805f03de081c10280390fea1f6c25680430ff6202c18542cb80b2022408f838502a2098c2dc872b06fa048480f8f85069203442c6827d100e21ec15a82ca8073102c23184610071098e74f824f0e75064e0bd817917d9047e04481510b1a0164605811f0c12020475480d104fa08145f0411f811205442c6819306e201646058ee908ba3a5429a811f1d520344090844504fa201c198887a832701640448ea902a203442c684cf1d4a1f6c13e415180b2302c04486090102205c04481210c1201640a88c0b06fa1cac1a4808103260ad445441938112048402c815118160df40c9867304c60b2e176898884c7022402c8c0b02a20df439583490c12020415a419380b21cac60583490c12020415a809513090546044805902a211740c984712132302c2338e950a6a1824040812108da0fb42e4875721a23dec2678cdd0c6a059c100856d0e0d054602c8c0b0112163413180591d2a14d429d8c0b011218240408121070e054475290db032643f484c82fd19ca100486841518b1a02dc0a8833a856b0ad44cd898e824301647be80890b1a182474a853d05960344796827d1eee305440d805f0242172c2f581b70e321f6a198c16702be1f42185c2b501923212165c2cb00b23dea165c0890596016474a872b0b1a302c1b88f8d0832034c1be8f7d20020634041853d1de20be430484931d42436c2e486351d7a0c2c621871d0f420cc41d2c16719b90cc616b87a8861718d467d82011b010b2e04480591efa302c800818d1d2a14ec29a872b069218242c682cb06ea189418583811d4a46742eb91d5061e0cf43ed8d730e3a149c24981c709ed0c2e02c8e951efa02246059001031a0b2c29e90ff1d4a436c0c98f6d20b50b2e18584850c12016474a853b1efa02246059001031a020c1858ea508d60b2c3148cbc8617016474a860921fe133c1b68ea508d204e47078634832735cc06984ce81270314049408980b216343048c0b1d523a5429e853b1d4a0e942f6884109da143c6c784131cee0a1c04481930aa20c2c19882770d2a07246fb86f50adb1ffc3bc450f874a13b409c80591d2a14d42f6864b1d4a14ec29e8c0b1de2163417c819306da11a42a8856d06ee143a2b6c4851d45154618d81cd0661143e427822289db01646058ea51d2a0e942f682a10b1a182431a872b06ea080c29384ed03250e961d280591d4a16346058e95032614f429a8ea90c1209dc18d81ff04fa100481e44fb830e382a1d2c0591d2a14f429a823d1a163a942c68c0b03260e941bb84a5909e08b21d2c0591d2a3a8c24280591d2a14f429a823d1a1602544dd41938a6a064c1c584c1074910062768e84874b35cc528436b873e303a0aec15d17990d1e146802885fb1d5c17e85e91ed50bf60419095221643f2165c7db067a18d47b582cb027200a47358468859718d42ec81391f1505fe0bf8f870fe61bea0a8c151189e055c6154223851e23041758922834f069c6704085810a027a0f2c36b15f505460a88161192106ce2b0823c834f329427c8ccc832714d41c7417389f6120479b82e9137104860688db700be00e2078c0d1007102fe66e8c3d07fa331a05bc0b717e605dc62c40b9a3a6338205bc17302e22fb2059c0cd007102be61e8151191101660578059026e3d5c05c8587015e17dc02c40af9ede016611180b90b0e064c2c68059015e0dc426380b3016e1b34234862f06f634f430b8621234202fc5a89146817f161c78082c10586386c6ca8e91076102de24480b380b2088c05980b70172161c057822300b202cc8d083710c2e064c337862f0c56436c38183b102b242340d98f73109e2f8445388b705be227a059c0af098e0dc411180590e0602e42c381930b1a380c33786cd08d218bc69e861723423c041618e1b094a0ec40ac8f73109e1ffc43d40af8446016405c8587015e1b34059856d0c5601cc30b8621234202fc1d680871c36097c6208347222502fe7808e1b1f0902de043814f01de11b2059c0af0d9a02e402c85870c56468486d83ad0c9a097c6208f9e815f088c02c80b90b0e185c2f584612342380c2008f85010e02bc0768550815f17646c4834680b3088c05c85870326351c36680b306e2131c315862f067a1f6c234862123420484099847106ee0df41bd911d00b20e9405b82fd015e03c485e40b7a276163413f8dff0eb207ac7f7882f1ffa000c58b8b6b0a1e02fc55740598166131c6a3847106f60df405c85872342088c19e91df02b2150437082fd00b2086435040b38166130c23840b39a8e1b3411180b90b0e064c2c6862b0c5e1f6c30b8621234209fc238856d00e602cc7c283a703ca097c12e8c41016e3cd40d341e58172161c1118d470c561b3430b91a108e215b403982fd01671f6c2c38dff1f0a0e9c0598021003e0792111c223026e3a947ab82ca84473a9433782cb0172161c0c9858d0cca130c19e866b0c2e18840c382f905f60eb423581470db20dec11146cd8cee35ca332c0b90326199436682f9109e18bc23685d704b613ea366ce3d01711a560af8163176d0b2e16580b903261996361865f01a6124a32fc6c31f09) (ReplayFast.packedGroup 6 0x50c44b841f0c420dec1bb80690f6d106e1ef841a81fb034407e8f8e8bf301b43d3456f827211a22b1c1a3066d156e16a82ed13f908d611a8a288a670b3c0ab4525a07636a4371428389ae0a0c881451b8ae23b921c1c55307190cde0ab88e1089902ee0a48d690175055e0ab8331883211320abc44d02ae10b40ab844d22520bb416a8a53089a055c4f483310706293a198c2d5089a055c1768d75066e247c41f8353149615641e18ea1090a1c648ea85d70a4a326c75589a10d0e0cc43614337878620fc26d8583078e3aac19b851a83fb17b40fe45259d460e2464d8eaa8a37121448787092132427a265c583066e146483e4433890a132a0efc60b0a36077c82241e183c2146c87b43cb841e42921c1c3cb081615f424290d30e32084c7a441fd874618da0abc157089a060e33f913e82af11340ab81fd05aa060c52741fd889a055c0fe82e1030628f20fec44d02ae0b8431f86770c1214943d5872b1d4a158c29d891f09ae180c0c18a13145e06644f38a39065a076c2ef83db0ade10cc39b873d13f60a0438b85ed1b66176422285f903fa32ba198c1d50f2d060e33b803902c31214266415782ae1cb40ab870d02ae14cc1708a3d123e151c7528a350bbe11fc6f241578662060c299844d1aea29dc5348a9f065a31a40b0847721b60d2c0ab416194ee31a41c1415788ee05840ab84cd1896223c6474183889a0cc41708a331aea28ec23f8c6903050cc6176833105aa293a198c2ed0a66113416a8a31123e0cb4251883f0bf60a7c19881d51d421c642eb87970445145628a855b1bb11cb654282e114811c3616a8a3e870729a40c1c4850706243c6908d3b08560e7c6408183183114ce22682ed09b6182c6ba82d5107e3a8438c85d704460b942a889fc872b1c4c6d5820f226e14cc1ca90a4839b07344ba46cd8bbe177451b44958e9643ea226c6cd089a05243cc8542889b113437084948e07160c87b4495892a1b348ad444d8d9a1132147c28f1cf20c7401446e7829221d42a1416b82d6433a370c5ed1f651b3637086e70d991bee17a81948dcf05246ad46cd8dc212560a486cc832b05240ca84948dc33ed48a046d98b0a41f2332c5cd0cc9156e766855a8cd719ac82e4275843609d2366ca071dd627321f4c283220909c613883e88d6715fc13690e684e321d413844ed8ba613b2355c68308d11a560c38cc28d0704e465e450f82c6057c5de440188022a52276c6d908e912be27684af0a1d19962e385d50ba61eba313c07300d60f5a312d0ef0916081c31c409185a6024230ec6972119143e2878cda85470a8c01090808c2f4784645417182e217de40a8c548beb189c30e45cb90a6430229cc5390a7a16ca2dbc5ad0d0105c60b88c6a8b2f1a245ec4177980a05dc635455581aa1552042c0d30109155611580848a4716b4774450f8972335a276ccdb096a3352249c5ff0c022422220c3df1db9045608a91c8884b08cc35942219e2208821e7cba909722e8a1dbc3cf084908867da822084df05243554221844209bc1db86ab029205340a58839140e2734176828719ca25544a08951115e1ce44a68e090a8e1dcc389860b10e210e21dbd15d04df0884340826e851b20dc4c3426f8926143a110c221139a09bc355814b029a08842aa90db0052281c14687550e7228640e28c430dce26ca147c1c7006909be8ae8221851e09bc355814b0a1e088421243a385720e8a137c26f04470edc11144258b6e12d425b8d2687ab148c319428f851e1aac0a58493079e08861108424851f09bc14743cf8962165a1c3c3d5079e01da147c28f04460ba423e89c484df11043558def029209bc287838709d909be24984411bde1aac0a482151c06109413787df0b2d1106220850f0882433c17f8d07197e12f42d68d028b7b084c01445b79a5a12f469a450f9a6e12d469d4387870e1f7c4cc849713151106249855508da11c4077850f0eae458c29e84408a1f11b42e785d71d4a14c42a8850e892712c42494597897212ec6944551838a3402287c481061611f423d82e5140113de60a8eba89db34d425e8d2d0b5a336a249c4b91a71118e17682d71235113647b82d1123510962cd84248633000418c83a1165d070e14481c288830e342cd8540884b168c2a0437586ea0dc42db442180020d6c1a78b8e883f1b646a6440b808a012c1d44273829e1102138c27104e601da201c1a31155100652389f11a3a28821f4c81d0c560ee62a9914c87470adc03b42fd9056220a059c0450165096612c8d82849f093c12b854084ab0bf463e8177182d06d612a8d6e82fb301c636817d191901a61d181b500d105760ae8c3c843b0ee43ee817904390dae06e836a87cf068c4744193832636ba1abc0c106ad0f86201859683f307e46ea438789421f8a1c2c04908990e0e242842081c7038c1f3436b824a0fa21a4c1290d0507a62e781e8837f18340df433b8ad63b8a01bc371006d0cc648f850d14950c2e48b891b08f2248a17ec17902f62fa20a2cbf71981048e09181448597180447642a18976204213dc04b00520f84184841e84d717d44ee42619e9a407c77a86c284bb0c44000826104ba0e0a131cdc31b9610e20a8c4dd09b614ec7cf4121890e1b0a08fc26b04d201da058c15f02ce05546144089854202c412d408586fe021202cc9db0b25010e1b58d148073))) (q (ReplayFast.packedGroup 6 0x107401b868d00020c4426c84db110e0bf2029c0f9000a18bc318805301ae0014318862f01a640242e38139012e17340788461016503c600286310c5e034c80485c70272025c2e680b3000a18bc29b86310a7616bc07c80d32012025c102813900de09fc4378f570849035e29d85370b5e2ebc5cd8ba9097621b2059c0f101ad014e00286310c5e000418880d32012171c09c8097001e00c42e684db09be1374256845508ba119471980b30232237c46e8ceb00063d5c0f2805302fd03e629f85d5000a034c7a882cd201214dc2e3862f0c9618c400780010622136444380f281af21bc06b40d3812e136426f85d501a6361479c84db11be14dc2e380050c5e08143188139001e000418885cd0a5a0e2c01b868d09b620ac3cf40d7800213645d78ac3044e2ce2069c097000a04e475d40c78006000426d84dd07de11441d08e33171e3fbc18c4097800a2d7c3178b5080a704945884005812e05947e18005018e0dcc02940c78baa080a029c00500a63f0a002c09702ca175412d8fe31656003c0e9800504a600041888a7311e5025e06381351f861c240638097201213641be886f06963a2435382050b5a43ba04bc0c7012e014e029800f000e3f045cf8798812f000418885370716025c31680c700a6003c29d853f0baa136426d84df059a034c7d8866f0cf6041c36182b711be465c13282ff16e640b45ba40d3818e4024007800109b2034c80380d709c603ce4ac82d71239035e59984bd1661034e029800f22b5025e06380531fba387c2e685c70c66025c2858135001e136426d847701ae254c4a68799129e17741ea89510aca3732063c0f300020c4429b838f01e6014c81181d31f8606840638feb02b2054408c80d30a6e428c001862d001e000401883110b9a174c26c84db09be171c67881b50402208479c829311be3ff434886af01f206ec25c8b588377003c26d822f129d06d67f5815904a614fc2ea84d90a6e361411c81b5040a16dc2d6827d047a06ec74b85db05b503e60008b9d15e603e4585423d974e12e45d041bb92661bfc1df41b584a6136449a894d1282176c1df41a181e6014c1e78253034103ce0e9837d09b2098431680f31f6219ec0dd848b0d4d03ce1308fc303a60df41d9825300a6003c2e685c7047a035410285b70b5a189413e90271faa0ae423b85cd0a761eac88f866d1c9e06d4079825f128108f60e982610c5a0df429f84d90a6e08f40dd86a684c3074c2e685c7069218ca12fc4d909b620e47f385470776164c3a48685142a46fc49b422f800200c408c81511e820fdc72a41d3973e3f0c02981d30baa001c22490bf1b0a3ec450341d384a6014c0078001062229cc49a41bb80020c4429b84df04023bca0d0c00f00020c4470b893480a7068402985c70b9a18dc2628f108343174c029846d098a173426c84db0b8e18cc72c83d11d7d05461a78000812f14ec29b80d10b69014e00083110a6e4752007c09700020c4429b8151001e40d47a8838e801f0544007809706fa1b5c7e08053087e223a029c09702a204dc00783710e6e11a41f784db09ba38cc1be86d700063f04024803b000206ec224800500a61f1c22681a10da506ee0a8800f06fa1b5c04180d30a7e36048048b5082a3003c2e98fff06fa11b2007c00f012e174c23a800106223d44117400f80020c4429b838b001e158c04b85d502a23f0c00785630baa2d7c2248d8482a318bc12d400f812e17342e9853f09b61374007845708b23ffc56f80c708860d140b4901f01961b0c3dd826920b608045a8400f812e1cdc007862f1f86054402f81ba82a3175412d84d909be074c148400f812e1cdc29d8e95001e05443ef8bac812f025c2ea82611f86097c0b2800706e6080e038820284bf025c7e1814104c2136c26f900922120fbc39688df200a0c4c1d38ceb04be011c2768eec84bf00041ac85cd0ba610f4001825f02b203ca1d3c313069718b41a4c00516bd0c4e04b8fc30282136c26f88df200a0004130872d06b24024437910907de00c45cf8801062633ac0968e5486271cdc29b862d0b722732130c0970e6e17342e98fc31f82031c025884b0e3203cc332885f06fa2e7a101c203011a364212fc001006204b422540d78a6e171c32540978ba611b404b8ffe8187126424e8846812f3f0c39b85cd0ba6136c26e837d018e2e7c21e8349089a025c83b834b1d120e4c0b48261203e1b0c06186812082097c029855a818714ec29b917c812f174c2e680c7087a2e7c12980010a7613641d380f31e9a29e442f8a6b14ae0c4c061809701ae2b4c56c8ad1158e10a456a47378ba63a822adc73700060004188900f006232145c98f3f0ab51cde020803f15fd1cb60b18aba8b6b16d45414719802e0174081470d83461132384c6651ead16860928b008b3316642d041079a7e041a2d2c853046e1dac0e9427584ea16942a046d387420c645c7434f869e0d645c445638ac6459c2b18d4d0292050a343c60d08aa3c1a084c60d08d610f2083c109020e01ac83c40858b360212310ce670ac5180e01486d3237904861c490ff024238a22e2c5c50b9210f2021c6030085059e0b38c208c070e5c1cd8c088ab741fc89083591a21107e3008e650cad0cbe19789bc876329841da8a9883f707ec6d3414385ca156a034cd4520da35340c38587075a06141e083b1028e) (q (ReplayFast.packedGroup 6 0x32f434b82010412329464b8ce10356013c04980f519a6047466681a70702331c05c8307062e1bf437b86db0e02077478b82430726400418a41a7834e334c0648c97005e329402080bf19ba0e943bd8f87024a04b40948c6519b230f406f8247020a02e487f84f50a0a2a1a08ec16f197a03d4669811d0402325c01781ef0412013c049806d00ea01c434b8ca50082032470986cf04ba33840e0838123a5097666e83a50541070665e8209009e024c1008c97005e01b403a80710d2e329402080f519a603240f7811d0d221b540b781c10526158c7c38131896e337a08ec125025a04a46328cd90fae30f207accbd0412013c1bc8201017e0dfc279837d074a337405c8cdf09622532049cce106be0d6c07a8cd2809f01540278cde80ab058c5e6404f997a2f340628201192e00bc036807500e21a5c6528041041233840f7816f023a336402a835f06b60d546698cc7199a013c184809306ee11ba049c209040201d401086290812431a02ac16f03de32f41048ce100da01d40388697194a01041008c97005e2f34062811d19b2330c02a80bf0d223e1c72d84b119ba024c64481851ea231940918c3c81272f34227901880ab0154092812d0252319466c8c3d00ca062406f8cdf19123a0c46e89e117fa108c66681a701260e7c3518334823b04b41b084b51f0d024e5e6807d012503de023811b004614c207ac379198d02fe2428021121d02f60108c88804f1b2436586b70d5e1d346568f68804333742258cbd01ee0e940ba8021115e02fc65e83a5004e0084661806518ca05d423088a319ba03d435786cb0542334c05e8cde804332f407b844d004202fe61e845d2211008622684cf19be02f40108cc2817b04a407b8371197a009c1d28175017e04c463281bd01ea10ac3578ccd0d96012c0d480bd074502fe21181bd017e319207bccbd074a33740ba8cd9023a319466f842701ee30f47019108823b32f405fc0651985009e661829319be008665e806518ca363461e83a502ea17e4190811d0e9a108c213842b19b2333409c86310c52187c8358743044e411c30e80bf09ea02e4010802704f624da08eccbd00ca319461e8129074a337435c86b70d5e1b247b48451023a02fc5fe8bcd04ba1932257c8ef12023474476417582ea31940bc8cde891707d40f98c970cd232920bac16f19be05d464480e71d8232f2230c125025231947768c3c88a707945fe445189620d5a225c4b119bd10fe2708bea82b7121433f8455099902464888967129224bc349895e80f71214269403b82b602443ca402b80f600ac01d42078c1235e474582070e562972214c57103b613f2212c4550071108630687e704a639f2207c40f089a2632207c19712690b6621282d913fe103c210442585a6271a210c2d714d90b6616c8934883b183416644138c1219d43b644078cde3c4a1f0c60d0bd60f740bd43d591b23ed416b88e887430e8476943cf8532101c1a24127842e16f207bc12701b21d341fc80f6877f0eb41d485831c650eee49389070ca224e21d3cd790bde3c8a1d0c2d711b10dce3048d8e819f033c75740018002166213ac00104e903f600080fc810b0004042435d800242c21a7c0010aa90d2e00085508457000411543498002379a1a2c0010a41093e000824e864b00048a3431980023e62189c0010f6d019e000806685fb000488642db800246e2114c001045107a600081e88217000408542cd80023e8a153c00123350a960008e0081170004045429d8002450a14bc00121550a4600086f884d300047c94265800239c2130c001219d097e0008dee84a7000414e4241800242ca11ec001082508be000904e844f00047b5420380020a5a0ffc0011b3d079e00088d683cb00047ca41e180023e6a0e9c0011ee506ee0008c9481cb000407241b5800237120d0c0011b2d05fe000854082f700042ec41718c1a07f20b4c0010cc21fba0b2c57f230505662a785b282a30bb46fc4135800204d422985f4828312b419b41219bb60c9208ccc7b02f605e45f341079b860406865872281f31c0c4a240f182e205d42fb40e98c2e05d40bd8bee81af37046f086011219034e1769106818f0f0c09040b38aea149204bc445095d015e07485b080a719f4343404f8b920f82026c58503c100ee01e8240806f0a1c39c40318b8a1f92007c6070e81001e1ad81e6800b222445b800385ae229a000c00f000200c42ea84d909be001404b803700a618ac0598061008e00ec024804b00b6017400185a101e21084026808d1e7229ec11280070b5a131c528875b0726015c55b4007812e00dc2ea804d011a136426f8f39000d013604b8037000a014c31580b3009a0174027404d8baa136415282a71656203c0268b6a8167025c01b85d5018e023400280d3026e07fc1ae853701ae428c39b8053001e136c26e8e1f02823d5c0b4845108c20d1405986810072251c4ae892d065a2d92063c00501a604dc04b80f906ba07bc04b8f4b000a014c31580371e56239c2d080c681f3025c06b800501a604dc00083110202001c00e80d12129035e00280d3006e035c04b40f196d607cc59e40d7826e175426c84df1e1a023479c81ff06ba001a069c037012e1cdc1528b2b0baa0a9c276831e8167175412d808d026e34aa029cb6d006f025c00285cd0b8e18bc09c8631040a034c804805301aa) (ReplayFast.packedGroup 6 0x293c16989d7078e0b4405f8071014e2832052cea5085a19ac17d807509e2009416782d7142628f451c8a451492181c0cc8447239a1d943b48e350d1636cc052876280eb009416780751e2a293a03ac42d0cd60bec7528025059e0b5c31f8a1313ce28f448f8a39148a29fc0cc844707b6076c2ef828313f6302c03a862f0fb607ac653407583b632cc88281ed03d60a0401181f6804b01d416b802480eb00942c380b900ea02f4057856b041e068c06282850132257c4a490f90c0e075437540c5819202f2057c0bd095a19ac17d80ae817b10b42264075817200943218587085a18248098ea5018a28844f88a8914fa02f416c8285041e13542a2860707b6178c03a40c5818a03260d18910818b3a942c38609202602e40128643059e0a1416a80f3127a23a44a484d50a8a178c03f83db041e181c03a895e818317b4145817a817f1584109817e817b28844f88a8d00fe2a2205cc58700d301a470640af87ce27c2056c3411bb1029e8e183a3014d01c62b0817e804b01c40d18024814f17b410b80af024d029619483b32345024e30287b3085236ec2978494804b0b3c012892280ff40e439085a680eb0cec2e14025859e02943048093004a01440f34025812601c403a85470c1212b433582fb059e161c1ea8025122e3e743b3871300fd00962f68c0b0c1218ac31787a1015a029c012801d015f039420840ad8bbe1b346ac82eb1385029e605862b1e1e247c3d0862f0ad6151c30482fb0b0e45cc6e687670a1a36ac3899137076604341d680a1031202b4122860305161f640e4808c812701c42a38609095a19ac17d82cf0b0e00e403e89171f3a1d9c38983d500ff17b42a390cd226e142c1d988050c720ae44098f770fda0eb203ec051037501d616784771c0612b41854071859e10b448d8c0b00d20cda031c21f036d0156240804f0286248a027c14305ce0b5c47740418942388201ec3651f1900ee389913707a900ce7af9122805b09dc0034027832e00867da899d05da22ba006c44d115d002e13e80068013010475c4007800e334c016800902ea02fc0194007800e32240058cd9001200347c18c64801b002c66c8007191200ec7a88c3d06e200845e680c5005a00242308175017e32f409c80270352337c01e84230856125c6668f59001900f606c8113037a1ae41718e9c8077001c05e4021800e3224010802d02ea002405f837d19a600ce09888ae805b001c644800b19b201541d2400782aa00ec1f78cbd0066319406e803f0016336409c802d007a00242308175017e18c46708093000e15bc21181130d7a018c64b82010f763d3c5fe4007805a32f40058cd90c6233840ba837106da0dd41b38cd3198e333400481e5116a2ff418a9087000e1aa2019c00b19b20024027402d979a01f409d800b19b205d40388c65197a00b41a6837106ce334c66684e9210a1a6c352902100662ff2016c00b19b200ec1f780bf005a15ba038c00b19b2002465e804f826618a4153402d81ba00242308175084600b4089403d827603240628cd3179a0df4238403b801205d405f803b074a22bc01d844b19b900ee0058cd9007605d400480bf081a100c207402d805a1ae201dc13b015e30f406d8bd30d5a1b04004803b00fa01fc2298bcc807705d409f4033997a330c245863119c100b672d8699018a00ea005c00919be002c211842718ca438461e815f0012337c25a8175017e22ba006c2a317f9002e66f84b5017e05d400488af017e05d466f84b50012264c222800b18ca10841d28009187a05740f2837d17fa00cc669400b80123bb401e400980ea002c67c800b00122ff4027800d026e330c0168c6500122ff40c38c8919be12c466e837d179a054c071869e801700245fe804f0016334c341800c801700245fe869519be00b4632800b187a0364064816f017e32240578da507f6397c1f78ccd08460d9c355400b99be002c6448f510041002e09b802d18ca04940b7800b005a31940048bfd009e032c3dd868d06da3334663842b20c21afc1b5402d80122ff40c48cc280171a745e64009801632240388cdf0016322403a80211ea230f4094802d0182013c0b780bf197a04e400480270c5218c430f81a919c212dc6698377198e0d6c09181f503e6325c65281ad1a9211ac1014009869a0d9c0048ccc80eb337c66c80bf096a1132038cc65030a330a016c3a5001632240168cd900ab3d4401ec15f187900b61d2805506fa334c05f84bd0899002e050813b031a002c80a8155001604ec0608d5107de337c06f812f02de103420a8cd9198e046c25a835908461b72005c13b187a02bc06d800b080a337a005c00b18ca30f4094813b015e01d2005cc3d01b604a4016813b015e02e403f80c1007a05bc07586c90d9e1a9435b86c1014e0dac038813d0aee181c142800b041e1baa075cc3d01b604a409d80af00fe03040b781a901c61b1409f400b88460e4c0eb81d91c26002c1a6832b060a0d0c66640e3987a04a409d80af017e1ac435d8bd322360dac1f784470526108c66c8cbd02720c8423440b9817204ec050818c817317cc35286c90172337c65e80e301d6336409684b502aa0d5a075c0df020a03ac21b817a817304ec05785f3187a04a435486b100eb446c149804f0e6232f2038c125022101b62b183d480570d44015404f83de01c4036807502de)))) (q (q (ReplayFast.packedGroup 6 0x150a046c00b0e390226005871a80ef002c383406180160a4202fc00b0de9017600586e480b7002c368404b80161ad2024c00b0d41011e0058d9a8053002c0144045801601da021c813199d00664098cd0802f005c68484bd1a09005e25a8502802b068c010400b80860174337805d0086011402580170752038c00580150f7e158c3be9175105a0b743f0401580ba25fc00b80e3002a011c07680190f9e00e4268404780ba25fc0248497013e00e4023404980ba1424021897f002e038c00a800b00b6012402f87c310ca158c7be83b522ea09e405b8ca080bb0174051800b01c625fc07a405d8086011402580170752038c02e87bf10a2018433e80a280c3010c022804b002e0ea44bf80e30032030c06488bb0679017600b804b008a017415a40198016158c021917512fe0064256815709220e9a02ec0430cfa005402e889901c603b406e806080bb010c4bf801701c6012c02284a3011a01740768089182634fc19e408992fe00547528088811b128c021867d00c3005c07180ed076a011c3178cec80bb19f4021c0450096005c1d4897f01c6002c02e805b00be018406c80eb01da023419b87c30f7e1f4c3ea80cb1b9e010c3b78685090645cc2ef87c0811b023406f40f582821f0a06fc00b12fe038c07580ed008a012c00b83a902821efa046c0e301d603b400b804b008a02343e980cb090a010a046c00b12fe03ac2994047802e012c0228047076a023421f40dd895a01140258017075225fc07180c310d6125c42840d9808a012c00b83a912fe0054432884d056a036425684970d02027e022804b002e0ea400a884d01c61f3c4bf80490a12027c4458827195e076c43382fb0ff1036600a800b01c61f3c4bf83368147038c05140cb81c6002c23f8ea50f81005e1d9801500b6018400b80dd07ae032c4ca800b0ac617b40a48ea512fe3ecc00a800b01b220ec170889481b3002c07180ed01b22274170884281b3002c06c885905c220c206cc00b08f61fc441982e110d1032e00a80dd00b601841eb83b301c601740258045008e017c3e7802123be1f5475280cb1f6a03643e0843b0fe21f0a06ec0dd01c6002c7da82ed0fa5037600b84ad001605247338156802f037402e80171a8e040a06ec00b0af60df4058409f802a219404f884c81970174030897f08d10316085825a802b037c005801508ee11f423f8e030306103a061c0c301d900560c18015014703ac0764015802a0114023825510ea12140518ea50e32165c0af800a814712842548848802b42b40058015034621fa00ac0c5215a017402d804b0092005c00a804500be018443a855307a22144065814f0faa399c242886b071a0b6c75b87fd036a028c2bc8891065a18f45fa40cb895a002c7338336818b42b402e805b00be018406580c501ba1f52062c0cb008a011c10e80df0f7a0314005847f1a8e1f02062c0df001603d406f800b044a03143da8de90ede1a141778a150f921ee43ae87b081eb0bc43d840ed889a008206fc0df1d6621e4075c1a30015037e06f8eb3002e0054022804701d6053c10e87d281d7037c256800b02b6055a06fceb301be1f4c071c1970015037e0a48eb3008a011c06e818d0fa503760228047043901662b3805881b715148c340d98fa611e43e040c98096011c69c873f1a450316108826d0afe3a1a05bc81f0fee076c430409f865a222a046c4ef1a2d0226432844710a9002e05b87a900163c4c05b87a91d661e8c005878b019202dc3d4805d00b6012c02f806101b219bc33e87ad0f32432c3b886e9018a1e140448b771bb21e7c1f88783033e0b443bc82f50f1d02262af805b00be00ac17f827d1bad00ae1088239047e095c07e400b816e1ea402d80150032017c3bf809f001635e40e88eb304fe113a005c0b70f523acc3c5800b0f5a180402d8015013e1dfc05b87a900960124022805f0f4609fc86585490ace0b8c3b982630f0e1c4c28582d30b260144044862f0c3219f428387990f3e069425e851119922fe40158bc8811317b405b87a900ba005c00c805f0112023408181d11dce155c20a8d5c801702dc3d48eb30c1219bc00587a281b302dc6aa87a88193032400b8015008a011c87882730ef1032606481950ef1032602e8045008e017c06282bb17c1031605b86e10f5102de06287a301b202dc3d680c90ef247243b7868505ce1e1c3b987130ace151c3228045008e064c34082eb0efe3ea43cd8a1508ee0114023819317c2164c31790e281b303243bc80b70f5a128425384a90f321e4c3c88517081613046a240cb808a011c0c640c5818a1e64064819f0ef1031606280c9808a011c0c682d702921e3a062c04b008a0ebc3c880b70f5a005c00a80470ef212a410e814f02ee195416190d2816f02dc85687a2816f02dc16b878e816f016c02f858d016e09f40228047018a0be42b640c5808a011c2ca88450ef102de02480450b12099c00b8015008a011c062814f043a1de2005c017002a0114023800b0f060484333814f016e1de2005c58d00b6017c121800a818b011402387e8817b15a48bc40b98c0a1e72057c58d0cde02bc1038cbc815f18243378f06814f0f943068788814b03b41a3814e8087010c4314097812e33542588cd680eb0ba41ea40718b1a01a62dd80258b0e01a401282cf0b0e10b4335899505f601d430784cb014a) (q (ReplayFast.packedGroup 6 0x23f206cc1830019013e322804e81a7158c06940d7840a319a059c59f069d02960cf800c811b05540af8c26811300840cb800c804f00342268026801b022400680679f6a2732006c12b00ce04ac88a808d12aa00344a88567121618046e087730e2604ac2a38ce5014a02cc8168590816716140da40a5889a0c0a046c90b001a2544095808d05ee0f5417388f719ca253403f894f0b0206d2046c12b00cf25e488a400d8112003416d83d4801b04ac88a800d215a019c48d8287048605bc7da8ee11399022648d806785ae04aa02ec0210346000a022c0d9042215840d98239013a072c022405380622312026d0cb009a159c02e80530cb6432c482849d1cce242a029c05300bb159c0338046809b159c02680031be6419c484890500a7159c12580d6809b159c0a48dc11a9a124a018c2eb009a017401887471a960232018c04d00ba252402980030662013402e89490062142c2a48089025202f41ea8493121236ac49480b30e5e075407c405d80a6029400685490bfe126402c83b50766000c08083d502260bd46fe814900ba4594497411380a6000c6fe82d312290406112858d0ca6090c08e80ad9f6a1a02052c0530006089405280ad023a043407140ad814a014c09340a585a6106449140678bfe3702029c04d1f6a014c175894880a70bac2b3906700ce0b4c08782e30eea1b1c3b88e350dd215242ff84a700b23ed40b780310a16194c47f892300a228ac09d82b3083e07542e084310302014c381892e80cf3ed4033405385660bac27c895e809b014c0268de10ace1dcc3898e2507660bac7da811310710136018850b009a0bac7da80ac80a70134018850b00a63c3c169891505c60294478405380a60b4c48f82e3014a23ea029c1010ee61c4c16985671c4a0ecc6d5804d00a63b941ea8dfd1a9e2452029c2d300a504062b380310a16013486580d71e1e2412056c92f1e1e257a026c04d000637cc3b987130a9202f41128fb51cce2732033c2eb122101366a7804d05d6459c488404d8062142c2a482250ace195c3b98713017a0b4c48d81bf044500c62a4843905a61d1c6a590cb006237cc001804d00a7353c481404d9b9e2422018c1010a9210e43a38d4b2196163413191c91bc217fc175812f0256242422a8911121a2414056867d00a6013411d8067006104be250808d0006241411d890c82573ed44a941018a9210e408087471a960f5481d8dc903aa1b7c2b3820d04923c2c32085bf0d1e0e74865812b01ad04063a38d4b07aa040481d412b9bba2412093c6fb0005016e242805a820f08bc2204047825e041c4a5866f0ce625040958131008e049a098c58d080e00b2096c3ed0051041e083812b928e3acc0974107923204b4095810712920b7c463412d92320b4447a4089811204a206ac48501aa134a083c12d0ee6041a01bcdf5006d04b6389812d19ca250c2a28567026204dc2c84139837235fa09bcce512863bac2f6850b0a1a25142c2860b21ae140411e8227061a04d60a68028826304b477589790ca6324a097c94905ae2462096c91902560b5c4a4412b92320b4c7ba88c682531dcc046d0cb1211022604487131c5a049c4a2808d0e8a0ca409488c70256463449441298e2609a449483b50a51023648489450bfa135c09386410a1614344a18e1d1b5a432c3b78e9b063a24cc09488c71ab2071c47a875107b2123404684728257159c1da8e24811315742b38585091a05fc044820b043604ec48c86ed121104a616982e3123233fc47a4127833e000a092c25121ed048e136821122bd04861da85fd093a38aa08fc51d02b104762c6802c80bf053402f4015832e005208dc2270ead044e22a8432814b0a1c2f6841c808f19bc7be4003822622d47da88b700061d7c6a580a5008e22e2089c0a51172046c1ea8fb5116e000c3af8d4b0225046e08d889f1f6a22dc16f82db114d046e7da88b700061d7c6a580a5117222946f490cb07aa098445a41139bd22292088c58521ed043626284c30865011e86588a48007029445c8645021a0084088800311620bac43d8005113e158410a80471152090417e8d95116a0f541a988b2808f0a1c77588b10a96177423b80a51172011c45585ab037207147338df5029622b401b80290bfe373c25185cf0ee61dc43998e3509d60c441fb830f065236ca023c2870bda22c402381b90396044c1f088ac8227158405288b91b9e1dcc39984eb06220e3c04e83df082e116c22f8044808f08542f68d7f1f5a39dc18d80d1040a011c22d8ec48007000c175889e8007000c672887682231914088410d8c8a0434088c2eb142a227c458887719ca0012086c4790219042e3bb80c680371834088812a8017351c0a6801b0015041613483d4814b029408588b705d621ec002889f12f2198c45b800505d60412088c3dd0bd639d409a85a8814b3a9485688b51156029404a80208217182408586711169042e339810a821b3a94455410ba34e0082082c1b5113d02963298c690b1a19cc45b88a50e5622cc1b9865d07420b9c03f88a3000e22c467282768017002c05240c18016030207ec00b024d03d6005817081db002c0fe40bb801602ea075c00b051d038e005826e81bf002c11040dd80160e1a06cc00b023d00de00580368197002c39a40c9801614c2061c00b0e4902de00587048147002c38f409f8016) (ReplayFast.packedGroup 6 0x61e7da898883033ed44b841799f6a25ea0bbcfb511a105d67da891082e73ed44a441719f6a248a0b6cfb5127905a67da895e82cf3ed449741619f6a258a0afcfb5132105767da89b0824f3ed44b341219f6a26a208fcfb514bd046e7da8a6281d73ed44d640e99f6a27b205acfb5154102ce7da8a4e81633ed44bb40af9f6a26da041cfb512d9018e7da89a280ab3ed44ac40418cee0122017c0b10236213a012cfb500aa027c7da8623004a00bc0638063040218b423583451bf606c476884f71a920e042d2402f8c4611c430c82271bee00bc07184711d86018c19085f90c4618bc393841b0c32089c0128df70c5a01041a282cd07d600a40d6908d010602bc7da80e308e2386c181867723be0f5c1db8a06815f3ed417b8681086602bc67884a4815f3ed405781e50166034c00140b39f6a095408c80b302da0fe4093800a810717e410084f704fe08c41274063804a186431185f9010611c411380b501d201040fc8063068903a66fb802e816b3ed404184711b1a00942fc80b50436416c11b84a4816b038c2388ec31c3602d4161905b015e048205ac0e308e2386c76186190c46089c6fb875500520fac1a282c520b6213c2ca80028107027c7da80250bf2043406382cf064237dc30c86230c5e11ac0b48ec3208246846fd83d7016a14d427b90d1023e006401040638bae0fb41f58df500c600a2012c0e90cea1864311862d0bf203c40ae8539004a027c0a482270106416c84c835d01d60c0c3aa8fce82bb17e42ce820504e900967da80e90c5a172c01240f19f6a0152074cfb50b46166c02a81a1004901e603c816f01e2353402b407981d205bc0f280f11dda15ec7da800b090208b4794807882b73d3412c885282af055c45f4159895a01220abcfb505da27020aacfb50445010e7da86810059006600c84b50085054e2c1907c82a33ddc3f6414d922e247c48185e507d1050e15b81fb0f1a05fa09fce730a4e072c85d413d85120d2a09bc4b502be2ee2068c86701a2300c1cf8cfc8263076c2b88db8802717f400940a585d200c2029c05312750176733804680930054011c0a500b90076011801d044e0122097c82f09f61ffa095c029090a158404d91008253162477e8010824f0b9c49e4121909e000c08fc2770ffd031631780c4822f3a9446241138cee041e212816082030b6c18140f982a2000a051ce67014503be3b287711d9d028e2428559121e3a844ef84c907860e3486d808301de0c8c0f080a3211e086480f40d78e221c3c6a587651d9d03461cd83971801031e086868081671a245ea81790b2d02be10a81b280830b0404f403f92ce248c68e8910806b0b5c532400188e2000401a811718c10006000803588e205340a5802f8eaa436c01440018082318423882c3029a00fc0b18bc1217e08cc127800101a2035c13e40018892316c01790bf045603445f480350b1a0d2405980010af231cc84a8c7f0be20aac0fa8c79077a31ba01fc0e3007d01060718167007f09540014035807e2062012c32f0459004e28682628017004c4808041001623fc2f3833311fa00c430988bc8017010400584710292013a005c0410c8a00d447e800b001a009470188f28017002c6a28d750786031c2648363211e079484f40358306002c00989011d4a00d2020c00b0026240424688ff0082060c24480348083121424688fd001a02bc012c8ff0a8e002c00989011f3a123c3af88f51a96092c07c88fb0082000a005c00b1f6a23fa005c00b004a23d47338100804b002c01285df0bba23cc6a988f8804b004c48088f1004a00346e787750d161dc471a87731b56128c2ff800b0ae61904083852f0a56153445e826107aa3a94479876307b635c41f18753073209344764107802624044788025001a373c3b786851f3a047a012c18300173a9447e88f100160094027405986224752012ce6711ea23cc24288e108e204ec00989010006151c47683db1b9e1dd436387711c6a128c2ff818100b1002e47e88f100262404006849d004a044c47c829b0bba23ec305800b020e23ca005c9e3001606ea089c11311e60f7c2448d471d5a1c2c13541138026240424e85df020f11e416582a8804b23c447e800d076a004c480849d0a8e19140b9802511f2044c1ea911711f6388409081070edd044e2a3801312023c2c3b78115020f1a142858f9d024d00964788013120212742a3829b11f6445c1ea8f0b0ede1a147ce88f31a8e04ec2574013823e004c3298c69001a044c47a86750cde23f447f836f11e2009418f4013802642b447e81130072133485688fd1816004c32788ff0c1223c4089803911ea0034146836f0c4e041c47940138026121418f40af891223ca009c013181623c2009c11311ea02bc0068f7d0e5623b41ea88fb0ca2004c47740af815e23b2093ce9b11e502be7be83d5022623d424b8607015e23ec19684350e7a1c5c6b8811e815f42b447e8e3705f223bc16b800711fe13dc057411f9d4a23ca089ce67001a044c256831e82270b3c47782d722ce23fa01ac00d11e6177c23c810111ea17fc24c87290ec60ecc2be8241006a23e42a58ef8806b00d408f81af0452073a080ceb311fe0b5c4778d4f063d03e647f85df049623ec07c845508b2115c00684791bca07c42a688fd04e222f207cc8ed11fe18342ef8d4507ca11dc21e8a1d1956))) (q (q (ReplayFast.packedGroup 6 0x1dc437487730e2617b40158635007f142c294402b8c620abc6ac81d500aa1c0c06d8168803700ec023802b003605d2015c07300d6116407a401b807600bc093800f0342011c306801d02c201343b98dab0bda055400d863708ae01141ea82ff007e0f2c09d8d62803700ec017800d024e003c0d0816f050a011c00e81610ace0a4c0aa841f037a013c17f85610c1a09a40b3849d0036094c628401b8c1a0f7400d82030055013e3068c4705320f84129402f80ba00ec0c18161009e049c02687731b5600bc00781ad0bda108c0ba805907aa0bfc01f83cb000e04ec09880a1182a05a4305831902fa062c00140598076003c0178183009e06b40b0812702aa01343b98e2d0bda016402d805504d2059c8e381690c16289c2f686370572011202dcd59039a142c0b485fb04d2059a02cc46508ce0112027c03b005e003c733804702ea10b40b38ea90e560f543288168805f00ec33b81270cfe05840188177001e00bc027850b1ab206b2027c03b0cee049c33f8161006205dc007802f00b2013c1ea405985a2002c0e68169013205d2027c03b0cee049c33f8161006205dc2b082111cce445c132804702d217ec0b3402f807619dc093867f02c200c40bb8561009a1dcc38987330ace0434007805509aa15146ba816d0bc6013c0b3839507aa00bc2c784e507660162017c50d005d013e02a816d0bc61514243831111ca18ec27281690a16054a017d11702d100962bf8211005e048c30a802480970074056403b85ae003a00ed0ad003a0f54014c00f05ae083c09381750aea37a43b98dab15d204c40b4401d84c20552007c03b001a003c4928339001e2494304803b001a19dc0278171124200e403d83d3079a03b400e400f80b6013c02380770c16247c0258029122a0cb448184a3007600340b88071124229342fd829f0ee2142c0078ea7122d01de01d800d00ee060c490407780b600a448a804f008e05c46e787730e2600ec0068485011e0b9c018800b1182014403b90db1d6a096c09e80e5025501de02881710a8e013c023803b001a023c22e91af0c72012c285891f21f6096c28c83d501fe011202dc17100760034038892105ce00c400588c1056e0ae403b8561002244bc04e805a80e300ec06c404b8076003433b89250cfe248402687731c5a00c4460817105ce002c01489150bf6471c2859110805300a401d800d00e210ca014c04f008e01c401d800d02e218fc22e8485122e0f6c23690db08e20efc1f681e9010e053c01484cf1bfa02ac00883d50096070c0ef814d001501c601d83c3001900ee01d808d124a01c4209892080e30234492803b00e2056201dc08d124a05c4304808b007617842ef800b00fa245a045c1710a8e152c49080b7123900ee04689250152245401d8003093e02344928609011e05c40458479237e12fc3b384450e26462400b403b922a02344928171012e24842a383b51d4a245c1b791bf008e1d9c89c803a812f02348568924811b3a940b884ad122e06942ef80e1009e011c24c829507b6111c39480d70ec603bc49083ff076638d41888d710652154c046838b11821b0c777917b0ebe424c48a408d82e2245c2ef84ad034a013c0238499052a0f6c22380d712420ffc130831107aa39e42ba891d01f60e42027c08f02e21074028804e81173a9448b40858252214a032c2f912f2158a017c57f04221acc0e98122804b074c0b2401d85ce002a00ccfc702a9005e31c86330023186431180250c5e06dc04280170cea00bc00e82b705720234101847500320f0403291a11db200446db90ba8033186431180250c5e06dc04280170cea00bc00e82b9056e023423a8037053a022c1be8db70eae0064226408b8c5a005c04280250c320ae415b81b70cea18bc311802f003a02341a282890ac2050c620829d1d4a11d409d8203006e022c23b8d59002208fc11b8325041606bc22680690a5a0c4404b850f02c604da04bc28100a2011c1ea80f3057e0eec2f184ab0ddd02361ef83eb08d604f407e829d025a425c04d8151036500be15c81b103fe436c09e80c9025a0a9c6fb8f3d08e200bc0238087001a000c12a849b0b2e04640d283f905ae05b200bc1b70c5e005c6a280de802f06dc01280ad010a0adc15c86190c4618bc00e8261011600dc17f808d01ba005a046c2ff001a023409d8463034d00de14380368117009415c83cf0205021601286190c4618bc0428489036102160128619010a18bc04b80c7019603041bd81550116030c331817e819706dc03340c1818e05546fd82770031025e04280250c3219d404b80c101760552060c1010601025e0aa808b847a11ac06540858c5e186401281b7012e19d4042847121b60e0c2cd85a3011604bc06040858c5e06dc04b8085076e019a097c3e501bd025e0db8025056e0ae430c86230c5e02b40dd82a703fe04bc0aa8dfb109e09dc04b800c825f02b48cb86c308e2089c6788757076e197c6fd8021025e05120ddc2cf02a904b609680c0836f009415b82b900ee18bc21941b5806205da0d8c1bb0532106a0d7c6750f5609f201fcfb5007d031e7da80c6806b3ed401a40f99f6a03e20d6cfb5090102467da809081a73ed406940059f6a0012079cfb501e506ae7da83b083533ed411a41a79f6a10020d2cfb50615068e7da83f283433ed441c41999f6a1e920c4cfb5132d) (ReplayFast.packedGroup 6 0x400282e302ed00160078001002200146a781a0800b0004001803f024e01040b381731b9e1dc437480092382012c00583d502ea024400283c8801300440114007807e000e0008017001e001c009800300120bd408e8215024e01343b987130ac200540b48d950a2a059c00d80bd11c2003200ac00f000e049c02687710dd2000c004817500260bd408e83d506a60fc402a8ce50015002601a8003802e003c0038001024e01343b886e9000605cc00a8017001e0af40038001024e00c414981b505e61bcc0018173009a066c672805500361dc437487730e2617fc0cc8019006e067421c82b30a26002200bc00f1cce00340cf8d4f0005004e00980110075005600582b102e900467338011002a007400b8f4d1d5e033c0378ea51d4212142e8832707110076013890e8023007c001801d17c200440c9401f803a009c0c6401d895a00bc00f86fb0039007e242801f086604cc07b802e803f121401780150192007c85b8029004e0642014c02f030a243a013c621005100564878d751cce009c0a480148053052400740198006000400c4021832e000a00cc19702e9005e4878048802b05040074013800e003a001c001000500160ea803c800705e4002805300c613540018ea502be178c028818907b600ac30086410066010c3b987711c5a38d43a9804f0042111c24c8db3085e0ca41568045024219243a780290a1600e400a82fd008e0a5c1d5400380063a9401581790c02370c3b987130e66014c0318545000a057c009802d0242005c285851f003100b62a28fab0a1a006601681390fd5005e02b8005050e006400b8a2a80af001400c802b060625e40528082802f182c2f68227050e05ec2c286d921ee0c340f181348027001414385ed003200ac0bc86011b861dcc389805300c615142b3801304c60484285860b00ae25e400b821b1e4e018202bc30304ae0492029c05301f1010e01586012076010c0c04053800a3394001c0b105ca000a028ce67009100963738024800f1634003404f83060092025c16b0049011e1dc8024808b0fd40124043854a0092020c25f004900fe8568024807b13fc012403b8b1a02b201cc57d004900ce2a98024802f163413b4015878a0092003c017059e001c1ea80150226009200bc2f7007205bc3049041007646840ad8ef10022005c019403b9bf6001c0008075015d00e601c8fa1000e194c8d08589007601b401582eb12d100ee1ea8065009100e630491bb1b4100ce5f08038802f01e400b8dea800f001c1678040800f090c0128033084a001c06a8f8880673bc417c8025012a0222009c545002500b60008082804f1214051810a804b0004013802501d600b416780b4805b0094075802d0c420582016c027004a03ac016856302c100b60a4865323824494021402781660b540b04025832e058200bc611228a3e8400b906d0cda00cc01380391cde18ac3178589179e000465b8f7919c606a401d89791ab200f40d580d1004a00b403f80e8807b034408f403b8072034c01ac195001d009e7d0819f004d00ce040803a802f184433685890a7a41b47d08027002e0edc7bc81b307ca00f48994017979e18443369145006a287c00b801102121624073853d006617a477b80a720aa1c5460a8cb6806718448a28011006a039c336853d179e03c416380330e29005e29e85ed2192005c1b4813e806b353401a403b810a03344294035807637c40348191031e0b24304808111ba00d201dc0790073194c000802a806f05cc0878174806b15ec007402f9bd6186c23a402d8002046a015c15d003300ac0108677003100ae25681a0805300040c34025806a28ba00cd0ad020e03aa000c00105ce0094176800b1dd6052c01b85cf23823a8402440018002009405d80488003121417682eb05ce00940058e67118e0b5c028800111a6038c0018e090ee61dbc39986851cce231c46980e30006129c238814b21b6017c0c185ed119e006402985470966177c32381b903921f1475084e709d6173c28583fd002e40c40628c50800317b430482cf06263a5c11e800300ae055c46383df021e027c462846b000211e403386770cf200b2012c2ed001d007619b800e8037151c2a2805480330fbc08b400f805e0064025801b008e00ec00c867502c2003c00e8bcf1db235340b483d502760b4c0bb81751cba01140d6401d8036011c1f2803b00321824017800f0cc6068489c83d502ea353416982d1027606140a38177001636d422180bf025a1bc4194833f1c5a02e40b4401b8076006401781a10cea18240348161001a059c1da8497084600e48098ea502da111c66b8d291eee148a00cc02f001a00ec00c801d012a058200cc00f035a00ec0ba803b024e006c0178155034200ac3058169007e058401483d50032084413680250a160e142fd858b02cd00fe02285fb007e059a022c50b0a1a356402a403f81260412015c03b005e0034093800f03420a1400d85ff093219643b886e90ee61c4c0aa801d02c200ac1d983b502ce00fc285804502d2073402a8545087101160498dfd07a900fe6ac8055055e0754381816906a60412015c2850bfe126432c87710dd21dcc716802b02ce00fc2858d5900aa0abc26a8545238e07541ca816902220f5201fc499022a17ec2a28169039a0152015c6590ee61c4c2f6802b007e18ca015c2850cb2)) (q (ReplayFast.packedGroup 1 0x82000c009001e00040ba8001000e049c005828722a20f540018011004a068c0028177001a059c24e8f0b0ee636ac37181d50a3600f40b4400b8016) (ReplayFast.packedGroup 0 0x80110e1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24660 : (runProg 6 (evenMask 217) (s24660,get4 s24660 0) p24660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s24660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4258,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z5380,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2163,(R Z7002 u31 31),Z2163,Z2163⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z202 65),Z4674,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,Z5812,Z1235,Z1235⟩,⟨(R Z2374 u38 38),(R Z7289 u64 64),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R Z3314 u96 96)⟩,⟨⟨(R Z487 u78 78),(R Z4798 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6190 u28 28),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2660,(R Z7782 u31 31),Z2660,Z2660⟩,Z3642⟩,⟨⟨(R Z731 u31 31),Z4977,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u102 Z1968 102),(R Z6618 u111 111),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u117 Z2843 117),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4346 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z5492 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2188,Z7049,Z2188,Z2188⟩,(R u124 Z3090 124)⟩,⟨⟨Z281,(R Z4734 u78 78),Z281,Z281⟩,⟨(R Z1335 u94 94),Z5871,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2411,(R Z7572 u24 24),Z2411,Z2411⟩,Z3376⟩,⟨⟨Z546,(R Z4822 u78 78),Z546,Z546⟩,⟨(R u102 Z1749 102),Z6278,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u124 Z2707 124),(R Z7829 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3732⟩,⟨⟨(R u16 Z771 16),Z5043,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z2003,Z6682,Z2003,Z2003⟩,Z2898,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4418,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u94 94),Z5558,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2240 u111 111),(R Z7123 u28 28),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4754 u78 78),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1485,Z6022,Z1485,Z1485⟩,⟨Z2491,(R (R (R Z7657 u24 24) u31 31) u111 111),Z2491,Z2491⟩,Z3441⟩,⟨⟨Z637,(R Z4869 u78 78),Z637,Z637⟩,⟨Z1808,Z6418,Z1808,Z1808⟩,(R (R u117 (R Z2752 u101 101) 117) u125 125),Z3801⟩,⟨⟨Z888,(R Z5100 u91 91),Z888,Z888⟩,⟨(R Z2056 u38 38),Z6760,(R Z2056 u38 38),(R Z2056 u38 38)⟩,(R u57 Z2928 57),Z4084⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4604,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1175,Z5741,Z1175,Z1175⟩,⟨(R u124 Z2282 124),(R Z7234 u24 24),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3244⟩,⟨⟨(R u65 Z418 65),(R Z4777 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1510 30),Z6114,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2560,(R (R Z7687 u24 24) u64 64),Z2560,Z2560⟩,Z3539⟩,⟨⟨(R u16 Z665 16),(R Z4897 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u4 Z1838 4),(R (R Z6498 u28 28) u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 (R u102 Z2789 102) 117),Z3874⟩,⟨⟨Z950,(R Z5218 u91 91),Z950,Z950⟩,⟨(R u121 Z2117 121),(R Z6906 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2953 57),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4278,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),Z5402,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2173,Z7018,Z2173,Z2173⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z213 65),Z4692,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),Z5841,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u109 (R u102 Z2379 102) 109),(R (R Z7342 u24 24) u64 64),(R u109 (R u102 Z2379 102) 109),(R u109 (R u102 Z2379 102) 109)⟩,Z3335⟩,⟨⟨(R Z492 u78 78),(R (R Z4804 u78 78) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u65 Z1689 65),Z6214,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R (R Z7788 u31 31) u111 111),Z2665,Z2665⟩,Z3651⟩,⟨⟨Z748,Z5010,Z748,Z748⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6634,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R u117 Z2847 117),(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4362 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,(R Z5504 u91 91),Z1103,Z1103⟩,⟨Z2198,Z7064,Z2198,Z2198⟩,(R u124 Z3094 124)⟩,⟨⟨Z304,(R Z4740 u78 78),Z304,Z304⟩,⟨(R Z1339 u94 94),Z5966,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2421,(R Z7599 u31 31),Z2421,Z2421⟩,Z3385⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4850 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1765,(R Z6354 u24 24),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7834 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3758⟩,⟨⟨(R u16 Z780 16),Z5049,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z6698 u64 64),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z2903,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4528,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5573,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2264,(R Z7151 u64 64),Z2264,Z2264⟩,(R Z3205 u125 125)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4761 u78 78),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6038,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2501 u111 111),(R Z7668 u24 24),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3469⟩,⟨⟨(R u109 Z641 109),(R Z4874 u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1816,Z6434,Z1816,Z1816⟩,(R u53 Z2757 53),Z3827⟩,⟨⟨Z899,Z5156,Z899,Z899⟩,⟨Z2061,(R Z6824 u24 24),Z2061,Z2061⟩,(R u121 Z2933 121),Z4100⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4616,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1209,Z5752,Z1209,Z1209⟩,⟨Z2290,(R (R Z7245 u28 28) u111 111),Z2290,Z2290⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u65 Z427 65),(R Z4782 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z6134 u31 31),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2583,(R Z7710 u28 28),Z2583,Z2583⟩,Z3575⟩,⟨⟨(R u30 Z669 30),Z4904,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u68 Z1854 68),(R Z6518 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2809 53),Z3878⟩,⟨⟨(R Z967 u91 91),Z5233,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2125 121),Z6913,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z2974 121) 124),Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4294,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R Z5425 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2177,(R Z7026 u64 64),Z2177,Z2177⟩,(R u121 Z3037 121)⟩,⟨⟨Z249,Z4708,Z249,Z249⟩,⟨(R Z1282 u91 91),Z5848,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2386,(R Z7394 u64 64),Z2386,Z2386⟩,Z3351⟩,⟨⟨Z514,(R (R Z4811 u78 78) u91 91),Z514,Z514⟩,⟨Z1712,(R Z6230 u64 64),Z1712,Z1712⟩,⟨Z2673,Z7806,Z2673,Z2673⟩,Z3707⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z5019,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u102 Z1976 102),(R Z6650 u64 64),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z2881 u24 24) u64 64),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4384,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,Z5540,Z1115,Z1115⟩,⟨Z2215,Z7091,Z2215,Z2215⟩,(R u124 Z3098 124)⟩,⟨⟨Z327,(R Z4745 u78 78),Z327,Z327⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5986 u28 28),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u16 Z2458 16),(R Z7617 u64 64),(R u16 Z2458 16),(R u16 Z2458 16)⟩,Z3415⟩,⟨⟨(R u68 Z580 68),(R Z4858 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1788,Z6378,Z1788,Z1788⟩,⟨(R u53 Z2729 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),Z5056,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6725,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z2907,Z4052⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4552,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1160,Z5583,Z1160,Z1160⟩,⟨(R u124 Z2271 124),(R (R Z7171 u64 64) u111 111),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u68 Z372 68),(R Z4766 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6074,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2505 u80 80) u111 111),(R (R Z7675 u24 24) u111 111),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,Z3475⟩,⟨⟨(R u16 Z653 16),(R Z4885 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u4 Z1825 4),(R (R Z6450 u24 24) u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2781 117),Z3835⟩,⟨⟨Z913,Z5181,Z913,Z913⟩,⟨(R u102 Z2070 102),(R Z6877 u64 64),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u121 Z2938 121),Z4114⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4656,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1221,Z5778,Z1221,Z1221⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R Z7275 u111 111),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,Z3292⟩,⟨⟨Z436,(R Z4788 u78 78),Z436,Z436⟩,⟨(R u30 Z1520 30),Z6150,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2608,(R Z7723 u28 28),Z2608,Z2608⟩,Z3594⟩,⟨⟨(R u16 Z706 16),Z4935,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u68 Z1862 68),(R Z6578 u31 31),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2819 53),Z3883⟩,⟨⟨(R u4 Z973 4),Z5296,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2141,(R Z6929 u111 111),Z2141,Z2141⟩,(R u121 Z2978 121),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4310,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z5469 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2184,(R Z7033 u64 64),Z2184,Z2184⟩,(R u124 Z3085 124)⟩,⟨⟨(R u102 Z258 102),Z4720,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1317,Z5858,Z1317,Z1317⟩,⟨Z2407,(R Z7514 u28 28),Z2407,Z2407⟩,Z3359⟩,⟨⟨Z541,(R Z4817 u78 78),Z541,Z541⟩,⟨(R Z1738 u38 38),Z6262,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u124 Z2700 124),Z7821,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3725⟩,⟨⟨(R u16 Z762 16),Z5028,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1984,Z6666,Z1984,Z1984⟩,Z2892,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4402,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1124 u94 94),Z5547,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2236 u111 111),(R Z7114 u24 24),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u124 Z3102 124)⟩,⟨⟨Z332,(R Z4750 u78 78),Z332,Z332⟩,⟨(R u124 Z1436 124),Z6006,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u16 Z2467 16),(R (R Z7637 u24 24) u28 28),(R u16 Z2467 16),(R u16 Z2467 16)⟩,Z3424⟩,⟨⟨(R u68 Z592 68),(R Z4863 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1799,(R Z6398 u64 64),Z1799,Z1799⟩,⟨(R u117 Z2741 117),(R (R Z7847 u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3787⟩,⟨⟨Z864,Z5074,Z864,Z864⟩,⟨Z2050,Z6743,Z2050,Z2050⟩,Z2911,Z4060⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4584,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1165,Z5721,Z1165,Z1165⟩,⟨(R u124 Z2278 124),(R Z7187 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4770 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1506 30),(R Z6090 u111 111),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7681 u24 24) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨(R u30 Z658 30),(R Z4892 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u4 Z1833 4),(R Z6474 u24 24),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 (R u102 Z2785 102) 117),Z3861⟩,⟨⟨Z928,Z5192,Z928,Z928⟩,⟨Z2083,(R Z6898 u111 111),Z2083,Z2083⟩,(R (R u121 Z2945 121) u125 125),Z4122⟩⟩,⟨⟨⟨Z175,Z4668,Z175,Z175⟩,⟨Z1231,Z5796,Z1231,Z1231⟩,⟨Z2360,Z7283,Z2360,Z2360⟩,Z3298⟩,⟨⟨Z464,(R Z4793 u78 78),Z464,Z464⟩,⟨Z1595,(R Z6166 u64 64),Z1595,Z1595⟩,⟨Z2623,(R (R (R Z7731 u28 28) u64 64) u111 111),Z2623,Z2623⟩,Z3633⟩,⟨⟨(R u16 Z712 16),(R Z4962 u91 91),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u102 Z1963 102),Z6602,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u117 Z2833 117),(R Z3976 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z5334,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2149,(R Z6977 u24 24),Z2149,Z2149⟩,(R u121 Z2982 121),Z4240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1012 68),Z5381,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2164,(R Z7003 u31 31),Z2164,Z2164⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z206 65),Z4676,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z5813,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u109 Z2375 109),(R (R Z7291 u64 64) u111 111),(R u109 Z2375 109),(R u109 Z2375 109)⟩,Z3323⟩,⟨⟨(R Z488 u78 78),(R (R Z4799 u78 78) u91 91),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6202,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2661,(R Z7783 u31 31),Z2661,Z2661⟩,Z3644⟩,⟨⟨Z742,Z5003,Z742,Z742⟩,⟨(R u102 Z1969 102),Z6622,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u117 Z2844 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4350 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,(R Z5493 u91 91),Z1070,Z1070⟩,⟨Z2189,(R Z7050 u111 111),Z2189,Z2189⟩,(R u124 Z3091 124)⟩,⟨⟨Z301,(R Z4735 u78 78),Z301,Z301⟩,⟨(R Z1336 u94 94),Z5954,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2418,(R Z7576 u24 24),Z2418,Z2418⟩,Z3380⟩,⟨⟨(R u4 Z548 4),(R Z4824 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u102 Z1750 102),(R Z6282 u111 111),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2709 124),(R (R Z7831 u64 64) u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3749⟩,⟨⟨(R u32 (R u16 Z774 16) 32),Z5045,(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z2009,(R Z6686 u64 64),Z2009,Z2009⟩,Z2899,(R Z4036 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4420,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,Z5567,Z1129,Z1129⟩,⟨(R Z2241 u111 111),(R Z7124 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z341 4),(R Z4757 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1487,(R Z6026 u64 64),Z1487,Z1487⟩,⟨Z2492,(R (R (R Z7659 u24 24) u31 31) u64 64),Z2492,Z2492⟩,Z3443⟩,⟨⟨(R u109 Z638 109),(R Z4870 u78 78),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1813,Z6422,Z1813,Z1813⟩,Z2753,Z3806⟩,⟨⟨Z892,Z5105,Z892,Z892⟩,⟨(R u102 Z2058 102),(R (R Z6818 u24 24) u28 28),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z2929 57),Z4088⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4606,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,Z5745,Z1177,Z1177⟩,⟨(R u124 Z2284 124),(R (R Z7235 u24 24) u111 111),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3246⟩,⟨⟨(R u65 Z421 65),(R Z4778 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),Z6118,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2576,(R (R Z7699 u28 28) u31 31),Z2576,Z2576⟩,Z3540⟩,⟨⟨(R u30 (R u16 Z666 16) 30),(R Z4899 u78 78),(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,⟨(R u68 Z1848 68),(R Z6502 u28 28),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2806,Z3875⟩,⟨⟨Z956,Z5225,Z956,Z956⟩,⟨(R u121 Z2119 121),(R Z6908 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2954 57),Z4150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5407,Z1023,Z1023⟩,⟨Z2174,(R Z7019 u111 111),Z2174,Z2174⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z218 65),Z4696,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),Z5842,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2380 109),(R (R Z7367 u31 31) u111 111),(R u109 Z2380 109),(R u109 Z2380 109)⟩,Z3337⟩,⟨⟨Z493,(R (R Z4806 u78 78) u91 91),Z493,Z493⟩,⟨(R u65 Z1694 65),Z6218,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R (R (R Z7795 u31 31) u64 64) u111 111),Z2666,Z2666⟩,Z3684⟩,⟨⟨(R Z752 u80 80),Z5011,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6638,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u117 Z2848 117),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4368 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R Z5505 u91 91),Z1105,Z1105⟩,⟨Z2207,(R Z7067 u64 64),Z2207,Z2207⟩,(R u124 Z3095 124)⟩,⟨⟨Z316,(R Z4741 u78 78),Z316,Z316⟩,⟨(R Z1340 u94 94),Z5974,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2423 u45 45),(R (R Z7604 u31 31) u64 64),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3386⟩,⟨⟨(R u4 Z561 4),(R Z4854 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1770,(R Z6358 u28 28),Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R Z7836 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),Z5050,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2026 u101 101),(R Z6702 u111 111),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2904,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4538,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5575,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2266 u60 60),(R Z7157 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R u68 Z361 68),(R Z4762 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6046,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z7671 u24 24),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩,Z3470⟩,⟨⟨(R u109 Z644 109),(R Z4875 u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1817,(R Z6438 u111 111),Z1817,Z1817⟩,(R u53 Z2758 53),Z3828⟩,⟨⟨Z901,Z5172,Z901,Z901⟩,⟨Z2064,(R (R Z6826 u24 24) u111 111),Z2064,Z2064⟩,(R u121 Z2934 121),Z4102⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4620,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1211,Z5754,Z1211,Z1211⟩,⟨(R u109 Z2328 109),(R (R Z7262 u31 31) u111 111),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u65 Z428 65),(R Z4783 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6138,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2585,(R (R Z7711 u28 28) u64 64),Z2585,Z2585⟩,Z3577⟩,⟨⟨Z670,Z4914,Z670,Z670⟩,⟨(R u68 Z1857 68),(R Z6526 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2810 53),Z3880⟩,⟨⟨(R Z968 u91 91),Z5234,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6914 u111 111),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u124 (R u121 Z2975 121) 124),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R Z5427 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2178,(R Z7028 u111 111),Z2178,Z2178⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z250 u38 38),Z4714,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1288,Z5849,Z1288,Z1288⟩,⟨(R u102 Z2388 102),(R (R Z7396 u64 64) u111 111),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3352⟩,⟨⟨Z515,(R (R Z4812 u78 78) u91 91),Z515,Z515⟩,⟨Z1720,Z6238,Z1720,Z1720⟩,⟨Z2678,(R (R Z7816 u64 64) u111 111),Z2678,Z2678⟩,Z3710⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z5022,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1977,Z6654,Z1977,Z1977⟩,(R (R Z2883 u24 24) u64 64),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4388,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,Z5541,Z1118,Z1118⟩,⟨Z2219,(R (R Z7107 u24 24) u28 28),Z2219,Z2219⟩,(R u124 Z3099 124)⟩,⟨⟨Z328,(R Z4746 u78 78),Z328,Z328⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5994 u31 31),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2459,(R Z7624 u111 111),Z2459,Z2459⟩,Z3417⟩,⟨⟨(R u68 Z581 68),(R Z4859 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1789,Z6382,Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R Z7842 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),Z5059,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z6732,Z2030,Z2030⟩,Z2908,Z4054⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4566,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1161,Z5586,Z1161,Z1161⟩,⟨Z2273,(R Z7176 u24 24),Z2273,Z2273⟩,Z3211⟩,⟨⟨(R u68 Z373 68),(R Z4767 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6078,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R Z2506 u80 80),(R (R Z7677 u24 24) u64 64),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3488⟩,⟨⟨(R u16 Z654 16),(R Z4887 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u4 Z1827 4),(R Z6462 u24 24),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 (R u102 Z2782 102) 117),Z3837⟩,⟨⟨Z914,Z5182,Z914,Z914⟩,⟨(R u102 Z2071 102),(R (R Z6882 u64 64) u111 111),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u121 Z2942 121),Z4116⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4658,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1224,Z5782,Z1224,Z1224⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z7279,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3293⟩,⟨⟨Z440,(R Z4789 u78 78),Z440,Z440⟩,⟨(R u30 Z1525 30),Z6154,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2609,(R (R Z7727 u28 28) u111 111),Z2609,Z2609⟩,Z3601⟩,⟨⟨(R u16 Z707 16),Z4945,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u68 Z1863 68),(R Z6582 u31 31),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2820 53),Z3884⟩,⟨⟨(R u4 Z980 4),Z5297,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2143,(R Z6931 u64 64),Z2143,Z2143⟩,(R u121 Z2979 121),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4314 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R Z5472 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2185,(R (R Z7035 u64 64) u111 111),Z2185,Z2185⟩,(R u124 Z3086 124)⟩,⟨⟨(R u102 Z264 102),Z4730,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1328,Z5862,Z1328,Z1328⟩,⟨Z2408,(R (R Z7521 u28 28) u64 64),Z2408,Z2408⟩,Z3372⟩,⟨⟨(R Z543 u91 91),(R Z4819 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u102 Z1743 102),Z6266,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u124 Z2701 124),(R Z7822 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3726⟩,⟨⟨(R u32 (R u16 Z764 16) 32),Z5038,(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1986,(R Z6670 u64 64),Z1986,Z1986⟩,Z2893,(R Z4028 u78 78)⟩⟩,⟨⟨⟨Z88,Z4408,Z88,Z88⟩,⟨Z1125,Z5550,Z1125,Z1125⟩,⟨(R Z2237 u111 111),(R (R Z7115 u24 24) u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3103 124)⟩,⟨⟨Z333,(R Z4751 u78 78),Z333,Z333⟩,⟨(R (R Z1441 u91 91) u96 96),Z6010,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u16 Z2469 16),(R (R Z7641 u24 24) u28 28),(R u16 Z2469 16),(R u16 Z2469 16)⟩,Z3425⟩,⟨⟨Z599,(R Z4864 u78 78),Z599,Z599⟩,⟨Z1802,(R Z6402 u24 24),Z1802,Z1802⟩,⟨(R u117 Z2742 117),(R (R Z7850 u64 64) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3789⟩,⟨⟨Z882,Z5081,Z882,Z882⟩,⟨(R Z2052 u38 38),Z6744,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z2914 57),(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4586,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1166,Z5724,Z1166,Z1166⟩,⟨Z2279,Z7211,Z2279,Z2279⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4773 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1507 30),Z6094,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7682 u24 24) u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩,⟨⟨(R u30 Z660 30),(R Z4893 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u4 Z1834 4),(R Z6478 u24 24),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2786 117),Z3866⟩,⟨⟨Z935,Z5194,Z935,Z935⟩,⟨(R u57 Z2086 57),Z6901,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2946,Z4126⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4669,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1232 u96 96),Z5798,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2361,(R Z7284 u111 111),Z2361,Z2361⟩,(R u124 Z3301 124)⟩,⟨⟨Z466,(R Z4794 u78 78),Z466,Z466⟩,⟨Z1599,Z6170,Z1599,Z1599⟩,⟨Z2634,(R (R Z7732 u28 28) u64 64),Z2634,Z2634⟩,Z3635⟩,⟨⟨(R u16 Z714 16),(R Z4964 u91 91),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u102 Z1964 102),Z6606,(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u117 Z2834 117),(R Z3977 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z5336,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2151,(R (R Z6979 u24 24) u111 111),Z2151,Z2151⟩,Z2999,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4272,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1013 68),Z5399,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2166,(R (R Z7006 u31 31) u111 111),Z2166,Z2166⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z207 65),Z4686,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),Z5816,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u109 (R u102 Z2376 102) 109),(R Z7339 u24 24),(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,Z3331⟩,⟨⟨Z490,(R (R Z4802 u78 78) u91 91),Z490,Z490⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨Z2662,(R (R Z7784 u31 31) u111 111),Z2662,Z2662⟩,Z3645⟩,⟨⟨Z743,Z5005,Z743,Z743⟩,⟨(R u102 Z1970 102),(R Z6626 u64 64),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u117 Z2845 117),(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4354 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5498 u91 91),Z1076,Z1076⟩,⟨Z2194,(R Z7056 u24 24),Z2194,Z2194⟩,(R u124 Z3092 124)⟩,⟨⟨Z302,(R (R Z4736 u78 78) u91 91),Z302,Z302⟩,⟨(R Z1337 u94 94),Z5958,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2419,(R (R Z7577 u24 24) u64 64),Z2419,Z2419⟩,Z3382⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4825 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u102 Z1755 102),Z6286,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u124 Z2710 124),(R Z7832 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3754⟩,⟨⟨(R u32 (R u16 Z777 16) 32),Z5046,(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z2010,(R Z6690 u111 111),Z2010,Z2010⟩,Z2900,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4517,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5568,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2242,(R Z7126 u28 28),Z2242,Z2242⟩,Z3158⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4758 u78 78),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨Z2494,(R Z7661 u24 24),Z2494,Z2494⟩,Z3445⟩,⟨⟨Z639,(R Z4871 u78 78),Z639,Z639⟩,⟨Z1814,Z6426,Z1814,Z1814⟩,(R u53 Z2754 53),Z3823⟩,⟨⟨Z895,Z5113,Z895,Z895⟩,⟨(R u102 Z2059 102),(R Z6822 u24 24),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z2930 121),Z4094⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4608,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,Z5748,Z1178,Z1178⟩,⟨(R u124 Z2285 124),(R (R Z7237 u24 24) u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u65 Z422 65),(R Z4779 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z6122 u24 24),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2581,(R Z7707 u28 28),Z2581,Z2581⟩,Z3543⟩,⟨⟨(R u16 Z667 16),(R Z4900 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u68 Z1851 68),(R Z6506 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2807 53),Z3876⟩,⟨⟨(R Z964 u91 91),Z5229,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6910,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2956 57),Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4290,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5413,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2175,(R Z7021 u64 64),Z2175,Z2175⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z225 u101 101),Z4702,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R u121 Z1279 121),Z5845,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 (R u102 Z2382 102) 109),(R (R Z7369 u31 31) u64 64),(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,Z3339⟩,⟨⟨Z503,(R (R Z4808 u78 78) u91 91),Z503,Z503⟩,⟨(R u65 Z1700 65),(R Z6222 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z7797,Z2667,Z2667⟩,Z3691⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z5014,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z6642 u111 111),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,Z2859,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4380,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1108,(R Z5508 u91 91),Z1108,Z1108⟩,⟨Z2210,(R Z7084 u28 28),Z2210,Z2210⟩,(R u124 Z3096 124)⟩,⟨⟨Z322,(R Z4742 u78 78),Z322,Z322⟩,⟨Z1355,Z5978,Z1355,Z1355⟩,⟨Z2454,(R Z7611 u64 64),Z2454,Z2454⟩,Z3412⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4855 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1782,Z6370,Z1782,Z1782⟩,⟨(R u53 Z2724 53),(R Z7837 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3762⟩,⟨⟨(R u65 Z840 65),Z5052,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z6706 u64 64) u111 111),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,Z2905,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4540,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1155 u31 31),Z5579,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2267 u60 60),(R Z7162 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R u68 Z366 68),(R Z4763 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6050,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2503 u80 80) u111 111),(R (R Z7672 u24 24) u64 64),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩,Z3471⟩,⟨⟨(R u109 Z645 109),(R Z4883 u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,(R u53 Z2762 53),Z3829⟩,⟨⟨Z908,Z5176,Z908,Z908⟩,⟨(R u102 Z2067 102),(R (R Z6828 u24 24) u64 64),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z2936 121),Z4106⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4652,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1212,Z5772,Z1212,Z1212⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R Z7264 u31 31) u64 64),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u65 Z430 65),(R (R Z4784 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z6142,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2602,(R (R Z7720 u28 28) u111 111),Z2602,Z2602⟩,Z3591⟩,⟨⟨(R u30 Z671 30),Z4919,(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u68 Z1859 68),(R (R Z6530 u28 28) u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2817 53),Z3881⟩,⟨⟨(R Z969 u91 91),Z5266,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6916 u64 64),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u124 (R u121 Z2976 121) 124),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4298,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R Z5460 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2180,(R Z7030 u64 64),Z2180,Z2180⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z251 u38 38),Z4716,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u30 Z1305 30),Z5852,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u102 Z2391 102),(R Z7500 u64 64),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3353⟩,⟨⟨Z518,(R Z4815 u78 78),Z518,Z518⟩,⟨(R Z1734 u38 38),Z6242,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u124 Z2694 124),Z7819,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3719⟩,⟨⟨(R Z757 u111 111),Z5025,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1981,Z6658,Z1981,Z1981⟩,(R (R Z2884 u24 24) u64 64),(R Z4022 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4394,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1121,Z5542,Z1121,Z1121⟩,⟨Z2224,(R Z7111 u24 24),Z2224,Z2224⟩,(R u124 Z3100 124)⟩,⟨⟨Z329,(R Z4747 u78 78),Z329,Z329⟩,⟨(R Z1367 u31 31),Z5998,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u16 Z2461 16),(R (R Z7631 u64 64) u111 111),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3420⟩,⟨⟨(R u68 Z586 68),(R Z4861 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1790,Z6386,Z1790,Z1790⟩,⟨(R u117 Z2737 117),(R Z7843 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3784⟩,⟨⟨(R u65 Z854 65),Z5063,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2038,Z6734,Z2038,Z2038⟩,Z2909,Z4056⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4576,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,Z5716,Z1163,Z1163⟩,⟨(R u124 Z2274 124),(R Z7179 u31 31),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z379 68),(R Z4768 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z6082,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7678 u24 24),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3489⟩,⟨⟨(R u30 (R u16 Z655 16) 30),(R Z4888 u78 78),(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,⟨(R u4 Z1828 4),(R Z6466 u24 24),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2783 117),Z3839⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨(R u102 Z2072 102),Z6884,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u121 Z2943 121),Z4118⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4660,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1229 u96 96),Z5785,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R Z7280 u111 111),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,(R u124 Z3295 124)⟩,⟨⟨Z461,(R Z4790 u78 78),Z461,Z461⟩,⟨Z1593,(R Z6158 u111 111),Z1593,Z1593⟩,⟨Z2610,(R Z7728 u28 28),Z2610,Z2610⟩,Z3613⟩,⟨⟨(R u16 Z709 16),Z4948,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u68 Z1864 68),(R Z6594 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2821 53),Z3885⟩,⟨⟨(R u4 Z986 4),Z5302,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2145,Z6964,Z2145,Z2145⟩,(R u121 Z2980 121),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4330 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z5477 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2186,(R Z7042 u28 28),Z2186,Z2186⟩,(R u124 Z3087 124)⟩,⟨⟨(R u102 Z270 102),Z4732,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1329,Z5865,Z1329,Z1329⟩,⟨Z2409,(R (R Z7567 u24 24) u28 28),Z2409,Z2409⟩,Z3373⟩,⟨⟨(R Z544 u91 91),(R Z4820 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u102 Z1744 102),Z6270,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u124 Z2703 124),(R Z7824 u111 111),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3727⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z5040,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1992,Z6674,Z1992,Z1992⟩,Z2894,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4414,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u94 94),Z5555,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2238 u111 111),(R (R Z7117 u24 24) u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u124 Z3104 124)⟩,⟨⟨Z334,(R Z4752 u78 78),Z334,Z334⟩,⟨Z1447,Z6014,Z1447,Z1447⟩,⟨(R u16 Z2472 16),(R (R (R Z7642 u24 24) u28 28) u64 64),(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3427⟩,⟨⟨Z620,(R Z4866 u78 78),Z620,Z620⟩,⟨Z1803,(R Z6406 u28 28),Z1803,Z1803⟩,(R u117 Z2745 117),Z3791⟩,⟨⟨Z885,Z5086,Z885,Z885⟩,⟨(R Z2053 u38 38),(R Z6745 u111 111),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z2917 57),(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4588,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1169,Z5734,Z1169,Z1169⟩,⟨(R u124 Z2280 124),Z7220,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u1 Z398 1),(R Z4774 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1508 30),Z6102,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7684 u24 24) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3505⟩,⟨⟨(R u16 Z663 16),(R Z4894 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u4 Z1836 4),(R Z6486 u24 24),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 (R u102 Z2787 102) 117),Z3868⟩,⟨⟨Z940,Z5198,Z940,Z940⟩,⟨(R u121 Z2112 121),Z6904,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2951 57),(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4670,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1233 u96 96),Z5800,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2364,(R Z7287 u111 111),Z2364,Z2364⟩,(R u124 Z3302 124)⟩,⟨⟨Z476,(R Z4795 u78 78),Z476,Z476⟩,⟨(R (R Z1600 u91 91) u96 96),Z6178,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2635,(R Z7776 u31 31),Z2635,Z2635⟩,Z3639⟩,⟨⟨Z716,Z4972,Z716,Z716⟩,⟨(R u102 Z1965 102),Z6610,(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u117 Z2835 117),(R Z3978 u78 78)⟩,⟨⟨(R u68 Z1006 68),Z5338,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2154,(R (R Z6981 u24 24) u64 64),Z2154,Z2154⟩,(R u57 Z3010 57),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4274,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5401,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2169,(R (R Z7008 u31 31) u64 64),Z2169,Z2169⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z212 65),Z4690,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),Z5838,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2377 109),(R (R Z7340 u24 24) u111 111),(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3333⟩,⟨⟨(R Z491 u78 78),(R (R Z4803 u78 78) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z7787 u31 31),Z2663,Z2663⟩,Z3647⟩,⟨⟨Z745,Z5008,Z745,Z745⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6630,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R u117 Z2846 117),(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4356 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1093 30),(R Z5499 u91 91),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2196,(R Z7059 u31 31),Z2196,Z2196⟩,(R u124 Z3093 124)⟩,⟨⟨Z303,(R Z4737 u78 78),Z303,Z303⟩,⟨Z1338,Z5962,Z1338,Z1338⟩,⟨Z2420,(R (R Z7585 u28 28) u111 111),Z2420,Z2420⟩,Z3384⟩,⟨⟨(R u4 Z555 4),(R Z4849 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1762,Z6350,Z1762,Z1762⟩,⟨Z2715,Z7833,Z2715,Z2715⟩,Z3756⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z5047,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R (R Z2024 u101 101) u111 111),Z6694,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z2902,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4520,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5570,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2243,(R (R Z7144 u31 31) u64 64),Z2243,Z2243⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4759 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6034,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2497,(R (R Z7666 u24 24) u64 64),Z2497,Z2497⟩,Z3465⟩,⟨⟨(R u109 Z640 109),(R Z4872 u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1815,Z6430,Z1815,Z1815⟩,(R u53 Z2755 53),Z3826⟩,⟨⟨Z897,Z5150,Z897,Z897⟩,⟨(R u102 Z2060 102),(R Z6823 u24 24),(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u121 Z2932 121),Z4096⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4614,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,Z5749,Z1181,Z1181⟩,⟨(R u124 Z2287 124),(R Z7244 u28 28),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4780 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z6126 u28 28),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2582,(R Z7708 u28 28),Z2582,Z2582⟩,Z3574⟩,⟨⟨(R u30 (R u16 Z668 16) 30),(R Z4903 u78 78),(R u30 (R u16 Z668 16) 30),(R u30 (R u16 Z668 16) 30)⟩,⟨(R u68 Z1853 68),(R Z6510 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2808 53),Z3877⟩,⟨⟨Z966,Z5231,Z966,Z966⟩,⟨(R u121 Z2123 121),Z6912,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R u121 Z2973 121) 124),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z5417,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2176,Z7023,Z2176,Z2176⟩,(R u121 Z3036 121)⟩,⟨⟨Z228,Z4706,Z228,Z228⟩,⟨(R u121 Z1280 121),Z5846,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u102 Z2385 102),(R Z7382 u64 64),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3341⟩,⟨⟨Z512,(R (R Z4809 u78 78) u91 91),Z512,Z512⟩,⟨(R Z1706 u101 101),Z6226,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2672,Z7801,Z2672,Z2672⟩,Z3696⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z5017,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6646,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R Z2880 u64 64),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4382,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z5538,Z1114,Z1114⟩,⟨Z2212,Z7087,Z2212,Z2212⟩,(R u124 Z3097 124)⟩,⟨⟨Z323,(R Z4744 u78 78),Z323,Z323⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5982 u24 24),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2455,(R Z7615 u111 111),Z2455,Z2455⟩,Z3413⟩,⟨⟨(R u68 Z574 68),(R Z4857 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1787,Z6374,Z1787,Z1787⟩,⟨(R u53 Z2725 53),(R Z7839 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3763⟩,⟨⟨(R u65 Z843 65),Z5053,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2028 u111 111),(R Z6710 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z2906,Z4050⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4546,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,Z5582,Z1157,Z1157⟩,⟨(R Z2268 u60 60),(R Z7169 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u68 Z367 68),(R Z4764 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1499 u125 125),Z6070,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z7673 u24 24),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3472⟩,⟨⟨(R Z646 u78 78),(R Z4884 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u4 Z1822 4),(R Z6446 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2780 117),Z3830⟩,⟨⟨Z911,Z5177,Z911,Z911⟩,⟨(R u102 Z2068 102),(R Z6873 u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z2937 121),Z4108⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4654,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1218,Z5773,Z1218,Z1218⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7274,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u65 Z431 65),(R Z4785 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1519 30),Z6146,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2607,(R (R Z7722 u28 28) u64 64),Z2607,Z2607⟩,Z3593⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨(R u68 Z1860 68),(R Z6570 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2818 53),Z3882⟩,⟨⟨Z970,Z5276,Z970,Z970⟩,⟨Z2136,(R Z6923 u31 31),Z2136,Z2136⟩,(R u121 Z2977 121),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R Z5462 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2183,(R Z7031 u111 111),Z2183,Z2183⟩,(R u124 Z3084 124)⟩,⟨⟨(R Z254 u38 38),Z4718,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1316,Z5856,Z1316,Z1316⟩,⟨Z2406,(R (R Z7511 u24 24) u64 64),Z2406,Z2406⟩,Z3355⟩,⟨⟨(R Z540 u91 91),(R Z4816 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1735 u38 38),(R Z6246 u24 24),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u124 Z2697 124),(R Z7820 u111 111),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3722⟩,⟨⟨(R u32 (R u16 Z761 16) 32),Z5027,(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨Z1982,(R Z6662 u111 111),Z1982,Z1982⟩,(R (R Z2885 u24 24) u64 64),(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4396,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1123 u94 94),Z5545,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2225,(R Z7112 u24 24),Z2225,Z2225⟩,(R u124 Z3101 124)⟩,⟨⟨Z330,(R Z4749 u78 78),Z330,Z330⟩,⟨(R u124 Z1435 124),Z6002,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u16 Z2463 16),(R (R (R Z7634 u24 24) u28 28) u31 31),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3422⟩,⟨⟨(R u68 Z587 68),(R Z4862 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1797,Z6394,Z1797,Z1797⟩,⟨(R u117 Z2738 117),(R Z7845 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3786⟩,⟨⟨Z859,Z5071,Z859,Z859⟩,⟨Z2047,(R Z6736 u24 24),Z2047,Z2047⟩,Z2910,Z4058⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4582,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1164,Z5718,Z1164,Z1164⟩,⟨(R u124 Z2276 124),(R Z7185 u111 111),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z387,(R (R Z4769 u78 78) u91 91),Z387,Z387⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6086,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7679 u24 24) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3491⟩,⟨⟨(R u16 Z656 16),(R Z4889 u78 78),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u4 Z1831 4),(R Z6470 u24 24),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2784 117),Z3854⟩,⟨⟨Z922,Z5188,Z922,Z922⟩,⟨Z2081,(R Z6889 u24 24),Z2081,Z2081⟩,(R u121 Z2944 121),Z4120⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4666,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1230 u96 96),Z5788,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2348,(R Z7282 u64 64),Z2348,Z2348⟩,(R u124 Z3296 124)⟩,⟨⟨Z462,(R Z4792 u78 78),Z462,Z462⟩,⟨Z1594,Z6162,Z1594,Z1594⟩,⟨Z2611,(R (R Z7729 u28 28) u64 64),Z2611,Z2611⟩,Z3632⟩,⟨⟨(R u16 Z710 16),Z4950,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u102 Z1961 102),(R (R Z6598 u31 31) u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u53 Z2822 53),(R Z3974 u78 78)⟩,⟨⟨(R u68 Z999 68),Z5312,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2147,(R (R Z6973 u24 24) u31 31),Z2147,Z2147⟩,(R u121 Z2981 121),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4336 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z5490 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2187,Z7048,Z2187,Z2187⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z275 u78 78),(R Z4733 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1330,Z5868,Z1330,Z1330⟩,⟨Z2410,(R (R Z7569 u24 24) u31 31),Z2410,Z2410⟩,Z3375⟩,⟨⟨(R Z545 u91 91),(R Z4821 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1746,Z6274,Z1746,Z1746⟩,⟨(R u124 Z2706 124),(R Z7827 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3729⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z5042,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1995,(R Z6678 u111 111),Z1995,Z1995⟩,Z2895,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4416,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u94 94),Z5557,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,(R Z7120 u28 28),Z2239,Z2239⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4753 u78 78) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1473 u31 31),(R Z6018 u111 111),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2475 u64 64),(R (R Z7656 u24 24) u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3430⟩,⟨⟨(R Z621 u45 45),(R Z4867 u78 78),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1805,(R Z6414 u31 31),Z1805,Z1805⟩,(R u117 Z2748 117),Z3792⟩,⟨⟨Z887,Z5087,Z887,Z887⟩,⟨Z2055,(R Z6752 u24 24),Z2055,Z2055⟩,(R u57 Z2920 57),Z4080⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4596,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z5736,Z1172,Z1172⟩,⟨Z2281,(R (R Z7229 u24 24) u31 31),Z2281,Z2281⟩,Z3242⟩,⟨⟨(R u65 Z415 65),(R Z4775 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1509 30),Z6106,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7686 u24 24) u64 64) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3536⟩,⟨⟨(R u30 (R u16 Z664 16) 30),(R Z4896 u78 78),(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,⟨(R u4 Z1837 4),(R (R Z6490 u24 24) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2788 117),Z3873⟩,⟨⟨Z947,Z5202,Z947,Z947⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6905 u24 24),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u57 Z2952 57),Z4134⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4672,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1234 u96 96),Z5807,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2367,Z7288,Z2367,Z2367⟩,(R u124 Z3307 124)⟩,⟨⟨Z482,(R Z4797 u78 78),Z482,Z482⟩,⟨(R (R Z1601 u91 91) u96 96),Z6182,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2639,(R (R Z7779 u31 31) u111 111),Z2639,Z2639⟩,Z3641⟩,⟨⟨Z723,Z4975,Z723,Z723⟩,⟨(R u102 Z1966 102),Z6614,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u117 Z2836 117),(R Z3980 u78 78)⟩,⟨⟨(R u68 Z1008 68),Z5375,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2157,(R (R Z6989 u28 28) u111 111),Z2157,Z2157⟩,(R u57 Z3011 57),(R Z4254 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24660 ok24660)
