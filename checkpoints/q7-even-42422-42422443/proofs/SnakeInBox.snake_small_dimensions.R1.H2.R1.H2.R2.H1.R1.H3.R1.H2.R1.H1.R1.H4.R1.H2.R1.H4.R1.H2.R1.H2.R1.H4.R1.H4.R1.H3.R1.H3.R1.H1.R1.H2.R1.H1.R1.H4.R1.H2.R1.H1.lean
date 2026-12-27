import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29320 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309863) (lf 7231871364596804927524) (lf 155653)) (node (lf 7046832169) (lf 1135020364721520718) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 9298194940028278063156) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394310) (lf 1022407285298987028) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646761) (lf 3514795) (lf 8560226106682844512324) (lf 1646761)) (node (lf 96218744414351) (lf 1144040758115811430) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 1026922976333430842) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389500973) (lf 15235072038) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 927836090298646572) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 1144008871808499756) (lf 34638441930803) (lf 34638441930803)) (node (lf 135804116066455) (lf 9298122896727891165262) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 87970325725196) (lf 2007267) (lf 2007267))) (node (node (lf 14966841505) (lf 113258757996598) (lf 14966841505) (lf 14966841505)) (node (lf 17114325167) (lf 1135002771931217966) (lf 17114325167) (lf 17114325167)) (node (lf 69825364418639) (lf 9298276023513268551766) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531562716496056) (lf 8560036929110215540756) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1204363) (lf 3522869) (lf 114360215797796) (lf 1204363)) (node (lf 3959808043) (lf 138546787287045) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 1144026463994478646) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608659657) (lf 1022408384944848918) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918813498284261508) (lf 3539307) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 8855220876281263800364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 1144016568389943354) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210991) (lf 124808529051708) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825475609) (lf 810743599364210734) (lf 3825475609) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 9371981911925203976236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 9372081009808703979598) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131109) (lf 8560172032700990390284) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 138547391594550) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 927840484519755828) (lf 13624729795) (lf 13624729795)) (node (lf 6510338081) (lf 1117024657037197402) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 8560181044298291658772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7231952435987167510576) (lf 1105927)) (node (lf 33538124849165) (lf 125353251864666) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697804) (lf 1117010363385823286) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909421) (lf 16845586458) (lf 909421) (lf 909421))) (node (node (lf 2214731789) (lf 3408249) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1080958476085542956) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 112156226519116) (lf 6107619411) (lf 6107619411)) (node (lf 16040714415) (lf 1022439174492110918) (lf 16040714415) (lf 16040714415))) (node (node (lf 12550627475) (lf 1080959577006932014) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 1135002771930923054) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107586587) (lf 1035951066443415636) (lf 6107586587) (lf 6107586587)) (node (lf 8523817079) (lf 91268994875406) (lf 8523817079) (lf 8523817079))) (node (node (lf 8338730055520019054755) (lf 1026922978682372154) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 918833286070501428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 9298194966416557129828) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3547567) (lf 104463671476246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3424599) (lf 114361557975096) (lf 598057)) (node (lf 1433647) (lf 1135030260326170720) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 1144046255204073526) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958059) (lf 124805576097828) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 8412634126500250615852) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587159) (lf 9298185946023162839116) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919390896) (lf 15571116136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4093911053) (lf 1026919680013271092) (lf 4093911053) (lf 4093911053)) (node (lf 8389107757) (lf 8265069182209072152622) (lf 8389107757) (lf 8389107757)) (node (lf 794701) (lf 1144046255204073556) (lf 794701) (lf 794701)) (node (lf 1144050661371723990) (lf 7674539170375017906196) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 88858040197222780681601030) (lf 1035940073407561804) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 9150548929844295155764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705543946405) (lf 1022405085738827788) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195157) (lf 114359544709146) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3457325) (lf 6789194542823244169252) (lf 286731)) (node (lf 12416524455) (lf 117653516222471) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 9372080995515052818484) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 124804502355988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3457381) (lf 8560226107782356140102) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 1135043454465704056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 1135009369000935482) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 15235153968) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044238889312262) (lf 1008900883591462956) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 1026915279752085548) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1080977167783510094) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 90169349013516) (lf 2023651) (lf 2023651))) (node (node (lf 12819062927) (lf 117656804573238) (lf 12819062927) (lf 12819062927)) (node (lf 12416589985) (lf 9371954891426951331886) (lf 12416589985) (lf 12416589985)) (node (lf 15101321431) (lf 1035951066443415642) (lf 15101321431) (lf 15101321431)) (node (lf 1040507) (lf 96766955749396) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3522871) (lf 101166210285606) (lf 1597587)) (node (lf 12550774955) (lf 139646903238740) (lf 12550774955) (lf 12550774955)) (node (lf 5436448837) (lf 1080977167783411766) (lf 5436448837) (lf 5436448837)) (node (lf 136904835915977) (lf 1022435872735952918) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 810742496564248620) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 9371972912422530613306) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523735119) (lf 127558583386172) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509721) (lf 1035945568885194836) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389566549) (lf 118756651761676) (lf 8389566549) (lf 8389566549))) (node (node (lf 1319057) (lf 139647037456438) (lf 1319057) (lf 1319057)) (node (lf 55531042086981) (lf 1116991671687888948) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 1144050653250650202) (lf 6510288977) (lf 6510288977)) (node (lf 115457101795695841518534718) (lf 8560289130689348747284) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 581639) (lf 3342661) (lf 11811651632) (lf 581639)) (node (lf 97318390292645) (lf 136348368306266) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 125351037190198) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 124805307662368) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3539321) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 7600896322462261133356) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1144026463994544204) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 1022439175163199568) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214813709) (lf 1135002772669693998) (lf 2214813709) (lf 2214813709)) (node (lf 1126004372998078618) (lf 8412553062806469427246) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389402715) (lf 1144037459110920276) (lf 8389402715) (lf 8389402715)) (node (lf 8523800679) (lf 9529950222) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274378863047984037892) (lf 1116994971095728186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497987) (lf 927840484922605620) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876195) (lf 9298276031209849946212) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 7674566195271317061658) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3227993) (lf 13153894460) (lf 1253511)) (node (lf 25841409253391) (lf 1035953267547095140) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 918836584202731578) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056363) (lf 936838889090973732) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 8925921287) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 927836087278747692) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 9372062994310682837068) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 7231790286609372577804) (lf 958563) (lf 958563))) (node (node (lf 172045) (lf 1035926879402246196) (lf 172045) (lf 172045)) (node (lf 69823216705583) (lf 95663552102446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1024085) (lf 1008923970718351446) (lf 1024085) (lf 1024085)) (node (lf 13872496543863466164280) (lf 6493974571253223391252) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8486285992611741450374) (lf 1135019265344110668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 1035926877187555380) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 9396051980) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211543) (lf 91270202834976) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 7231952429390097743908) (lf 1138821)) (node (lf 15637749925) (lf 123151745449991) (lf 15637749925) (lf 15637749925)) (node (lf 6107537483) (lf 1008908577555300406) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 1130517865612050452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624254603) (lf 3424615) (lf 8560262142076933308496) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1144050653854679160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573325) (lf 9150548933142830039098) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676909) (lf 882806688678707256) (lf 15906676909) (lf 15906676909))) (node (node (lf 963853893275631750) (lf 1080958477495304236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 1135001672419590188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 8486511193479468286030) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 7231916387398939181068) (lf 2056403) (lf 2056403))) (node (node (lf 14966841495) (lf 123154362794038) (lf 14966841495) (lf 14966841495)) (node (lf 12752126112) (lf 9298194936729743179822) (lf 12752126112) (lf 12752126112)) (node (lf 140202699579599) (lf 1144037459110920282) (lf 140202699579599) (lf 140202699579599)) (node (lf 2089211) (lf 882786895388966932) (lf 2089211) (lf 2089211)))) (node (node (node (lf 106501) (lf 3359035) (lf 7231979452087373643814) (lf 106501)) (node (lf 11745452171) (lf 1026938369496236039) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 6040485942) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 124804905009178) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13892722831) (lf 3359091) (lf 13892722831) (lf 13892722831)) (node (lf 11879686313) (lf 8855247897879028072492) (lf 11879686313) (lf 11879686313)) (node (lf 8265082710607389065360) (lf 9298276008120105762874) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114734831) (lf 999903577525436478) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393365) (lf 963865986829303854) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280857) (lf 8264952088618760306734) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117015867454570696) (lf 123151745499220) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852433461) (lf 82472901722126) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813457) (lf 102263507550266) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311491) (lf 837768492777685044) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 9298185957018279116896) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555359906676926) (lf 738672806287671318) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1630343) (lf 3342663) (lf 108863462883376) (lf 1630343)) (node (lf 130304007577765) (lf 138547525812314) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 138546787336246) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958125) (lf 1022435873407041568) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3391869) (lf 14026940559) (lf 14026940559)) (node (lf 12550824083) (lf 8412553061706957799468) (lf 12550824083) (lf 12550824083)) (node (lf 5704933445) (lf 1026932871938129996) (lf 5704933445) (lf 5704933445)) (node (lf 13577312604388730732592) (lf 1022439175700070488) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 4093861909) (lf 837768495663366196) (lf 4093861909) (lf 4093861909)) (node (lf 4094124085) (lf 9371783754641110941742) (lf 4094124085) (lf 4094124085)) (node (lf 745557) (lf 1135032458745249876) (lf 745557) (lf 745557)) (node (lf 7986798647) (lf 108861181181966) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229502117) (lf 1144016568860000314) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151171) (lf 98962086985780) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 9372026979807314968678) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 6789149501329412243482) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253509) (lf 3391835) (lf 14898937916) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 1135032459349426276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191291231262545068174) (lf 7896134307331279798330) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194661) (lf 16845668388) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161207443) (lf 783720902088310828) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 9371873825534146887724) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1008919572671791182) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 81373255860236) (lf 974931) (lf 974931))) (node (node (lf 10805797007) (lf 1135006071070359604) (lf 10805797007) (lf 10805797007)) (node (lf 1564859) (lf 1135002771931168814) (lf 1564859) (lf 1564859)) (node (lf 53332690034767) (lf 1117010363385856086) (lf 53332690034767) (lf 53332690034767)) (node (lf 136905775325369) (lf 87970862596116) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1384489) (lf 113258623877198) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1144013269855060020) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 1022408384407977998) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326231) (lf 999887084515196960) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 11006345252) (lf 1138823)) (node (lf 8560118009301034123428) (lf 126452763508820) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13758980235) (lf 1144016568389681206) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 15234924564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3228009) (lf 122060286967896) (lf 1155085)) (node (lf 62125695688749) (lf 783720896786710572) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 1035930175722438714) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 16845832248) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 1135001673023848492) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9298167914032467279916) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 9371981930616901648462) (lf 66526426865737) (lf 66526426865737)) (node (lf 1728691) (lf 101164465455116) (lf 1728691) (lf 1728691))) (node (node (lf 999903581619568790) (lf 131950321729590) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4765294659) (lf 9298276001523035996206) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 1080990361923141722) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139105000128748) (lf 104463537258516) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1155205) (lf 3506491) (lf 8560172046994641551398) (lf 1155205)) (node (lf 26941055131685) (lf 1135024762768031830) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 138546787287094) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 1022439171539320858) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140973581) (lf 3506547) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 918828887084285996) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609772716176) (lf 7896134317226884448332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911055) (lf 15235317828) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 1008901983103090734) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 95663551856686) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 136347495645268) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980549861) (lf 6125057700878335901710) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 102263641817146) (lf 11208532131) (lf 11208532131)) (node (lf 1026930679425286276) (lf 9297996781644673400884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709958062288) (lf 9371981940512506298464) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260675) (lf 828744798835245078) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598023) (lf 3178833) (lf 127555160834096) (lf 598023)) (node (lf 8707655931444491223180) (lf 1035951068658057312) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858300615) (lf 1144039658134208566) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941675) (lf 15235022880) (lf 1941675) (lf 1941675))) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579221) (lf 9371783753541599313964) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973385237) (lf 1135019264605634636) (lf 5973385237) (lf 5973385237)) (node (lf 132507057660081) (lf 16846094424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 499739) (lf 98961684070407) (lf 499739) (lf 499739)) (node (lf 8389107771) (lf 9298077843139431333934) (lf 8389107771) (lf 8389107771)) (node (lf 6510256205) (lf 1135033558256894036) (lf 6510256205) (lf 6510256205)) (node (lf 16712130775) (lf 127552879132686) (lf 16712130775) (lf 16712130775))) (node (node (lf 8412526040113556504708) (lf 112159112200268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 1116991671688134708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076771388835266596) (lf 9298276037806919712880) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260687) (lf 101165404979226) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384593) (lf 3539291) (lf 118760007204926) (lf 1384593)) (node (lf 97318524477583) (lf 1080990363332509798) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 9371873833230728282170) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501029) (lf 1022425978204897318) (lf 8389501029) (lf 8389501029))) (node (node (lf 83572884127876) (lf 837764097616855084) (lf 83572884127876) (lf 83572884127876)) (node (lf 1098979476296319124) (lf 1026915279752036396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441649815) (lf 1135020364117213262) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 84671790792716) (lf 679987) (lf 679987))) (node (node (lf 12819112087) (lf 1144013270459334708) (lf 12819112087) (lf 12819112087)) (node (lf 2089151) (lf 1008901980485795886) (lf 2089151) (lf 2089151)) (node (lf 69825498701903) (lf 9371954913417183887446) (lf 69825498701903) (lf 69825498701903)) (node (lf 136904835801273) (lf 90169885884436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7046766631) (lf 1035941173053407310) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 8486529193584326639668) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 1022399588717477908) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326245) (lf 118757993938976) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3375405) (lf 7305658340891777351716) (lf 155655)) (node (lf 7046897705) (lf 1135020364855738446) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 9371981916323250487348) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394278) (lf 1022408384810631188) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7379454317793767374980) (lf 3375461) (lf 114362363281476) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 1144040758250029158) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 1035930175722389562) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315497005) (lf 16845684774) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256632912558071889926) (lf 94566926155820) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339772796967) (lf 963864884297777196) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 9371909873022863589454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007251) (lf 6789140486433576091660) (lf 2007251) (lf 2007251))) (node (node (lf 10403111055) (lf 8926167094) (lf 10403111055) (lf 10403111055)) (node (lf 12819308721) (lf 1144009971320176686) (lf 12819308721) (lf 12819308721)) (node (lf 12913153249393756520526) (lf 9372062999808240975958) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 1121530463204868280) (lf 91269397528596) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1335435) (lf 3408183) (lf 127554355527716) (lf 1335435)) (node (lf 3959775267) (lf 138547391594580) (lf 3959775267) (lf 3959775267)) (node (lf 5167996997) (lf 113255335444534) (lf 5167996997) (lf 5167996997)) (node (lf 136905372803303) (lf 124804636573718) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914660876304) (lf 9150368781461153497132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579145) (lf 9298167921729048674362) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735143) (lf 138002668585020) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 95666437537838) (lf 5972959257) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 9372026947921477763116) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048137830297449857048) (lf 117653784674388) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121131093) (lf 107761535320076) (lf 8121131093) (lf 8121131093))) (node (node (lf 1297089471455625232) (lf 138546787041287) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161600707) (lf 98961684086836) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1135039055815114842) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529118) (lf 114359142055956) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 122887) (lf 3195205) (lf 101166881374256) (lf 122887)) (node (lf 90673421238059478307651620) (lf 126452763508826) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062962225558880396) (lf 1135024762163740726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 892971) (lf 1022408385615937568) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3424633) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1116987273641377836) (lf 3691421747) (lf 3691421747)) (node (lf 6107586627) (lf 1008918473160163404) (lf 6107586627) (lf 6107586627)) (node (lf 1974385) (lf 15235334214) (lf 1974385) (lf 1974385))) (node (node (lf 12550627467) (lf 1116988374025961518) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1144009971319881774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 1080987063388209236) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147495) (lf 96766553096206) (lf 8121147495) (lf 8121147495))) (node (node (lf 1351717) (lf 1035930177802911802) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8265060178308352278580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709555343520) (lf 9371981942711529554020) (lf 123709555343520) (lf 123709555343520)) (node (lf 3383707) (lf 122055857782806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3473751) (lf 118759604551736) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1135030260460388448) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858267791) (lf 1135043453861691446) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859787) (lf 137999715631140) (lf 1859787) (lf 1859787))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 9150503889449974857772) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 9371972922318135263308) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367650955440) (lf 16846225512) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 270349) (lf 1026919677798285319) (lf 270349) (lf 270349)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 1024097) (lf 1135043453861691476) (lf 1024097) (lf 1024097)) (node (lf 2039929) (lf 8191048004439824875540) (lf 2039929) (lf 2039929))) (node (node (lf 88859811120685952419553286) (lf 1080976069681348684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 9298122882434240004148) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229124) (lf 124803965485068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3277077) (lf 118757591285786) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 8560081973902582349860) (lf 548875)) (node (lf 15637749927) (lf 8926216276) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 918836583665713206) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 81372115337236) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3539301) (lf 114362497499206) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1135043454599921784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 1144016568389894202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177901) (lf 16845766704) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 1026915281966759980) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307680295) (lf 1035922479141044268) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061472918) (lf 1117005965339344974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 747674507984289804) (lf 2023635) (lf 2023635))) (node (node (lf 14966546575) (lf 8926216246) (lf 14966546575) (lf 14966546575)) (node (lf 104465954111648) (lf 9150611976940543574062) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862863) (lf 1080987063388209242) (lf 140202833862863) (lf 140202833862863)) (node (lf 1007707) (lf 828743699323617300) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3178809) (lf 855775192826740774) (lf 1597603)) (node (lf 11611234443) (lf 117656670388310) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 1135020364117164086) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 1022439171270885398) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702673) (lf 810742496966901804) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 9298194943326812946490) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735087) (lf 811068) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393367) (lf 927837189676056622) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 6862999539014284247086) (lf 12416622745) (lf 12416622745)) (node (lf 136903762043033) (lf 1117010363385823316) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566517) (lf 127552744914956) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813457) (lf 918836587491065914) (lf 15100813457) (lf 15100813457)) (node (lf 97926090784102505085681668) (lf 1135006070465806388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510288929) (lf 1144052852273938522) (lf 6510288929) (lf 6510288929)) (node (lf 1148555360443678942) (lf 127553281785876) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1171591) (lf 3211591) (lf 104465416306736) (lf 1171591)) (node (lf 97318390292621) (lf 138546787336197) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 126450683035702) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 1130511269347491872) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 837764094328520748) (lf 12148170915) (lf 12148170915)) (node (lf 5973385299) (lf 963882476483821644) (lf 5973385299) (lf 5973385299)) (node (lf 13577312605488510992432) (lf 1044959922079203408) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4093911067) (lf 1144009971790233646) (lf 4093911067) (lf 4093911067)) (node (lf 1126004372998013082) (lf 8855274920576303972398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 794715) (lf 1035953265466703956) (lf 794715) (lf 794715)) (node (lf 8523800663) (lf 104463134605326) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229436579) (lf 1116994970222804999) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007083520195) (lf 927840485325258804) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892579) (lf 9372063007504822370404) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 8191075029336124031002) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3277145) (lf 13288128572) (lf 1384583)) (node (lf 34637770743823) (lf 1080989263820882020) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439695047) (lf 918836584605384762) (lf 122609439695047) (lf 122609439695047)) (node (lf 1663147) (lf 936838890701586468) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 8926167047) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8265069181109560524844) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9372081008709192351820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958547) (lf 7674512144379207122956) (lf 958547) (lf 958547))) (node (node (lf 499733) (lf 1080962875541815348) (lf 499733) (lf 499733)) (node (lf 69823216672815) (lf 1008901980485746734) (lf 69823216672815) (lf 69823216672815)) (node (lf 1024077) (lf 1026938369496268886) (lf 1024077) (lf 1024077)) (node (lf 13872496543863466033208) (lf 7231844334202947633172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035920284480454790) (lf 1144026464464650316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 1080962874132348980) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 15234859020) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227927) (lf 96767761055776) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 101166076067876) (lf 1204357)) (node (lf 12416589993) (lf 123154362794068) (lf 12416589993) (lf 12416589993)) (node (lf 6107553867) (lf 1080966172666970166) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 1022435872601735188) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403045515) (lf 3457383) (lf 118761215164496) (lf 10403045515)) (node (lf 1450033) (lf 1144052852273938437) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 9298122885732774887482) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980484301) (lf 1130517868027969592) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 1080958477629521964) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 1144008871808548908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 9298167932724164952142) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371))) (node (node (lf 14966841487) (lf 125353251864630) (lf 14966841487) (lf 14966841487)) (node (lf 104465954111648) (lf 9371981913024715604014) (lf 104465954111648) (lf 104465954111648)) (node (lf 14967038159) (lf 1080989262411497562) (lf 14967038159) (lf 14967038159)) (node (lf 2056379) (lf 1044916484390223892) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3391803) (lf 7305766428382346068006) (lf 172037)) (node (lf 12550758563) (lf 1080981567239487574) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323589) (lf 123151745450038) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 1022425977399590938) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13892968591) (lf 3391859) (lf 13892968591) (lf 13892968591)) (node (lf 132503030833321) (lf 9297969755648862617644) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855378520966094717072) (lf 9372062984415078187066) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194319) (lf 15235268670) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877013) (lf 95666437832750) (lf 14563877013) (lf 14563877013)) (node (lf 16711622825) (lf 9297969756748374245422) (lf 16711622825) (lf 16711622825)) (node (lf 1008925627905540248) (lf 125351037190228) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980582645) (lf 6125012664882062114830) (lf 16980582645) (lf 16980582645))) (node (node (lf 1335331) (lf 102263641767994) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 8412553066105004310580) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179297) (lf 9371972933313251541088) (lf 123710025179297) (lf 123710025179297)) (node (lf 9408965512754617893054) (lf 747680005542428694) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 139271) (lf 3440975) (lf 114361021104176) (lf 139271)) (node (lf 130304007577741) (lf 139646903238746) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232104501263) (lf 139646433181750) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941731) (lf 1022439171941974048) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 837768498751226002) (lf 8855274919476792344620) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5704933397) (lf 1035940071327088716) (lf 5704933397) (lf 5704933397)) (node (lf 132507192074449) (lf 1044959922616074328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 221205) (lf 918833288956182580) (lf 221205) (lf 221205)) (node (lf 68723570860085) (lf 7600977388355065577518) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389353549) (lf 1144039658134208596) (lf 8389353549) (lf 8389353549)) (node (lf 7986667575) (lf 114358739402766) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641602578041397330052) (lf 1144016568994218042) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127007486173379) (lf 1008905279020630068) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 9298276032309361573990) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 7305658335394219212826) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384581) (lf 3440987) (lf 15570108476) (lf 1384581)) (node (lf 97318524510375) (lf 1135032459483644004) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 927843783860142138) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389533805) (lf 124805710315558) (lf 8389533805) (lf 8389533805))) (node (node (lf 5704687637) (lf 810742499852582956) (lf 5704687637) (lf 5704687637)) (node (lf 134702322458773) (lf 963864884029325356) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1026933971449708622) (lf 122610110881991) (lf 122610110881991)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899))) (node (node (lf 12819112091) (lf 1135006071204577332) (lf 12819112091) (lf 12819112091)) (node (lf 17114325179) (lf 1144009971320127534) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 1135024762163773526) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905641238745) (lf 6125057704176870785044) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 2751782949) (lf 113258758094926) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 8412724202890844700724) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 124804099702798) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244321) (lf 10737909792) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7674701308757696561188) (lf 1204359)) (node (lf 1400875) (lf 131950321729620) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 112155823800374) (lf 13893198019) (lf 13893198019)) (node (lf 108807751456828358694338600) (lf 16845537300) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5167751181) (lf 3359083) (lf 5167751181) (lf 5167751181)) (node (lf 62125695688745) (lf 6862972516317008347180) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353743) (lf 1080966172667232314) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211047) (lf 124807320944700) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 1135001673158066220) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136309) (lf 9371954890327439704108) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865689) (lf 9298239990318203011150) (lf 66526426865689) (lf 66526426865689)) (node (lf 9224480056518695862450) (lf 1044912086343712780) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 999903581619568782) (lf 136348368306230) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13356277955) (lf 9372062977818008420398) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 1117019159478976602) (lf 1843297) (lf 1843297)) (node (lf 16980590836) (lf 7969876226739257507860) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 1220741) (lf 3522875) (lf 122056931524646) (lf 1220741)) (node (lf 33538393350181) (lf 1135024762902249558) (lf 33538393350181) (lf 33538393350181)) (node (lf 1062963875027697860) (lf 139646433132598) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150634525732254580904) (lf 1130525562596212762) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214731791) (lf 3539315) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 94563637575724) (lf 16174686377) (lf 16174686377)) (node (lf 1728595) (lf 927853679464792140) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 16845930564) (lf 16040911023) (lf 16040911023))) (node (node (lf 7969822190145161576596) (lf 1026916381478387758) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550665770) (lf 1026916379263418414) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454455960) (lf 138546787336276) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980549813) (lf 7674584203072756809742) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476967587) (lf 1008908580038639674) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 9371783757939645825076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976446263456) (lf 9298240000213807661152) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3416479) (lf 101165136543766) (lf 3416479) (lf 3416479)))) (node (node (node (lf 139269) (lf 3244369) (lf 855785088431390776) (lf 139269)) (node (lf 1062946280693907596) (lf 1080987064931844192) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609573945547) (lf 1135033558256894006) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958115) (lf 16845635616) (lf 1958115) (lf 1958115))) (node (node (lf 14027071633) (lf 3359103) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 918828887621337132) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1144026463994593356) (lf 48933972254741) (lf 48933972254741)) (node (lf 132506789224625) (lf 14898978910) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214764557) (lf 963869285229969460) (lf 2214764557) (lf 2214764557)) (node (lf 4094074925) (lf 927837186387722286) (lf 4094074925) (lf 4094074925)) (node (lf 8389402709) (lf 1144040757645852756) (lf 8389402709) (lf 8389402709)) (node (lf 17114783975) (lf 82473304375316) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113757855876) (lf 963882479369502796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 1135006070466052148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132933) (lf 9372081028500401651824) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293455) (lf 999883785980313626) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1646737) (lf 3244383) (lf 122058542137406) (lf 1646737)) (node (lf 131403519221927) (lf 1117019160351539302) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 963872580610719802) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 1130517866820010022) (lf 7315693645) (lf 7315693645))) (node (node (lf 810731505810817156) (lf 837764097751072812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 1080958476085788716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1144027563506171982) (lf 135804250415255) (lf 135804250415255)) (node (lf 111830139851395718072385586) (lf 6493974566855176880140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966595735) (lf 102263507337270) (lf 14966595735) (lf 14966595735)) (node (lf 12819325103) (lf 1035923578652672046) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 9150611998930776129622) (lf 52232909938767) (lf 52232909938767)) (node (lf 1121531563521933528) (lf 747678906030800916) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3825541157) (lf 1080977169192976462) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 8855464075059188760628) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 1022401787740766228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162407) (lf 122056528871456) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548871) (lf 3391789) (lf 7674593222366639472676) (lf 548871)) (node (lf 11342766245) (lf 1144027564110495822) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 9372026952319524274228) (lf 15638012101) (lf 15638012101)) (node (lf 8781695141208057757862) (lf 1022418280415428628) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1006739467) (lf 3391845) (lf 8560262135479863541828) (lf 1006739467)) (node (lf 131403384938639) (lf 1135039056419192944) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434513) (lf 1080966172667183162) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 124806381404208) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777027746147745798) (lf 94566926204972) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 9298122878036193493036) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 1008919572671840334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007219) (lf 738667308729532428) (lf 2007219) (lf 2007219))) (node (node (lf 12819062935) (lf 9060384822) (lf 12819062935) (lf 12819062935)) (node (lf 12819308705) (lf 8412724199592309817390) (lf 12819308705) (lf 12819308705)) (node (lf 123710025162959) (lf 9372081014206750490710) (lf 123710025162959) (lf 123710025162959)) (node (lf 2056315) (lf 792714902304587796) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3424567) (lf 96768163708966) (lf 1597579)) (node (lf 3959775243) (lf 138546787287047) (lf 3959775243) (lf 3959775243)) (node (lf 42336231399437) (lf 113255738097718) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789404873) (lf 1022425977131155478) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3375473) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 9371729710346070769708) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353741) (lf 9371954898024021098554) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927759) (lf 118753900298300) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 95666571755566) (lf 5973155865) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 9298276000423524368428) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509769) (lf 1008923970718318676) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131061) (lf 8560181039900245147660) (lf 8121131061) (lf 8121131061))) (node (node (lf 1319065) (lf 138547525812278) (lf 1319065) (lf 1319065)) (node (lf 8338874188302428700867) (lf 98962086740020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1144046255204073562) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529086) (lf 8560262109091584475156) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 188423) (lf 3227973) (lf 882802288551755824) (lf 188423)) (node (lf 90673421238059478307651596) (lf 131950321729626) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027648652) (lf 1144031961552699446) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909411) (lf 1130494776672829472) (lf 909411) (lf 909411))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1135001672419295276) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 1117004865827668044) (lf 6107586579) (lf 6107586579)) (node (lf 62129722695761) (lf 16845946950) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 102264984453258) (lf 1116988373152940039) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911276699) (lf 837765193840148526) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510305365) (lf 1117015860944044116) (lf 6510305365) (lf 6510305365)) (node (lf 8121147479) (lf 101164599672846) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528894341157) (lf 1035930177937129530) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8412634130898297126964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 9298240002412830916708) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 6493974574551758274586) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1106053) (lf 3490135) (lf 122058139484216) (lf 1106053)) (node (lf 26941189316623) (lf 1144037459580928096) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606508239) (lf 1144050653250650166) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859755) (lf 1022421580024102948) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 9298077842039919706156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775720983) (lf 9150666036628746534988) (lf 52232775720983) (lf 52232775720983)) (node (lf 1085497268139327664) (lf 6493920523659648335884) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 499745) (lf 1026919680147488820) (lf 499745) (lf 499745)) (node (lf 34638576148527) (lf 9371873826633658515502) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389304397) (lf 1144050653250650196) (lf 8389304397) (lf 8389304397)) (node (lf 66527500640313) (lf 8559982885914686996500) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 127005338427555) (lf 1117004866700378188) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1008905279020679220) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229092) (lf 855760901658624012) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326229) (lf 7231862355198526914592) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3408175) (lf 96768029491236) (lf 286739)) (node (lf 11879653541) (lf 9060434004) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 102260219002934) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 855765299705135124) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3359079) (lf 118760544075846) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 1144050653720461432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461298454544) (lf 963872580879171642) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16980484325) (lf 124806918275128) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429659287) (lf 1035922481221517356) (lf 14429659287) (lf 14429659287)) (node (lf 30239992635415) (lf 1080958476085837868) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1135020364117262414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 7010510422517748121612) (lf 2023603) (lf 2023603))) (node (node (lf 14966841499) (lf 9060433974) (lf 14966841499) (lf 14966841499)) (node (lf 12752191664) (lf 9371972905825460846638) (lf 12752191664) (lf 12752191664)) (node (lf 15101321423) (lf 1117015860944044122) (lf 15101321423) (lf 15101321423)) (node (lf 1007675) (lf 101165002326036) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 882796790993616934) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 117656804606038) (lf 11745452195) (lf 11745452195)) (node (lf 5167947789) (lf 1144027563506122806) (lf 5167947789) (lf 5167947789)) (node (lf 132506789388489) (lf 16845553686) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 3482023) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686383) (lf 8264952087519248678956) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 9298239979323086733370) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449731119) (lf 1859644) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877015) (lf 927837189810274350) (lf 14563877015) (lf 14563877015)) (node (lf 16711622837) (lf 810743596075876398) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 1135024762163740756) (lf 136904298930377) (lf 136904298930377)) (node (lf 7852564565) (lf 8559955861018387841038) (lf 7852564565) (lf 7852564565))) (node (node (lf 1843361) (lf 927843786745823290) (lf 1843361) (lf 1843361)) (node (lf 97926681079912863791333380) (lf 1144013269854765108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510223393) (lf 8486529217773582450784) (lf 6510223393) (lf 6510223393)) (node (lf 1148555360443678910) (lf 6125012669280108625942) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1237127) (lf 3227975) (lf 8560172052492199690288) (lf 1237127)) (node (lf 95119232770189) (lf 138547391594586) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 131948912263222) (lf 52232238784527) (lf 52232238784527)) (node (lf 614443) (lf 1022425977802244128) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 837764094731173932) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 9298122895628379537484) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510795824) (lf 15235416144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 270363) (lf 1144009971924451374) (lf 270363) (lf 270363)) (node (lf 9224227823600260169882) (lf 9150422825756193669166) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107603021) (lf 1080989262411497556) (lf 6107603021) (lf 6107603021)) (node (lf 8523800631) (lf 8560172033800502018062) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 1135009369605242938) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 9298086853637220974644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859779) (lf 9372081021903331885156) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 87971265249306) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3342681) (lf 13959299132) (lf 1646727)) (node (lf 34637770711055) (lf 1117018060839911524) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 9298077849736501100602) (lf 122609439662223) (lf 122609439662223)) (node (lf 9224444023323630321834) (lf 1130517866685792292) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403111059) (lf 136348368306183) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 8855364991469339918380) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 963883575726997582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958515) (lf 8191020978444014092300) (lf 958515) (lf 958515))) (node (node (lf 499725) (lf 1116991672560844852) (lf 499725) (lf 499725)) (node (lf 1432179320012849198) (lf 1080959575597416494) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1826911) (lf 1035945568885227606) (lf 1826911) (lf 1826911)) (node (lf 113643491687329514818043960) (lf 7674566191972782178324) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1035923583082487942) (lf 113258623828046) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 1116991671688183860) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 16845471756) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 101165807632416) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 855774093315112996) (lf 1335429)) (node (lf 15637815465) (lf 125353251864660) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1116994970222805046) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 1130525562193559572) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3506535) (lf 122059750096976) (lf 13624270987)) (node (lf 26941189365801) (lf 1144052852743716988) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858316945) (lf 1008908577555562554) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980484269) (lf 12348842040) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 1116987274514333740) (lf 1677910037) (lf 1677910037)) (node (lf 93696104703966975552176150) (lf 8412724198492798189612) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769431) (lf 9371954909019137376334) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859795) (lf 96766418878476) (lf 1859795) (lf 1859795))) (node (node (lf 855771900466610318) (lf 126452763508790) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12349472928) (lf 9298239972726016966702) (lf 12349472928) (lf 12349472928)) (node (lf 17114587351) (lf 1135032458745249882) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 9932603412) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3440955) (lf 8191210143922015158310) (lf 303109)) (node (lf 12550758539) (lf 1117010363385823239) (lf 12550758539) (lf 12550758539)) (node (lf 114912724033677) (lf 126450682986550) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063176) (lf 1022431474957811738) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 9371756731943835041836) (lf 11879686289) (lf 11879686289)) (node (lf 8855446076609906966672) (lf 9372080998813587701818) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194287) (lf 16845881406) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416458905) (lf 95666572050478) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 9371756733043346669614) (lf 16711622809) (lf 16711622809)) (node (lf 1117015867454570648) (lf 126450683035732) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114405) (lf 84671925010446) (lf 16712114405) (lf 16712114405))) (node (node (lf 2617548835) (lf 963872583764852794) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 8855274923874838855732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025113761) (lf 8855473106447699329120) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162371) (lf 91269531746326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204807) (lf 3457359) (lf 118759067680816) (lf 204807)) (node (lf 792728653582860428) (lf 139647037456474) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100949364644900102929465414) (lf 1135030259721961526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056429) (lf 1130525562998865952) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 9150422824656682041388) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1080976068271882316) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507191877809) (lf 14496325720) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093861901) (lf 927840488210939956) (lf 4093861901) (lf 4093861901)) (node (lf 4094124077) (lf 918829987132964910) (lf 4094124077) (lf 4094124077)) (node (lf 745549) (lf 1080990361923141716) (lf 745549) (lf 745549)) (node (lf 17114800375) (lf 118756785979406) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412490009117514285188) (lf 927853682350473292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 1026919677798547508) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280644) (lf 9372063008604333998182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 91269800181786) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646725) (lf 3473755) (lf 114361960628286) (lf 1646725)) (node (lf 97318524510351) (lf 1144039658604183652) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 8855364999165921312826) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194637) (lf 1022421580158320678) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980840614172431630340) (lf 94566925910060) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 94564040474668) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804653084887) (lf 1080977167783460942) (lf 135804653084887) (lf 135804653084887)) (node (lf 811091) (lf 8191048000041778364428) (lf 811091) (lf 811091))) (node (node (lf 14966595739) (lf 1144013269854748677) (lf 14966595739) (lf 14966595739)) (node (lf 1564847) (lf 963865983809404974) (lf 1564847) (lf 1564847)) (node (lf 53332690001999) (lf 1144031961552732246) (lf 53332690001999) (lf 53332690001999)) (node (lf 136905641238713) (lf 738671706776043540) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3288670247) (lf 1008919575289135182) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 8855446060660679245876) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 15234875406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 104464342564896) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 104464611000356) (lf 1335431)) (node (lf 3154485291) (lf 136348368306260) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 112156226453558) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404901) (lf 1022401787874983958) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017446539126980612) (lf 3391851) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688721) (lf 783720899202629676) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085573265) (lf 1116994970223067194) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523751535) (lf 124807723647036) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797333) (lf 1144008872278605868) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136297) (lf 9371972904725949218860) (lf 66524279136297) (lf 66524279136297)) (node (lf 103971162662587912732344344) (lf 9298276019115222040654) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007157) (lf 9395732492) (lf 2007157) (lf 2007157))) (node (node (lf 999903581619536014) (lf 136347495350279) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 13624713411) (lf 9372080992216517935150) (lf 13624713411) (lf 13624713411)) (node (lf 6510338137) (lf 1135033558256894042) (lf 6510338137) (lf 6510338137)) (node (lf 16980590828) (lf 8560172037099036901396) (lf 16980590828) (lf 16980590828)))) (node (node (node (lf 1351813) (lf 3309887) (lf 127554489745446) (lf 1351813)) (node (lf 26941055082509) (lf 1144031962157006934) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 117653784674358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150666052579047833768) (lf 1044959918455324698) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288473615) (lf 3252619) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 94564040228908) (lf 16174686353) (lf 16174686353)) (node (lf 5839167571) (lf 8265069198701746569292) (lf 5839167571) (lf 5839167571)) (node (lf 17114718415) (lf 1022431477910601798) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 1035923580733145134) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 1080959575597170734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087627) (lf 139646433181780) (lf 6376087627) (lf 6376087627)) (node (lf 16443547829) (lf 8560027918612425900046) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476983971) (lf 1008908580172857402) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 918833285667848244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709958062240) (lf 9372063005305799114848) (lf 123709958062240) (lf 123709958062240)) (node (lf 3482023) (lf 855766396733718550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 204817) (lf 3260753) (lf 12348522552) (lf 204817)) (node (lf 1062944631225090188) (lf 1117015861816655968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858300559) (lf 1144040757645852726) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056431) (lf 1022408385884373028) (lf 2056431) (lf 2056431))) (node (node (lf 14027202705) (lf 3383707) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 918828888023990316) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704818709) (lf 8412724216084984234060) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587536) (lf 15235530846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 4093911061) (lf 98964972716084) (lf 4093911061) (lf 4093911061)) (node (lf 68723570810925) (lf 7896134300734210031662) (lf 68723570810925) (lf 68723570810925)) (node (lf 794709) (lf 1117024657037197396) (lf 794709) (lf 794709)) (node (lf 17114783959) (lf 6493947549655459119124) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 112159112249420) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1144013269855010868) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 9372081032898448162936) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326223) (lf 10335256602) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384601) (lf 3277151) (lf 127556100358206) (lf 1384601)) (node (lf 105015240155279) (lf 1135033558861054054) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412365) (lf 102260621869114) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 1022435873809694758) (lf 7315693613) (lf 7315693613))) (node (node (lf 98966046916740) (lf 918828890909671468) (lf 98966046916740) (lf 98966046916740)) (node (lf 1098977826827436180) (lf 1116987273641623596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 963883575995449422) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 720652910220017676) (lf 2023669) (lf 2023669))) (node (node (lf 12819112079) (lf 112159112134710) (lf 12819112079) (lf 12819112079)) (node (lf 140200551866543) (lf 1080959575597465646) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 9298185951520720978006) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521933496) (lf 7010510426915794632724) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7046766629) (lf 1080977169327194190) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9298185932829023305780) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 1022405086275698708) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227943) (lf 747687702123823140) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155659) (lf 3440941) (lf 91270471270436) (lf 155659)) (node (lf 11879653543) (lf 117656670355540) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 9372062981116543303732) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 81370504724500) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 3424613) (lf 127556503011396) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1144046255673950320) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1116994970223018042) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980517101) (lf 11811971120) (lf 16980517101) (lf 16980517101))) (node (node (lf 84023517546404981246148614) (lf 1008900883457245228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1008900880974168108) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 1026933971449757774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 7674584201973245181964) (lf 2056439) (lf 2056439))) (node (node (lf 14966546583) (lf 117656670355510) (lf 14966546583) (lf 14966546583)) (node (lf 12819243169) (lf 9298167915131978907694) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862871) (lf 1026943867054456922) (lf 140202833862871) (lf 140202833862871)) (node (lf 1024123) (lf 8560081965106489327636) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3473719) (lf 828753594928267302) (lf 1335443)) (node (lf 11745468587) (lf 138547525812308) (lf 11745468587) (lf 11745468587)) (node (lf 5167996941) (lf 1008919572671742006) (lf 5167996941) (lf 5167996941)) (node (lf 132506789404841) (lf 1130517865746268182) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891648401540) (lf 3408241) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030849709) (lf 6862999537914772619308) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 9298185936127558189114) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449927727) (lf 124809065988156) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 9372062976718496792620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 1026938369496236116) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389566565) (lf 114358605185036) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100813465) (lf 139646903238710) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 1080962874132054068) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 1135043453861691482) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902398014) (lf 118757188632596) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 319495) (lf 3260741) (lf 1044931877553012784) (lf 319495)) (node (lf 90673421238057828838834188) (lf 131950455947354) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 123151745499190) (lf 1695823) (lf 1695823)) (node (lf 909387) (lf 1130504672277626912) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 1144008871808253996) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1135019264605585484) (lf 14430134467) (lf 14430134467)) (node (lf 62129454063665) (lf 1022435876628267088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214813717) (lf 1135002772535476270) (lf 2214813717) (lf 2214813717)) (node (lf 1126004372998078634) (lf 837765194242801710) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510305357) (lf 1135030259721961556) (lf 6510305357) (lf 6510305357)) (node (lf 8121147447) (lf 1044913185855340558) (lf 8121147447) (lf 8121147447))) (node (node (lf 88253503491431971867082756) (lf 1080966174076698682) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 9372026978707803340900) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 720660606801412122) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3178841) (lf 12751192124) (lf 1187975)) (node (lf 34637904994319) (lf 1144037459715145824) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945487) (lf 1144052852273938486) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056395) (lf 1022424878559035428) (lf 2056395) (lf 2056395))) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 927836086876094508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 9372026965513663807564) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 6789068428839538032652) (lf 974965) (lf 974965))) (node (node (lf 4093812749) (lf 1035926879268028468) (lf 4093812749) (lf 4093812749)) (node (lf 69823216705591) (lf 963865983540953134) (lf 69823216705591) (lf 69823216705591)) (node (lf 696397) (lf 1144052852273938516) (lf 696397) (lf 696397)) (node (lf 13872496543863466164312) (lf 84672327663636) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 783718705347707014) (lf 1135019265209892940) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 1026919677798596660) (lf 5436416071) (lf 5436416071)) (node (lf 8707908163813707907236) (lf 1044959917515800588) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162391) (lf 90170691190816) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 828752495416639524) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 123154228576340) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 102260621656118) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1022425976996937748) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3408231) (lf 122059079008326) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 1144050653250650119) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 8855401027962940342330) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15906676941) (lf 855785090914435128) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429642899) (lf 1035922481355735084) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 1116987273641672748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1144027563506221134) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 6789194529629104635916) (lf 2056419) (lf 2056419))) (node (node (lf 12819030159) (lf 123154228576310) (lf 12819030159) (lf 12819030159)) (node (lf 12752191648) (lf 8855473078959908634670) (lf 12752191648) (lf 12752191648)) (node (lf 17114603743) (lf 1135030259721961562) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 855765297222090772) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1089541) (lf 3309881) (lf 11140562982) (lf 1089541)) (node (lf 12550791339) (lf 1008923970718318599) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 117653516222518) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 1022405086678351898) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105863866925062) (lf 3539313) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849681) (lf 8412526040109193527340) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966728) (lf 9372026955618059157562) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194343) (lf 2056252) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780629) (lf 95666437783598) (lf 10805780629) (lf 10805780629)) (node (lf 136901614280873) (lf 810743596478529582) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930329) (lf 1144031961552699476) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564533) (lf 81373390077966) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813465) (lf 927843786880041018) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115941660810297348) (lf 837768492375031860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 8855464099248444571744) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443547838) (lf 87970996813846) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1368199) (lf 3260743) (lf 107763951239216) (lf 1368199)) (node (lf 97318390243469) (lf 138546787336199) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534087) (lf 136347495645238) (lf 52232104534087) (lf 52232104534087)) (node (lf 109412288176133264657432618) (lf 1022431475360464928) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 12550824099) (lf 8264979109117012951084) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 1008918473160212556) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312605488242360368) (lf 16846028880) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111373) (lf 98964972421172) (lf 1812111373) (lf 1812111373)) (node (lf 33539064504365) (lf 9297996778346138517550) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389353557) (lf 1117018059967332436) (lf 8389353557) (lf 8389353557)) (node (lf 7986798679) (lf 107761669537806) (lf 7986798679) (lf 7986798679))) (node (node (lf 125905692598437) (lf 1135009369739460666) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 963869282075836468) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 9298240003512342544486) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 6494001596149522546714) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3359067) (lf 14496235580) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 1117018059967332359) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 927843783457488954) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 15235055652) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 138547525812229) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 9298086849239174463532) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 113255738146894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974947) (lf 8559955859918876213260) (lf 974947) (lf 974947))) (node (node (lf 10805797015) (lf 1116991671687872519) (lf 10805797015) (lf 10805797015)) (node (lf 12819325103) (lf 1116988373153251374) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034775) (lf 1080981565830021206) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775456473) (lf 8191075026037589147668) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1035923583015338118) (lf 963883579015348302) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1135006070466101300) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 1130491476929937422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293463) (lf 855771894291857440) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 882795691481989156) (lf 1597573)) (node (lf 15637881001) (lf 125351037140999) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1135009369000722486) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 1044959918052671508) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7453250302387237781643) (lf 3539303) (lf 127557308317776) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1144052852877934716) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085573321) (lf 1026922976333479994) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906480301) (lf 15235219512) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 1116987274648551468) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 8855446056262632734764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 9298185947122674466894) (lf 66526963769429) (lf 66526963769429)) (node (lf 1859763) (lf 7231952416195958210572) (lf 1859763) (lf 1859763))) (node (node (lf 999887088542466190) (lf 126452897726518) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1597507) (lf 9372026949020989390894) (lf 1597507) (lf 1597507)) (node (lf 17114587343) (lf 1144039658134208602) (lf 17114587343) (lf 17114587343)) (node (lf 14020088513050675347516) (lf 7305766418486741418004) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 565253) (lf 3473723) (lf 104464745218086) (lf 565253)) (node (lf 1417261) (lf 1135024762163740677) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 131948912214070) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579048063144) (lf 1022435873004388378) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 837764092583657516) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906933904) (lf 927853679062138956) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718439) (lf 1044942873944719428) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 1008901982968873006) (lf 14563942553) (lf 14563942553)) (node (lf 1116994424494424216) (lf 95663149203502) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 131948912263252) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114357) (lf 87970459942926) (lf 16712114357) (lf 16712114357))) (node (node (lf 2885984291) (lf 102263507599418) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 9150422829054728552500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 9298194964217533874272) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 96767089967126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335879) (lf 3490127) (lf 122057602613296) (lf 335879)) (node (lf 1062946280693907620) (lf 1026943867054456839) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100949364644899552838074382) (lf 1144037459110920246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941707) (lf 10738229280) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3473789) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 9297996777246626889772) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385285) (lf 1117004865827717196) (lf 5973385285) (lf 5973385285)) (node (lf 132507057856721) (lf 15235481688) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 221197) (lf 98964972666932) (lf 221197) (lf 221197)) (node (lf 68723570860077) (lf 918829987535618094) (lf 68723570860077) (lf 68723570860077)) (node (lf 1024091) (lf 1117019159478976596) (lf 1024091) (lf 1024091)) (node (lf 16712130791) (lf 122055320911886) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412526037914533249156) (lf 927853682484691020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023109831) (lf 1080962874132299828) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 9372081023002843512934) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 96767358402586) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253521) (lf 3490139) (lf 8560262132181328658494) (lf 1253521)) (node (lf 105015240155303) (lf 1144039658738401380) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125265038) (lf 9298086856935755857978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194605) (lf 1130507971215212582) (lf 7584194605) (lf 7584194605))) (node (node (lf 810731505810817156) (lf 94567060127788) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 1008900880974118956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415303) (lf 1117005965339295822) (lf 135804250415303) (lf 135804250415303)) (node (lf 811059) (lf 8559982881516640485388) (lf 811059) (lf 811059))) (node (node (lf 10805764239) (lf 1144013270325116980) (lf 10805764239) (lf 10805764239)) (node (lf 17114325167) (lf 9298122879135705120814) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 9298167937122211463254) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641107641) (lf 8560027921910960783380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825541159) (lf 1026933973664432206) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 9371954894725486215220) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777095) (lf 16845488142) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 114359947362336) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 8560172045895129923620) (lf 1597575)) (node (lf 3959791659) (lf 136347495596039) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 1135019264605519926) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 1130491477466808342) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 774698310208405636) (lf 3457387) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 8264925065921484406828) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595473) (lf 1135009369000984634) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 124807857881148) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972893717) (lf 1144008872412823596) (lf 5972893717) (lf 5972893717)) (node (lf 66524279136281) (lf 9298194935630231552044) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 9372062995410194464846) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599349) (lf 104463000387596) (lf 8389599349) (lf 8389599349))) (node (node (lf 999903581216882830) (lf 138546787041285) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14161584323) (lf 837768490630168628) (lf 14161584323) (lf 14161584323)) (node (lf 6510338129) (lf 1144040757645852762) (lf 6510338129) (lf 6510338129)) (node (lf 139105000128748) (lf 107762072190996) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1613957) (lf 3350935) (lf 828759092486406192) (lf 1613957)) (node (lf 33538393350157) (lf 123154362794074) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 1035945568885194806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052578913616040) (lf 15234973722) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957263) (lf 3375481) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 1008900880973873196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6107603027) (lf 9298086866831360507980) (lf 6107603027) (lf 6107603027)) (node (lf 17114718383) (lf 1022435875957178438) (lf 17114718383) (lf 17114718383))) (node (node (lf 6107389979) (lf 1035923580867362862) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 1116988373153005614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087579) (lf 1026943867054456916) (lf 6376087579) (lf 6376087579)) (node (lf 2023543) (lf 90169483231246) (lf 2023543) (lf 2023543))) (node (node (lf 12013854883) (lf 1026922978548154426) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 123709957996704) (lf 9372081019704308629600) (lf 123709957996704) (lf 123709957996704)) (node (lf 3514795) (lf 10066821142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335889) (lf 3342673) (lf 104465953177656) (lf 335889)) (node (lf 1062946280693858444) (lf 1117015860944044039) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122609573945543) (lf 1135039055815114806) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958091) (lf 1022418281489170468) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 8265060173910305767468) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587504) (lf 16846143582) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 270357) (lf 1008905281503756340) (lf 270357) (lf 270357)) (node (lf 8389107765) (lf 927837186790375470) (lf 8389107765) (lf 8389107765)) (node (lf 8389402701) (lf 1135039055815114836) (lf 8389402701) (lf 8389402701)) (node (lf 16577781975) (lf 693635710502256660) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628540203047) (lf 1026932874152804428) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489772093574) (lf 963869282344288308) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474179749) (lf 1022398488668962828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178773) (lf 104463939911706) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646745) (lf 3318163) (lf 7969930296323065118788) (lf 1646745)) (node (lf 131403519221903) (lf 1135033558995271782) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434573) (lf 1008908577555513402) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 1022439172344627238) (lf 8389501005) (lf 8389501005))) (node (node (lf 98966248267908) (lf 927836090164428844) (lf 98966248267908) (lf 98966248267908)) (node (lf 1098979476296204436) (lf 1135001672419541036) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976533143) (lf 8265105228598277226574) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 8191075021639542636556) (lf 2056437) (lf 2056437))) (node (node (lf 14966595727) (lf 113258623778870) (lf 14966595727) (lf 14966595727)) (node (lf 17114325179) (lf 1116988373153300526) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 9298194958719975735382) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521802424) (lf 7231871355800711905300) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3825606697) (lf 1117005965339246599) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 9371972909123995729972) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 1130491477332590612) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260711) (lf 7010510435711887654948) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p29320 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x243e3fa89c10e1e1c1c32e86ff0dbe1b743be91ab0426037448789690106440c0288603155e29fa4e2c4a513d21534513490f921e25a601e803f1dc639c42e98eba92cb0d5c1a988f2921f037437f87070efa084c8d587910e1e19743c98083220600740288603065a0adc1c18965155e27145418969132e243c0e2835306ce4052557cee31d0617bc7624a7383be39da3fac9c10e1e1c1c32e86ff155e1fd431586df0dba178c3be85e50426037401f8083003a2596109832d056e074a3fac9c10cba1fd44b282130c661b7a4e0c7070cba1bfc31886dd080e1dea4b2c7f5155e27048d787931d5e0af44b249c18fea2abc334865d0f261b845398eaf12ca035c12d832d13822b445d949c186a646b24b2c32d12ca43944df835312c125964e0835312c929ce6ca8a7114e6020c25684a91b62151c67051b181b6020a3facaaf0e0e1bfc3be86330c621fd28d7ca7114e646623faceaf0fea0d448d847f58cba1e4c4e089bf0fea46bc04151b18e26197437f91ad05f200ec1ac8a73010646648d7c6e101b60e528d6c35917f92abe38987070f261bfc8d5862b1d5e0cd43bf8e99026e04cc17c8e1b05be2ff45d9839506ae0adc55751ab8e0e1bfc3bd81390ef92b461ae8ad0a353166476f47f5938226fc8cc47c78fea1f1a8d3d0b310451f2e29180630f9621aa8d2c7c9117a216a8d1c6690cba440c041804b05211fde45e87f694ef29d453b8082a3430344041519f91c644ac8c0519d8272020a8cdc57f1a01466615e82bb0105465e35a828ca32b0cfc8c98542a2af1e4435f9156a32720ec4208878a3231e443ad86b70f59463e3c683670f4d45d68ba87ac90c3231443048579102215a853c69d0afa1d2c853518d81ba020a8c5c841107544ae4568892a143163c85051298c9e44ac41b4bb78f1a0d9c894489d913a2eda3d2c8db10621bce3c487a50de60cea8c4d0d7119d461e36582930511434e3c990d2a30b0f04761512f8b8e44ba8c1c7490d461e8a8c0c3c10be1434e86983468f331a1c3cc517f892611ca865c40501051e6e3c9879b0f3a1c14865517d8f96018a417c87f105d45ee3c9837d0f6145e62fd863a8f871f0c40151778d121b728bac70d068d45ce34e87a2a2e31ad4370516f913e193a8b6c6b10f5523463ae87aa8f771eec468516b88fe1b328b4c7c3119e1e5a8b3c793045e0dbc1a55165845e19b28b1c0b308e921be46e886ea06b1ac43d847a78e9a1e9a29ac36b03be40d2298c53100fe14d28a4c7932291142e3c983730f651416285870b0a09458635587890e9a0dac3d2515f883a106c016515d9026456e3c487490d461e922fac5c70be945662e586b907ae1d7c304510b882a442a8abc37d0f59455610582050bc9429e85387a2a2a71f0c44d864e90ef16242e047bf8f7e21da8a8c8d310e1453e20c8417005912d625a8870a29b44dc470514b8b9a173c016514986e20d328a3c74b0b021e8a8a2c6930f39450e46888d3114d450684d88a4a2171a5c885513f8d3a44f63c487a4a2773fd47cc815b1e3d44e6059822f06f60a325d4c5c90d22442a44ec3671751204e89288da901b171c327889d0f76203444788df04e217d422987a88f7b171c41988370f761ef4406888f113e09c42fa84510c9d1f063e08812901f203c89bc8c5112144d6110826ea267087414c826ea263198432e8346a14b4294327512f878217d2896c893115a218a890c7a9224209ba895c8ad113d433e86787a8a2530b1c19d512784420b1c1a147a38f121e8a892c8dd119d448e4568810a243204445688e2a23f079c35d81eaa23b013c0f386bb21e5446e1928063105a1f2e45187ca8bf30e6c1ed42ff809e17e413d81e885eb00f410281b903ad09de17a870505fd03ae027820704ee079a074c0eb01d21c6a88cc2c9068d445e38687190a05445601d8131010543f62fd83ff21f9444e0dc81d4a22301441d0841507b1443e103820504ad443634786890c7111ae23583a107b118de31b910d07be0f7422f839b087544361fc83fb087518de2358636a2171e4c114866ca2131ae4883c4150cd9441631d81d70ee60be287ec04f21f9440e0278209010503de07380f6a20307fc19050ff81ce04c407b50fd83d600ac1ee50fb87f6117c25b50f980a20ffc04150f781ce0bb407b50f5813e028434b8256813f00e404f47f5919a1fd2877c04f21dd43ce102804f037207aa878c27721d943be0f58015010543b6027820703d943ae3c8875521d112862508082a1d31afc1bb87aca1cf1e3c34687390f31439619983350105438e2048082a1c30cec86fc8b5118a20d286ec37121a1436e07280fca1b31b0423c50d791ba20c286ac789058e1d341a190b50f4912d63dd88de895f12bc03d84b4a1a71c143cc50d18f2608a41a550b18d0642c2867d0b5067d42b62e2872f0cfa42b2866c79306e21e64865c659068d432616482fca18f17242f150c58fd622f43eb50c386b60714860c0f31ee942fe19682f8a17b100c3bd50bb8e6642e63c7879aa16f1cac340835d0f2d42d646f90b391a620ca858c09b048d42be162833a8f3f1e3c3cf50ad838a1762855c4050c7942a63e988cb10b1429e32788df214b234c44e50a38e3e19fc3cb50a18f220de43d8509f858e0d0284ec39b07f21cd41dc509b91ba236a31bc3a107c118d631a80810c6d) (q (ReplayFast.packedGroup 6 0xa41cd8ebb09b6386c09880f8999f3b1402484e71c5a04ac04180d5019e37b46fb808501590abe22387f5121e09f424f87db0cba1b844e087910e0e1bfc15e919921ca1dfc295852f055d330e6d889890efd2e1e43387e791961f9a568c52f0105265e8958874931304d467047db8cba188c30585c50cce012c02884730fb61de44c48ad1132d22ce46988b30df52b467678ec5089637da4cbc711009a0144383850913de3b642738ec49313013471647db8cce012c32e805108e601343c887070dfe1dfc3ed8e2d13120c2474c4989809e3a0a3edc50f135226344cb89810d4615fc3ed8527131213041e08dee8fb715244c8449f8fea09f448789c10fb61c1c37f849f0efe1b6c8728ed91d161c4438386690cba0134025804f00a238b46fb8e8305163b14284826509ce24c23f0c8cd0fc11f6e4e087f5121e09f424f80d701b612b425487da93d32ad41a98ad88fb7174476c8e5b1bda0ef475d84d7085a16ac661449f8db6188c31985d10d861de44f48067016e035c06d84ad01a2127c2548b87077a1f6c76f8ebb1cb637b421685a115a2333a3edc7db09e63b123edc0491d323a2c6f68df703fe02143ed826104ca07b47414cdf8a922b425c3c791055d1f6e15080ab102e21fc3ed49e98ef21b6c31989e9010604dc0998e5b02be386a58fcd310aca333a568c5530a9e330a4f4c65d009619a4027828b009a3a647458e2d1bee3a0c1848265124927160708104855f166476f8791055e20ce419856f0ae215cc6814833906634542bd8d78906715f42bf8cfe855f1e441578d910f0b34142c08d68855f1e441578d750aea343a157c5770af233f213ec90f0c4618cc30587f51382197413e86e1055e1e122acc5591066337c2a68d46906715142a38cc68ab3363c66c85591a751e164f483750e0e1bfc3bf865d0cd21e143c88833138a2b445c38b1f01a2020c2958137026638546bb85a11cb535de3c88dbf1b1e15f46bb4e159c2a119c76f4e1581a21e4405a8599012638ec72a81471c292e1e5688b81170e15145b84b1f8e0e1bfc3bf865d0cd21e143c88833138a07b47418df704ca3a2a568c52f14e712b404149c58b8a012c0278a51152e29fc14589c50d461d244a489a514c6077c2b98a730be527a638386ff0efe3ad4419c363106627a40418137072527a61b180db07250abe32e827d0dc22704157883306c619a432e89e9051a034487249e98f221e4c4f48ad1196a0dac5a74ad186ce0d945ce49e98f221e4c4b9cc1713d2319a419c7910f262a5c4e7836713490abe48787790cba09f437086230c66182c3fa85d1138219a41968335055e20cc872801d03ae095a419c65d0dc219a406b825a855f17440ed82af0f26273c48d8e6312e50abe2e881db0b8a1e443c287110e0e020c256849f09522b441ef8e1f1066040458f8e4718120abc6004b1f963e0abc5944e1f8f22387c7238b11165215fc5774e479cc639b270fc79118122fbc2bf8bcc95a31c443838e1f020220cc2b6850315a120ce18c87910f0a1e4c7238e6d1cc6302460087491065398e1a781c51cc539b63c98bb9038a39c2725c7490ea2319a419ce4b043e1e443c28e6d0626208c41488d3108220cc473833b069e302435187a89cdb314462a8547183d392e16282c71755391e56b8b1f158a2ca43a682c70d461ea418988e1104b23144124e1f8f221c443838e1e9c8b1cbc713c8c5116a1bea70fc50915a246a240dc8d3103537fe45e88689767232c3e94ad18f2211b46d58d210af63612236c46d233635ca236c57d0b02343213ec90f0fea270438386ff08da1dfc19a827c855f1d243518509055e141a539d14d0f510abe2b683bf0f5245342f8427d8c66188c38386ff0efe2ecc36d860b0b8a1e1438886670cba29cc15791a3010643e41b1827d009a29fc28484730d461d245688dff147529ce31187070dfe1dfc5d987930706466487689cf14fe25244d2836914e536de895883697671e4454b8335233111b62368bb31b6d38461b28c669bdf1d3c275912d0be136de3c88dab1ace15146df4bb39382243c319879108da2a5c36d852f0106359c06a87911b56199c220854d19d511b648786db0c4618cc30587f50b8a2704333865d08da14bc2938ad11b6e37bc3a587850cce19743c9804b00a2273c53f8bb308e61a8c6ffc7a9233e280a6f7cdb10106035472d81631bd936de51d919895a315b4568857d0afe28ec6808083019e11d2568c56d14a235cc0418581019e11d4686446d921e1b6c31989c10cce19743c98ad11b1e327c528846d0ada15e42bb8d0d1ae611d429580cf01052b46487862313822b446db8dff0a5635dc2be87490d461e4c65182930f0a0adc1568b19170e087c1b48def224137fe53191989bdf077c62a4ad18f2615cc4b4846d0a8a3222236c90f13823b7c31187f50ba211b415690ec88db18cc6d887790db6188c3c8876317663ad473b859915a211b40c883dd00560e6c8cc811302661c4c8828e111bde031c74c8e831ce23aec71681f7008e00d41f68309223537be7238def1c3e39146ff8e4b03ee010c05f830900660fb488d4e118e261bfc17c8ea31d26389c73d8e6d1c220b8c1848baa9cef14ac8cc4db1826e338606c808297670d9c1b482ad16812b46333865d08de11cc0c980b31d6a2abe1b389e986d22d024b4c545144d) (ReplayFast.packedGroup 6 0x171c0ef87510d4e20dc3ed88ad0c16224c2f9480d807200f401f880d11e20adc12c866b0ad639c2406c6790b8a0b0c395806500e600540f387f506c63b643c38039007a0de4268c8071efa1d3435582b70fb60964305821b0cc21b8480184a50936203473b8831106e20d446e88ad118a220c44f88b50baa193c37d842309a22762406c6ab0e9a270c4d589ad03be103c40650038d5619e439587a513753ffe0ef85f29377158c4dd4fb1807200f4670896512a20d7447c4f818d561e963c387a49eff26ac2b289b08f871f0c4184f7d8e561e1c01f852311e223e44858e770cf2340a4c7c56b1efe263a403c03f0a4629d448e82b70fb6398c305880715013b6673d806500e600540f387f5007a00e476c803f0a460dc47678f811f623df41ae892112ee259c1b581df1ffe09047864f7d807600f4478891d11e624341b581df1ffe0b8c7be4fb180ca01cc00a81e7007200f401f8fb120061d3480a892112c2259c355821d06d617140ef90311ffe3c342e9823d0be642be407826ea02b0194039801503ce405449d8a6906d6077c81550158d020714161872b0e9a0194039801503ce00f47b9836b202a0b941829006a02b17143c3881f104222b442088891176176437d84d1125d400e01e894b12ee29d45409001838a077c7fe4fb1807600e4478891d121a0dac0ef8f0d02d23df27c0c03d00723b644c9894f124623d433c81c5043a0d747c0824312460194039801503ce00f47b98263200d3e063c3880b1082236485b4f7f9d2625f27b9c03d20393ce639386790b8a220c40c85d909ba0ba2771c7271dbf19e43cbc7870f2d1fd62e587f49db30adc11482589d9f1d544344ec58b8a220c40185d704863aee30582930dbd3ad68078fb106123ff2751c81f101322b44044e99a0323e54170905c9d2700e401f84a508893a0e01d803d1c1239841708e8c9cf700ec01e87372191263e2b1898e9cef088485747f58c461d5c3fa4e71888624a2736c6b309361b82731c6231cab1abc36f47a58f2e44943d24855915a2152716c57d0f45201e33c85c50e561e1c01c803f13a2201c4a58221058a0cec206883111ba220c2ea8423088627aa681d1691061201e4e8894b04420b1419d86a722511c3e01d803d0e1d1f263e4862314fa182c01f852314e200ec01e8d030d6a0a9c48c82ad21d62a547318d770d461d243c4867d0b8a1cbc2eb8883110e222446e88c5115a20c44468807103e38b42f981dd0512086c11789cd058a0d3c72a4e63807600f40e28d769cab0d04123814f05d1391e3c6822106ca0cea71dc8e722b538b61b789a1139a087c1a78bb69c3f0dd41c94e1b85ca385644488ad103d0a9e01c803d054e089c12c4d039a0601cc03287c90c4600540f4894714fa00f44d08ded83be401a6bcc887118a201a681c03b007a340c6bbc9711a2b0cb413b4d03807e148c5388039007a071448c8ce1856e097a667c5f31b6e0cea661d123106d298686f86fa9383071473047c98f9200f473787c9007e148c5388eb90ba63b82487c03f210d2246359849b0db921a635887ac90a72374418833a8fb700e401e86df0cc209623e4c9a10f921bf4032801500e61f6c530885314fa1abc3fa86df055a079a429c6fd0242214c54a858f22d9214e39b8971007e148c538806f00e601c403a85ed21de00440328017007a1f4c4a388530dbe1b7415b849b123228041ed80b508a1214e4a3806f00e601c403a85ed21de00e40088065002e00f433086b314020f6c05a845112320adc12c4451843a19f40e284508fb71f2439b897114461c7437e803f0a4629c4032801500e604843e981e70fea29f43ed8a950d620de43d647db8fa6251c0ef806500e600540f382c30f121d34355836b10a60c444138829115a210440888e70fb61e8c36f85790d662802429c03b007a00fc429900105c23dfa429c5c5007600f44298fff1ee60dc416f84d5139a1bec11090e090a7174c1708f808feb1abc30147c982421f2454a87550d621df436f83830f591f6e35182930fa60adc4a3891906d6077c10e826e8f931f2450086b30dba126c24989e714c2151c52647c98f9215e42c08a6114721d64293877a8f931f243e9c6b5055a1b7a3e4c7d3056e1f223e9c03f0a4629c4032801500e624643e98a7d0eae1abc0f386028fa719f4008844700ca01bc05a8947002a01cc2f681e9134201d400b844700ca17b41ed8749043a1aa43c48039007a0dac0ef8451224208ec11e8f0a88a31d24354878906d6077c79c900308a22032291c5c90a451f2601c803d04bd178e44888c510a5148e39a862b0bc504860908039007e199c22185228e1f0cb417d45238e1e148c526854d1445148e2b285228f8f22b4444470f93ce1c1e4ee854f0a47276424fc5531415123602188cb0fa602b2157c6a30be109f645e87c900c5070624691a500c5048615786ff0e0e270448786330cba127c37087f504fa1f6c66186230ba21c4c38786690d861d8c7678e5b018e148c3bc82bd010614ac09681331c3600cc4348ec507ce0be415b82ad03b6048487681c0838f018c3e381c690d3386c01980c707ba00ac1cd8ebb07da0ab4090ce2d008a3a6409081e91d060c240fb911a8a473b3c37f87071986396c06387630efe3b641f981230b5e123442d8859117a232c43487d30a46148426f8ccf07ba))) (q (q (ReplayFast.packedGroup 6 0xd0a19ec78d06790d063c68340a1471e1c85147a98f121ea22a1c78b0a85175e2e285d68bb317142ec445980a2116244dc5cd11353b3e3c88ece90d31e44434470f8e6e1c3a40fc493103d114634484509d271a2474941218f1e048281ac79120691e663c78798a1d31afc8bd48d18f22234217fc20705fd4386102911ca1bf013c88f50db8b9245522fcc0510bf142de3609138a13f1e3c8a2509d8d52451a818c793223111ae028846aa02b08148895003807643fa7ffc20b21f903de01d80f69f631e4487441e7809e079a0f4c04f03d107ae02781ea83df013c0f743dd80a20f721f0c05107c10f6e02883da87b301441ec43df80a20f7a3d7c7910f5d1eb63c887ac8f631e443d847ab8f221eaa3d9c7910f6507b602781ec83ab00f40ea434d8f260d32052c0390149028601c80a0874b17341d240fd807603f207cc03b01f102d602580b48c13172c3044f818076436a088c04d0221028e01c80a2814f00e405340fb807603ea7bec03b01fd17962e485e48bd317242f446078b96181a302c5cb0c09180e2e586028c03172c30041d3807a074a0edc03d03b5075e01e81d683b300f40ec43b7807e0eda1dac03f07690eee01f83ba877300fc1dc43bd807e0ef21a3c793068d0d263c9834886971e4c1a54f738f0e42da2f3c5c90bcd17ae2e485ea8f3b1e3c3ce49f78f0e27da291c6850a453ce601f909c9dbf08fc11d8f088f6b1ed40074ed9882a110204ac0950cd93b160ef861520793aee82c90550eca410a738c665046a08cc38d84c9898e13240164e3b9fe641b42d7906e812f199433180972295340e35185f288b311641d083da999f1c04384877a95a3012c027828a848719f40e2824293ef1e2c3c48daa93770144282498f8b9e19940eb825892ab3d2c13290368f071aac3518b908f031e0437e878291b722242e1489b87fa100c1d248898a5a2b4224cc499198e154466c481f8d66105423a47db8a5614123e4c15f02c63bb224cc5670aaa34ea228c6b309261b82227c6b30c62126436e42a780ea01cc01e803b00de01c43e484510fa6188c4aa82a71a2a3ec2153c07500e601bc0388451055a1ad437087d30c46255487582a70f9200fc291844f0e6e1c3c16087db103e26fc4c98a6914ea087c1b38bb71076210471d481f8d0243ac3c3881f043e20c44448bb7068204fc4c548898e4e1e1c6814853827e294a418c5691451207e03a807300de01c44aa89bb094a3dfa3edc03f0a46243447c890b123a23d4393898e889f01d4039806f00e211443e9862312aa43ac3e4803f0a4627dc340844f137e25844c98a6914ea087c3958367199d113e037807300e21f4c311807521de0ab435a89550c1643ac1ba828f0512086c227881f1062253c1b387da90631c9c2e286810f0e071416288531d8a0d9c46e8995106222c43a483410df615044c5481f8e4e17143408787134e25dc54082c30ea2071476288dd106222c484f86fb0a82294a227c7270b8a1a0435a878712a2270c4e8897b038a1d2435182c30166175c76289ad11122374456888d1136236c40f82af0be6193c172844f060a1ea26f6d09b11051f6e34087870e4e1f6c10f885312ee259c667c6a30f49214e10f81c5058a214c76247db807a1f6c4a849f780ea01cc037807108a21f4c311895521d60a9c3e488f3121a23e448e872b11ea263e1b3915d007e148c76f890a92ab0ab435a822f06de43bc1444451807600f468a8450916b23d4478836511f1227e2b4892e9127171c35387511ffd20462b4898289a3243447a88f111f2171c353875103be0884667445182421f2476c803f0a463ec42288ecf09a224844b0895112ee19e4393880784422032268c12108a23b3c3e48ed91f6200fc291872b09a21a04403893b137e29d410e880d86d23e02403c7c902423b647d8845109a23b3c0e2880d100e249c4a583671ee5201e4088806901b04843e48ed91f621144268892302423b3c4068807807a1f6e0e2901c89a33b3c76c8787007e148c268893b137e242c53a82b70fb60da43558e630c1639dc53488370b8e1d2445688930be6077c4c944d18e563b3c76c803900ca005401e80730cf2201c0f387f509a223c4493894b127a0adc12c83670d46086c3d244d19db21344408c36506d62742268c06500e600540f387f5058619e42e2872b1db21e1c01c803d09a1201e4918ecf1db2201c406c97b06d2269a403c6790e563b3c76c8039007a201c7be86ab056e096410d87a51db225ea401c1ad072511463e481211db23ec43c3803f0a46019400a807306c6263c0f387f508a224844b0895112ce171433c8221058e0cec0ef87510d4e20dc3de88ad10062552228c06500e6005409087c91db23ec44c781e70fea0d8c3c3803f0a4620343408451127626fc534821d1cee171c0ef87510d4e20dc3de88ad13ee200e40888930d6609bc75d85f288a31f240908ed91f62263c40682c306c61e1c0e28451124e087c19d883111ba3ce4497445182421f2476c8fb1131e20340e285c5002a0044340872b00ca01cc0f387f506c61e1c0378039002e00f401f8075043a227c73b883111ba220c4018ec50bb2091c32f86b10d6610b405a83db088627844ea845113d5227e0e287f5007a37b44e1480d80ca01cc00a81e70fea0d8c76c8787007e148c406893b137e242c5348e77056e) (ReplayFast.packedGroup 6 0x23843e3887f0bae1da40e19154a51b15a4945c55716d14a2638682f6a4f749ec47152878592432417b813101f14a160e8869104ad221644288a6a46f48dc47052838c32175c93f8768a50318642ea527f910a230293ec6c90b521d9a903c7c7240d22be40588aea4f7221c36552798e560d4c3cb5277a2821e8a8efc69123bd49d65a2927386ce2cda738c7931ce149c68a086c8a4df224c0ef889710520c5a936c633054e020a257c4af0972034423c522981de03c43b7c7730ede1c6a085c0270042042c914526b84da0782934c11124cf03c4077871a90a321443ee444581c203d221ec4450cae10f2932c12f01f1176e0958209066d10ce2ed8433076d498e32c866b0881498601380230289497e17680faa21b1cf42f5510787fe17ec886910707b511de42887f088e311c423b525d8d6e1eca92dc103001a07825aec3ff07bd15d6328865f088115be5ae856f0aea2d7a5aecb750ae22d72246c08909194966194838aa4af1a548fd4437885e10dc336525583f600d4022811922f9494e23180b4a4a344ac3e7524f8bbe0ee2926c20503cd492e27c8110a493039c07c524788be13fc1ec5245811a0282379c78d0dde22ac41b88e30de51bbe37786f7248744f4920d0b5067548fe04780d7014148f610681d6a477083c0ea50cb807e432a91cc57d219d48de43f8768a46b130425e8d3aa4671dac3e688bea46302240564ecb87e63b2a917c4c1097a34f2916c6810e521e5a915d22b180e1cc46b2522b8e461c945ee52298992141a4e2c3f91389489e43f88e0a44b093c0ea43b3a18e0ecc4e25223807e00e421f522182663df290fc5c522d1487606980a6a4371f843f452198d561ea290bc73b05921e7c90ac6592291484e07982e6a42307f48be515786fa08bc8ab870d0699483e1a4834b0e1a19843d6520d8e661dea905c6610699482634a879ea40f070c2eb52058d721d7c1eb8600a407071439785d6a4030b0c71351ff8c9a0d0a8fec3531171230e1b991c711861e7a8fdc73b0f3d47e6113828ca3ef089c33651f583a20bf2738c2c91ce240c2890c73d224147ce3d787b10e1a44c28f8c49123df10548d6c6b9235947b639e90c6a34b1cd48d251eb8eaa1eba8dfc6bf237d47a61b987b10cc240c25c7c6ab171d479e3ab91e0a3a70dbc8e951e586de0a941c851e38eaa4782276c51309d9478639b832d0efd477e0e885e4a3bb1d7c30151db8b8e1d447134ce18d5a33828ecc2350695475e3058602a3ab08748a951d3845e40c28e8c7cd119d473e040807d0a7542fe39b90bea39b0b1c19e51cb90421bea8e4c60b0bc9230e32886591185471e37e870522621eb28e2c3d30059470e03b84b8a3830b2417c51bf86ee1eca8dec1d123771a442f551b98d8219b28dbc229068d46d6164871aa36708a481851af811e027a8d2c757234946b61eb846ea3571d6c35b87aaa24f0dbc89351a98c160efc30051a58c3e466e30086070ca21aec86d919b03cd468e305850f0ecd204e4098796a33f1aec300519b837217928cac39b07b118a629686290ef546061bb9190a2f7082c0f35175918a45be3b3916d910222fa1d9c68f0766431a8b4c8b311bd45761178290a2ab0c6417b51478f7623028a2c49d0b8144e610b8638a2671c843078768a25b0a34147822d03d544a609880faa24f08bc1a348178f8a205c1504def8cf637ba892c4910b7d44860e882f68fab1edc3ea511f820e1f9c3dc511d89221054237511b8eaa1eaa155c2ab0552020a88cc3770d7e1ec2889c75d1f61441635e88d0a1ff1a4c3cf50fd89e614e287bc6bd0b161eaa87ac20d03b543b610a8638a1ab0ad41588082a14f1c8c28b876685471f1440b82a29cef1ccc3cf4def87521752681c2210685338610e88aa88e3197c23849c587360f724c7d0a5111d22d6289876689a322d426847bd8d5a1ef24c4c78d232923763c490a691a717244c748cd8b8e37ba465c03921e923163a7918091871e448ba463780a218da45ec36721a922ee2e38d0291731e3473b48b7808a2712157c5c7055d22c63458ce0915b084c4c448a38d4244ca44cc365224d1e9e3c487a681ff00e407f488d826243da19fc78d067d17562e285d48be3171c2f841c9806a07221d6c03707590eae01b83aa875f00dc1d7409d80620272083c045020d04160228104821301140844103808a040a07ac03301e902ae02180aa815b010c05640af808602ba0f0c04703c1078e02381e2878b01241e243c780920f1a1e1c049078517ce2e385f2900b234c402488591a622123e6c8dd0f99220646e888c801f228c00748479146211a3ffc8a30ffd1f6645187d890bb228c42e484f9146213a426c8bd1131211645e88448ffb22f43fe47eb917a1faa420c8bd109920a6420882890432104410480b9082202a432c88110c922ae456916e910f22b4455487f918a230a40ec8c5103921264628886907f20fc424486d907e21b242fc83f10bd214641f8850907b21fc41e481790fe205a400c87f10011ede46687b69087233442147b591961ed23fdc8cb0ff51bee45d86fa914322e437d47cf916e1bea3e6c8b10df5193e450864e80c71f3c03147c58f9a018a3dcc7c500c5003e3dc800e8f6f1edc00750cf86d21aac3c4813f0442433a41dc83b1082239c3d4487191be234c438854286771e3419d43438f1a)) (q (ReplayFast.packedGroup 6 0x285e04580b494234a843654a098fda04124ffc6db2271272e70784e71bf126764558837068125be0978f7c92c7353c3068d5692b3046c2728945820a2e1c28e48ed81ce03f2475c0b922f9234e5d980aa89fb17242e784fc909b21346d686191b69213630786151b5d211e86b8818906701240228e248fe7028401080fa8fcb17242e58d290c1e349a3c2c7090e2a172c2e685090a0e117c1ed47758b5a16ac763461b8b92173c10881d68bff17242e683b88bfb01bc03c80d701ba234a2f0ced71d9a16bc72c45dd88020eda2edc2b3042e1b7a169c03b05a517460988f7c8b4b100406b8435097114060af81631bbd0bbe0a682ee81e309f407844ff81ae12c227ec20f03ad0bd63d088330f090bce7608ed109ce38aa177ce3d02be058c70b8de705a7039c046914a83471a743a0913c83431cf48ef4003808a000c79840598f8a20bc88040578ca219641464055837e0b4a029c691218d0016096924a8007014c0248f5100ae13e47aa82ef05e63cbc0018f4f1e720e6c235873d0bba068c7ac400385e63cbc17780491ea2015c27c8f5509fe3d5c26f8053008e3d0426d88eb0006256400281a10ba20bd479f85d305c23d647a287750bb5001602685a50b463cdc7a9812901b6020c88182051e8a0b8479f400389b6137c002800300aa016416a873b01ea28943f187e5108e21b41d5855f0a390bce17780491ea2015c27c8f5500a6011c7a08f8105e60bc439b873d1e7e3d142358f4f09fa3d64105917889fb1d942e98a6e88d70e6c1dc42ef80923d4402b84f91eaa13fc7ab84df00a6011c7a08081079e0ffc1fd83f921e607ac7ac8f531e9e3cfc01385a30ba6068426d8f2f1f02499439e85c114ad0686002805500b214741d7884710d5015e02980471e8201247a88fff1eb2015c7aa82ef00fe02041fc81111e9e009c07680e503d63cd479781a109b6287c5048515142206b40a38f3685df015c7aa80491ea2011c7a08fff1eb20bbc088812702563cbc7a287810eca136450f42ef80a601247a88029004e03941ee8f2f0342068c39e83b91e9e136c50f8a170eca174c7a282ef1e7d068e02980471e82176c7a28765143e25bc26d82e11e9e3cfc2f083b8834301247a880471e8217f437e87371e721cd496e8f4f1e7e136c2e98a1680af01247a880471e823ffc7ac8053025a0ff4088853701ca1cdc79c87770e6a3cbc7a78f4505ea3cfc17085d312c5014e0238f4100923d446fb8df500a604b427c83fd022200a493385ff07b9014e0238f4100ae082410587811e8a3d547ac8765040e01247a880531e6e05e47a5899d0342140427f8f570f5e2a3c0d6836706d6297c4e589450af242dc4ff41a1808e3d0402b820904161e047a28f551eb21d9450f80531e6e28d40d68511145d015e6fa8df700923d440238f4100a63cdc09481a11e8a015c088802724ce17fc0f54057808e3d040248f511bee37d402b81bf03d605bc9238f350bb60bac7a481511e5d06860298f370352014c79b8129008e3d040248f511bee37d40d081eb004e06fc02b811083433d540238f4100923d440268df71bea17ec2ff92471eb2499c3b2811111da0f3c041405789fa140438d40538342011c7a080491ea237dc6fa805709fa140438d81bf00a607ac0f782070412387a029c0491ea237d46fb850109fa1c6c26f8f5508d6011c7a085fb248e3d6402987651e8a176c1758f4902ba3cba029c05300aa01642908dff01e1015e7aa80471e8201247a88a310bda17ec2ff924700ae3d62078c7f30345015e6fa8df724ce11ac0238f4100923d44029805500b2015c0788f450eca287c088807f024e3cbc0d184db0fe63d3c426839b0c3617441dc40f18256176c08882cd01e21c6a518cf55008e3d040248f51138a3d3c97390f31ffe3cfc2f48f590ba6285c518851314dd4b9e7ff92e702561e02973c1111ffe009c3c092e5841207aa517cf55008e3d040248f51145e28442898a5f248e27147a784db1e5e4b8e07281270221491e2fd85ff0ef511ae0238f4100923d446fb8df50b3616bc2d28f531eae0fec22f924709fe11ac1ef8029005617ec2fe811100fa01dc0f390fb09621a2436f82730da94b860dc81d2a5bf035404f4607840e085430352dd83ae0bd41088602a5b70b3c1198346a2f718248bd8600a5b317ac10890c6a5af1a5c12e52d5826603da940c72125014ab63aa92ac8db3036c06e83908dab1b6436a866ca5a70134025819ea5a30dcc81a52cf8dc60e243c052cda1ca020c3198780a5971d3489e51ad882a124c8d652c98e664822963c6af0c461b72962c68723f54b0e343879ca583204c3d146e5a3321b8e37286510dc54afe34484a50db923162e388c4a57b1ccc3cc52bb8b161ec295cc75d0f5d45d634f85c70c2a45d295bc3d70ebe140a95ac1ad0b7938b63a58e2ca56718643b352b18c321da2957c08d069544262e59108a55b0dcc3d652aba316239c89e52a9a4fe1d9a953c76722da17c240dc81b11814a9689e86490675133e40e887f1c4e0b9c267876aa5471da4950c87f11514a7e23d86dca53b069c29485c091a31ac446847cf838a1f3c3e385d6a28b162c8d550bd835645121dec3bd080a42f216cc2d90f99076e10881daa5370b0c3e65299843e0cea94bc69323f54a56305929385261b2a948c1ad251f16342df515591c6) (ReplayFast.packedGroup 6 0x4e7407390c924760be29cec2c9250e075403e820f01f20be29cdc2b70d161b829ccc221058e209e0ef831104de448c4135397a03a090478f52898dfa4a2294ac6bb05124a5430151018c161b2a253c0b108e1128633c87270bad0a7625384a0853749ec0d1829b053a238c8809123008e010c13851018346238c3e3922511c221fc93d86190e824e543b381251b6a20b488053958c324dc691b81a2a15f077c8579370933b1e344ce5393842e18fa93dc69d0ce2068c30c927aa723321409f8d36a71f1d543d6538d8c1e224a9c5c2270d1619b29c4c72f0c324da29c3c6a10d5635829c2c79d21724e0e32886fd0f594e061c8838f05260c64951d2a30d954dfe33e872f0c324da493f9202a6fb026c1ad8f04a55f029404792aea6f71a5411490d2a6f318649bbc36b26d2489c0d1537586ba087414c8f730486202c46c4813902644f2539c4ab14e54dce93c918923f94dc63068892a6df06b41ba8390a5330b141a79298a6d70c641c64d4b8c32352a9b4c31b0e8e1da2733c5c71ccd49b6318926ca20f082c88353538ce64da272fc1311cbd0b4e32982d2a2eb1d3c8ba52ab8e9a4aaa9a2c12526a54d0e1f99344a6230fdc9a1526f8e824c42700c0891c01042e038810a8ddf1d4493743b38d1e0eca322c6450ddd4d8e163936aa5971a74965533988024ce28d8c04d2361431610990c4a5eb02fc97a4e05817e381270bc0bf1c2d37fe08d8dfe8bb71a2c2ed529d8b124a7285ec58d217918a63ab8628a2671d0c899535b8eb64d8a9a3c12d26b54bbe10893468867102421945f787fe17da940c1332491387e2028e1ea4bf082c97745fd8ca617f2912c6712501234e098925e918b1a9446248bb841a489245bc7491175226608a88b6855f1d24157488d8f1a226207fc12f01fd205601d888c854302f415088d31029337e0458cdea4bb04bc92440038086000a235c3f908d5285e0658a16a37b1d6c92e51958e7a46f232ac3f9232911661fd84588243195409050e1837243822fcc3f90bf1405601e9014a6db1b040598290a5570d9c9558bb6a6d7087c1b3833aa6670b34999536990264b2a9b2d30d26ca439c69f53658cf24d946a353678c82190c92153658cde1e729b1c59524b94d86205853aa33b084c8ce535f88121b6c9aec2150c7d4d6e27d811085e304c47be82f11e694bf61da92fd07714d661f980c90f714d5e06b80a6a6ab0fec22f83dea6a71d941925351810201fc0f3802702214d3e022811b04f947b60e991ed03a907260fc85d3036a07229a6c7350bc94d2e2c98504850b08c41428094a693195c23a53478bbe075a9a2c5a3089a122a9a1c203024a09f29a0c0d5262d4cfe854848aa67b19843358478a67719443308256a67300fc06b84350106007c1db533781a202d26efc2151bbd4cd606e82150db60afa2fbc5f708c20f6a12fc0d704bd4cce165802ca49b06e492653318d661054344866ca36304a48d851a7858e0c5c8d3833aa65f1d7443451b58f2646d2996c73321fd4cae1fd83daa18b083c12a428fa462038c8624287851e198414353298b8e1a6c8a95327a0621cec32c879ea61b4c0c986532591be42cc8e653238c2a3502990c72b25814c7e16490bea6134c2421d4d8fa606363a8cbc2ad232d4c769818d3aa6370d4419e531981a64c5e046809ea62b06b498a93038a964c0a98ac1ad261b4c346988d8f8ad2363a989c74f0a2645d2988c71f25814c3e11088bca61b158c985c55d1a754c2634b809f08794c1e1e0860d11994c161e0860f11994c0e2ab85511a8d4c061f6839908923d6297fd17d10d6148271ec3d91c7a0f7297ec68f0bc9492e224924a8b07167c29f8582a5f706d40f052f9806e0fb48be52f787fa020a97ac0891c0903a63b8877701d1097e21a80a084ab095432c825ea18b43140814469826e11a2979c5ed03d54bc6010809ea5df17ec0f552ed880a0ee2029c1d300a6075a975c0d301414ba6069809ea5cf0e6c1fc83b4a5c310d4258524f880614ca925c3e70785491e10b8082a47b0c94908c82f0fdd477e04280b9015945e634286de885310a41d5510581da0442871c08b019602827acc4e907853d5610890f89e9f1af43d84f4b811a232a79fc0130036020a79cc0110032020a79ac0e901f13cbe1f3844909150e761ce83b69ccf22cc44785f49cbf03ec17582f10e3538f635c86029c57023c048866c9c3f177c1db4e17889a02b2707c405249d382613680aa840b08149704e05889602b2700c2650155337e065809e88d300e4069808288bb1174234866c963f1af43d945918e3e1e5a2acc5912209126624c855891231a1444845598ab22c7c2ad855f1981126666f855884ff12642b485570ad6330213ac27504fe19b26ffc4e70209349e0fb8d268f8b1f1441783209bf700d408d804507ee48426fcc025016903c606280f09bef12dc2588de78d12110a6efc0dd21c536d601b83ef22f936b604480aa9aaf1a5450f4d4f94ae397c74682e31c09352e30a8d4a9a53045407081029a4f0c14190411d824604747094a6f807a00e412e42d38cca1c5c2e485cf0e02096c12b82d314dd2a3e2e485cf247929be17c81d694bf049c07280f894af295c70482dd1c01295e16f82e11cc128d601b80351ccd28c6518815d029637ea518ce09028e38c2517c01900ce028250fc7010f3d)))) (q (q (q (ReplayFast.packedGroup 6 0x43fc5f28adf0a9a2f0c9bf8cdc97eb03cc1ad8f8e962f2fd458b90c31b5d434e96d868728ce1e6487390d30e0a076411a822f069223b4a17836b20ce40747cc82e3155a4e5c11d92df209550be5988a9f170a03cca174d879b124c9c6c74be59b0e2f946c5937f160d51c618d82c306be484aa37c3d10749517e026804b0329516e01f80390885515e29d8508a89b0daca064d899b1250828cdc2a5289936266c790e71b1141de86392e7233536262a89457058e1d1ca37945b0f1a1c8c3b1947128ea14c46c88d8728be35a48c885c50c3222cc2898635111e230483b8d89060a1db2a3ad46f1b2251ce3ae9222a74f1a549d35471a8b6362a9e0d3c127b151be26694218aa2311a266cd8f21ce1332322c3510c891336a2b82c728420d9c0d184cd11be1a743a087231b0e4e84325813f11795086a2d85511b154f8ea1081a28c8b0c6c1b382c70e821e34a03864527c551b61aa9362a74f0a949d3546b899a068aa34c21f2555519e34391fb056e0e441c68135066e176e107933b0bb551960ef8835104a0c42a31c5511b21518630587d295bf153456f545f897e12f46b4545d91c21ea2a2dd2c31b1d4f2e07987cd2795516637e87988be718543a3913710fe17cc1828768a8af154464a48a18d4a22828bbc49322ed0c061808768a8ab18546dbc88d1b6e224aa29c35d102504ae0958110a83f1a14a0f5451881212c2a27c4cb1c4d51361139284a897087c1ab922d23120cea954c61925524892a24c8ed01fa0b441a453cb90320b9a407c40f279509c64078270a88f082c0f6544583be17caa21c6150be151063a09172a87f12d4716542f86924b6c476942ea87b1a74716543b856e114237bc355043e19dc37b5439a16a068aa1bc5cb0c6a3b82a1acf9511da3f72a19c6710532480c6bccd7904854bae04692eaa8630a4c18c83929c2b07149018e1505d14fd6359849327ea11ac21d4847858a087c0e28341108e0ba2a17c1d9285b07141ad8f74a8570ab48b8524386d21aac1109242a84f1864338869d11c6509c4438aad16620a6436554278c3219c43a08723284d50a614c927aa84f238c47084cd0f8e21fc16bc5d705ae1da2a12c2d70bad133630c85c50e821e2439188e311c21f1c43f84cd1c4d1f3e3a087890b8a18643e75423a1ae220aa10c8df21664a62a0fc61d0dbd5076356840f22a54f9e20993e6a8370adc1c85419855a0a1aa0bc0b30339505634290c6a34748148d192b6a3ab10448ea480d86ae087c340880ca82708841a0405983fe01628d4c7450a2612f4430887f09d646a445a522d86ae48b28e8c2c523a249e26c4cd8b0be63622a08d06f20e61d9482e41cba79e072aa07c03d00760bf2379c6a9081e1bca6f6c1a31bda4f622fac1df0be950263c49408a81b1aac89e53f589264fd476c540b8d3a19cc4095407906a501aa04c6450df6389c8c5940791c24a92322c64b0c8950160548270a807183c899916d116d50060ce8199012602d29c5c6b527154596381850c8f231e4435f9164a44716543d74989827e2622285c75d0b2a142a6fbc075007e00e40378df724453b6634484931db14ffe2498415087d2c7e2cb8b1ea7fb0f548bd529b8e8e4a6a9fdc6b70c0147de34a8d5723ed4fe62cb91bca79f00fc01e85ea8397072c9e744ed897a13b29fbc5c70d4a104c45553f599be11ca37bc6f70681458e2c69162a7e71ca43c384bd27a90eb62e983ac83a71cd40e953f181e625da8b1c49122c54fbe58e860d16414fb63ab8600a7d70dec96c53e9881e22aa9f3c6ad115513363b384cd24494f9602780510c114f7e9ef893a8fff07843ff87eca7c71d1c16184cea7c3077c45145f38d3618543a185f2a7bf1a442f353dd8d1e179a9edc69f0d954f562e393d48bab19f42ea43b180560ec40e948b58e4622d29dac72327694f661d49224a7af008407c48b58e8a22d2457c8af0d994ea603f807d0c7d20f641e87ee910b1a7c30c8671075211fc91288850d914e9e11393a9274e438412b53d58e9e389a508c6710c3228449c451d7a246221c13786cb03ba475a9e9c6b70eb6180a267c723099d0ed620183b484bb195c335825ca7a300f401c8254a79f44349e785e489db1d1427645bb880616ea9e7c40507694f362488ed8a3eb1cf48fa46f78dee22aa900c74724011a0e04d868304894f2e34188aaa79304c492453c784520b248a453c58826150a8b5c69f22d54e8e0ef93a29b9f08bc1a54dc59bb237143078dce887318646e94431886210e433652838ce24a0a9e1c8850d954f063e68882a2c710548b153bf81aa029a9dec6510cbe10ea7e2c40307713d767ae815f1f894eee35086caa7731d5c30141cb839600b29dbc7350c3e46942f285e907f20e6c34783b49f8b3d740a98fc49ebb3d740a68f68a76b1d14289876a87ab01441ea802ca767020429b53b18c1a375a9d7c47b0879220644088a4a75b18546e153ab8ace154466d53a984b6438c14353a784b6438c8fc53a5809a012c0ce53a38e861a6c30a85f322da1da29d0c78b097e22ca855d0db0bca42ac2f553138e464c4a450c7530b8e0f0473388a1061e219427752d98b1a02cc0cd41d38bd64b640e9539f8e821d2c69551638d82458a1a6c22f06f60d32866c73b059243329cec08d0149481e30c87210ce249ec0d1829311c6481c12b523b8592) (ReplayFast.packedGroup 6 0x4e326cfc37926b533768b690a697e71d1c163878d1b4636745f98b80998f1d741bc922297e718549284aff858e391a57dc60b0c2a33746cf48d18b0e2342572c2210675251633a916a91231d7ca3b47b59a621454691464387360eda269d0b322a22242262c60b03423652261c67515c9068e26981a327220c7e2a5930a863b046c4a24223890a11520d1c367063e2bec8e68aff09a62fcc0d187210e464f8c8cd813f261e2dc20d1c4d317e60d9c0d188df2166238443f88e3110e1a743a382c70f1a15445128a21027e4c3c1a18b710c86192c11282232336389c6a884c509864e5430c87b506392fce16383670346237c8598bf3027e4c6a5f9c55117b52bee18f84d306722bec2a88bf295f70d9c0d188df21662bec57fc71f06b22e1257dd46d15fd22468ff85428f0719fc9f4431f89a6224491f8891239a2bec26992b3280e134c3a3831f0aa6331a18fc367058e2bfc3c182b711c20c7c4128d5926b20c4418c92d8a6b3077c9e08b708f070d9c89e93c10f0522462a891cc8f07381c4488782a39b134c19c8bf32869331e26983670e8e48fc34291cd28c21a6435786b5227a238c895939115fe331c6ac8b71056e12949ac8892a39b134c3a382c7239a331c1aa84a524864e9aa1ac4d3272234ea57dd47b286a4acc26993e3247e2beca4283670e8e1a6435786b5227a238c895855728d551ee2a89435a86a134c19c8bf325664f8c91f947b290b5184a03547b86ce1d1c34c86af0d6a44f4471912b272251ae6ac938d16e15186269939115fe331c252939aa86b134c19c8bf315f550ae15b868b1cd92bee95984d327c62beca03d3911a8d48fe9c88d5e95f71c8426983670e8e4e4433d85c5083e2bfc6af82b70d1648fc73681c319f21aa4207913d11c61f1c57d85d728c22dc29f1cd5127230d64a3d52b3a7224acc8e684d30aa2351c6af8cc7027e1294344930f274f50ac5b85391883e134c13f52b3a39a134c19c8bf31a7547361ab947a978b197c2214afb8f1a1aac11088aa95c3164c95b4aa98e4a4da22a0c78d043e19dc45544d3a1ce134c2a08ae11b5e0d9c0d188e110fe2aa434a8bc5027e2bea5e2cd3327122f4257dc3670346237c859869d117a473410d8351240e2f52570c6c3290915061b390e7213e0b1ca358afb0a821cec9048b090a9a2b822a0c367058e51ac873854095f70d9c0d1864591be42cca3645418c8a2f12269c3670e8e0b1c19c92c30f3a42e434a871d0e762ac4a039409103a134c7ee854127222fd45f544d3a1721c743a38367058e1e7434a92c30e762ac4a0490e7213e04f4a1a84d315f52f5e39092b295f70d9c3a382c717ae0c6c1a893e324862bec9d38b6c9b0f1e3c6c3548586ce1d1c163821f290a1a741aa92aaa90b0d54921906706ea2db29f1c72506aa4f8c598940695532be49c48aa8a51f126c9474ab186aa0d44558523f856e095499d923ea74f0dd49d3523f84ae48fc9cd548381660dd415286c123f147de0d691f6a9030ab4a3fc3751005224630e88909073462c47388390f7e13042be87a90c8f191c2a14251894a0942a3ec375051151ee3a3871f1bed51e630a88c4a7c74f8c0e28d4ca8ef0f5c28651778d6645da266c55d099951d634387d2a89b087ca265471894a09faa33c55117dd2f9e354857f0f512f165f3854d17894dbe35485810f512fd639182c717e9381e355936e9bef0b1c1b393670f2e37dc70354639f2a3dc40a581611ece4914778544d8d3a4aaaa17c6570cbe1b7a9fac07900ee0cda128c6892855092612482510cd94dbe3548b62a6b3182c37152d9835a0e525f9cbf325b1431e152936e97e72fcc9ac4e57894a1b8a5f9d0d31cae15a49fa8da28bcb35cc5c08bf30b8a171c6ca8d9d0d0a1cf430e88910bca1abc863924d0caa1812928c5c724a2224aa13c589284e14a42de5427857629cca10c589253a17042929198a83f18943af86af079e18029fac2c70e8e4f045c086ab0442490c0ac88bca7b312942df53c1855a4dba72bd0d30ad20d9c0d188e1058e51ac34e87890e8e1c8c6ca93c11ae612f4a048e270c9606b445e814b1cad4f061b381a311be42cc470887f0e8e51b458881a103a2182c9b887670632143c890928904ee1c6452f85890a0d4d662b4864517dd4c3e355930ea3e316148f852d98aa24aa62b48c9ea4ff153c65646698cd20a328fbc37525b146a69ec927f2711434e2669420a0ef0d6c7c7c21d05321a0a705c7230b8a4f02407c80f11c5072e342873d0395381e9b388129bef233c32490d7176d2a7e20a93f4899b2a7c266837928c536be39d90b89b131c8ca384d878d8247da266ca9f06e2133266ec75f20ed2fd618d80f306a20b9a5f9c221058e1d1c39184bd1c4e20d4446815906750c7e357941e863b1d9c36486cb063e0c749ac4be58e460ea49544bc38d2a1e725c2c69d26a52cc640e82e4962b1a2458a4b178d5e46a258ac03f00724ffc6fb4a9f953e5082285c6610a152a7e6c48a9f1186363a54fcd891b1e4dec54f8d8717ee0b0c18d8d890e462c6ca2480f306b6382c1738e0710324a6c25f8d9095bf0b2417e80e7250d2a7e6c48d8f26f6363c6c390e70ec63624869944915be362496d81d9162e2c545988a9f26fe2e1258ac74706d65134a138bf317ea2c5256fcd8925b607643b190d322ce449c4768705162e)) (q (ReplayFast.packedGroup 6 0x1cec0868cf91a76288c98e948b0e82354438286fd07aa143ca1b88e32256146c6a385151a5a30e40d18c8906e2474c1a49031046a08cca3581412919146e0d684a50b850f5698e868901e21cec0868cf91a76104c354948b0e82354438e86fd286e238c470885510fe1d9c305860f1ab21abc30083bf253e1152086c4470e7603c45108a25263a107ca4587411aa21cf439b871d021a501c6af94410ce21a745eb8d5511c6238409287c7110e21fc91285d70d921b2c1f781fb019209f442d927d0915043698e80f129161cf439d87010dfe4cc41ea949a81e34c74a45873d0e761c0437f855101e20434686933107aa10fe64f840d834631421eac68904522a7a086c0f10aa23544a45810d21a61d0435487a311c221fc853860f0c161cec38286fd149a36743578b170c0235cc62881a3193e0dc41a49031046a08cc0a083d4821b4c74a45873b035a12945268a51021a35cca108c51295e068c1b88c9e821b4c7439d825117021294354868929161d043c48d510e3a144c25e93051b3a1abc95f939b0bca182c58882bd021a218c46388e309da1db43d4830718a1043633e85c50e3a1c0437f87c719c2175420683a70cda46bc21f40f18aa2522c6a8873b0e3a1c0c37e8fa90d5247c42cd81ad149e292c6d194410ce218645eb8d5511c6143c28c851b0a261f1c4438d73244a175c36585890a0e136c0fd80f1021a043c07c8f6ea3e3522c6a8873b23e13ea62a8948b1aa21cec7d491f1a9422f5c6d14fa98aa24c74a458d510e7a1cdc39d87030dfa368c68694410c322f5c2c688e30a1e144c3e38d73244a47c428384db0c6a297c7d454af835a0e42a56d14d271952ae0d18b38a953068c1ab8abaa94f068c61754a58346308aa51cc77034630aaa50c51721a5527e65681a318bd2e465b18b7723e22e4295fc6af257d52762c291a2a44f0d545624b37a44e068c59b8c3704420a6aa4dcc892933068c61c531d8e7609fa913c69d0d562db26fbc73b26392f5e3a09441244e2f5a5a6c3571bed2cfe59f83671699525e0d6928ea7cf08849f354958c761b8aa47c7030dfa16242864a618f120b1c5308bb6a917522c39b948f1a71524e1b58c4ea91f15a4a47549186ce313aa47d48b0e6e1cec6d34f2381363c8aa46c66127f9522e39b873b0aa2522a2a0c5c506ae150446b8ee2a917155c6b154898c1a2312a43c60d210152162a68ce8a46f0de491b54658e9a37da6a8cd510e7a51942ab8d32a3471c7438191a2a8f7156c869547787a21432a33c373206219843d951c786e6471aa32c5691aa151861568802a2df1d0c8b788b6a86f1aa42bf87a29aa31cec39e8d510aa23652a1ac37f246f163c3d74d558e8248dca204d4d98b212ec6544b658d3e1a845b248bd843e22f26a5cd4d1aba183c6aa49639a96258aa03cd5f1ac618646a84cf599ea33dc30c8cf29b9318543068dc8a7ff01fc03e86390f014fee1fe83dca48f10249234c839932320a9f4c6bd21414f8e2bb874b22e53b3e1bc8ecea7970de48f553b38d6242829d3c7410f4532662a88c98a7230b0c39888b2a6df04dc04183fd080e11c29b4c40922714d6e2ab8c98a6b3081c0de827303cd496e3f587fd24b5021604280aa81ef04bc07b53458fc603d27aec0a5014e4e749df921d004201dc07d8f5c931f263c449534381363c62598cb3111a946e611791b88bcb1a242f245db8566176a98dc5c9286d0eb61f883ac87631a3c1d8530b817e4d0a95bc2032689380605e8e00821701a408552b38e964dba58ace9316294a8634493fe9bdf1cb46f752038cfa480a942d0f90106012c23851558e42455270dc67d2406071470d523f8c1e371a911d401019e06728ffc35106aa2ad277fc7c91ede05a477f51cd858e519457f50b18b1e0de45f94ed595ba495c5e04e958222008407680b503352fce3d787b10dfa206e328879e8c971d6c9fd4417894a110421e8575082e4bb495f45e5894a1b82266c87310f2389c8c5864b0681132e249846e897713342f2878d058e1d1c25d84cb10360c6c5dfc5670aa22f0240dc513097a1c8c3b18bf28997179425d84cb0ad2159c66644cb897613342f2881b06a2439c265481b8ace2efa2f2c4cd09761c8c3a38763058e1e342f284bd0a26206c18d8bf3a76a23044598e951daa04e49d98336903715a4266909f28cd17962b484bb213e46a2265c31b099a12ec391874717e617142f284cb10352fce2a88d6a8bcb0b1c3c693ca899b13346d7827e899b15a426690b10b1e12ec94b91a9097a42c4391878d235644642a88bf317020d942f251a98aa235ca858c1a3252e382e2a88daa903712f425f84bb10362f7a5fdc6bf21412fd625286b127351a3630a860f17f508ae34693ce83a30adc8ca81d1250a4cec458822b04be4e6a5f2c61d0bcd2bee3e190b0919319c4434c61917ae4a84442482186f221a225dccc7034615442b4855d1b56434c25d81a30e461a1c8fd8bf106a22fd440c882121ae232457f93691706182ca3a481b8e461d1c18d8bf510361daa442c69f09061b2225dc1a30aa236943a38763058e1e3484f8cdb15f61a3434a8d971626382c5f28619110a0d5425d850f1a1e161483992b70c692bee2a881a30e46427c66d91fb17e22fd48d488211b2e232439c8afb26d145b61b28b34a2d71a348fd4e47a3160d02138c1df04e2) (ReplayFast.packedGroup 6 0x2e4614c894496b315446a246f58dea150a3d2c5cb0b9218ea373c7a50dce1bb492046e7a27a1b9c3d24b3786ae4d8a58bc36725952a7e3398796949f1d34952426f86ca2bfc0ef8cc304dd292e078924d03ce082417b4a3984220752437c1c51cc9191e84d886f098215f43238e2c944f1a9489749858e6203cc17448ffa78e0b248fa93c9224120ee046802c8df31be437883691076340a464d4a11b7a14446c1473d81e200f401d82fa85e303c417b82f105f91cee352930481e303c41bc86fd1042522c4c2923721a61cf458f87450a26354439d855b149e19c443485451a191cf6a45898511fe51eca45898511fe5284869873d01e2354439d86fd144e0ce425d8a9f185620846cf8a4b14722322265c41509952a7e39e855901e1289e39e80f10e761bf45138c170b2a519a513c73d01e21bf42ca94670e7a03c46a8948b130a289c47f90d3153e1cec6cf8caa953f1d1c3078cdd2719293e2a28da294731d0c3a38c5a8e7b1cf4a458985149e1ceca4589850e7a28e2527ca4f0976153c61e4a4f8a9e323251cca391885292e62f84bb1959289e513898501e2522c39d86fd1f622d0425d91c7169d28e625d8c92944f289ca45898528f62614078948b0dfa3ec45ba8b390b0e12eca338b46944f153c4c2c98511fe28962b185571a6128868c48ee2930b37dc47fc0f111831bf491b410d8e8a0f04352810c8e7b471c078c0f10e761cf46b388ab8aae34f2447c5892569218e357917a900f0ffc1ed476d8bae08e4365473d8e7603c439bc5691c151bfe1b8838e8db312ec6294601897630b2242cc61097632ba208ccb50976319a185d1470b210c0625d8c20853712ec60e4271984a068c63940f1882203c2086c60f254d03c6a45810d01e20c042b990d30afe09c40d18d510e760b5438e8c2b0616307c8b18b41090a1aac11083690536317a242c0f1060215fc39d948b04e2068c615810d0ae6525c8694301a9161cec20682718e7609c42088301193e474c5c04301882209c408680f129161cec2b9857f0afa434c24283010616474c5c88b5886171534086430184e21044242948b021a03c42b990d30afa1cec1808b7708da458c2a68ccc860303c42bf810d0e760c2c2a683008617474c5b143019aa2522c307871d06020c2c117837b26da07748b7430b86023544a45860f021a1d042e2873b0e3a1d9c8b788c1117e4e8484d915b06162d02180c6a31aa2522c307810d01e215cc869856d0e82171439d871d0e061bf42878503077e17c4447913722564e8447088c70c02458c5a087410602456a300d1d316b11216a45810d01e215cc869857f0e762d3c63b91630a9a31b2208c569021909c608680f10e7609c4242841106c64aa42bf857d0a9e31dc6498c170d560434a4587411aa244f447188e1225621fc9c6949d19311046208848584e20434078948b0e76434c2b9855b193d1046138810d0e76104495481ad0d560434a4587410e7649fca458d510c3219c438e938088231cec078810d082215b40d693a5295e4a3c242857f135a509c6384485835a26dca138c8c882315f4954427184c20434078856d29161c141b883492366050413884df0aee434c0d68411090914f684d9160882306b4a57838f251e0cac088922284e314f4086873b04e215a462842718a7a03c42b6870506e20d240a092db028640c43308271236606b49d28411021a522c3a08d510e761c741b586010db20e2c18c93950ad2368a36cd3411e3e419c0b08ff48c0306b41b891b30e7652bca139067149a0d84482453d86e21c1496d91b3069205040a190310cc209c40d680f10ada4e9420886ab29161d0439d871d0afe14f4a579427251e23fc500897f07a31a041e8454186d6204a29ec0f106e246cc13881ad0ada0984242c38f07220ca415f86d90b7d1046086948b1aa21cec38e8411090a153c6218d7f295a4582242c0f10afe0984086873b0dfa45ec2a78a39238a3402208c6ab0e8235cc61e8b030cf20f461b58361102509c6086948b0aba434a086c0f10e7604342b985631a750436a458271082203c46a882d50e3a15041e886790672068c4038369166e52a42ea942b02190f46078856d0e0a12146188c33130a260c0868c0d0afa0dc4617834920624b6c0a08143005a0f44a478183267912162a086ab291609c46a8867901e215b43a085c50e3a0dac8b0881311c62384895887f271a14f463e84850afe15f463791a318f514f6355878906e246cc818821b115614f41b08af48a8309c4208928a84e3104439d8d3b0e76522c61c81a319122dc41b586ab144e288c078856d1aa21c1437e857f0afa33e46968371069240c496d81410286086c33093fd005a35641e8827101524cf2208d48b0e7610448e9949a8823522c20891d30ba91046a4580f11aa218040d18c31021a4f04a419163186e2aec60d869d08221502300c0f123a631f42bf8c6f22c6154c63445d598fe068c6194485986a068c9ad410d986215fc61140f1821a522c0788d510cf2155c2428c7d0a37068c618448586e2474c8d98b6915ea1aac1eac36124dd06de9818d30821b15a4078c789291635442e2873d0e6e1cec16a871d01e22894510810d19f21aa469d841307aa501c6af94410ce22f5c6aa88e311be429409287c7110e48942eb86c90d960fbc0fd8239036e12140e343d581e2))) (q (q (ReplayFast.packedGroup 6 0x27a47564c578cca194c12b927d18ae0d747424d4d9d02378c7594ca58f0a376a62bc29924f92e262e485cb17262e5c3068b8c891f011c38487010ef6123c5c44bf79baa31940ef8b9a946b1c5c893448f8b9e172402386530cb61b7c15d82b703aa1c5c3328383068e1c043cc86dd0e121dec7378ee1256a201c75682411bd628d4947832b2672123a5c4cee115a349042e485cb0c9248fc6e84a8395060fdc1fa8ec695073b2c7694a3d8b96173c9724a398ac615746b34a359a9a372a403c5c90b964aa46a944ad8cca1c5c2e485cf0e0212b23c2c5c90b964a9a256d23b2291123e7708eb90ba639ba0e0c1410286452a023c785008e0cb430d85c90b9612b489c840903821de433286530e021e7c12b8807091e3ab24ffcdc7241a3012247c5c9091d201e3328717068e0e142e14785895a011c2e485cb227210240e087790712170a31dd16d177517f62e48b9d181232d415292a4895b011c3bc86530e0212b42fe863b066a0af45c4463b8e12196c33187150b9601340258051150611cc2848a05230a28f22f0cd5b03be30ea256c0470c6207043bc85cb0b9e085c0f5865b0ca61b8473688070bc212b42e5804d13522a0c4a6878503be28f473e8e2109ce39e2256c047065a178431881c10cb6194c37084ad0b96173c10b81eb222a43944d38a81129628a40ef93f11c0517860e0865b0ca6011c37084ad0cca1c0456883351711070631d83630b9217846d981c1008e182c3328653065a0e0c1b7861b17ee329412b89d3163518ee32d81c10cca172c2e7821703d60a242f08c570b9236cc023860b06321c5c3298701065a0a945fb879f068e2c6c161872f1b7e27a470d45fd8b92172c2fe45e18bc207022fec40913fd178602387790b96173c10b81eb0cb619942e486530e020cd42fe8383070a2b44145879f0bc20344204926d227117f62e585cf042e07ac32d86650b920a242fe82ad26d1070602387790b96173c10b81eb0b9218ec19683350c3628d42fe8409227228e40e08e751d6507062e48b8d129607047374e758b92172c20491390db6378e1318e8897131e7c9364a398b96173c10b81eb1d0128d638b85c90b9636e46d98b8918ae2fdc0ef8e751cba0d940e28ca5236e2c6a31dc0470c160c6433285c90ca61c0419683830c361e7c12b863b146a36cc62b8bf71b7e2c6c161872f06ba386a51ac047065a186c1c283350ef2172c2e7821703d6172451a85e11d0239bc20481df22722e344a581c0946b172462c80470cca194c19683830c362eb412b8e6f038a2b1a31dc5c90b96370c60191f5164117f6023832d0c361de433287170b92194c38085e107121e7c1a382571d5a123e9478e6e83832cd44a681c5259a17f455240478b96172431a8217234218ec03f8337258a102c1ff83e30d863a742e781eb0cb6199438b865327361b8451c8389070617841a380470247018c594835915b1018e1aa83611969011e51a8e491d4e3a847308e731d3e048c063804703e6018c0e0885f0896123c6f98cdf1bc54cc6405824693a7480ca11929892f325e412189d2a63b3ce404f47a5881608543d252b58b92172c95a8b1ca60b17242e79224a51f27a49478c0893d327a4981c35d06ae2eea74ec5c90b96085c9814de39bc63a742158ea0a607101431d430b86161da297bc20b03d14a7e2e492f7196a4a3c94f52f78b923dcc1ae88cf1cc2435c0e2929919514afe21a83b693830d744e052b5964e183c5904a919506183c54852a99ab6183c6b252a7a7623732952d28f16524a7e1a78e60a51f37340e28b28a4ff17242e5927ea5171a8434d8b92a4ff2ffc3068c029a331a6c34f8d18900f172c2e68806a483172c920527d8b92172c9f75267880617fa920d2410c3218346ea52418b92172c9d68dca812f039404b5225841a0752906c1c5164547d60e28e6e84870b14397821f038a090c75182e4a3e3198c2e486530b9a10048e6c4410775471e307931aa38b1dfc20590eca26b44d45ac51a3843a50ca8d0c4090f4945fe6038bff0c1e300a8b7c5272419451e60480f31acd39c6078940f1ce144de2c387aea26b434c6a4512f9df23f340ab8f009df305340b18ef8a127424c7b881631de1424e0af9092a243101c8d050a7a1a62d62849c1691e0140868299021047a3c9a845c65126913f9e01d8039007a3de4784815b1fcd3fd6038806f007600f403a897714ee430c5144fb1a1a6283a7d4c35b12e116b62d685ab21253dbe318863301053d5637e870313f939963cc84b29c173d4c6fbc4532115376684a908f08963d5a6dec6b300a2012c20a917e9b433c9c7f0814f1f4526e635493a6936726f44d98545137136363068c829abf1adc3ad93e49abb188c9f64d5986be2a7a6a8c03d1ea927f602680510a1927ee4fe89fb00593516161831b099d3396248843c99c3138c2738fc299bb0284053868b1c55330e02892f6995719ac32c945a9933035406e926299274fd41c54c7185920d22636c6a704dd20e635586e68c9331b484f8d5d0ace3392269c57d098220e4269834311be19243d44c6d9bb2155c6d0431186ca0b1c89a831105264daa61ac4c1278922be33a86a1053222bc3414b5996b23632513c74f144d30be25e874b281130b63a487a8983f1d448e64c1ba53242d495940558b961d7c1eb86b911221c6c304926700a9) (ReplayFast.packedGroup 6 0x123c38485cf031e1c542e58eb90cb6198c054808d04be11d42fc850d2632355c2fe85cb1d7217e493382f28bfb196c33180a908ea33f42ab8d008b9f38640b48dea891f123c764844b1d8116ee7668edd0b463b5a179c2f30b76138c2728e248b773afc2748e28808f147425680a91d72196c3318e531bfa173c23a8e4f089a172c2fc8dfd0b9e393c72981690b3e378402385bb0bfd063e026818e808f1c2438a804713ea14340c7c0ed031d173e2e485cd08020edc21a85ce8bc337f42e7c1691bc114760ba8e5889fb17242e692ec895b3ae407385ff00fe03e217ac4010bfd011e2b687090cb6172c2e782f51a22011c3d991bf02e62d840f78c2703be390a250ccbd0aaa3412247c44d08a63af2208c5cd1d7217241dd4347861e2492150c26705410b4e2038538850717242e5884c84df4f5c04f42578ac2158c66c41e19ad2158c6b941c38a3a5284290418f8b9e173401c883a824f07dc18481e0812f182c3be40638096013c1484047808e3a5c0c78063060a172c2e78097091d03ee3659143153d025e0318363008e03ec770865b0cca17242e5809705120ab40938634831f070c03183630b96173c0c781ef1a9a2d0a0c7c04700c60d8c384865b0cca194c3808289012e1df436f818e80c7018c13782830e121c04023877d0efe102c4d485c918b2199438b86530b961e7c1ca8c67026e0b4c12b863885a7196c32986e101b649b2141c26f0b92018c62c80470cb6199438b86530e021e7c633818f0dbe1b848d082578422095c17b8ac713822eb2137c0630387269c4d480470e121c5c2e485cf0e02070c3be877f024e085431882b7057a020c0ea813305ee353c5d641c38e02194c3cf8c670b92011c38b85cf1d5a063c15b82bb158e07541ae82f71759063e2e58c5d0b9231648e38c64824f1c242e485cb0e0247143be40fb808e1c2432987010c161f4c3be8ad0812f172c2e7820b03d5018e137834700c63a6c04b87170cca45240238e8d038603ec74181c081f7011c07d8717224e2cd207dc7170cca452474681c30e7a070204bc0471d1a070c32d86650e2e172c38081271c4603ec17b90f3030a063c718809705162d4409f8b8281f703ec1ba8b34812f1c5c2e485cf0e021cf417b82f91176025a093c0fb008e3a3438b85c90b96173c38080450612046473981eb03de0a0c87890f303e2082c6f98e8505ee3aa405e897517fe49fc308881681f7172c2e780fb1ce60dd40f740fb808e3a3416a85c90b9e0c2471182d301f601f409381d714ad0b4e16a80471d1a17242e585cf0b9a039452b861b03ae3aa404085ef1d3e043c1ee40fb830a05e472480fb1461070e026804f0821018e031826f0e2e0ccc0e19127039a30241ac8bba839b0d7c1a88cb483872e741af8b3480c709bc02387170e020bdc27e87010ca6070c031835906aa1e7c594406380c612b45a840638e021c5c329912715b21e7c03141c38b961c04023871705ee43cc0e1865b0cca355c0e684a105a64524a3e8b9d06b22d42250cd570b92172c14982a5056e2e345ce8b97171219e494584a089fb172c879865b0cca17242e7806b009625340ea82a5051512869e184a0868f172c1998dd704de2e4c1a383751d350d1e2e58717224e0d6464143338ca6287a137c26f04c20ccc0ef8371068d0cce2e585cf091d09be13785cb0b9e09840f783331d01104671183091ce50d1e2e585c91b86199438b85cf206246dc6018b2103b221ba137c7090e02011c27e877d0efe102c19c85cb0b9e09840f786530f3e09bc96c8395071a04dc0be81a903020d1c0ef85e0868f196c33184111be239fc01e8d51042239e423c808308a62812137c7010ca61e7c384804709fa1df43bf840b068e088419c85cb0b9e09840f787170b920a4c87682b7260a0bdc2fe86a703be09bc9478e5c8bfb17242e58dc31642274c60145e19bae158c6dc44fd8b9613f41308bf70976178227ec5cb0b9e0984247c1ef1d01104672e80470cca1c5c2e486530e0239cc12b82f7251d0d1e2e585cf04c207bc74087090e02011c305877d04c2172c5fb84bb100d0cce64181df16a1090e2088d66808f011c7708a3d008e196c33285c90ca6172c3c2824306661b7c5688dd118c20cb40ef84fd1cba095c4ff433384861e1418c86650e2e172c1498383068e0ccc2478dd118c232bc3a886a706ca4e62247c213091e04e419b87170cca0e0c1a382930e02194c3cf80470632196c2e486dd056e0af41538407233229dc54b891f260625e2199c213091e04e4023865b0e2e172432985cb0e020cb4a078ad10dba0af42039199152229da121c785091e04e4023865b0e2e194c38083330426090c196940f15a21b743e982bd080e253404142438e2e19941c1834704260a4c38086530f3e123c09c83190b922a3c2fe833713d2371c5cb8caf180a0a941a98243164527a638086530f3e123c023865b0dba1f4c15e82a7080e253487243338f0a1c04329879f008e196c33285c90b9e1b7c5688ca5172e0ccc1968a3503ae3014657825706a627fc73047858e02194c3cf8a3d0cb619942e485cf0d864904199832d03ae49fc62b8b89146a1e14144825706c64a7c93e47858e02194c3cf8785054a27a262bd241065a49fc2e785c90666075c38086530f3e1e1433287170b96315c1c183471d5a0d4c6c68ca893d3)) (q (ReplayFast.packedGroup 6 0x235c8958259047618448ad8363230615b4037807300e201d42f690ef0e3e1d043b482af116e0efc18287f712fd22ee3ee885b875a240a3eec56904751c8e33992c08c23292411d854f143908ee475823b0392240c2a88904847708ec544885b12e225344f38a2304b200e401f87dd139a1e4c117872311c226a445d92a10c2122ee039807513420964542937f14e217e434791090c211c8e43f823b14462a244a689e70fba273442d897104b21d04391803d007e449c38289a10eea2aa43b5860b294217a412888ba8fbb0ce43ee49a9807200fca2089b9150a4a84500423b8456253411d8925942a1544520423b935224944e0823b0fcb427c4a9423b8e4209643a0867d045600ec01c803d00e601d496282770fca18fc18c869d0c324a0c951823b047a3c6a3f2d2c523a61f924e0c9d9252e255a492c9a9007600f4a1680f3124a260a4d4c9e5252e25b40e2929712da0d6c50e803b007a43024a6c8eb0ace25324bcc039007a00fc8088f17047a41024bac1c91221253612c8a1d1306068c4d891d312ae249612c81a3136208ac50a83ad1206449c9bf87050f32286a475ca2315121f748e9877500e601c419b8971007603cc7c6485b90b6096245dca710c322a12437c045223d217e01c803f1e56421c215909690b726840d191d31399216615690b6909b15e44dc483f8c2a29a241dca450c322902185c71f05c60b8418548338b8a39121bbc1c526f909661bb90eb04b1201e11580731fe91ffe1ad813f108d190e39a91ba84b31ffc5148807123a089c4bb80f3007600e401e803f054a3e7c12c86910d2e190c53a48078ffe28a41bb823712ee03cc038806f007600e400a803d007e01cc03a90c31de229dc04d81d30d1e27aa3ffc3770ff300ec01e8d148d7f0ea404d8f108c870ea44f543778d7e0ddc32147f781664cf49b643778d7e01c400b807506ee28745fd853b141e444c1c09119140e46442cb851514320f7440389ec86ef0ddc3fb8bfb16b11fde1bb8bfb21a50dde038801700ea166c29d87f90ffe1fdc26f83d906ee12ec4bf883323022652419c517100d0dde03a801709be0f6428b89ad06ee46444e18807878242323fbc7f7222626d23fbc4bb0fed1ffe2cb91188ff3151452447f7a226261a3f2c9c7097626623eec9a1097627323e8c24111e51ece4df822b13991ce64c9822b13411afe35f87388f0b19e4340890a8d7f43a48ab80730d7e0df4117801503160a448c881ea8eeb26844b8831b15111ce64d38a8d1452474c4bb831b00e601c419b803b00724fc4773816d1f151b7e2a88a528c87269c5148a8d0976274230dc1ad0a4e16f2309ca0b0ae6283a308ca010afe29322ffc97712be15cc4ae45f9807a00fc34785f88bfb480c1a78d788bf34f3c2f387350c79173e23f9486875b0a949e8422b8e7208aa0e4c2270d2a29ba061c04f009619ac32f8290813b030c11e81c90ff21fdc41f87d1075a002c04e45cd87f2190a2ddc14105a20d322dcc0d107f6118c6fc83da8a3b00c402188ea89fb437c8fc81e6895b48840788f34891f0b847c9446b8a1e0eee23d85b885eb194c380879f26190bce20483ba85df0e641e1418f8ffe040a08ec3eb22f9011e75c92671d720bd475c85c90b9a194c02386632399011e0238eb905e6047406381651d41047675c84ad0bfe01ec03685c908d6123c1798047007e0bbc518851d023a1c5454187750e1217242e5818f262e14244198d570b7613f42b48d7d1afe28dc309860f25fd16ee28e815f139514760af8e1289fb1c2438087e50ef634aa256c4ad2492011c0a6804702ca38c2256c5fd1d71123e27e8eb8891b1cbc70a448b8aae332a208c56923510a0e071831c808f011c72c8eb90822499c14185b902fe37d2141c4fd1bea05fc329865b0dba333c77085bb05062d62208c2f51d710eee2e485cb0db643b2023ceb9008e0eec717848d05e6393c05f92671ca216a41f98411083e122c726844b0a39122e05f85cb0bf2111c245441185e6393c054865b0cc617242e683b700f60fe405384731c9a355c208448d9c5e055c6f043bb9d720eec8f885fe8823112c25041e18a9607821ddc0a91d72196c33185cb05e60eec2fc89c50b2611d21ddceb9008e123c17984111d7a38cc1dd80bf083e499c75f83f30b52122e245848d10b1104602384111d72198c179865b015211cc24786530e0212b42d9879f0a1b173c68285571a2512b638a866305e6196c0548473091e1c24286841f095a02fc1f3817b0a1218442cd848b10b621643f58bb325ea381471b8e1d000e37fa308c1810e12196c3d685988bfb01fc2ff45cf8ac6152c686450d81a6029c6ab84a1894232fc2ab8cba894315542b58d0c88233ae4179848f0942499c2e7850d083e1042286c7150e12140c331865b015211cc2fe8ebd1d7e1434854930a8bfb17f476384e30a7e33f22fec0bf25ea1f7442f859f1e5d173e38a87090a06198c32d80a908e638dc7198e3509c6167c2dc8cfe8a3b4cfc97a44a19c723b041798ec907ce02fc331865b015211cc24792671da216a428687dd10be122c20f84a08a1b02fc91844a19d923b442d485b90941123e179848f1d9912b61798ecc891f172c22385f908963b0a1ddc5c90b9a0eea179c5c90b9a100495f404781523ae432d86630b9612b428e80470b9e023412f84750bf2) (ReplayFast.packedGroup 6 0x15a41ea87a713b2097474986e684bb00e401e825d16291f763578d5c8f4f15a450d473d845229ba373c9050a92241a322c22110710f562b4864507a91a661ab86e68c8b03c4017892f13b211d450a87270c2220344d843d58d0215a401788110e9a0f544a0896b06d61aac2ffc72b28a50f563ca83d5054e1a244ec43d5805e0f547b988cf2136458449743d58d021e84017892112da254c3558e930bfe0f52321c71f0e5625b21d6c6850759187601d803d1a2a2592308c03b007a03c486443ad807a00fc5f242e5807e148c3fa8a68839303cc4b3416181e6254a02cc73508e900be017856900b100be0e483ad02c224648e98971005e29c402c8259807600f4861402f82c200bc39a847513ce07241d6891923a625c4172805882c307241d6833900b200bc11587330f3e1a4c0b0894d0c260b944ef4161839200bc399879f0d261e641d691d300b200ec01c803f04b20ea430888f312ea19140798f911dd205840d68f6a8c2301648e983ad005e1ccc3cf869304b20ea401c803f1e45096601d803d12a6430c47e41c980b200bc12c87890c221ecc4e685c50e5a07243fc88f912a207144bd874d05860d6c07982e910321f3425f89b68c2318444d08611039223d4308802f0ff2016439c894f0e5a03cc3ff898a8c2300bc1d686430c22246495e89108c23016434c872d0b8a187412c874d007600f410f873d12e20d3c0e28a610c2213547ba473d8c3a0164017803d007e1ccc3cf87990d2625ac4f1834f038a0ea480b4699805e09e411587330f3229aa321c3ad00b200ec00980110c3a190c4798145120a03cc1a8813f1ebd191647e86c300de00fc03a89070972121c841464384b22c5c32282588c3b1fe40174613923208ac4854611923225c49b194232159133e3a68b4c88eb00f401f868f0bd50d36079896a86071a7436542e5807600e4079809b1de10a7e01e803f0c8509e601f8a710a462a1202cc059005e0964038806f007a00fc03980751306285411585230e6a4edc5118a1b0bd217ac87786730d3a182c32886590d22240c13c89571ee60d7439588d7170a221c1b1918684f309648e989b103070d84a344059807200f402c89830306288c771849f13b232ac96b83611205060e017932d13b209640178e770d0e286c34e8695120600ec01c803d01363c2477881c502a622f40c1405984b2233c84d805913061d34309918f0f4645cc4d886a9143621644f6405980b20c6414f856d119e426c12c89830e9a09e489e836713620eb40d691d31206255c0e28fe684f300bc12c86990d3a1aa43518a1b13da28643fa862309361b74371865704f211d214fc8cf213609644c1874d0f4e1e8c1b1869d28c2286a11dc9110fea243202cc98310b6233c02c872f0e4e08ec511405984b2233c86b805912ae08ec5118b3723a626c211dc957213600bc12c8183162e4b1450d418392ae39ec4d8405991aa20740e282c306b60b92017c2590476184438f88bb005e1f744c181a31362474c4ab8f7306ba071418d82c3166100be45d82590476184438f87410f1201c401f80731352235443f802f066e016450a899312c20c6c1ae829f0ed501660398071005e0cdc4d488cf21ae235443f88d7110e0c0c11d88bb0d020964308871f0e8201640d18983129e265494c83630306182c30e87671332528434e86cb035a0c56149838a8307016411d861104b2068c4c1803d007e179c347831480b300bc4d488cf2136235443f88250606096411d86110e3e00f401f80590bd2179c37e87030ca21a143478183069a254c2a6895c869b26a446a887f04b208ec308871f0e820d343b5831b06290d3611d88bb06ba01cc038802f066e26a446a82590c221c7c3a08789007e0a7c18ac56512f90a7e40e831b0586133c17384db1d21060e3a089831432255c50d860306360b0ca2081dd0ed615b418a850f020213942838a0680b300bc4d488d510fe096411d86110e3e1d04305876700b2144c4c18aa912ad01664d488d510fe08ec308871f04b21d0430587670a1e1da4467909b11ae221c18188bb0d0200540c1831b12f626544c3822f06de1aec30e875f00b226620c1c9a911aa21fc11d86110e3e09643a0860b0ece143c01788cf2136235c443830311761a0400a896712a2256c35d861d045e0dbc3af896b00b31a743659441252a0a4c2b6925f051a445c2828183069900be4d488d510fe235c443823b11761a0412c86110e3e1d0401e803f00e601d416a80f123a61fdc88685e90d0a1a3c305863d0ed21d9c18c850f0e7a1c6401789b1138e26ac289869d0d9226d423f8ae1135900be092802f0346260c47489990a321a74365829f00b11fde50a8993097626fa181c23b11761a0412c86110e3e1d043c4803b007a171c3fb88e311c2237c895887f0f763dcc3cb8357129a23ac45b87690ece0c6413b894f12ae0c0ca2747f78fee26a611d86110e3e22ec4bfc68106c21e5a4a6c96123a626fa3fbc259047618448ad836300de01cc03880750bda43bc45d87410f1223543fb861511d629ac50a89930d6a0ab425d8289045e26fa3fbc8d510fe235c443912b04b208ec308915b06c6460c35188bb0d021c7c3a08769055e22dc3fb8319060a15e42248fb10d9251844cc48eb8b8e00f401f860b0c2a179c2f4868501e2266450d896b06ba35123fbc8d510fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123e13c806f005e01cc15f803b00723e240b48f14847f01bc0178073057e08ac01e8a6b1216258414c900d101641220e5c56505b608ac13c8259005e01c40378039007a01cc3b1848f066e072c15f823f14d6242c4b08299063640fc80482411e1d08fe13c82590e42127c11f829926f223ca11fc07300e21d8c19b8039007a25ac48881c50636403c11f8f02893f01bc13c802f00e60afc12c916111c221fc0388763066e0dac3a0927b12d6244418d849e8397123c0d1825906d6159416d81cb0d2a4f4453782930452176493d87b2891f0b6c24785eb0d2a1cf22f5c2db0396096435585650e8201cc13c807504561d8c31f85eb00de00bc15f871d0fa21ce2405c03b007209041718ee48fa300e401e87210ce2186480592a31e26411c16e87d08e3b09e44cc45eb84f2266414993d104b20a6447a448f80e609e403a82db04561d8c31f87410aca09640e5803b007a1764247829305324f4430988f911e61c8430c83690e0e4dc416e82df1eed17663a0827904b2271c2eb896a891f0b6c11587410aca09640e5848f0f6625842ebc3510e0d123e039827900ea0b6c11587630c7e1d0412c86ab00761c84338861924f61b2c951836911522544424848f0bad159616d827904b21aac0e5803b007a495c3088277063215943a085d913321ce447a87210ce2186414c92a28bb309e412c81cb06d6068c4e388f928521eca2b2c2db0c22495c3fc82590d5624544cd89c906aa51a216dc1cb007600f42b281cb12e217ac16d8279005e01bc01e80730bb20afc80645d983961764544872504f22a1412c803d007e202c5388691101a179a2ecc2db007600f42ec88111ef117660e5806f04f200bc039871d057e0a7c538872f150a19c42f582db04b21aac01c803d13421d348b0870711c627343e388870aa617643668f050856279a408c71d05b609640e5803d05be1b9c1c189a106d6407238ec5eb05b600f480645eb839609e4542853d04b10b6e0e58279150a096416d853d85260a642f54425829e3f5a16dc2db039600ec01e8d77039609e454282db084a246414f8a710ce200ec01f853d114a0c0c2e98f9f05c641a22f5d3d11231109616d81cb04f22a1412c86ab0f1200bc0378039007e01cc11b821d0cee071415f8a71209e3c5474387350c9e11d445389e7084a429216dc1cb00722a2416d8f1527a22464120904885b7072c13c8a8504b217ac53882db24f517ae0378279005e01cc15f81cb150a096401e803f0d2246542f585e712e21c74406c60b26ee2682405c72503964de44d0464f807a00fc9e785e90cde440229ec1cb04b214f44d042db86d6268216cc03b007200f47bc81691e1109e613c82d900720b6c327823d1e39193e16c82790bff17fc16dc039007a3b7a13cc2790c9e0b6c95e92c50fff01c403987f78f4e0cdc37347e5807600e401e8f7904823bc23d3c03b007a0b7416f8f788dcf00ec01e901305c63e32327c27905b64b1412c82d9007200f43278951129e0dac1b893968c9f09e41aa82d885b7072c01d803d05b625c42b2c0f104ee43244d0832d139a068c54442db839609e416c82d51f5109e612c82d9043a1b0c0e5856505b6193c13c8a71075a1b9c53e4707858a490a373c1cb15121d044b886ab13421dd41b582c3104d193e0e582db0aca25c416c8645838a17fe01e901885b7159416c803b007a00fc11592bd0f323aac80c8f9520d21c7416d81c512ae0ea43f242db8f1225845368a1505c20b6c3a084db09aa48ca2b2d2c504b20b6410e86ab039618444d092ab1399127e390803d12f240242e9876885b300e401e88b1093e24543a081cb0c26171416c92c511e61e241ea88df1206241425f939111e90b6601c803d05b1127e0e58039007a4af416cc8b11231096612c80f1005e00ec01e90c91246249c0d187f9128509660e5802f128e248412c89410d0e127c017835b05b223c224fc02f124200ec49780f31f2909660178259125d0b66017835114de08a44934259805e248401781cb128e08ac49d86710d3a1b0c397803b007200f4039807504b223c412a82932592250c31f82d90e821864951848f85ba123a12cc02f0396251c115825912750b6601781cb128e08ac49d86710d861cbc2e28789007600f401f807300ea250c31f87410c324a0c2eb8f77203e220c26a82d884bb00f401f93dc8397127c322825d0aca193c0e5880d053217fc4bd41cb8c9e159424f8645005e072c493464f805e227c2b2825d0ce6193c4bd8359099d193e24f864504ba1a7401c803d06d617fc9a9829304aa23e40d1861d1229191638e87290e4e11d450a45ff893e0974339869d007200fc8b088e3110e4ebc3664565893e154c01786110c8a17fc490835d0ac917fe12e849f0aa6184432286730d3a193c4c189570e9a0dac2ff464f84ba1b0c24f85530c22191414c806f005e01cc15f803b007e193c7c284dd2089193e24f85530c220d84322c25d0ce61a7401788f111ea240c479874d06d61ca41af88128acb00bc2b4892f12ae1cac12e8a9f119e426c8b0881087ab00bc1ea88f08aa700e401e822925ad127e3838565093d133e1b48644884f154c522442386ba19fc2e281c5084e42b4211842d2662193a213c35d0cfe220c44591531016109c12343d5a2c223d20e5c4cf1245019603280130022005c0e5425d8ad6) (ReplayFast.packedGroup 6 0xea63a8939886bb058404e8a85005e251c13483790b2e47ac8de89a115121dd453e8725274509a6134835d039648dc4bb435d82c225ac0178921039625dc00a807300ea1d6c3aa81e912ce25b431e8ec5129d0b963aa923685b700bc00a801700ea159211dc831152908ae46790d710a60d020e4c1cb005e252c305860f27a624f20b0c1cb02c207247678976839302741538651007200f445881cb039208ac54a8919255a0d3c4e6422b839618741ae88f9255a24720e4c09d054e1a2401f8523007200f4458802f002a01cc0f387f50392268449188f5132625f44ca8787043a1a9c21141c980e600bc00a81e70fea00fc2918039007a22c404e81c9128e2464538900114f907261618073005e00540f387f5013a0a9c328803f0a4600e401e88b10d86072c3c381c9123a23c411d890b255a077c2688ffd0ba640b20e4c073005e00540f3809d054e194401f8523039601c40378039007a01d43228a7705ca24ec95681df137e3c2c7fe823d0b9d058601c803d116202740e5802f00e2004c00a807302c22a344b6891515120d7432181e7066e266c16181c914da071475a8cc70221072604e8a890f0e00bc4a1803b007a00fc34283ad0bce287453d860b0ea2077c928902d09aa3dea0b0c039007a22c4038807302c20cdc4a788f3013a25c40e5897706c201cc017801503ce4174817830506f2419a0b0c1610d6242840398071066e1ab40398071066e01d429d905d0636260ca50906e82c300e401e88b10396247404e81cb152a0d74017894b00e201bc00a803d00e601d40f389a7066e0c6c8079027038a077c53b83ad1501027601d803d013a3454037809d257a00bc03987330f3e1a5415f86b7124223cc24f867a813b1adc0b08071007601d41d4809d12be25b429d82db12ad02761d4809d0fca07241158795007601cc03a92c524ae18fc48a86130bd61c747d543a99b5e027435b816100e200e403a895f12da14ec4ab851702ce3ca204ec6b7039200ec01e809d04ee25b446183a912a1027601f906900723c7401e901902c208ac017806f002a01cc03a86bf258a495c94b863f03ce0afc25c9073205e4124836842b01391afe0388073066d1ade038803d00e60b5485d86b70d7e4064170833720b91afe85d82d50ffd1ade85d82d500e200ec03987f71f291ab63d386e68cf700e401e8241a0923c54120900c8bff3ec452e45eb805e005403981e727a5173e1108c6c8b0f271c32489990976286a247c71d107d108640d87ac8753255c25d894e869b18648d142db8a2e3e9a16cc02f0442087c478426992be15744ab41c984d2072c0e48a8d02c22994038803b00ea28a429d851727e23e9a134c1cb03922a340b0822b14ea01bc0398075258a4a5c31f84b9150e27ac30c885e8393072c3fc87332412201c48e416182c24af41348161265a08ac0e5806f002e01cc03a81c91452276450d875521ee0b6c4f684b314320f6c31c847f0c1a45bc84483c1140d07261348161265a072c017806f00e60b644a589eb150e0d3448e82bf053207221a6d2c902c10b660b0932d005e1d5487b834d05b224a42a68932869b27542a689f085b301cc115807502c21d5416d863900de4cb487b84b304d200fc35682d913ba291452183a90b9d0b6e87b802f002a005c03a86b7091d0b6625f81610eaa09a49968733045601cc03a86390ef645bc28782d90ada15344f189db260e278216cc7550e66206c3d542698456058450a932d13be1534520416182c208ac4924161805e05844998551125d05860b08a490aa228720e4c039007e1afa0b0c1cb02c242c4514416182c2072c36f4161845600bc037803b007201cc03a816124ae4a5c962863f057e072416d83a90c3223f414c82d8839301bc0b09257005e01cc96282bf00ea08ac31f929700e200fc1348537039220ec3838a2a84d300bc0378011002a00fc03985590b0e02d48d581e90e3a40e482682651e99072603a80710a6e0724289854d13b507260398075045618fc01f90850bb21c720b0c22b02c20ea40e4854d0bfd07261d4867b083e00bc037803b0072004400a803f00e601d431f85eb0ab2161c05a84b3235607a438e8def1f3a3adc7908f4d210240e4441834d0392108413493288e3b18643078a788bd701cc03a863f075201c401d803f0a6e1c7430c834d0bd628ca38ec3a9121d1c1e289908482c3331c0b085511455058603a80710a6e01cc11587070c7e144c0b088c121fd058601d89e302c218647d247079d2615444ee45ff941601c401d803f00ea23444ae8537145603cc2f5c5131f3517660178015002e01d48a285658d6e1d6c247d1ab0b0e0f648bd43d5839627ac1d48a2885b7286c1d489e285b33c4c0b48f8684f30da4110898884b30d540e28afb253108fe1b488b882c305844ec41cb85b608fc96481cb0aca25b434a8a6f045227241a8825905b608fc96481cb0d2a29bc11489c906d208ac53682790c9219c4330821b27a20a4c2b2896d0d561c1c45c873f0e9220dc8eb8a7a847f072c2b282db04f2096411f85d9122a0b64399803f0f3e41a434988fd0752240a16cc2d905b6072c2ec89150e66096413c8565047e2444338848f093e1aac01d8039007e0b8c3cf8ef11f3e1a4c2e988fd07aa10ac93845d984b209e42b2848f093e0b6c11f81c50bfd127e4b5829911e5)) (q (ReplayFast.packedGroup 6 0x494a02cc3ef075500f607882cd05f900ee08d810480731a14315934c805f047c27281c3170e226200bc26d24d600240574015860e34a2009c6890d5e128c31286dc802300ec00b83590076004418c8039002e072c77188d5119e21fc86b803d002644cc02c80150bb2269a00ac03b0072005c77188cf21ae004c46a887f00220c64039802f002a079c3938aff0e8e07243b44059805e24f457f89948027004c017894315fe266a01ec013002e00bc2ff855b13062bfc497403b80b2005c2b489b08023004401e803b04ed01965108afe807f0de48c8403980b200e400889bf01e211d47bf8016807300440e5802f00e201bc01d8039002a00f401f807300ea074c032919514ee4f440f3899304ee22c4149836506320cb49c98a6b27a61a841d48a6880cb074c00b8011007a00fc04e8065221a242c1ab899315fe20dc8c5888711b208ac536816114d61a8414c80968457164400b406583a6005c00880f100ca242c23a88f511fa08ac48a835915fe4624851422b802223d4163803d007e03c42f4860b00b2005c3c3802f0c3a187c2684065813a074c110801700220d5c115870f058201943508299012e229c85988050682055c122409780221c3c386832d01e2025c3654065802e0d5c0e9825d06ca2bfca25918b11b21e5c0328a148457005c1ab81d3005e005403981e70456229c11d825d06ca2bfc8c588d90f2e1c7c0328a6c84bb264c34289988477004407881cb00e201bc03980750d861a8414c86cb0c9e182c53b8a6d27a6123a115c01721661eec57f87970e3e266a0e9c01101e200bc01e803f127644342f491950ca219bc34288f105b2005c1ab802f1282248c163860b0396252c039807503a6235c467888721ae0cec1b190a1271e24dc31e888527f224aa0e9c017005e48b4497409d802e004401e803f0cde44343c24065807a00fc00880f10bd2182c8868685002e1bb438f8ae50c9220dc30f912b1332224c53c40598c22004200bc0110c22005c04e805913ce00bc4a389cd044226840e98aff106e20249e889190d06027400b93d1123200bc4a389cd1342074c57f8837225601640e58a9500220a64542806514e208ac3ad875514fa4e34544422b813a072c54a802f128e005c9e889190532208454241d3813a273400b8039007a09541aa8918802f00440e9809d007e465400b82b71509074e149809d00b2279c01789470022246430889cd134208741aa86830f862bfa0b0c09d054d016604e801101e211d400b8a850d1218444e682a713422a2425d8a22802f027401789470a7a027453886c300e601d4009863f013a00bc4a386a103962a54008801500e618444e681e7134208841b293d3215e29f2009c7f90023097411d8269013a00bc01d803d002601648c8816103a608ac0088947125224f4339801712861d0c7d5830b2045074e01e803f0bd24e0c2f3401182c20054039802f047601648c881e9053e00420b0c23b00b246440b08015007e01cc03a86390c7a09ac9c7865103a50a7e83e826d207908ae11d80592322004c12e8161091e08ac00b8a7b0c1a29b200bc059002e08ea115c9e10c1a277a008c02f002201bc11580b504d200ec01e8f3d1e5a0b8c7a3405986f208ea009c16100b2004c4cc405982c20a7c02c8a6b0476182c2f5871d0c9209744f18017807200fc9c786511789004e0178161128208ec14f860b0bd629e40ef8751013a2a1402c8a6b0cf21e1c00a8011002608ac00b89fb04d20d8c1b989c704421ef48fe429f82c2016400a8011002608ac00b89fb047601cc03a829f05b60f6c31c8a7906a6331c5194353807600e41e08f2502d23e8214fc161045601bc03a84b7053d016612e816113c608ec039807500b217e48c883730b0d0a7e01f803904ba058421e89e284d700f401f807300ea0a7c348863d0bcd097604e822b04ba15ac500425d80de01d40b0822b083e12cc0178039007a01cc135894108fe097415f902111e10976017816104d6250423f869f013a251c33f840f00de01d4115841f096608ec1348015007a01cc1a9856d07aa097446b8855110e115436483bf0c160d7432581e9127a17bc80243d5807e420a12ec67f0e561e5c216825c86bb00bc01e803f0c16174c9ef4353805e0584135894108fe01bc03a822b083e12cc11d801723560f6c1a98df721290d4e017801100de08ac05a8f5284d709ac0b0809d084e2a12135c06f00ea0584115841f096608ec008802f016a00f423f83531cd239ac79d826b06f2406a135c67504ce09ac4a2941d11490d4e01d8fa304d20b8c836425d807600e401e8eeb05c63c1a11dc1cb013a08ea115c1cb005e0d744a5825d13a2088404e8a9504d20d4c1628161150e19cc115927884bb072c0b0835d150e027454a826908460f54532825d123a154c2af89ea84bb02740e58a950ce600bc4a586a11ee64dd446b8a75110e1b3436584870c1609744f54423839600bc4a5829305324f4448e43d583960d7401c803f07aa33944f543d5839605841ae8a87005e252c350826900e201bc039807507aa2a3421182bf045229bc4d38691142229da211c03b007a40347c482e320910f5620f809d03962a54395802f129601c4037803f00e601d41af8d5911ae202483b891d053e29dc1ea9068875b19cc1b2937286bb0de435e92bb163e1d541ae85630bfd) (ReplayFast.packedGroup 6 0x7d48214869a77e027c3478e2a90bf1adc205919e802b0454183801524220c8242dd1d9005915968538d42884f0dc496d434f858a0d3c2b29431084d002613280088677114c19d485987ce112419d48539e86112c82848499bb211342248f50848307ec0ff900c847b090476f823c884b109478a44218e1a1c1421048478222065241fc32d071d1b0629686c085d70bac801483d82da3c0234cc1531ee1184629388768b17162c7a745e78bce237a2c3ca350b0d0b0609a80db0581177e10f86988a43435c84d82c706ce293a008c04b002110a61f38f58880b038c1f98283294214821e2c39908510e7622592f510a20f120e7c43501ae1004097825f26ae28bc0418025039e177217fc0d708024b82124c1b905fe013c20285df202a0924308839c907704dc29948398f0e4742418c56718d5209e2a88bf08fef439c64044d3827e134a360c52f055651fa325c6c10fed12ae255864a903706fc0f54811828a517a3a4c74d0e921d2c61f464b8c962b6234ac4a70d2904ee0d2813a819f033c041480d9fda418c2d7906083b7177c0ed480b90163bb40a98ef49017055c0b48f62900f439c64b48058a4e223a3ffc36924e51fe6027820b01051fde059912c8fcb472c4c247d1831205c41c847cf893a125c04147c38cae1944025805108f11ef6196928904ee074c8f047b5976a0d9c5d347b38c762e7a031c6590ca2018a325ca9b06d62ada255c4ab0c951eb61ad90188f5715cc2bf8aea8f4f3ce479f81448df3020403e85328d631aa43d492b30df21d3461f42a38406046405e83eb0545192e5638365154912ae1b4836715310b2e0d281a90d7906c616581d4835f06c40d784ab0d7a14b42db86b0895706c40d7864b0d7a12ac96747838f062c223c2c6eb11990cfe1108369067d1e0e2a88af88a9b4c9458b42f185e203c403e820f1e6a0be21dfd0cd213e0efc4618bf1178e15345ee46a782ba3c02168c2d102820d222fac6a70be90efe87383be897f0c6c3a3876a877f42ec5e188c3077e2c744618b130f16171459392c31646186458084bf0bd62b1a1dfc8c3077e365c84f8ce30a9a354a3bbd0b90f3a1c1490a43bf91861ddc1df879d1aca1a4ca4243bf8eee4b0c46183bf0f3a3584349854d19cd0efe30c920311061e2c33e85c52586230c3cd879d06de1a4c3c184bf077e153461047838f1633245b9938723a91dde96188c31b4a36a430c92030f8e231c9c48c528eeb087445747718e620b14617476980fe470a3adc2c510651d46351869d171d18ee31d836706d62caa39fc2f70596079a290c11b0a422e1c01d418f90ea21e48c58474801307d492d87d70156001c004818e8e7b04cc927473986fe47ca38ec36924311c3e1c6820d05ed1c1e3ab861f0e6a1df21a1c2c7027e0d0a37cc6a318591bde3c786af0d0e19b2376c1a9034a020a373c29927751b9631586dc83571d543bf41a7834e06ac04146df918a453484e46d581aa0afa364c1ad0b1a42f436485c08d9706b42c685bc8d93125c16c430d90c212f49f9830d09dd17f61b585fc85d30dc48d9424785d23a8c12346bf83da07bc040802b07b500460089120838300440e046bd80223dba35bc01119851ac600886e48d5b00449b7469580224a1214ec01105391a460088a728d0700448d8467f80224cca33dc0112339193e0088dde8c97004496644c980221322155c0110555191600890d48c87004446d463f8022222231cc0111b61189600888ac8c3b00448cc46138022457a308c011229d183600891028bff004487c402d802200b2041c011010517f60ef85e88bf32b241ac8aee847b3c7411e90188be32cfc1b58369182917ae55483bf117d17a6513914d2565179e2e2872f058622ca2f1c011080e46322ecc1190205123e33e848e805f0fcc0174259843e09622eac2c91ce1134e3a584d2821b1c8408645d3a1a617522c8c78b27cd123633e848c81d3499c074416188fe05822c3c7932371159610f85fc84af152c12b455b8e5635622a9c6ab0df115261b28c1e87ab0d3c1ea437b8e420dea177c3e505dd07ce0f992fa8a7b1d54a1a45178eba44da263c4c728dd135634e8b64810b02e404244d181e24702256c0f123690bde07882f685fb03c417e42f981e20be224fc0f122a9123e39287ce88eb1e3437b447381e248ea20bc689082d088e34f8222885b52843da442b8f0e1e0a213c72f1c35108e0788ade881f1cc490943d58e5e211a1dfc72525350ea6392920086f71d049ca436d8e4a4de21aec0f1250d0d4e008840b042a36c21a0c24f26810cee08a80e109d2002c504402f8b4600ba192c3250a9225a2192ca0d0ab62942185c73300d20144026806d0dfa1c0ca2b42fb8ca2195c23942e38dfa1c0c284412181e20bea009c6890fba1fd42e581211cc64b1c009935922221b5216dc6271ca90b6600890e48583004492342a79e323cac3b28f2880171f6442780ad00160f0a074c133080614ec29987770ee21de40748e5f11a6131c97e429f820620f41b6426ba6ae02841298e2a84d31d1434f83c10c2a17c42f1845484bb02cc360837b22b908ee3a087491b3508ae38f87291a71074e09984ac839716045eb41c98ce21d1428a886882c3103c34f8454813b0c9404bd211021101d615291f9050e438499d40739f2a056c78e4071804a00a40a2406f81a2))) (q (q (ReplayFast.packedGroup 6 0x21c6209887092eb25d437049bf9f02206a353c1670d4d26e61b88c70828f3e547f981471fb925ae86f828c91730da44b588b8936f1c3493449a993524aca0b1c1631e3926b638e90b5135926a685a833e93070354127931c91a33f740a68ff28c8f337c897419b91a2066a309c2d125b646dc3098647005924ee6388336910713a48354009817a002232fc6570cbe1b723bbc0f105f21c343be46478e32226a317c05722e118b66c585511a8517760fb81ff2049158603f8077096d127e317862d01050a8604482a088cf124c35991790bb90d1618385d881bb0bd406e930d21762d64869898301ba4c3485d8b5921a64b0c873877708ce0efc3c487411a6234949b28d431a7e130449d94410b8a1c842b08619027a191c47083451aaa127c4418e27284a2f4a4c1cd251a9215f4698477781ba4c344c18777077e42ec5ac90d32586439c2b6818d0aca4d942b08d3e9307037446dc4672619158639086190d3a51046aa88e30632221c949838a88cf42ec4a8446588ca0d841ac8ace88cb2c641aa8ca286db3be41b642b985722d6222dc9831b7d0ae615c89830aae32540d18c4686db3bf40ab8fc682c7058c7f940dd930e16b42cc8467261a0db406e819514be206a06ec561261a1664232845b25861e3c06e89a92125037606e88da9363035c4d893568ac34c341c8836da58642ec873837106ea152c2ae8561252e2f444a28d3d1a6e34cc618836d1a7126d601b80351fc9236e13588db136346bc21b49ad86d2340a41ec165107926ae5588ad306b62ed2242c4850c9126a692488ed252e1da2474c8e9173d269e06b9244934334bc62284bb1b05028e06b80a28e4f1ca4393872b17a90dbe117836f232d26768f0870d217d266e15b891c8517079414549998412243a121c2431bb926561b08aa691932e3459d8b4903462e2a3adc72f281114463c6875a8663232469785150a223592197c331065d12a625484a301052626100917c8b5b16b47fc85a91fed261e4c38988932721c45f3498ba78e06348d949899ff616ac84c48dd8b8a19c446e49878b3a16847fc49838aae364215cc2b9194512162428d6092fb068c25d8d608383199438b81c1229110fe2a58563087d25ee5ce8e11196915862a5856119ae336c63581a3183925e62b1854b1b450ae615c8dbe90c71d7c43149758d5e25d24bbc371033125d64b89494887f369c21f8daa92e3102c20386e28573068c62a42b385660ae4041496d98ee30ac9878b62865f0cbc041496ba16a1c724b4c2c3081d259e64d836718991f2666f819482b71f240ad4965860e3e323e4c5a70f911cce399853a92ab0b84806426392aa098c1338f40802b410c7db8f89002a412a1cec3e7073925867cc8f1f029e3f7a212c4251f11257e1cc83e5078d249644c800b0fd9245638f88128283050448a478b8b1e249237bc78b27ed1b9e33b86e6888b045422244cb8b961bda263c6b30995106e20d84c692bb1a848eb495ba1fe399202ac59300a903b60ce93a501da00b2333c65d0cce11e22a7c3251426298c2a78a3e92b3036c25b49578dfa45924a9cbc3261925465ac85d32269253e8258fb7060e410a35fc5fb0d7d25362a585610aba33024a5c59308e1251e27a84fb03391eae3d58b06928b25142a5855d16d125165bc855116d5250e922909292833f5c0a98f88925324a42b4855719dd17c62f8894119660d9463249418be22e6a181d13f22820c0a49ec6510cb20a2249dc93b02b205947e5493b9fe205347ed4937a682424a499d2770d9924be01181bd119524ae86891af069524761968394909321247058dd892330de41c9415f82be24747b8415f82be2462494ccf90aa23432490c0bf01923d0a3d8c7b10f5d2436490890d223214c447583790b1606b4a00812d1d2901ce0398ff2924f0de47a7492586fe50d43d8c7b10e1a482a491c1fb03ee401a214c4490851248648693ca923b05947ca491982d63fca48ac143059e00b20adcf2702b63e8a486c58f121924467f68faf06123fa2487c1bd03cd2436298890ba1764c32481c90320b1206e40d86998d323f32483c14f02a23c72482cf6502ce3bda12dc69704b5240e81285ef20a123f67e08fb5060a3eea47cc32d05ed23d67fb8fa3028e3f8240dc15f02ca05347af400982320022051c08d01450486879881b02412336466816302be3b92479c6530cc610ea0d8c1b105f1216e96d82d110b506c60d8827691e301b4034853280130c2400448eb80f601dc29b48e986a20d7c60b48cd919a3da246dc24b04a619b246cd3090141234e1bf819c87bf0ff41ef48d1a20a0672466c1691df5231e10f899c91831a7468c48bf98aa120c61548bd9f72416c18790268d1b1b0c346861917f122ee0969104898719cc33b84c28873372421c8dc091631cac54f48af87fa43f2029c053005606e471e48ad809e081c04148a9a3be48c4779489f890e120c4eb42278cb208b411391ec819f012c06741b5809e020a093c1b5024d1b4618483228427083410982768d9f184c86c40cb8096032c04146418da2190436740fb8ce61c7c07d4095846202541454893886a387a447c05107f2020a445c0e312b104760ba933c8093012408e488981ae12e2442c00d024d1f4e3e982ad00ad21de2b9857904e309c4685470f86521c3a428c44b25ea214417741f5a052) (ReplayFast.packedGroup 6 0x4fc8638b6318560b1c4d6416188da1d2c3d188e311be44ac8a8816106a20d5418683ad1b3a2fbc58886df29121312186c3551a1a17e409f90c712d90586236874b0f46237c8a888e32256215418683ad1b3a0f0436f948902c2182c6ca8cd90e6a0ecc835430d8e961e8c46f91511a1a130409f85430c9a4aac61541cd80ca179c64186a30e96073447188e12256265c2c083c10aae289c607830d18f9179e03283590bce1c1c39383750aae16043548d99189a259c1e085e92566077447188df10aa42cc59b8bb7161a193415289c108ad1c9e2ab8d99189a17f45be47078aae34222f3c3590e9623043398557099e179c2c092c10e524a341ba88251861179e1ac8673099e30945af83751049019603285e68cf336142ab8d748bcf179c338cd730aa234b2314c5571add187e2ab8c8c8bcf155c2b48d2289db35c4269c1a3187910c62ab8b74881b529c695406580ca116a1a1c40d1b4d0cf6a518d1c839b38b484e8c7280cb07341b18375067a01946338d21196a2e741108dab0686464c1d6c57b138d019619e8431067a073449383ad0ad20d641ba806509a6187a032c32d0e0e2dcc0328d52875b073419e892706ea13b41d684d38e3e0d64269451195fe2e0a1d6cc0717360eb432444ed86b20dd4029872709a720e454f88cf21ae15a433c433d839a0dd41b1833d0c52134c2888c772566238443f886111c6448c2c08b4f195a179c6588c890a2613b49da88b503960c243058ca71146068456b45e78f120cb438385e68a232ee463b92b311c221fc2888cb1063620d2288cc771912014c25e851089a719c416384d30346381c3a581ad227a237c859946d1b4e294423a8b108e5f11b45f7872f170119c616384d30e962fbc2eb8b808c530dd4290874b058e15a41ac82e724862db219ec33d182e30ac2c087a925650cf619e875a88eb03c48f38629123a14bc322433d86b21d2c1738c29167a16048678c4c85cf0d6433984cf251907361738671039a0cf43e68cb51bba34846ed869f0ea606b46d5813f082615ec4e3887510e621e443f918b111a11d45ce8b29054a466c1c58dcd06321c8495847cd90321bc219ec33d08621f3419ec1ad067a14862ab856918f90cf60d182c706b20d9c32492cb11be42cc19e814d1fdd0736338875305ce14844558d21196a30246ee81cd1b561336260813f0af613344e348ab8ea6206463b8bb919621aa42c0831b0f46238443f8835a76a322240cc1a3058e0d9c2698da68a4319c4173852108620b9c33885210f9b187c25d88aa8c3f155c6d445218a42155c30f909d11be1eec64d855b1761187e2ab861e8a431d4c0d182c706b214841b3855726ce233c93c8bec8e5f0d4445c46718e5e319c3e68c1685af21fc39286710c320b5c41947cd985642742c087a991be45444e38c508e5f0b9c493872f0eb7155c607472f91d20d64339869d0aae30942c0926f189d179e703846d0bce1bc66448551193d179e91a8753058e0d9c26987a91a76179c6ca46eb8ad234f2270c5690aae34da218c55719410b9e17386eb0de2130425e84311a7606b441f84e08cf3519457f8b7289c312f402984e106be0d645d744e1897a1bc437584e11902322c63786790e5b1aa42c092c089c31baca32922e886330e46118c3b181a30dc354858106b21c8a173c4e108620b9c383832d00a50b9e0d6883f0ea61d6c288878d058e0b9c1a88c0917b62ff484e85e78e5a487a288ccb50f12179a173c753035a1e341638825228e37346048d670b8a1cbc28887cd106a206457f82e7130a2e7418c81c507260a945944431835a20fc2ab8430932f15a4637443189c2014c21848398ad235822f3c753196a329c2f38bb88eb7348463b8bcd1a2e0d9c16383510eb510c64fb8753086236ac6868bef1b2a179e2f3909c8863187c4cb883917d636942188c9a932f0d7c1ac8bb090731a7c3398753107232845d88581264120e6339882517e2365c2e28838904b0d9c833461f9796343c639835f0861138641284e10aa230e2270c1ad0c3e1382412c1ad104a314430fc83f00a6187c4cb88e98ad230da30fc35911d1014e3ab8735234a187c9db87070c5219541078052932f1c9c54f88cf21364274493c5691875209661584e18ad2308a22dc45b261a230c22d930d09c21daea2c882089c3116c27085eb8b2e249a270d30d0bd64c3427090bb16b2434c63f44e188b64c34270882521762d648698d4321a6265c6a090d3027e130488c856d0ed633c24cbd0d3027e13046a089970af61dae209876a932f309ca2a8b60904b42ec5ac90d31a611dae2a1899728f1138601f845a86271d3c412887f27aa0c4c270876a91b70de481a45658d724ee222dc8db0aca0efc2b2845a8f5b0dc41a487050f3115962b287ad13974b1498647ad91b60dc498690bb21ce429c96d8d3f26f62bdc5e981c503b21eb22b2c8db261a433498685650bd7272c6924565a61a159498687892176439c5ac90a71a7e2f4c6988c330b8a186426085ea8acb42ec2b249cda0de3efc27290708a831cac2a049cba176429a4e4c14d0a85133616287250f1a13324e3c13f1869270e30a86de855f19cc38f869d153e4b0446b88d5225621fc157476786d250e419f42af8c2a0abc2718766938302a414348398e5620e2218c72b28c90246053809f136210c434480910875)) (q (ReplayFast.packedGroup 6 0x15f443884a086032c445c08d0d08fe336216bc2b5192509e68bd83cb07422ea496e825505624d740f3860284d3438c92280770335072e66c8cdb17822d5c60e86730e960d7c2a04013831e004c0e5845a848f175c5b441cb9b5e42ec112858d035a44945e185bd014e072a112c8eb2179072e84992d5225d063e22d818f0396163c5fd91ab1906089412388db18ea323c5a58c130d4a0f04209857b0e9e13040ef8a27112a215c432845508d613aa123c2250b1e236c64d42258b1e46ac641890d05ca08942a88c7b18de321c2bd8413077609a2112c58f2356320c6398c8d193a4c4c63e41cb831e089422d8013031e072c85d82470aa2091c6428c7b18de321c2be84c10602439c64090e7082e12940d68bc30b86143c475873b013e46bc64184190995091e63e909f1061072e0c781cb044b322c2a88ca08397004c0c7824703960d3c13c83690826154464387f70d3a38b447188870f8e23842608789044a0b5c5659257175d0da62a88c6e8397063c0098247191a31cc63e8c9d0a26072c4034247a65a0c04123434f8aa231ea180c5550aa231a2123d32d106231f2112c6770e4218643b688dc843f19dc14c821d0489063e009845b2162004c22d8daf031d071657181a31571063e85d818f038a34bc2a88d74838b0a6c2a886d91b51063e85d818f081a1544276418fa176063c180855117da068c5d2418f844a063c85d8351058a0d3c398855101e6431c8738567038a51d4128860b19a2123456e41c5858a0d445868d93043e19f40e283d502ae091a1a7c2c506a21d2c8638481067e04fc1d684cd10f22bf410f8e46867f146c69c430197b2068c5d1418f844a063c85d89a10536431c413833f06021d1425d91ff099a314a14dcbdd1aca34f467d828b86a2133a0c7c22521760d3c0d68375218e0a6c0c7855117be35c458190e7051635aa0c7c69d1a462f3c579813f0afe104c1a882c50cee231c0c786f485370da42a890e7213e0a6a247c5c5038a1f9214dc4bd177e159c162829b15ba123c668429ba9220a6a1b4c5810d3a439c1b4813f08260eb43df818f11ca510457e43699a722bd45e8828b1a650d3e11290bb06d206b41ba90c7069d0da6676855119f90d3e36190e7069e0da42a88bca86d312f416285511a162ba42478d06869f2f245738cf319ea0d3a180c69f1b52360c593813f0826063c1d64259961e068c55e423f8e821d346204225847e08942a982590aa242eca558b7e84b32db45b490bb258a2cb41a88300844b089484f93ab04b10cfe2a88d0e84b315d484f8cc8844b427c11f90e706d242ec5e18daf04b20cfc11292c315610cfe2a88bbf0ace332c60d8adc844b0da49cf8225027e348c5e88c1b15e9096612c85510ace32ea12ccbc919e62b9c12c8cb6844b0da419f82252316348c4738be6847f427c11f4553970615445b9430196b62dbc9cf8b67099a2cb214dcd711a162c3c60d8bec847f42ec2a9823f0602159c2ba423f847e0d441aa829b06aa0d442b3855517a2495c57a429b8536154476a429b977a495c56d423f86d2088414d86750aaa1bcc2f38d0b1bda08fc8b58d068bcf19d43798cee8537179c2a8829b19ad179e6628cc1027e1d9a2bac5551a79154e2a985550ace2da22a9cb570aa22d5211fc23f0aaa33bc5e5877119f908fe11f8cb8899f1d14266447f88fe1dd2145c619069d08fe267909d11be454485983ad16ae08fc5e0422d845a0a2a277d4630d4e01ca218c0f1086110f62ba843d138a447221cc4391b89004e22d801309de154a2c8caaf12f5154e22d9291002514861a88355156513be248827e88eb15f46214431865e1dfa1a1c5c10f024cd41c9430da3ee505c45d86ca84f31d043a58c90839b1d2c5bd82af16fd01963a085d68027116c03293b300ca116c9e080130de2004c0e68b9d1b0a34846d583ad027e21e48c5888d18cd0736032845b08da073409f8279061a34045bb8d8108260da42a9874113250c36236830c84f304fc236830d1a0228ec5bb841306d2154c13c854306a20d543df8be3160a23940d684750d610c363a5830d075a1efc47292b30e3a0d9c5a0430d96c60c3486741cd88da116c6b98b810e961cbc1a181cd06aa2c4419ec1ad133507363a5871d11be42cc1108bb718a1004e00985210aae1bac2ab827109da179c2c0874b06b213ba009c45b00ca14840e681ad0bd210c419e80130e9216442b693d88bd31d2c49485810b224a322f3c56916d116461ac90cf09df1c7446f90b315fe15a461844cf8e9632ec91c8b52896b52646b1448b9682068c5cc430199d20c046644481a94a33da22bc74128190cf62b5848a844b0da44d442239a3e180467d41618106187416d406588b60194055c58f035a24342de406580ca19e4032867100ca187c31483590ce6133c2188375104a155c61e406580ca058419e8dd71a422a4c65a8ddb1b560f04352874f0b8e13042bd8413075a21d443988552256218422b84550446231427584ef0d8a120430b934f0b221bdc3eb822501550cf60b081cd8aae1baa0b0c1cd02c2346c3548cad1b4650fc1d64161839a019422d8161067a31dc64189c319610cf622d8065039a0584236833d096a427436f88df0c2a45441d68da6896b36746e983ad096a51020b0c1610de1131625e82c30e6222820b0c8c102c10c361aa8d0d0bf2) (ReplayFast.packedGroup 6 0x2ccc5f78c010afa14d2079c0f3170215445b840f381e63bfc0a0913a81e735cc6288d9d1a7648d4079414186d611d2095c6ab160a2c9456284c10afa38b41b58eb1025503b62c681ad274a03b2095c3a911c103ce39880f281f700ac1ee40f383be0dac35185c705861d2c07988b31cce208c274831681db1b241a140b386e216340d693a5071e0e4436482b50a5a19ea04dc45b0026014ca4b821f045e026c31486490e3e0dc40d687870b1a155c5f58c4d06be0b0c18d80b31b3203b410285bb216e458ca419417277e3354586812b268503b61b5916106262382059c6490e3e06b42c680b302822df40e58b0c8137116c0098053043e08bc04d855701da086c6b88c3d17be0d7c2ad940b11aa0dac2f98b75016635b204dc45b0026014ca4b821f0d3a19cc117821b06e206b42ab809b01f62fb45f4871f0c2a4e0207dc45b0d3a155c3398013035a16341af855b11ae221c0e685c108f61244366840d052642dc07d41cd86be155c1b8858d035a4e9411d823f01f703ec0e6423f835a16348fb88bb282d08ee1b890dd02860b5c1c783910c2619ea117c45b00a6525c11f862908b6014c339822f114e22943dd909b0aae08ea11fc45b00a6525c270845b00a619cc11788a7114a1eec84d943d0477156c5d29161251a458ca41840e845f1a74009837108b6014c2c681ad274a08bc23d849d092e1b3416c8314845f116c94880528137014c009845b0166026a10fc55706d1086e3a5823e81f71d4411d841911ae221c07d821b043e15a469b421f8c2a0abc3738b02843715a469c40fb8832235c4048d991b362c2c339821d0532091407d8099092210f2102cb7d039a2dd20e5c36b0d561a041e540ed8e3e1cac5f040b386e216340d693a50b7602cc12e93eb03ca050c07683d30d9d026e22d81ad0d86014c2c680130282026c2ab871f0ce60eb43cb88d5103a072c59c8b2f1b122da20e5c6730e3e0eb43cb88cf2136072c8b0836883971a84339871f075a1e5c46b8809174a2af49ba9077043e31240e580990d1e4f3204dc557013505061b893a50d72172c88590dd236e09a438682cf04f2050204dc6731b522dfc5f6869d06be1caca4983ca80a7014c22d8bfb08b6004c0298205013503ee38f8a9f01f6235c30a880919a62c2c7c78b7a840b163c8f4409b8b1e0dfc29e87b10b1e06b42de88bb244650049fa891880a7026c1dd801300a6474c10240538136014c009845b04a2086c0d68371137208bc37f83910656492449b421b8aaa086c14e8ccc84370b240d68371206226e48db829d043620fc09e8300853b0b240d68371206246dc387839119320afa128c09b0776081604d82050ce108be0d6837128350816029809b0026116c494820508da06b41b884130982427446f91510a86272409e8699225e3e043e44205835a08ba079c6ab06d60b0c8ed945c8137155c029c01308b6081402991d300a636ac6b98d0d13ee2e041648a51035a0dc481891b70dfe086c11a870f07222c44628832b25be0dac04d8cd9053a498a04dc09b07a9014e5f78dab1ae61d2c2368d0d13ee06b41b884170b7647945888c51058610ac128834f1a7648d407e80f3088236540298735076236741f083c1098a3e5a220c73106b6123a215ccd90ace34ea20bc37117de36ac6b9874b1a1a27dc5c08c5106d60b0c2fe92b31b3a238446f8d3b246a03cc41993911b2a383402985d11b4e0c6c74743d58d524acc6f2880e85d712943448440840b116c0098205059206b41b8903123a646dc11a870f07224b7c1758c9924c6129415f42eb87aa058a144c1df206508e699a8780840b08141b4422f86e243741c7900302bd0816009845b12520bac3548371035a105c22a8bdf16062dd47b9822f0b76235c2358251055a1ad4a40836f19960a248948cdf013608144668de91e1208e4215446b86e206b4175841708aa2f7c5818f7311aa207446b88870d022dd451683ad069e35bc61e8d2312d20c64360947f0f020a4c30593da88ab427446f87bb081e11541288b2f1ee62a7222ad09d11be1eec2b483ad17a210667b988b11619105e35491e516720e445ba8b2f0e9a0adc2c0835f0e561c8c5be42eb85d610645ef8b031ee6233c84d841688330dc417583ad213a237c3dd906706d62af47b98ba485d70dc40d690dd236e0e3c175815e882f458461e440f8ad62f047b98adc881b0dc486e91b707220e3c0a182eb056a028427743cb8e96204a1ddc7371acd0d3e1a783ad16220d6c5f743ad86c20d7c555434f869e2f7c6b98d711ade22c446a881d187a3624691434f87760d3c1b4c7371a790d3e4948581213a238446f881d0f760d3c6d38bef18a20b0c18d840f1a750d3e34e86730ab649bc5f64301860213041b4834f082615ec2a188750f7e221c472909d0aae376c5948b9d172233aa1a7c3ad06c2346c1a78d20875b2bb41a78af086d30da41a783ad0aae2ca41e58cea875b155c690430186020eb4206909d1b560d84589440d91c6221c1ea8b11170233645c88da287ab0d842b58adc875b34341b08ae886030eec26a83ad0602130c3a584a10b024274960926f11c61ba42158cd6814b02940538cdf004201dc423434f8d3a0d3a1e5c47f17390eee3248b0d1b46369468487450e3e1a0439643ad9706343c66d847f16250da62ab8d1b1bb61aa41a7c4c11c5a)))) (q (q (q (ReplayFast.packedGroup 6 0xdc40f7837500e203ac34380b480e3014c0488371031a06140f788ed217606240b98cc7028e0adc15e93410f3208a44ab83fd09de439c9a08053103e01c41ed86af23ba4d7c4a88eff00e6056c11f824712222e7a075d26101d50a76282813b0b82014434841ef86e2051c15b81cd01224d040b9807311da02420a3c09102e60e5205ad26103dd02460298091056e0af40a38cdf05ae0c040bf8177016a25bc961829c860302440a382b70c8d0b5e15b8cdf02fa44ba0a3d2c3028d0a760e680ec828f4c540a389bf0329051e961837101220adc0e6814706e2024415b81cd053a0db2048c053072a06b40d2812b0d0e02440bf817704330c043cf409180a60e5409587ad217606b46638091129a25420ecd0511e86413c4288fd68123014c1ca812b06260c3434381a9034a02440ec90e703de0b5c015802309464ba43fc83b9285e379a0ecd4750c5e128c3fc4091872a04ac4b7805306260c343c781ad0352069414387990666439c1858091128a098c2124091a35e4ba404880250046076410c92ed0da64ef2189c1a5035a06040bc83010f310c360d281ad24120e340c08179060308a44b8873283df07bc0f342f19092143210cc2190dc50a2e357828b23b9086610c84a885b706b4485412ba62a0e5200ac01502563e2216cc5bd130e254216bc6e10dc61abca2342cb86e20b16663829a83df0b6c0f742c3954a2b1c0ef8b20857324140a881551ddd0ad645e8307060a3eca157c5fb25ed0a767be80fd00ee4bc204ec7650139094610484fc816702cc5ce42358eb2042a05ac3490e1a0d2c11a916725a6067c12880b4853710fc15c428b8ebe507c9f286270dd909e605f886e8087010c133881684e318ec5d085791759095e7c088ed032d094621382d1005a1324a3b42298dfa1c0c283409d860e027210dc62d0aba152c69b40d181a2086a111c2230ae609c2102c20504a242441f8907e842b24ac98b82291e9508161f98256839b08140e6821484471214241822318f109a613484aa8437118c10d426986aa0d6c3d9424786a20d54123425787da0fd4842425187de0fdc8404247956a2ab42b98aaa848b45fc3da868d113908fe1ad835104772b2c2a28acc845f0d441ad8acf1356120c5644225837224ba10fc20921bd057610f814b02ba3d8210fcfc902a23db2085cf7d01fa4884085421b87f612da0f0d1cf0d6d053e22d878b002505067c68fd9029e3c62076cfdd014b241c7ca4065917e317a029c0ed00a6152c2ae8d2280a7014c11980ec80a7014c076806521760702032c05300ca00fc07681410ed6230c052855d1a6e0a2c64240a58e4a14542ae91751a6a0a2c641406580a642ec0a080ed00ca070485d80a5077e07842ae829a814b145442688e110fe1574052854b186107062a5855d1a710506076854b01da01942ae8cee81db014c00983710f3502c625a8c8880a7019410d805280cb17ac03240a58e4a12fa032c06501da05040e092c3016208ec058821f014a08941ad822f047e1924648944d188108be1ad8693082a439c1b88587084e51240ec822f0a9635bc6b5834d16e908be6bd90c31a55029610f80b1014a08bc11fc54b09a63232117c54b1ae1029611290e706e2029421381d90a96332c1bb8d6a844b152c581421f843e02c20e0c0b1044a050607681c1028202c42bb855d0a9634e428a854b0aba439c9618d3317ae34da10ac35913290706058855d0a9634f2059c48b169d019605981c1082a03b405881411b0e08bc10a80650477152c5ef40658a9632345ba80651ae108be20a8d87042a08bc119c54b0aba2f42117c74b0aba152c1238c7c842b355c885837122621c149044141843602c2059c1c1082a03b405881410166361c10a821f8a9635d210ad22b042a152c5f84215a45e166c198853103c21e341a882c51d4a08543a286fb0aba462c69e8b73027e504a10acda90aa235920f0c54b194107064a680b082830efc05940ed8162050407681e103821a242498dbd0d6642ec2289177089e085415e861d21ea0b2c16c821f039a3a640998e3a83831e4c3448dbd0d6610540e084510cda0af411a809f1db107860a0943b01db02c42cd80ed21760782112c59b03c103b607680b1217625e485d821f27c6237c3dd90bb0ab60c7a10fc5630a962fba10dc59b2619085634286e4814b4e7490e80a4840b07342908bb8839b0d6c1a8835f15ad072e81d90651eae00247e14141a176095c058412b92aa410a079cca10a22314a076d0bb016728e4058c01308b602c422d80b3002606b41b890bb213e4deca2492af044a13ba059c45b00a64fa404dc45b0026014c04d80b186e216340d693a505a240c411a8233005a20fc33586650cc2196416491b71372474c3c98a4b01621d8425682f1073e0e8c211846f23da126c24b863c81634e941e986090c0a11e4237870b01624cd41d2925907160cac865409b80a6004c22d809b292e0dc40d6858d061a0eec1b889f70b1a06b49d280b301e603b411d85c109221032079cbe317562ccc5f7857d06d641ea076c21b13ee03b45bb8b4117022e545cc84c10afa0b0ca1e87251db645a2076c0ed02560d6c0798c4306d6419a079c57d20e103b66288b1106d60d6c83340b386e216340d693a5016603b4296852f1efa066c0588cdf05b218fc1c98207042a15940798be31756) (ReplayFast.packedGroup 6 0x1eec1ad919b1a7e0d64771435b832635241a88d430672254485d82e71a8d064e1ad83511a860d345e991e316b2116c0c98d9f2645064e61983511a861e349b291131a622dac3508d9f1a82064c209855919e10d6e663890c86a30d446a3834d258a2f4a1a8c79526190d3e2c4859521a6352419c85d2863f0c7c04d434d85aa00121a5c71f0e82502a123c3070232349c136882b0fce1fec44285d8848b091c122434986660014962849886870d641aa891a867f493439f4333800a163c962822286631a043cb431f800a485c009431b81e21d6419691e10efa14ac35e400b817e112c005431798a2369c25d8c9e85af1d6426482d6847308e41ca4315867e31f211ac2350c910c4e8738473242d024e04993368327171c110898e808f011c0c9430d808e26c2180c04710d1025602380948493011c12442f5808e1ef2135c04704d5074e02381d285e7011c66e42df808e1e4216cc04727150a16023828485af011c25642c5808e117213ac04704e90ae60238f34856b011c91442ab808e1dba154c047220d0a76023843684f3011c3364271808e1c6a134c7590861098e194832b0d21095e1cc83c6848f0d641b08ad482834b6c0a0424599620d5459242338e8608ca11fc59b013614f40094235986e25f464242338d36510a117c3390b2108b623386e283f301fc0fc40a78232029a10cc6bb04590856203895a841324dc40d41f98102217a0fac6810bbd029e0fb86d0808f0bd40fa80a7008e0e9c47985b7094a07e2053c2f506660824a3880a68413085432d86530dba029e053820926350856053822f0cb6172432985cb0f4a0852104c0a70b92172c21c8569041107e602381f9014e0862117c5bd0b1e16f4111c59b0b12026a10cc2092635085637086348413029c2e485cb12c6029c2e485cb1a9507e626b8ed682c7252453f85cf134905262bb857913dd03d626d80f4814f242c0538047074e198c32984430e021e7c13f40a7814e0524293859b0cb6194c88d8e770135029e0a4859b0e12196c38a870122361dec3bf8217042a034c09a80a70bfe140c04d414983f208240b181488413011c1d38653041216c473b88f304fd08261048665040a1c5c8a4420983f20822053d32d1aae029a10ac6531cee1c2432d85c90b961c043bd85c30efe102417991390bca09fa104c7090cb617242e587010ef6170c3bf840905e6269c2f29138840b166c2c4801282c7058c384870125024f243bf41f9808e0e9c2da88f303eb0ccc13f41ef80da019c25c41e1939600120ecc01b00d203e20ebd21b088903f647e830701f9064e07889b683230af433086590c3a127c36e840128290626720814d1cb505ae2ee81f4829337ac72c81491c7d05a606c82be82c714042f0414781b643ea09dc83d02c5042e83785a920d9024603c807d0fe5014e11284fc800b042c16d800502160e14048879b00a50246002810b070a04ec04882d1225202d2029c053021600141c28389026a0cdc10481690ba2083c09d90c5198e08f4255814682d324f43ce414190b6050c016413b8216034c09d8bc30f3a1a4c053413b821600141c4838501a604d419b820f042a0246048810a8257149c485410b8216057a087c1f90091042e2e8800481fb0c3c81440b5816a05b40b58ef080e701cc0ac816b1ecd02d678e81691f2901ce7ee81531f2901c615a88bd1f7a0c248154005800a01c447681ad02bd01c600281ad00e6014c1c7837510363e047be82572442042c94e80b50a09001609580fd070e00143cd8070800b03f40d481a500e6014c002816f00e242ec076c113217101c698a80fc800b03f40298073034a06a4095896f262a42ec85c811302ee043c38186fd21ce0e1c9698071198e254409d880b01da25840a08189239e001429d84070d5a21241118da08313202c0298cc70a06062413482a9055617fc1e783cd07f60ae46d0822f048906260298cc705620a9432285ff0be20f3415c82710eca0b7c7d3413b81fa04ac98a829317861e743498f5c822708a40f0895681fb014c039815f198e3e044769221046a25dc16c40dfa0da3c9c0aa8fe080e701cc87390bb00a616240958cc701be0e3c0ba896f21721c141a4895104662f0c87a823f1d31037e095838702be014c2c48cc700e642ec1b88951031a064c0c8837502560e1c873859300e2137c7be9221027603f403f807d022638ec4068029004e037c1dc935d03ce075c102892303b206247fb41d983b216bc0a58fe283b33ebc79b89b5122209e20c4c14b1fc104ae1c6812b072a06940d6805302f2060485c822912ae0ff43994091835a02420c2c1d920a5056e587829916fd04ee2b08f7c816b1d7c2dc4091858a014a039c0530b124c32038c071012201cc0b7838e80e701cc02980b502760aec15e815b034a1e6411486b712ad056e038838e827701c405a868700a6200c0398393034a086205ac071016a056c02883fd02760aec31c838e82b704ec04882bd055a02d496a807300e2056c0b89223098e250a0adc07100e64c540ce41479f323c7c0b39066827702d4038839305b6200c0d289710a7503ae131904b204a09b47a140b580e601c404880530a0a23b409d931500a20e4c1569223079a1872039c09100e205d41c740718122014c0b98371031a06144768071028e0aec15e829d0a4a14a43d340718122)) (q (ReplayFast.packedGroup 6 0x3482b81750302412c0bf8f43000604dc045803101b60052018c00d20ae05d40bf808b000600c402886ec8063003482b817f20a624841b68fb702ea3f5c071818120963d0c1af8e8b20a206141c583e700a624943f68f89068a03a4821400d86da3edc001800d20aa04dc0188fd700f23d0c02580cd00221adc041905320a2100c274904f2602210443d839e80f3003482a813706da3edc001835f00fa137c27490510d6e036c03c407d815200c4006905500fa022e203840307fa061203ec0030dda00c41b6856d0152067c7db8fd701c60144828845300a61fb417583852085014e3ec884f23be4bd41778f1520a6035c8274031806249747c4403182e23d0c01890531242003482a836d1f6e000c42c905100a20ff4376403182e6412c0b88f43001a415409b836d1f6e000c06d8407002b06d40419025050e09b41a3400d86be0db47db800d1fae005482980db0ada13940d280e300761fc4436811b000600c2017c1551e29005627285a3080900361b68fb702e23d0c006805f00c2005409781351f12410c0b5833b0406090482890590372497a00ad25d005d00361b68fb709ca005482181a9026a00bc07b82d5102a05cc82581711e860db47db84e502360114001807d020a0424006830f204a18341f1808b00a64c62045d00d006a3c5411e80b9038d01f61b68fb709ca046c2b6800306be1fc443680318b3a143c22d81c303060f8c041402f82e6412c0b88f4306da3edc272850f0ada000c1af8f8901c200bc82980db01ea020c0da8183204a0a1c1368930802b05cc825836d1f6e046c183808f0211000e0f882dd0632000c7eb803120aa049403e808b20960b841b681751f6e415c2728015013a0dda045c00301163f5a03ec0031fae01f4045c17305c101f616e831907260b740189055024a000c7eb831903e20db40ba80f71f6e253c82b82d509ca025c190403180063f5c03e803124923e2203cd0530b3e116a018c07d06be0b840018fd702e60db47db82dd03e20204070808b0ec614ea00bc2d503ad000e00182dd06be00c40b28feb06da3edc08c80e300f2116c26f81050fe221b400b9055080a070c82983ef04dd005e1af807908b6005c74580d080f305947f5836d1f6e038c00b8e8b013201e482b859d20aa034627b904902a2074c7c4407986da3edc16e811909be04143f78801002e0c640f8807d00f202040bf818109e63d0c825808b1d7608443fc900d204a09b4093409982ca3fac16e8319013241542ce905703020e3204cc35f0df1022e7db81190632412c4a7923d068901be045842f01a20b64037408f8fde20bc1a640319e2a0554824400385c20e847a18003027a005c16e81f100f202041af8e8b06da3edc08c80e300623c5490e80a1004a023c04c90531242040c1ec84df020a1fb497c92e7209d040e829892105ba0db47db81191e860c64223828f0612253c81281812116443a04cc88909fe1184179403185ba0db47db811900f20d7c00b81f1010200c405c809920a612c422392e723be413c3eb8103055a09f204cc0b9013200c416e836d1f6e046400b81f107461ee45d987e711520d14226822d20950e8e1af83ed209e17348738498874304f487183a11e290bae1b68fb702320d14082904b09d208b60c09056802f08b400b426f886a413a116c36d05c1005e17082dd1f6e0464828831903e209bc7a183a31fae05cc0ba904b129e415c274845302121fbc3f688010fb2213c8ef801705de3c54812904f04160bac116800b20a50d361a6832087470564824426f80fa01e41af81711fae0e8478a81531f12254c13743a182ae3f5a1cfc58307174144429844902fe415a06bc35f05fe169435980d6845b41641af83f507e20fac829904f20a20bfc2d2839b04590b76821811f86520012081c07d0102036c3fc902506da3edc08180e301c23f5c7c4817102e603dc7a1904b05aa091a081c36d1f6e01f404080db0ff240941848211201a04640f881030fde20bc19082dd209103d67c483e3080e10041fd9055209e414408f839908a6138c1e1884b0fc20d3407a4377842241621b6c16f14be25021b4c4090ff10d7e0d682e0863f00941d088d885d710d497542e182ca3faa159c45f0ca90ab61f8905882cb059482440d79d16035c21a82f2843b038492a82e12689085e10b85fe835f087414c895c834f1ae48ac827921b6243a06ac6db0b8500e695e827f094a00e4319863101aa149c30885890306069a06ad32d047d00e601c81af1cae129432f82eb0d1210ec036801f01aa4d341dc40d580d201ac03689828073395c252865f05d61a2421d85c30a5e14b406a806b003e3f144c1803881ab395c25285c30a5e14b4159865f05d61a2421d80d50c7e08349a683b9004a4b7a11cc1af072a0ab415d82bd0471053e0a7831e86b7038c187810286a33d041848f30847318fc11c8642867f117c9954339840e0cfa16bcb5921a6050a0ebc1d71131060e02689ba8287050c6a4818318fe230c0db41938b2a116a0a1c18318fe00140a190cd1a8d050e0c18c7f000a050c1748af68287060c63f83510286064c5b5845b18660dac00286ab26ca284c1b08339084e0b5a1a8c18318fe26e4002433996b21d0448a4193800a060c8e98c7e83070ce41a68bd306a2350c61981931a92254434e90bb1a8e2c5c0c188df15ee) (ReplayFast.packedGroup 6 0x1340a28595032d00be04b83250082012c028806912962d644fa802f109101a604b800500fa0104028804b129604ec020806900ce0144025806b00da4c744c582f0812f0c2c85c407d805a019c00c801d00d6001407880c3030205d42ca89b9261a1e5403e90ff241245ac03180a1012e075415f823c81870104025805112962124029c9f50a9627ca020c02d00d2019c035806d0082033402984b70186164c969809d0f4d030e0168053019a019c03684b70b2601049d240538186034402980cd018600b40338051009a01b42d8858505c643fc25940d1819a16d42db8182819b030c020802d000a033494b81ee819b00142cd93270025030e2a78041015e06b49d240af8b1e088a04ec05100960014818811d18e10106020808f80360064045c371028901060168041011e02742da808b0f3902760478041005a01b44ac800503021f0c8fd408f8082023c1c2800503020de41b8829b015e0c9422d408f80820144026859b0b6a16dc282814e808301a400d80f9103500b601681ad011d00b60478041005a1e54027804b000a0274533809b0516264452c874d0d46030c5ac871f034626f41b78371059246dc49c83d11211030e020802d0f2a027404d8055000902be3ac89fd03b21c6417c408f811e0782056c14908b5027e028804b1091023e047806900ce01ac0368333274a0dc43d3409d8ac600b2047c04d0096065c03cc33303c101563ac812b23c101069d988db005a158c0c9402da58600b4020804985d20012020c02d00824b442c781e08083019c00c809f009600b41b7894900a2007454b837114a226941b5804100f2218c2a5809a8083013c786816d205500b6028802d00aa1d8c85d87dd11de273c4a48a7f0442010448d8343000a0b5476789a500f2392c1178163152e51b404791a7052e0a5441b8119064e44ac41685f5009222da020c0552176273c020813f14a1010615b8237005a015485d894900a21f7453f89cf11de1b0c027804100960134002832d13360e340b989a500f236dc7e98fad1e663f3c1518fd080ab006c00c8145258602b40168949139e4b4c1a48dbd134a0274501836500aa2a5a056c379013a2a5a016c3750059025e48f891b11ee42ec04b40a98d3a24ca04ec9a5139e068c545409980a2013484c8ce1211d025e47d81a3122d022e033806d0f861a4c25940538b7a019c04580530f3e1f0c10a408f939e152453f405f86fa017a029c06900da16c4029408b80ce01b495e8e77265a1f0c259407d86161e7a03cc94914fe077c4d2405f8186018c16f4055805a2524028804f1abe4cbc53f8a3b134a0f0414440539eaa14da018ca3f0906291a017c34f137900b6027804b28310046029805f112204b490293610ebe1ae49f2920508164564105805f112204b404186230ee600bc253849500220ef425786670836107415a82ab006200b4167805480bf481402f812b26c1017e27887030d72017c23791ef0cae01e202fc7db0e06481402f91ad0dae01e63cf849880bf1c44381920522b21ae49d48769082a1a3c23c82790502069a029d20508164564105875f0d724f9429487cf0d2900d630a823311021902018c0f10cfe09c2017c3d723490056163836504421a84a2a8615288a077c09e86ef112e04043e09405033d003e7f0906d01be052c90e8ff6801b46441ef400385c20db47db800d20ae05d40bf81811fae3d0c82580e3002a4094136830f00061f5c3f587fd068a34a40f990431f124034176800480070db47db800d20ae05fc0ba8fd70302412c0078015204a00bc82a81371e8609b414384df0112000c1af8dad010a02bc05b89211e2a111c35b905320a2101c25b82d3078211a43fa893e805f0c3c7a1826d09be046c273835b20a21fbc3f688010fb236b402f892103c6414c2f69354802b003c26f836d1f6e003482b81751fae038c0c0817f1e860114001804f002a00c401581b3043206e4325900d07c200d482884e720aa00bc3764031809e000c376801504c2003c1b68fb7001a415c0ba8fd702fe3d0c0c0804500060f8c018905509ce41441fd83ff07f2414c82c904f124200dc6d687d726224d3c82181fd043e4034113828c8063003482b817f000605d47eb8f43080e100c1fe9053209e41441cc92f3073900be04484070806414c82792f507321f5200ac01520aa04dc027800d20ae05fc7a181751fae000c0f685ed03521bb435b840708064144829904f07320e7200ac00d20ae05d47eb836d1f6e038c0c0904b000600543f683452086266492681e7004606a482488cb005d005600784df06da3edc2739051002a4164006905702fe000c02983fb20a624840184053809e1bb200ac3ff055e17ec07d400f801a415c0ba8fd702fe3d0c044836d1f6e038c0c0904b002a415401d87ed0fb2003c829892125ea38246d680ad20a2409413084470d7e003482b81751fae0db47db80e3002a415401d87ed0fb205fc7a1800f20a624840c0904b011238248128dad04c24164018cdfb249a4032007c36d1f6e003482b81751fae038c00a905500761fb4427817f1e860224022800300620f8c204840107f6413c82880370732095c00785ed120606cc0f54031801a415c06d836d1f6e05d47eb80e3002a415408d8181209605fc7a18003034a1bb40da9025050e09b41878935027e0a7a00ac36d1f6e))) (q (q (ReplayFast.packedGroup 6 0x38c043803b0fda1f64000812f02fe06047a49067017202147048267205e412406c8207036a223c200906b1c0a41b203ed06f000201fc03e80a501fe36bc2c48d8e814b137c000800b1f7e0a0c04ec1751fb901f62cd807d021501fe00080d3025e0f8c1f983f707d203a400c906d20e641ac19f85b50c4e169203ec59305fd01de15990688003000446888ed00ee36bc057407791a2492403b807f11da02948378ff31b5e16ac04e8b5900fa116a060ceaf09ea074a000cff320e2168400040bb8186074a000c001014b04cc07d8ff2800f0ff406693fa800316f400589cd20e2116c2828ff320de002c7df8117008a04ec0a68fdd011a029412f83f920da031c1f981c310ce21ac5d987e700760004003917d1c2e07c40808f490262032a052d06f20d2135c0a1406789b23e52028c0c101763c7201eceaf03a5002e52f815f02de3f7406290710a7e002c837859d007a06b40bc8c4720ce4ae46c8836706d632546e78b78807b05bc9718072801706b400584070d06036c0b78fdd007a13ec27c8129018a41c40bc853f023e419c835905d071a014c456860720e640bc18285ef1895002e0b78fdd007a13e483584df018a41c483683e7089205dc7a4800b10fa160a01ec129022205bc7ee803d01ca029201ec0c520e205e483381771e92034c07280ef0042001422d803d05f2019c974820f020601d4028856e818b05ec062410384c209b49a8902e820341740fd8101203103167f98187029a3f7205dceaf018e031405d906d20923d248718cdf0d2e10bc12582c504ea285a080d05d1d5e07dc0ff8203205e412483982490052383a07dc14d24923f7207ac2cd05ed03a61f483ef20d60e6c83440df87320f941d540678272019c29c401f841a007a06bc43521c5034620385b7107503363ab875f0a6d02b66ff84770159030e29987590a7502b6273895e81570e6c2fb843324be17ec0de845904f1017e103801e8057100c02992ef03b6084401581bb00be096c70f40a998aa0d6460840a1998e02aa041c2d10105027e66f92e9032d01c62b98487015100fe5a28551168d00565658abb03462bf2007c03f1a7628940078d3d007e34ec6188071014208ac57a801518fa0d5c04f83308143003c69e803f1a7601c411580a11a6e005463e8359153e027e46790d715fe027a050c03f001e34f45fa827e80e3003c1728d3c801f00fc00a930d062a00140078071067a34da038c00f00e2005463e803f05ce34ea007c015007e31f49868c31000a0c5419683671a762bd40078b371a6e462c47392ca80e300fc863930c807f01c401f8d3c80e34b0c69b90bb1a72439c6998619002a31f49c28daf17860d8c5e889d315e900fe85d8315002b00fc00282c9002a42fc47c832d217630c49268a5f1a76028457a836106e201c2050c015000a0cb416490bf11fe4f1c92e92812492479c4cd93fe802b001486680151a7a00fc5b48c3106d634e469d822b08ae012446f8af50f7625fa00acd39000a0dcc81886610a16428400a403fa3a6001200ac03f0ec614c421681431a4634d400a8d3b0186165c0568cef021a0f042af8d331982208484686fd16ba0eca00ac76b1a6e028400a40c3885a236c056cd3b0e3e348c69b85eb22ea33ba050d1131a460e0488c91910ada165c69a8cef0c2a1a941e0878522e9005685d8d391a6e2da40508143002a165c2ca8cef1a4607248738d32802b1e848d58c311a6a0de41df801518f9028635087a10b1e30c48d587471a6a077ca2288970f8220a41bc83bf062231f204fcbfb16d1027686981b680230f5c008400f801e08e204cc00f0ba9025e007831a811f003c1314083801e050203ec00f04d101b6007819080d7003c1604069801e0582033c00f065d018e00785e280bf003c2344053801e0d4a028c00f0d59013e0078690809b003c327404b801e1322020c00f0c8900be0078642805b003c31f401f801e18e200ec00f0c49006e007861c8033020c007c02f1abe013402580510082003c238802d0036006400e801f009e27ec4fc800522321ce492b8981125a26bc480829906aa173a017c04b00a201040078471005e014c42489ee80a7012c0288041001e11c40278a0500960144020800f08e200bc02980ad11e20262029c005009a495c02580510082003c238802f003a166c189818e809b00bc192809b005e0c9422d804b00a201040078471009a063c0d688d2809f003c020809e801f013c0ba818100ce00c4002802f08b60104016805100320074025806b00a64a5c92b916b23f6028400781d505f6018c44f82bf047a244a029c0310a9d013e025804f000a00bc018845b008201442cc82fb23f60c92027c04f003600641bc8810809f0014016806700d6262c02782bf00be0dfc1c8805f06fe014c002405f800a262c035802d00ce013c15f8031005e16641b8809d0721013e018802f009e017c12e859880a705d46384031806200140578205031a4c9a018c005015e485c102402f805e06b4025802f0b1201340cb808f274900be01781d900624c7c002403180d201f4020802d00a2006c00c804b009a252c0a2819500a600c452d854b148d00c61b1801b003205140ec8041005a01b44d9813f006223d2036c9b3003600640a281d9008200b40368a55131a00c40ae854c80db152c2a8814280d301f400d80190096) (ReplayFast.packedGroup 6 0x3f6201dd1f302ea483a00ec03301b20694456820700020e24002816706720be413b84d100760484152827b0e261c3480a81f921ce188418082a70489005e0008389070e00740028017068209da00ec001070e007201dc3890eee014c4ce40378eaa06ac029877c806700cc01b8389060a3e32019cf8300660e2406c8129115a081c0bd800506720be409087130e1a1c6402383cf03f2140a01bc3871f3100ce1c38f991eb60e244b2402ba4121e640b44029a0be41e43b2907c804b4c64495401f839a001a00ecfdf02a23e6200bcf1f02ce3e62006cc6306b23052005c557159900260d880f9004e489407a4007800e00040288ff28003001c05b8eaf00023d2405f80b9017a41b478e9049001219443ce931480130c34135824b053900060008f9502e2054c7ee40078012001c837801f010900260038001001600744e6800d001205fc0c5881a801b001c837800b1f7e139c83589cd09be0fcc1f78016801300047ca800b1f7e045400e800d1e92137c00389cd006e009482e821d203241bc273906b00660114757845b0b6a01cc05a80d325d64c641a08697049a000c31b910903fe002432a87cb205e0c7c9de82a928210096003906f00163efc00e84e720d6273426f80011f2a0454019813508b616d405a906d01a60e1410b9067071241cc00186c70402010a00ec00720de002c7df80011f2a038400e800d06390076003906f00163efc0008f9501c2045403083f307de0fdc1f480e920da41a4839906b02be01ac82e801d020e1fbc3f4882f0fc2009474c84450a320c8a012c893016900760058fbf1d5e0c24055902e802f01dc836400d800e41bc0008066800f00dc0d6800b1f7e007c8388007004a41b40008f95002e3fcc002813700163efc00f9071000e009483680011f2a0b5422281d70fbe1f8c26f84e90fce41ac69483fd0a72007482e87770612003200bc5a708b6001426f8016803f00a40ba8036800f00047ca801f0806001a00fc02520da002c7df80011f2a038408a8037026e20ec29d84df0ec604143f787ed105e007482e801f014e40bc02f800303fe0c9a00ec00b1f7e00047ca81150066011400e8779000641cc06483f51311007e16a800b1f7e00047ca81150066011482e8e99003e000c06481ff22fa4be41fa9069005641ca01bc00102bd00960128029800201ca012c4070002057c09b80db003205cc002821306520e32003c4dd20d10006003906d004a3f74000840700f9000601e8029000200947ee845b02ea41c42ce906e805306b4000402580163efc0718001000e41b401e802501a20004003906d01b600f4097800b1f7e41bc01d8dff139a41ac2da83fb26aa117c0a384b10d1201a2012c02520de0004003906d007a0342012c7e9004a3d24014906907de135c01b800720da00040058fbf0b3616d44459070806f210c003906d1d5e055c78e8cdf21c601bc20f80df20d500a6003906d01ae055c78e402580163efc0718001000e41b406d812f011200a402d80b9017a3c74824804d006e41a4200843504be006490e8091004a06841db4037800e41b4000812f009a41cc3f7882f0fd2002c7df8037205e016483583fb003a417418492b680b317bc05640378002001c83680db025e002c7df80451d5e22b410383fb20d60e6405687b70bda06cc0f4827b04e60a7413540298112002c7df811b0fda1f643f480e30002001c83680db025e01146d682610052412402690731bf64064106801908020fec834906b006e0e64056810f0f6e17b481781b303d100a60058fbf02361f64000800720da036c09780451c0240bc1b4907307ee08046fd8db50a3a406483481cf1e3900367ff902e800f01fc01e800720e2167c0a74007807a016400085b30e7a41a40038f4900fe3f74097845b0302419c00683ed017e002c7df80e324621f5c2ae80050fd621141a283c520ba41ac19688ae801b000402c85b3000e3d2401e84470896166483581810019001e02c800102fe41c403f8fdd0a7e00f4000812f00163efc757926512de074c00780291b5e001c441841080b311ec085803d000206b422d403d8002497401e906900ba41bc1f7800b1f7e3f7402c9071010e135c445408780ba41bc02c80858b3a41c202cc03d20d2017483783ef00b2166c26b80a480b33f7402c906b010a002c7df80e3007a41a402e906f07de137c000812f063a042c06d83fb028e00640bf81810d860aec0f88f4920ce0a84001408580ba41bc01e84d720d101667ee803d20d2017483784d7007a41a41cc800b1f7e038c02e906f07de046c26f800100760c7405687e90fda1fc4421884f10da01641d782ef0a3e107c307844708fa41cc83680db28a101f600080f705aa04bc0058fbf01b60064194817302e24174833838d1e92091c02f902e80bb00f483484df0002002c7df925d1fba01f41fe840720d641b4060907100ba4c0203eceaf03a6000492e8fdd007a41a426f812f00163efc27a84f7018641c483585b7073241b4214805d8892210443d8582807b137c000800b1f7e01f492e8fdd01c602142cd85b70b6641b4838803d09ee41ac224858310f621f442087eb10ba492c082839700ba0ed420f8f2e807b00f403e40859d5e000403e8403025e02ea03ec00b00fa000411490b9262901fe92e800080fb01f478e906f09be000404e800b1f7e)) (q (ReplayFast.packedGroup 6 0x6240e94001804a00c402985bd0eba13ec0068025006216f4004800503320004003c049000d0036012803100a616f4005d28102bd0026293805c800f00342b48557001d000e00a80090036001c00b8023003e170a000c37106ea0de4017800b00ca004c000801900561c7c54f88cf21ae155c07940018002000a009c05500b1002e1b8869d0016004c01385690285009e02b8027008e51a40254027805a201402c400b86e20dd4000836300060064013834b007a068c1b0800a804f006402d8299004e068c014402f86e20dd4000837906c600cc0018019005e1a7401a81a3004e0a640fa805a806b00fc14c823a80670cb40298006805f158c015c033053200da009c8050025004601c80108047023c00840098012004200fc975002100769ec80108037074400840178bb6004200ac68b002300ac2ab8010800f001c1ca4011843600542c480a1006a005430d8649002216f4292852900be0054008801d0009005600b80150069005e01780170a96013a00bc7a10b36016200ac0a10435001e00f80018002001c897800906ea001400b838305ee1c4c004837905ea0052003c00102be001c000883d01ce02340454017841a006a00ac023002a0036006855100c1005600a8359000d00562b48023046a322c3398023190e30343a380f100020a4c09d800706c2005415282530496005c903830323923202011c35d084603d41c18c7080330064028855702b5006601180190081008e0118007000a08dc1b08063008600ec1b8836b22c240c402688e30cc2448c03493e1008a1d7c2a5805880470de401181c116b101a633b9123035e4f84022401386e2004a011c5170b1e1ebc2c581ad0b7a16fc0348023033501a60499337033200849a340678142009200cc361000d003600c800c80cb0064091403d803200f2015c0190055018e00c824480c3006418b405f8032527a02ec019047d016e00c80b280b3006404d405780321192029c0192629014600c8b24809f00646dd404d8032369a025c01918a9011e00c8ca2808b00646e940438032318a020c019173100ee00c8ddc806f00645ce40358032376a019c019165100be00c8da2805b006458c402980322b5a013c019158a155c55e402580324c32011c12d033900761b886ff0722026419480cf128d006e12786d4803336bc00240178ffe49d41b58c0c8023010c00080030032007c0be8181003a072c0d68cc7000e0b6c0b9837100360dd40088355006e00fc00b826502b23f52008c02300220094013857304b22b32013cb59157e068c567402596262b64161813f1fa9008e01180411635008e43b87aa803b006400f818105b6010c0d681a5035203b400c801f06ea493400d8371000e06940e680f105ee4a2413b87130571006e0d481a5035a010c16d8019003e060416581132411006616d800103520e1400e8019000a001c66391b324ae01d40258251249a089412a4019803a0e1418c82db000e331c0218001034a06a400280f1065200640118033004a011c022828700ae00bc01e8123048a068c01392e521be1d7c1e78029003600b2013c1dd03ca06e4641823d2156500c3c14025800a001c01280eb03ce493401381bf006900ce02189b90132020c81881750e160f24335889b0a0900960028cc7006600fc87392c506aa23245508aa3154a12ac1bd4023800a0ca400e838505b6001c663800103520094974921d00464a5c01d8287009703ac019403b8076079a00ec2db009602040d280010fa200740d68cc7000a36bc14d404b835200640024047850e1f4c1b4862e808b19743344041962615c4578403b844a46bc4b54037981e30442b98c18806b03e417e402fa17647ec19b401986560ca400c401b84620254142828c801b02c4121400980120adc15d8001041204cc00d80630806102c32f802f001a4efa017c00900020adc1049281225d002603c8009000216f44c382d680230f5c008934a805b012c284402b9b4615a400740099d9e0022014c07b03f1007e1c68001071d00761b8893a802f0d447a24009857a0aec0158001003e00a400e82b7002e04cc39e80092441005e000801f071e0dc415b82bb003e005c0d8862b0eed00ae000801f0f021b6c2d682bd057600a400e845a805300b406a8780803f0aec15e8001003e00bc4854017856e005a00fc335003a0aec000804f00c6037200ec2bd012e001200bd0bb003d0036344843a80030e1c00e91910002005c0d68389052617aca39803b08b60014078803700520adc92b800d0ac6317c0328c5b188630ac1e0803480530e1c1c4801d000a03c401d8001002e00f42108bf30f3e0bdc0bf86510cb200aa00ec1a5000a00a40008017035a0a4c00e90bb258a47ec94b92570cde01040228355038a2afc55e8ac315821d0403840459822302c2a38c0e808330641aa8ac6805303c41c4838725b6474c8d9903105921c3c17b816900da489200ec00505aa06940218001002e06b41c48387015200f415282b1056e010419c83e30ac6268c4cf8c5f12e6417c7e09037023207dc3e2848920ea0134031801d00520032015d0e7070e083480a82910055010e0b78a5f00e500f601e8359244d00f655b8361182d00ce01f83590165005e98a80171b5e25ba004c5230011007602680630f01005e0198389070e000400b801d01fa05bc0a88fd5060a) (ReplayFast.packedGroup 2 0x2980250062000400392810b7900060038001000a004401880030b7e00740519092800f014c40d8053004a00c42de802500620004008859b00ce0164004852901f2297c0108007013d0026029912e800300942cd803100a616f4000890d00b10006012803100a616f4000800b1036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29320 : (runProg 6 (evenMask 217) (s29320,get4 s29320 0) p29320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h79 h91 h94 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29320 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7493,(R u1 Z5 1)⟩,⟨(R u4 Z989 4),Z4546,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z5410,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2660,Z6114,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z173 68),Z3763,Z7806,(R u68 Z173 68)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨Z2036,(R Z5545 u106 106),Z2036,Z2036⟩,⟨(R u53 Z2762 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,⟨Z1342,(R Z5156 u106 106),Z1342,Z1342⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R (R Z6792 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4328 u91 91),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u79 Z1599 79),(R Z5290 u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2418,Z5814,Z2418,Z2418⟩,⟨(R Z3103 u128 128),Z7105,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R (R Z7556 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R Z4581 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,(R Z5453 u91 91),Z1928,Z1928⟩,⟨Z2695,Z6182,Z2695,Z2695⟩⟩,⟨⟨(R Z276 u78 78),Z3809,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1207 u32 32),Z5069,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,(R Z5565 u109 109),Z2067,Z2067⟩,⟨(R u53 Z2810 53),(R Z6546 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4190,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),Z5186,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,Z5752,Z2267,Z2267⟩,⟨(R u57 Z2948 57),Z6861,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R Z4362 u91 91),Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5316 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2458 46),(R Z5832 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3211,Z7156,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7635,Z88⟩,⟨Z1093,(R Z4626 u109 109),Z1093,Z1093⟩,⟨(R Z1974 u110 110),(R Z5478 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2721 53),(R (R Z6292 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3859,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5098 u91 91),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R (R Z5664 u106 106) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2848 117),Z6642,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4238,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1472,(R Z5220 u91 91),Z1472,Z1472⟩,⟨(R u46 Z2302 46),(R Z5769 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z3000 57),(R (R Z6970 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z859,Z4400,Z859,Z859⟩,⟨Z1782,(R Z5355 u109 109),Z1782,Z1782⟩,⟨(R Z2505 u128 128),Z5855,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3339,(R (R Z7264 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R (R Z7722 u64 64) u128 128),(R u4 Z157 4)⟩,⟨Z1129,Z4666,Z1129,Z1129⟩,⟨Z2009,(R Z5505 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2745 117),(R Z6362 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3883,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,Z5132,Z1302,Z1302⟩,⟨Z2193,Z5696,Z2193,Z2193⟩,⟨(R Z2909 u128 128),(R (R Z6710 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4290,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u14 Z1520 14),Z5261,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R Z5785 u106 106),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R Z3050 u91 91),Z7062,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z938,Z4494,Z938,Z938⟩,⟨Z1817,Z5387,Z1817,Z1817⟩,⟨Z2606,Z5970,Z2606,Z2606⟩,⟨Z3413,(R (R Z7387 u64 64) u128 128),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3531,Z7501,(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z4555 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z5417,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,(R Z6130 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3780,Z7821,(R u1 Z186 1)⟩,⟨Z1177,Z4722,Z1177,Z1177⟩,⟨Z2050,(R Z5549 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2782 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4164,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1349,(R Z5166 u109 109),Z1349,Z1349⟩,⟨Z2239,(R Z5728 u109 109),Z2239,Z2239⟩,⟨(R u121 Z2936 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4336 u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1649 96),Z5297,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u79 Z2434 79),(R Z5818 u109 109),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,(R (R Z7587 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),(R Z4586 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u46 Z1935 46),(R Z5460 u91 91),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2700,Z6214,Z2700,Z2700⟩⟩,⟨⟨Z281,Z3828,Z281,Z281⟩,⟨(R u96 Z1213 96),(R Z5078 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2072,Z5576,Z2072,Z2072⟩,⟨(R u53 Z2820 53),(R Z6562 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),Z5192,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2275,(R Z5756 u106 106),Z2275,Z2275⟩,⟨(R u57 Z2952 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4368 u91 91),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1729,(R Z5324 u91 91),Z1729,Z1729⟩,⟨(R u46 Z2465 46),(R Z5836 u109 109),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3237,Z7170,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R (R (R Z7651 u64 64) u94 94) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z4638 u109 109),Z1103,Z1103⟩,⟨Z1982,(R (R Z5482 u91 91) u109 109),Z1982,Z1982⟩,⟨(R u53 Z2729 53),(R Z6310 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3864,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z5104,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),(R Z5671 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2880 u64 64),Z6662,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4248,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1496 u94 94),Z5229,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u46 Z2351 46),(R Z5773 u106 106),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 Z3010 57),(R (R (R Z7000 u64 64) u94 94) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z887,Z4410,Z887,Z887⟩,⟨Z1793,(R Z5363 u106 106),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5860,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,Z7301,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R (R (R Z7747 u64 64) u94 94) u128 128),(R u68 Z161 68)⟩,⟨Z1141,Z4674,Z1141,Z1141⟩,⟨Z2013,(R Z5522 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2750 117),Z6377,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3915 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,(R Z5140 u109 109),Z1313,Z1313⟩,⟨Z2207,Z5706,Z2207,Z2207⟩,⟨(R u57 Z2916 57),Z6740,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4296,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1568,(R (R Z5269 u106 106) u109 109),Z1568,Z1568⟩,⟨(R u46 (R u14 Z2367 14) 46),(R Z5789 u109 109),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R Z3074 u64 64),Z7070,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z966,Z4508,Z966,Z966⟩,⟨(R u4 Z1827 4),(R Z5392 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,(R (R Z6025 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3424,(R (R Z7422 u64 64) u128 128),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7514,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z4563 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1879 53),(R Z5424 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z6148,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z208 65),Z3787,Z7835,(R u65 Z208 65)⟩,⟨Z1181,Z4728,Z1181,Z1181⟩,⟨Z2058,Z5556,Z2058,Z2058⟩,⟨(R u117 Z2786 117),Z6501,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4174,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R Z5170 u109 109),Z1363,Z1363⟩,⟨Z2243,Z5733,Z2243,Z2243⟩,⟨(R u121 Z2940 121),Z6821,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4344 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5305,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2444,(R Z5822 u109 109),Z2444,Z2444⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7129 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,Z7597,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4599,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1957,(R (R (R Z5465 u91 91) u106 106) u109 109),Z1957,Z1957⟩,⟨Z2709,(R Z6254 u94 94),Z2709,Z2709⟩⟩,⟨⟨(R u79 Z316 79),Z3833,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u96 Z1219 96),Z5084,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2078,Z5584,Z2078,Z2078⟩,⟨(R u117 Z2834 117),Z6589,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4220,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1436,Z5201,Z1436,Z1436⟩,⟨(R Z2289 u106 106),(R (R Z5761 u106 106) u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2956 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4382 u106 106),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1744,(R Z5332 u109 109),Z1744,Z1744⟩,⟨Z2485,Z5841,Z2485,Z2485⟩,⟨(R Z3261 u128 128),(R Z7205 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R Z4644 u109 109),Z1115,Z1115⟩,⟨Z1990,(R (R Z5486 u91 91) u109 109),Z1990,Z1990⟩,⟨(R u117 Z2737 117),Z6330,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3874,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),Z5109,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2141 46),(R Z5681 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z2885 u64 64),Z6678,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4258,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u14 Z1506 14),Z5234,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 (R u14 Z2355 14) 46),(R Z5777 u106 106),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R u57 Z3014 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z908,Z4418,Z908,Z908⟩,⟨Z1802,(R (R Z5374 u106 106) u109 109),Z1802,Z1802⟩,⟨Z2560,Z5865,Z2560,Z2560⟩,⟨Z3375,Z7321,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3735,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u68 Z165 68)⟩,⟨Z1155,Z4686,Z1155,Z1155⟩,⟨Z2025,Z5533,Z2025,Z2025⟩,⟨(R u53 Z2754 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4122,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1330,Z5147,Z1330,Z1330⟩,⟨Z2219,(R Z5710 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2921 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4306,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5275 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2403,(R Z5793 u109 109),Z2403,Z2403⟩,⟨Z3088,(R (R Z7081 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z970,(R Z4522 u109 109),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5396 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6050,Z2634,Z2634⟩,⟨Z3430,(R Z7450 u94 94),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u65 Z24 65)⟩,⟨Z1018,(R Z4570 u106 106),Z1018,Z1018⟩,⟨(R u117 Z1907 117),(R Z5430 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,(R (R Z6166 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z228,Z3795,(R (R Z7847 u64 64) u128 128),Z228⟩,⟨Z1186,(R Z5058 u91 91),Z1186,Z1186⟩,⟨Z2062,(R Z5561 u109 109),Z2062,Z2062⟩,⟨Z2806,(R (R Z6532 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z4182,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5176,Z1394,Z1394⟩,⟨Z2256,Z5746,Z2256,Z2256⟩,⟨(R u121 Z2944 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4354 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2448 u109 109),(R Z5828 u109 109),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7144 u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,Z7610,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1077,Z4614,Z1077,Z1077⟩,⟨Z1969,(R (R Z5471 u91 91) u106 106),Z1969,Z1969⟩,⟨Z2715,Z6282,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z335 4),Z3840,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,(R Z5090 u91 91),Z1224,Z1224⟩,⟨Z2082,Z5654,Z2082,Z2082⟩,⟨(R u117 Z2844 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4228,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R (R Z5214 u91 91) u109 109),Z1447,Z1447⟩,⟨Z2293,(R (R Z5765 u106 106) u109 109),Z2293,Z2293⟩,⟨(R u121 Z2977 121),Z6946,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4392 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u106 106),Z5338,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5846,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3323,(R Z7238 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3689,(R (R Z7687 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1125,Z4656,Z1125,Z1125⟩,⟨Z2004,(R Z5498 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2741 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3879,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1291,Z5114,Z1291,Z1291⟩,⟨(R u46 Z2149 46),(R Z5685 u109 109),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2901,(R (R Z6688 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),(R Z4275 u106 106),(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u14 Z1510 14),Z5256,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2359 46),(R Z5781 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u121 Z3028 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z915,(R Z4474 u106 106),Z915,Z915⟩,⟨Z1813,(R Z5379 u106 106),Z1813,Z1813⟩,⟨Z2585,Z5869,Z2585,Z2585⟩,⟨Z3386,(R (R Z7352 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R (R Z7790 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1161,Z4694,Z1161,Z1161⟩,⟨Z2029,Z5541,Z2029,Z2029⟩,⟨(R u53 Z2758 53),Z6422,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4134,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1337 u94 94),(R Z5151 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2224,(R Z5715 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2928 57),(R (R Z6778 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4312,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5285 u109 109),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2409,Z5801,Z2409,Z2409⟩,⟨Z3098,(R (R Z7094 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u4 Z980 4),Z4536,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),Z5403,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,Z6102,Z2646,Z2646⟩,⟨Z3496,(R (R Z7482 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3527,Z7494,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4548,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5411,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2661,Z6118,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z174 68),Z3775,(R (R Z7807 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1172,Z4708,Z1172,Z1172⟩,⟨Z2038,(R Z5546 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2763 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4150 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1343,(R Z5157 u109 109),Z1343,Z1343⟩,⟨Z2236,Z5724,Z2236,Z2236⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4330 u91 91) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1637 96),(R Z5291 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2423 u15 15),Z5815,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3104 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R Z7566 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R Z4582 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u46 Z1929 46),(R (R Z5454 u91 91) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2697,(R Z6194 u94 94),Z2697,Z2697⟩⟩,⟨⟨Z277,Z3823,Z277,Z277⟩,⟨(R Z1208 u32 32),Z5070,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2068,Z5570,Z2068,Z2068⟩,⟨(R u53 Z2817 53),(R Z6548 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4194 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1418,Z5189,Z1418,Z1418⟩,⟨Z2268,(R (R Z5753 u106 106) u109 109),Z2268,Z2268⟩,⟨(R u57 Z2949 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4363 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1700 65),(R (R Z5317 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z5833 u109 109),Z2459,Z2459⟩,⟨(R Z3232 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,(R Z4630 u109 109),Z1098,Z1098⟩,⟨(R Z1975 u110 110),(R Z5479 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2725 53),Z6298,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3860,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),(R Z5099 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2100 57),(R Z5665 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2859,(R (R Z6650 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z639 79),Z4242,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1473,(R Z5221 u91 91),Z1473,Z1473⟩,⟨Z2321,(R Z5770 u106 106),Z2321,Z2321⟩,⟨(R u57 Z3001 57),(R (R Z6981 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z864,Z4402,Z864,Z864⟩,⟨Z1787,Z5356,Z1787,Z1787⟩,⟨(R (R Z2506 u110 110) u128 128),Z5856,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3341,(R (R Z7291 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3721,(R (R Z7726 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1134,Z4668,Z1134,Z1134⟩,⟨Z2010,(R Z5506 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2747 117),(R Z6364 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5135,Z1305,Z1305⟩,⟨Z2194,Z5697,Z2194,Z2194⟩,⟨(R Z2910 u128 128),(R (R Z6712 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4291,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5786 u106 106),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3052,Z7065,Z3052,Z3052⟩⟩,⟨⟨Z942,Z4498,Z942,Z942⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨Z2607,(R Z5990 u94 94),Z2607,Z2607⟩,⟨Z3417,(R (R Z7391 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,Z7510,(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R Z4558 u106 106) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R Z5419 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,(R Z6131 u94 94),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3783,(R (R Z7822 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1178,Z4724,Z1178,Z1178⟩,⟨Z2052,(R Z5550 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2783 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z523,Z4166,Z523,Z523⟩,⟨Z1352,(R Z5167 u109 109),Z1352,Z1352⟩,⟨Z2240,(R Z5729 u109 109),Z2240,Z2240⟩,⟨(R u121 Z2937 121),(R Z6808 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4338 u91 91) u109 109),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5300,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2435,(R Z5819 u109 109),Z2435,Z2435⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7118 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R Z7588 u94 94),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R Z4590 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1937,(R Z5462 u91 91),Z1937,Z1937⟩,⟨Z2703,Z6222,Z2703,Z2703⟩⟩,⟨⟨(R Z302 u15 15),Z3829,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1216 96),(R Z5080 u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2073,Z5579,Z2073,Z2073⟩,⟨(R u53 Z2821 53),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4210,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),Z5194,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2278,(R Z5758 u106 106),Z2278,Z2278⟩,⟨(R u57 Z2953 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z793 79),Z4374,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1734,(R Z5325 u91 91),Z1734,Z1734⟩,⟨(R u46 Z2467 46),(R Z5837 u109 109),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R Z3258 u128 128),(R (R Z7172 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R (R Z7659 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z4641 u109 109),Z1105,Z1105⟩,⟨Z1984,(R (R Z5483 u91 91) u109 109),Z1984,Z1984⟩,⟨(R u53 Z2732 53),Z6320,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R Z5105 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2137 46),(R Z5672 u109 109),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R Z2881 u64 64),Z6666,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z655 14),Z4250,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1497 u94 94),Z5231,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u46 (R u14 Z2352 14) 46),(R Z5774 u106 106),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u57 Z3011 57),(R (R Z7008 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z899,Z4411,Z899,Z899⟩,⟨Z1794,(R Z5365 u109 109),Z1794,Z1794⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,Z7304,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u68 Z162 68)⟩,⟨Z1143,Z4678,Z1143,Z1143⟩,⟨Z2014,(R Z5524 u109 109),Z2014,Z2014⟩,⟨(R u117 Z2751 117),Z6379,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3935 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z5141,Z1317,Z1317⟩,⟨Z2210,Z5707,Z2210,Z2210⟩,⟨(R u57 Z2917 57),Z6742,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4298,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1571,(R Z5270 u106 106),Z1571,Z1571⟩,⟨(R u46 (R u14 Z2368 14) 46),(R Z5790 u109 109),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R Z3075 u64 64),Z7074,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),Z4510,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5393 u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,(R (R Z6026 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3425,(R (R Z7433 u64 64) u128 128),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,(R (R Z7521 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z4564 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1885 53),(R Z5427 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,Z6150,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R (R Z7836 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1182,Z4729,Z1182,Z1182⟩,⟨Z2059,Z5557,Z2059,Z2059⟩,⟨(R u117 Z2787 117),Z6512,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,Z4176,Z546,Z546⟩,⟨Z1364,(R Z5171 u109 109),Z1364,Z1364⟩,⟨Z2245,Z5736,Z2245,Z2245⟩,⟨(R u121 Z2941 121),Z6827,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4346 u91 91),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5306,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u79 Z2445 79),(R Z5824 u109 109),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7135 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z7598,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4606,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1962,(R (R Z5466 u91 91) u106 106),Z1962,Z1962⟩,⟨Z2710,Z6266,Z2710,Z2710⟩⟩,⟨⟨(R u79 Z327 79),Z3835,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1221,Z5086,Z1221,Z1221⟩,⟨Z2079,Z5585,Z2079,Z2079⟩,⟨(R u117 Z2835 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4222 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1438 96),Z5206,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2290 u106 106),(R (R Z5762 u106 106) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2973 121),Z6919,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z811,(R Z4384 u106 106),Z811,Z811⟩,⟨Z1750,Z5334,Z1750,Z1750⟩,⟨Z2487,Z5842,Z2487,Z2487⟩,⟨Z3263,(R Z7217 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,(R (R Z7677 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1118,(R Z4646 u109 109),Z1118,Z1118⟩,⟨Z1995,(R (R Z5487 u91 91) u109 109),Z1995,Z1995⟩,⟨(R u117 Z2738 117),Z6338,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1282 u91 91),Z5111,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u46 Z2143 46),(R Z5682 u109 109),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2891,Z6682,Z2891,Z2891⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4266,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1507,Z5247,Z1507,Z1507⟩,⟨(R u46 Z2356 46),(R Z5778 u106 106),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 Z3015 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z911,Z4420,Z911,Z911⟩,⟨Z1803,(R Z5375 u106 106),Z1803,Z1803⟩,⟨Z2576,Z5866,Z2576,Z2576⟩,⟨Z3382,Z7325,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3737,(R (R (R Z7768 u64 64) u94 94) u128 128),(R u68 Z166 68)⟩,⟨Z1156,Z4688,Z1156,Z1156⟩,⟨Z2026,(R Z5534 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2755 53),(R Z6410 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4126,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1334,(R Z5148 u106 106),Z1334,Z1334⟩,⟨Z2220,(R Z5711 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2922 57),Z6767,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4308,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u96 Z1583 96),(R Z5276 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2404,(R Z5794 u109 109),Z2404,Z2404⟩,⟨Z3092,Z7082,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z973 4),(R Z4524 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),Z5397,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,(R Z6062 u94 94),Z2635,Z2635⟩,⟨Z3471,(R (R (R Z7452 u64 64) u94 94) u128 128),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7533,(R u65 Z25 65)⟩,⟨Z1023,(R Z4574 u106 106),Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R (R Z5444 u91 91) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2690,(R (R Z6168 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u14 Z248 14),Z3801,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1189,Z5059,Z1189,Z1189⟩,⟨Z2064,(R Z5562 u109 109),Z2064,Z2064⟩,⟨(R u53 Z2807 53),(R Z6534 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4184,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1398,Z5177,Z1398,Z1398⟩,⟨Z2258,Z5748,Z2258,Z2258⟩,⟨(R u121 Z2945 121),(R Z6846 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4358 u91 91),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u65 Z1689 65),Z5311,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z5829 u109 109),Z2454,Z2454⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),Z7147,(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R (R Z7631 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z4616,Z1087,Z1087⟩,⟨(R Z1971 u110 110),(R (R Z5472 u91 91) u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2716,Z6284,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z339 4),Z3841,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),(R (R Z5092 u91 91) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2083,(R Z5655 u109 109),Z2083,Z2083⟩,⟨(R u117 Z2845 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z595,Z4230,Z595,Z595⟩,⟨Z1469,(R Z5216 u91 91),Z1469,Z1469⟩,⟨(R Z2294 u106 106),(R (R Z5766 u106 106) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2979 121),Z6953,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4394,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),Z5339,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2502 u110 110),Z5848,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3331,(R (R Z7247 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3691,(R Z7688 u94 94),(R u4 Z148 4)⟩,⟨(R Z1126 u94 94),Z4660,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2005,(R Z5501 u91 91),Z2005,Z2005⟩,⟨(R u117 Z2742 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1296,(R Z5128 u106 106),Z1296,Z1296⟩,⟨Z2151,(R Z5686 u109 109),Z2151,Z2151⟩,⟨Z2904,(R (R Z6705 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z663 14),Z4278,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u14 Z1517 14),(R Z5258 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 Z2360 46),(R Z5782 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u121 Z3036 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z916,Z4478,Z916,Z916⟩,⟨Z1814,(R Z5380 u106 106),Z1814,Z1814⟩,⟨Z2598,Z5871,Z2598,Z2598⟩,⟨Z3388,(R Z7359 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3753,(R (R Z7795 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1162,Z4698,Z1162,Z1162⟩,⟨Z2030,(R Z5542 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2759 53),Z6428,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4136,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,(R Z5153 u106 106),Z1338,Z1338⟩,⟨Z2225,(R Z5716 u106 106),Z2225,Z2225⟩,⟨(R u57 Z2929 57),Z6781,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4314 u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u79 Z1593 79),(R Z5287 u109 109),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2412,Z5804,Z2412,Z2412⟩,⟨(R Z3099 u128 128),(R Z7097 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z984 4),Z4538,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z5404,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z6106,Z2649,Z2649⟩,⟨Z3498,(R (R Z7487 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3528,Z7495,(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z4552,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5414,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2662,Z6126,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z176 1),Z3776,Z7810,(R u1 Z176 1)⟩,⟨Z1174,Z4714,Z1174,Z1174⟩,⟨Z2040,(R Z5547 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2780 117),(R Z6454 u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4158 u109 109),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1346,Z5163,Z1346,Z1346⟩,⟨Z2237,(R Z5725 u109 109),Z2237,Z2237⟩,⟨(R u121 Z2934 121),(R Z6796 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4332 u91 91) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u96 Z1638 96),Z5292,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2432,Z5816,Z2432,Z2432⟩,⟨Z3105,(R Z7108 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7577 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R Z4583 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1931,(R (R Z5456 u91 91) u109 109),Z1931,Z1931⟩,⟨Z2698,Z6206,Z2698,Z2698⟩⟩,⟨⟨(R Z279 u78 78),Z3826,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1210 96),Z5072,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2070,Z5571,Z2070,Z2070⟩,⟨(R u53 Z2818 53),(R Z6549 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4196 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),Z5190,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2273,(R Z5754 u106 106),Z2273,Z2273⟩,⟨(R u57 Z2950 57),Z6867,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4364 u91 91),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1706,(R (R Z5319 u91 91) u109 109),Z1706,Z1706⟩,⟨Z2461,(R Z5834 u109 109),Z2461,Z2461⟩,⟨(R Z3233 u64 64),Z7165,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3635,(R Z7644 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R Z4634 u109 109),Z1100,Z1100⟩,⟨(R Z1976 u110 110),(R Z5480 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2726 53),Z6300,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R Z5100 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z5669 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2871,(R (R Z6652 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4243,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1485,(R Z5225 u106 106),Z1485,Z1485⟩,⟨(R u46 Z2349 46),(R Z5771 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u57 Z3002 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z882,Z4404,Z882,Z882⟩,⟨Z1788,Z5357,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5858,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3722,(R (R Z7731 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z1135,Z4670,Z1135,Z1135⟩,⟨Z2011,(R Z5507 u91 91),Z2011,Z2011⟩,⟨(R u117 Z2748 117),Z6366,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,Z5136,Z1310,Z1310⟩,⟨Z2196,Z5702,Z2196,Z2196⟩,⟨(R Z2911 u128 128),Z6736,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4292,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1564,Z5267,Z1564,Z1564⟩,⟨(R u46 Z2365 46),(R Z5787 u106 106),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3072,Z7066,Z3072,Z3072⟩⟩,⟨⟨Z956,Z4502,Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z5390 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2608,Z5993,Z2608,Z2608⟩,⟨Z3420,Z7403,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3538,(R (R Z7511 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R Z4560 u106 106) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,(R (R Z5421 u91 91) u106 106),Z1871,Z1871⟩,⟨Z2667,Z6133,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3784,(R (R Z7826 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1179,Z4726,Z1179,Z1179⟩,⟨Z2055,(R Z5551 u109 109),Z2055,Z2055⟩,⟨(R u117 Z2784 117),(R Z6494 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z526 79),Z4170,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1355,(R Z5168 u109 109),Z1355,Z1355⟩,⟨Z2241,(R Z5730 u109 109),Z2241,Z2241⟩,⟨(R u121 Z2938 121),Z6809,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4340 u91 91) u109 109),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5302,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u79 Z2436 79),(R Z5820 u109 109),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7589 u94 94),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z4592 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u46 Z1942 46),(R Z5463 u91 91),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2704,(R (R Z6232 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R Z303 u15 15),Z3830,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1217 96),Z5081,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2076,Z5582,Z2076,Z2076⟩,⟨(R u53 Z2822 53),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4212,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1433 96),(R Z5198 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2285,(R Z5759 u106 106),Z2285,Z2285⟩,⟨(R u57 Z2954 57),Z6899,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4378,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1735,(R Z5326 u91 91),Z1735,Z1735⟩,⟨(R u46 Z2469 46),Z5838,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R Z3259 u128 128),Z7175,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,Z7665,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R Z4642 u109 109),Z1108,Z1108⟩,⟨Z1986,(R (R Z5484 u91 91) u109 109),Z1986,Z1986⟩,⟨(R u53 Z2735 53),Z6322,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z5107 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,Z5678,Z2138,Z2138⟩,⟨(R Z2883 u64 64),(R (R Z6670 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4252,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1499,Z5232,Z1499,Z1499⟩,⟨(R u46 Z2353 46),(R Z5775 u106 106),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u57 Z3012 57),Z7014,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z901,Z4414,Z901,Z901⟩,⟨Z1796,Z5371,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5862,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,(R (R Z7306 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3732,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u68 Z163 68)⟩,⟨Z1146,Z4682,Z1146,Z1146⟩,⟨Z2021,Z5530,Z2021,Z2021⟩,⟨(R u117 Z2752 117),Z6380,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,Z5144,Z1328,Z1328⟩,⟨Z2212,(R Z5708 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2918 57),Z6745,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4302,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5273 u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2401,(R Z5791 u109 109),Z2401,Z2401⟩,⟨Z3076,Z7076,Z3076,Z3076⟩⟩,⟨⟨(R Z968 u91 91),(R Z4514 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5394 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,(R (R Z6028 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3427,(R (R Z7443 u64 64) u128 128),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R Z7522 u94 94),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R Z4566 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z5428 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,Z6160,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3791,(R (R Z7841 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1183,Z4730,Z1183,Z1183⟩,⟨Z2060,(R Z5559 u109 109),Z2060,Z2060⟩,⟨(R u117 Z2788 117),(R (R Z6529 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4178,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1365,Z5172,Z1365,Z1365⟩,⟨Z2248,Z5737,Z2248,Z2248⟩,⟨(R u121 Z2942 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4350 u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5308,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u79 Z2446 79),(R Z5826 u109 109),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3158,(R (R (R Z7136 u64 64) u94 94) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,Z7602,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4611,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1963,(R (R Z5468 u91 91) u106 106),Z1963,Z1963⟩,⟨Z2713,Z6270,Z2713,Z2713⟩⟩,⟨⟨Z330,Z3837,Z330,Z330⟩,⟨(R u96 Z1222 96),Z5087,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2080,Z5586,Z2080,Z2080⟩,⟨(R u117 Z2836 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4224 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1439 96),Z5207,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2291 u106 106),(R (R Z5763 u106 106) u109 109),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2974 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4386,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z5336,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2489,Z5843,Z2489,Z2489⟩,⟨Z3317,(R (R Z7226 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,(R (R Z7681 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R Z1123 u94 94),(R Z4648 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1998,(R Z5492 u91 91),Z1998,Z1998⟩,⟨(R u117 Z2739 117),Z6340,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,Z5112,Z1288,Z1288⟩,⟨Z2145,(R Z5683 u109 109),Z2145,Z2145⟩,⟨Z2895,(R (R Z6685 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z660 14),Z4270,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u14 Z1508 14),(R Z5248 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5779 u106 106),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u121 Z3026 121),(R (R Z7030 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z913,Z4470,Z913,Z913⟩,⟨Z1805,(R Z5376 u106 106),Z1805,Z1805⟩,⟨Z2581,Z5867,Z2581,Z2581⟩,⟨Z3384,(R (R Z7331 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3738,(R (R Z7786 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1158,Z4690,Z1158,Z1158⟩,⟨Z2027,Z5538,Z2027,Z2027⟩,⟨(R u53 Z2756 53),Z6414,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z464,(R Z4130 u91 91),Z464,Z464⟩,⟨(R Z1335 u94 94),(R (R Z5149 u106 106) u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2221,(R Z5713 u106 106),Z2221,Z2221⟩,⟨(R u57 Z2926 57),Z6776,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4309,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5277 u109 109),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2406,(R Z5795 u109 109),Z2406,Z2406⟩,⟨Z3093,(R Z7085 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z976 4),Z4528,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),Z5399,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,(R (R Z6098 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3489,(R (R Z7460 u64 64) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7538 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R Z4578 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R (R Z5446 u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2693,Z6170,Z2693,Z2693⟩⟩,⟨⟨Z251,Z3803,Z251,Z251⟩,⟨Z1192,(R Z5065 u109 109),Z1192,Z1192⟩,⟨Z2065,(R Z5563 u109 109),Z2065,Z2065⟩,⟨(R u53 Z2808 53),(R Z6538 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4186,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1403,Z5182,Z1403,Z1403⟩,⟨Z2264,Z5750,Z2264,Z2264⟩,⟨Z2946,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u79 Z756 79),(R Z4359 u91 91),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u46 Z2455 46),(R Z5830 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),Z7150,(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3611,(R (R Z7632 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z4620,Z1088,Z1088⟩,⟨(R Z1972 u110 110),(R (R Z5473 u91 91) u109 109),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2717,Z6286,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z340 4),Z3854,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R (R Z5094 u91 91) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u57 Z2086 57),Z5656,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2846 117),Z6630,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z599,Z4234,Z599,Z599⟩,⟨Z1470,(R Z5218 u91 91),Z1470,Z1470⟩,⟨(R u46 Z2297 46),(R (R Z5767 u106 106) u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R u121 Z2981 121),Z6957,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4396,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),(R Z5353 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5851,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3335,(R Z7248 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3692,(R (R (R Z7696 u64 64) u94 94) u128 128),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),Z4662,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2007,(R Z5502 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2743 117),Z6350,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,(R Z5130 u109 109),Z1299,Z1299⟩,⟨(R u46 Z2154 46),Z5687,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z2906 u128 128),(R (R Z6706 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4282 u109 109),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1518,Z5259,Z1518,Z1518⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5783 u106 106),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u121 Z3037 121),Z7056,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z917,(R Z4482 u109 109),Z917,Z917⟩,⟨Z1815,(R Z5381 u106 106),Z1815,Z1815⟩,⟨Z2600,Z5872,Z2600,Z2600⟩,⟨Z3390,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3754,(R (R Z7796 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1163,Z4702,Z1163,Z1163⟩,⟨Z2032,(R (R Z5543 u106 106) u109 109),Z2032,Z2032⟩,⟨(R u53 Z2760 53),Z6430,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4142,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1339 u94 94),(R Z5154 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,(R Z5717 u109 109),Z2230,Z2230⟩,⟨(R u121 Z2930 121),(R Z6783 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4322 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1594,(R Z5288 u109 109),Z1594,Z1594⟩,⟨Z2413,Z5805,Z2413,Z2413⟩,⟨(R Z3100 u128 128),Z7098,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z986 4),Z4540,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z5406,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,Z6110,Z2658,Z2658⟩,⟨Z3501,(R Z7491 u94 94),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3530,(R (R Z7500 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R Z4554 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z5416,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,(R Z6129 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R (R Z7817 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1176,Z4718,Z1176,Z1176⟩,⟨Z2044,(R Z5548 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2781 117),(R (R Z6489 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z517,Z4162,Z517,Z517⟩,⟨Z1347,(R Z5165 u109 109),Z1347,Z1347⟩,⟨Z2238,(R Z5726 u109 109),Z2238,Z2238⟩,⟨(R u121 Z2935 121),Z6800,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4334 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1640 96),Z5296,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2433,(R Z5817 u109 109),Z2433,Z2433⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7116,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,(R Z7578 u94 94),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R Z4584 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u46 Z1933 46),(R Z5457 u91 91),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2699,Z6212,Z2699,Z2699⟩⟩,⟨⟨(R Z280 u78 78),Z3827,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1212,Z5074,Z1212,Z1212⟩,⟨Z2071,Z5575,Z2071,Z2071⟩,⟨(R u53 Z2819 53),(R Z6550 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),Z5191,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,(R Z5755 u106 106),Z2274,Z2274⟩,⟨(R u57 Z2951 57),(R (R Z6873 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4366 u91 91),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,(R Z5323 u91 91),Z1712,Z1712⟩,⟨Z2463,(R Z5835 u109 109),Z2463,Z2463⟩,⟨(R Z3234 u64 64),(R (R Z7166 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3637,(R Z7650 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R Z4636 u109 109),Z1101,Z1101⟩,⟨Z1977,(R (R Z5481 u91 91) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2728 53),Z6308,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z5101 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5670 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,Z6654,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z653 14),Z4246,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1495 u94 94),(R Z5227 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u46 Z2350 46),(R Z5772 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u57 Z3003 57),(R Z6999 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z885,Z4406,Z885,Z885⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5859,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R Z7297 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3725,(R (R (R Z7740 u64 64) u94 94) u128 128),(R u68 Z160 68)⟩,⟨Z1137,Z4672,Z1137,Z1137⟩,⟨Z2012,(R Z5508 u91 91),Z2012,Z2012⟩,⟨(R u117 Z2749 117),Z6370,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,(R Z5138 u106 106),Z1311,Z1311⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨(R u57 Z2914 57),Z6737,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4294,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1566,(R Z5268 u106 106),Z1566,Z1566⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5788 u106 106),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R Z3073 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z964 u91 91),Z4506,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5391 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2609,Z6022,Z2609,Z2609⟩,⟨Z3422,(R (R Z7410 u64 64) u128 128),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R Z7512 u94 94),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z4562 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),(R (R Z5423 u91 91) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6142,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3786,(R (R Z7831 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1180,Z4727,Z1180,Z1180⟩,⟨Z2056,Z5555,Z2056,Z2056⟩,⟨(R u117 Z2785 117),Z6497,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4172,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1358,(R Z5169 u109 109),Z1358,Z1358⟩,⟨Z2242,(R Z5731 u109 109),Z2242,Z2242⟩,⟨(R u121 Z2939 121),Z6818,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4342 u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5303,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u79 Z2437 79),(R Z5821 u109 109),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7128 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨Z35,Z3586,(R (R (R Z7596 u64 64) u94 94) u128 128),Z35⟩,⟨(R u117 Z1064 117),Z4595,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,(R (R Z5464 u91 91) u106 106),Z1954,Z1954⟩,⟨Z2705,Z6234,Z2705,Z2705⟩⟩,⟨⟨(R Z307 u15 15),Z3832,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1218,Z5082,Z1218,Z1218⟩,⟨Z2077,Z5583,Z2077,Z2077⟩,⟨(R u117 Z2833 117),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4214 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1435,(R Z5200 u109 109),Z1435,Z1435⟩,⟨Z2287,(R Z5760 u106 106),Z2287,Z2287⟩,⟨(R u57 Z2955 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4380,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1736,(R Z5330 u106 106),Z1736,Z1736⟩,⟨Z2472,Z5839,Z2472,Z2472⟩,⟨(R Z3260 u128 128),(R (R Z7201 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R (R Z7666 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R Z4643 u109 109),Z1114,Z1114⟩,⟨Z1988,(R (R Z5485 u91 91) u109 109),Z1988,Z1988⟩,⟨(R u53 Z2736 53),Z6326,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),Z5108,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,(R Z5680 u109 109),Z2140,Z2140⟩,⟨(R Z2884 u64 64),(R (R Z6672 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4254 u91 91),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1505,Z5233,Z1505,Z1505⟩,⟨(R u46 Z2354 46),(R Z5776 u106 106),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 Z3013 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z903,Z4416,Z903,Z903⟩,⟨Z1799,(R Z5373 u106 106),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5864,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,Z7320,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3733,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u68 Z164 68)⟩,⟨Z1151,Z4683,Z1151,Z1151⟩,⟨Z2024,(R Z5532 u106 106),Z2024,Z2024⟩,⟨Z2753,(R (R Z6398 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z427 65),Z3966,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1329,Z5146,Z1329,Z1329⟩,⟨Z2215,(R (R Z5709 u106 106) u109 109),Z2215,Z2215⟩,⟨(R u57 Z2920 57),Z6746,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4303,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u96 Z1581 96),(R Z5274 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2402,(R Z5792 u109 109),Z2402,Z2402⟩,⟨Z3086,Z7079,Z3086,Z3086⟩⟩,⟨⟨(R Z969 u91 91),Z4520,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5395 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6044,Z2623,Z2623⟩,⟨Z3428,(R Z7444 u94 94),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R Z7523 u94 94),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R Z4567 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5429 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,Z6162,Z2673,Z2673⟩⟩,⟨⟨Z225,Z3792,(R (R Z7842 u64 64) u128 128),Z225⟩,⟨Z1185,Z4732,Z1185,Z1185⟩,⟨Z2061,(R Z5560 u109 109),Z2061,Z2061⟩,⟨(R u117 Z2789 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4180,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,Z5174,Z1367,Z1367⟩,⟨Z2254,Z5741,Z2254,Z2254⟩,⟨(R u121 Z2943 121),Z6831,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4352 u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,Z5309,Z1659,Z1659⟩,⟨(R u79 Z2447 79),(R Z5827 u109 109),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R Z3180 u64 64),Z7138,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,(R (R Z7604 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,Z4613,Z1076,Z1076⟩,⟨Z1966,(R (R Z5469 u91 91) u106 106),Z1966,Z1966⟩,⟨Z2714,Z6274,Z2714,Z2714⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨(R u96 Z1223 96),(R Z5088 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2081,(R Z5653 u106 106),Z2081,Z2081⟩,⟨(R u117 Z2843 117),Z6623,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4226,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1444 u91 91),(R (R Z5212 u91 91) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2292 u106 106),(R (R Z5764 u106 106) u109 109),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2976 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4390 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5337,Z1761,Z1761⟩,⟨Z2498,Z5845,Z2498,Z2498⟩,⟨Z3319,(R (R Z7237 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3686,(R (R Z7686 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R Z1124 u94 94),Z4651,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2003,(R Z5493 u91 91),Z2003,Z2003⟩,⟨(R u117 Z2740 117),(R (R Z6345 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3877,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1290,Z5113,Z1290,Z1290⟩,⟨(R u46 Z2147 46),(R Z5684 u109 109),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z2897,(R (R Z6686 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R Z4274 u106 106),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1509,(R Z5250 u109 109),Z1509,Z1509⟩,⟨(R u46 (R u14 Z2358 14) 46),(R Z5780 u106 106),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u121 Z3027 121),(R (R Z7035 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z914,Z4472,Z914,Z914⟩,⟨Z1808,(R Z5378 u106 106),Z1808,Z1808⟩,⟨Z2582,Z5868,Z2582,Z2582⟩,⟨Z3385,(R (R Z7342 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,Z7789,(R u68 Z168 68)⟩,⟨Z1160,Z4692,Z1160,Z1160⟩,⟨Z2028,Z5540,Z2028,Z2028⟩,⟨(R u53 Z2757 53),Z6416,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4132 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1336 u94 94),(R Z5150 u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2223,(R Z5714 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2927 57),Z6777,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4310,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1588 96),Z5283,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2407,Z5800,Z2407,Z2407⟩,⟨Z3094,Z7093,Z3094,Z3094⟩⟩,⟨⟨(R u4 Z978 4),Z4530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5402,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2645,(R (R Z6100 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3491,(R (R Z7478 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,Z7544,(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R Z4579 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R Z5452 u91 91),Z1924,Z1924⟩,⟨Z2694,Z6176,Z2694,Z2694⟩⟩,⟨⟨(R Z275 u78 78),Z3806,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1198,Z5066,Z1198,Z1198⟩,⟨Z2066,(R Z5564 u109 109),Z2066,Z2066⟩,⟨(R u53 Z2809 53),(R Z6542 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4188,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2266,Z5751,Z2266,Z2266⟩,⟨(R u57 Z2947 57),(R (R Z6855 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4361 u91 91),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u65 Z1694 65),(R Z5313 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u46 Z2456 46),(R Z5831 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R (R Z3209 u94 94) u110 110),(R (R Z7151 u64 64) u128 128),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3613,(R Z7633 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R Z4624 u109 109),Z1090,Z1090⟩,⟨Z1973,(R Z5476 u91 91),Z1973,Z1973⟩,⟨Z2718,(R (R Z6290 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z341 4),Z3858,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,(R Z5095 u91 91),Z1231,Z1231⟩,⟨(R u57 Z2089 57),Z5661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2847 117),Z6634,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z609 14),Z4236,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1471,(R Z5219 u91 91),Z1471,Z1471⟩,⟨(R u46 Z2299 46),(R Z5768 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z2999,(R (R Z6958 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z851 65),Z4398,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5354,Z1765,Z1765⟩,⟨(R (R Z2504 u110 110) u128 128),Z5852,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3337,(R (R (R Z7256 u64 64) u94 94) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3696,(R (R Z7704 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),Z4663,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2008,(R Z5504 u91 91),Z2008,Z2008⟩,⟨(R u117 Z2744 117),Z6358,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3882,Z387,Z387⟩,⟨Z1300,Z5131,Z1300,Z1300⟩,⟨Z2189,Z5691,Z2189,Z2189⟩,⟨(R Z2907 u128 128),(R (R Z6708 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4286,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u14 Z1519 14),(R Z5260 u109 109),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 Z2362 46),(R Z5784 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 Z3039 121),(R Z7058 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z935,Z4490,Z935,Z935⟩,⟨Z1816,(R Z5382 u109 109),Z1816,Z1816⟩,⟨Z2602,Z5958,Z2602,Z2602⟩,⟨Z3412,(R (R Z7369 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3756,Z7803,(R u68 Z172 68)⟩,⟨Z1165,Z4704,Z1165,Z1165⟩,⟨Z2033,(R Z5544 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2761 53),Z6438,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4146,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1340 u94 94),(R Z5155 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2233,Z5718,Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z6790,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4326 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u79 Z1595 79),(R Z5289 u109 109),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2415,Z5809,Z2415,Z2415⟩,⟨(R Z3101 u128 128),Z7099,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z987 4),Z4543,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z5407,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2659,Z6112,Z2659,Z2659⟩,⟨Z3503,Z7492,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29320 ok29320)
