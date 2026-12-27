import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s34478 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359063) (lf 108861181181966) (lf 90117)) (node (lf 88859811084653856798556166) (lf 125351037157383) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 98962489655348) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 1080990361923141728) (lf 1859755) (lf 1859755))) (node (node (lf 7379454317793767374980) (lf 3359103) (lf 7010609507207108591638) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 98961684070428) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412361) (lf 126450683084854) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 1022420479438716948) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 1116988374160179246) (lf 120957017227296) (lf 46732801187861)) (node (lf 101716973625493) (lf 125351037239324) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048137830297584074776) (lf 8855473085556978401338) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 1044959919260631078) (lf 2072701) (lf 2072701))) (node (node (lf 51131384602653) (lf 9060728886) (lf 7969930291925018607676) (lf 51131384602653)) (node (lf 16980091061) (lf 95665968037934) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563297027211302) (lf 1135032458745249870) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260711) (lf 81373255860236) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3514795) (lf 87970862596116) (lf 1335435)) (node (lf 7046766629) (lf 138547391594592) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1026919679543509044) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 1117018060370149476) (lf 1941733) (lf 1941733))) (node (node (lf 9887797105876965343236) (lf 102258473926661) (lf 87971265249306) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 131948911968284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823225868432) (lf 131949851967542) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121131061) (lf 1022420479572934678) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 98965106884660) (lf 96768163708966) (lf 1253401)) (node (lf 34638307581975) (lf 1135039055815114780) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725987057749) (lf 112156629172300) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 1022435875017654328) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 1080966174210916410) (lf 8560181070686570725444) (lf 1269911)) (node (lf 12819308705) (lf 1116988373556199470) (lf 12819308705) (lf 12819308705)) (node (lf 57731273498665) (lf 136347495612500) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 91268860657676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3342697) (lf 7305766418486741418004) (lf 188423)) (node (lf 3959775267) (lf 1135033558995271782) (lf 3959775267) (lf 3959775267)) (node (lf 44535388872717) (lf 1026922976333217846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 1022407284762116108) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 125353251864604) (lf 103364428267546) (lf 2214731789)) (node (lf 1450129) (lf 112155823800348) (lf 1450129) (lf 1450129)) (node (lf 64327672078421) (lf 102261024473146) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147495) (lf 15234973722) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393365) (lf 98964502642695) (lf 101166881374256) (lf 12416393365)) (node (lf 12416622761) (lf 1080959575597170734) (lf 12416622761) (lf 12416622761)) (node (lf 12986944727638820388896) (lf 112158642536524) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211535) (lf 15235268670) (lf 3211535) (lf 3211535))) (node (node (lf 1297089471455625232) (lf 9060483150) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 837768493180338228) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404841) (lf 1135033558256894036) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 6124985643284297842702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 6936696430122569564182) (lf 79791760605869320014184452)) (node (lf 12685025445) (lf 95661135872028) (lf 12685025445) (lf 12685025445)) (node (lf 121509793800333) (lf 8456355894) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919587536) (lf 1022413881966198798) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 95666437537838) (lf 101165807632416) (lf 1543675923)) (node (lf 31339638579221) (lf 8456355868) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 1035930175722405946) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643491687329514818043960) (lf 1022418281489170468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 125351036895237) (lf 7674701319752812838968) (lf 12550627467)) (node (lf 855787295844221082) (lf 9298077843139431333934) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 107598678076773038304280644) (lf 131948912214094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162395) (lf 14496325720) (lf 3162395) (lf 3162395))) (node (node (lf 10773132748219717271556) (lf 125353251864660) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026932878448541828) (lf 918833288486420532) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892971) (lf 1135032458745249878) (lf 892971) (lf 892971)) (node (lf 3359055) (lf 7674566188674247294990) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 127552879132686) (lf 155659)) (node (lf 783718705347707014) (lf 136347495612423) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416069) (lf 1135006070466068532) (lf 5436416069) (lf 5436416069)) (node (lf 7584194661) (lf 1117024657037197408) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3473791) (lf 103364159832086) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 1035926877187244060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 8456503350) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 972858890016981012) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237060) (lf 95666572345390) (lf 8560081973902582349860) (lf 83418980840616371656237060)) (node (lf 6936804533563976614036) (lf 138546787385372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136354006106264) (lf 9150666026733141884986) (lf 136354006106264) (lf 136354006106264)) (node (lf 14020088513050675216444) (lf 1022425978875985968) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 51131384569869) (lf 102263507550266) (lf 120958896275516) (lf 51131384569869)) (node (lf 34638576148527) (lf 1135002771931267118) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941351) (lf 1135033558256894030) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457327) (lf 6936669403027247153164) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3457381) (lf 7010510426915794632724) (lf 1597603)) (node (lf 11342766245) (lf 1035953267547095140) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1035926878798266420) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1080990362862747750) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 112155286536197) (lf 7674593216869081333786) (lf 918813498284261508)) (node (lf 8781505959233624260750) (lf 918836583665713180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933395) (lf 918836583800078394) (lf 5704933395) (lf 5704933395)) (node (lf 7852564565) (lf 1022438071759241238) (lf 7852564565) (lf 7852564565))) (node (node (lf 5972893719) (lf 1026919680013271092) (lf 101166210285606) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 138546921832476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 1117004865827668044) (lf 68725987057693) (lf 68725987057693)) (node (lf 3482023) (lf 1022425979681292348) (lf 3482023) (lf 3482023))) (node (node (lf 12819030159) (lf 1135009369739460666) (lf 127556503011396) (lf 12819030159)) (node (lf 12685025441) (lf 98961281433652) (lf 12685025441) (lf 12685025441)) (node (lf 66528037642341) (lf 126450683084884) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 8117414146134136815628) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1237127) (lf 3285391) (lf 104463537258516) (lf 1237127)) (node (lf 1400995) (lf 1135039055815114757) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 102263037575222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129454063665) (lf 1022424876948422668) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436088337) (lf 131950321729564) (lf 118757591285786) (lf 5436088337)) (node (lf 1466419) (lf 1035940071326973980) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1116994970222968890) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523800663) (lf 1022418281220735008) (lf 8523800663) (lf 8523800663))) (node (node (lf 14564139161) (lf 102258474139655) (lf 103365904662576) (lf 14564139161)) (node (lf 16711622809) (lf 837765193437495342) (lf 16711622809) (lf 16711622809)) (node (lf 12986944727638820388896) (lf 9150621000632472748108) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178773) (lf 1022435875957178438) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 131948912164871) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 9150422829054728552500) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 131949851967572) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260741) (lf 81373390077966) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384583) (lf 3449251) (lf 8117288050842128351254) (lf 1384583)) (node (lf 15906250893) (lf 95663149137948) (lf 15906250893) (lf 15906250893)) (node (lf 8707800064226900869260) (lf 131948912214070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1085498367650955440) (lf 1022431474152505358) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5570224147) (lf 837765192095219719) (lf 7674701306558673305632) (lf 5570224147)) (node (lf 31339638464533) (lf 126450682986524) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 102263037804602) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775325369) (lf 1022431475628900388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521691) (lf 126452897726518) (lf 107764488110136) (lf 51129505521691)) (node (lf 1548349) (lf 1135002771931119662) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 6443155534) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490077) (lf 15571116136) (lf 3490077) (lf 3490077))) (node (node (lf 11342749859) (lf 131950321729620) (lf 11342749859) (lf 11342749859)) (node (lf 56630687899719) (lf 1026919677798498356) (lf 56630687899719) (lf 56630687899719)) (node (lf 811083) (lf 126452293746774) (lf 811083) (lf 811083)) (node (lf 3490127) (lf 90169483231246) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 6936669407425293664276) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 138547525812310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 1080962874132398132) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 136347898544224) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476770955) (lf 95666437472284) (lf 7674737329858134196246) (lf 11476770955)) (node (lf 105015240155303) (lf 98964502642716) (lf 105015240155303) (lf 105015240155303)) (node (lf 101553310987325458780586000) (lf 1135032458745249846) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 1044959918052671508) (lf 1859795) (lf 1859795))) (node (node (lf 98966046916740) (lf 837768495663366196) (lf 103365099356196) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 1117018059967332380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1116994970625966138) (lf 1810635) (lf 1810635)) (node (lf 139104597410012) (lf 11811971120) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 1319067) (lf 102263641866298) (lf 108864402407486) (lf 1319067)) (node (lf 12819325103) (lf 9298185929530488422446) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 131949851967566) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 7010483400919983849484) (lf 3260721) (lf 3260721)))) (node (node (node (lf 172037) (lf 3408231) (lf 6936804515414115024916) (lf 172037)) (node (lf 11879653541) (lf 1135032458745249797) (lf 11879653541) (lf 11879653541)) (node (lf 1679563) (lf 9298276004821570879540) (lf 1679563) (lf 1679563)) (node (lf 7584210991) (lf 1117024657439916144) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961593105863866925062) (lf 8926167068) (lf 7969786158045244817434) (lf 9961593105863866925062)) (node (lf 1369121227842846736) (lf 102261024309276) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1728659) (lf 8412634134196832010298) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 1022413882771505178) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825475609) (lf 1080962875541815348) (lf 8117414160427787976742) (lf 3825475609)) (node (lf 66524279136297) (lf 810743596075876398) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718491165) (lf 1080976068271849548) (lf 68725718491165) (lf 68725718491165)) (node (lf 3211529) (lf 990895280369664060) (lf 3211529) (lf 3211529))) (node (node (lf 855771900466610318) (lf 112155823800327) (lf 127556637229126) (lf 855771900466610318)) (node (lf 104466222612640) (lf 1035926877187260468) (lf 104466222612640) (lf 104466222612640)) (node (lf 108807456308923179341512744) (lf 8456503380) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 107761535320076) (lf 3359035) (lf 3359035)))) (node (node (node (lf 204807) (lf 3457393) (lf 8117540251321749930004) (lf 204807)) (node (lf 12550791339) (lf 131950321844336) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114897932) (lf 1026932871938015286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488242360368) (lf 1022438071088152588) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026940559) (lf 136348502523932) (lf 6936723457217891975200) (lf 14026940559)) (node (lf 3691405347) (lf 112158642372636) (lf 3691405347) (lf 3691405347)) (node (lf 102762089264516544363790356) (lf 102261024522298) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 1022425977802244128) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404224881745549475850) (lf 5234933767) (lf 114361021104176) (lf 10404224881745549475850)) (node (lf 33539064487963) (lf 8412553062806469427246) (lf 33539064487963) (lf 33539064487963)) (node (lf 811043) (lf 9298239989218691383372) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 1022435876628267088) (lf 3293461) (lf 3293461))) (node (node (lf 11476967587) (lf 138547525812302) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 918833285667848244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063144) (lf 125351037239382) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260743) (lf 6493947546356924235790) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384581) (lf 3219847) (lf 7674593214670058078230) (lf 1384581)) (node (lf 846773498378748044) (lf 1080959575597105180) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 44535523106831) (lf 6443155510) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 15234875406) (lf 958547) (lf 958547))) (node (node (lf 12013707411) (lf 95666572001326) (lf 107762877497376) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 8456405020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 1116994970223116346) (lf 53332287348809) (lf 53332287348809)) (node (lf 1121531563521933496) (lf 1022418281623388198) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537051025421) (lf 136348502523958) (lf 8117423179721670639676) (lf 33537051025421)) (node (lf 68723570810909) (lf 1026916379263664174) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 136347495612494) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277089) (lf 78074720927756) (lf 3277089) (lf 3277089))) (node (node (lf 12148088997) (lf 138546787287045) (lf 12148088997) (lf 12148088997)) (node (lf 98531217785703672605851654) (lf 98964502855732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958125) (lf 1135043453861691478) (lf 1958125) (lf 1958125)) (node (lf 3162451) (lf 101164599672846) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 6936696429023057936404) (lf 1204359)) (node (lf 3825541159) (lf 126452897726560) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 8486529193584326639668) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 1035953267077333092) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 3624108037) (lf 120956346138646) (lf 1155085)) (node (lf 96218744414351) (lf 5637586972) (lf 96218744414351) (lf 96218744414351)) (node (lf 131955422757064) (lf 1135033558256894006) (lf 131955422757064) (lf 131955422757064)) (node (lf 2007157) (lf 1022405086409916438) (lf 2007157) (lf 2007157))) (node (node (lf 10256777027746147745798) (lf 98961281417223) (lf 118758262374436) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 1117019159478976540) (lf 34638441930775) (lf 34638441930775)) (node (lf 1663131) (lf 112156629123148) (lf 1663131) (lf 1663131)) (node (lf 1720444884832141422) (lf 1022421581366280248) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12819112079) (lf 1035930177802911802) (lf 118760007204926) (lf 12819112079)) (node (lf 12819341497) (lf 1035923580263383086) (lf 12819341497) (lf 12819341497)) (node (lf 1908841) (lf 6443155540) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 6936714439023520940044) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1220741) (lf 3178857) (lf 8117414150532183326740) (lf 1220741)) (node (lf 15637815465) (lf 125352782102535) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 102259816349750) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1022398488668962828) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 8926265372) (lf 7969822186842263846938) (lf 1140973581)) (node (lf 16174686383) (lf 1116994970222805020) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 9298077849736501100602) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443547829) (lf 1022431474957811738) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780631) (lf 1135006070465789957) (lf 104464745218086) (lf 10805780631)) (node (lf 11511025036863824265240) (lf 810743598894448686) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332555800609) (lf 1026932871938179148) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326217) (lf 12617474108) (lf 3326217) (lf 3326217))) (node (node (lf 1297054836503805968) (lf 1135019264605519879) (lf 120960775323736) (lf 1297054836503805968)) (node (lf 1597507) (lf 7527109350565335220276) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 1135032458745249876) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 114358605185036) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204817) (lf 3391859) (lf 7674539171474529533974) (lf 204817)) (node (lf 11879669925) (lf 136348368355448) (lf 11879669925) (lf 11879669925)) (node (lf 121510062301381) (lf 5772001334) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507191877809) (lf 1022399588314824718) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 8455946245) (lf 7969786161343779700768) (lf 11879587985)) (node (lf 12550824099) (lf 125351037091868) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400518164) (lf 1116994970223018042) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66527500640313) (lf 1044959918857977888) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 8926183478) (lf 7010609525898806263864) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 9297996778346138517550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859747) (lf 1135019264740130892) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 15235416144) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 9060401236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 8486421107193269551156) (lf 125907840344261) (lf 125907840344261)) (node (lf 9150666052578913616040) (lf 138546787385430) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391821) (lf 8117261024846317568014) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1646737) (lf 3441021) (lf 6936804516513626652694) (lf 1646737)) (node (lf 1062952877562298508) (lf 98959670804508) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12322920480632667160590) (lf 136347495612470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974899) (lf 1022407285298987028) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1035923580733145134) (lf 7969930276531855818784) (lf 14161207443)) (node (lf 101716973740197) (lf 131948912230428) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332377) (lf 8855464078357723643962) (lf 53332287332377) (lf 53332287332377)) (node (lf 1121530463204868280) (lf 1022425978204897318) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537319477269) (lf 138547525812278) (lf 8117450201319434911804) (lf 33537319477269)) (node (lf 16980091067) (lf 95665968021550) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 136347495694414) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 6936642381429482881036) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 8926511188) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 1080962874132299828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 1080989262411497568) (lf 1958115) (lf 1958115)) (node (lf 3424597) (lf 103363622961166) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 114358739402766) (lf 155653)) (node (lf 88859811120682653817520134) (lf 126450683002885) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 1035926877187522612) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 1117019159478976608) (lf 1663147) (lf 1663147))) (node (node (lf 1006739467) (lf 3383707) (lf 7674692293861860409366) (lf 1006739467)) (node (lf 26941189316623) (lf 98961818288156) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 131948912312374) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 855765299705135124) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 1135002771930857477) (lf 127554087092256) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 126450683084828) (lf 134702591025317) (lf 134702591025317)) (node (lf 16644776136) (lf 9150620990736868098106) (lf 16644776136) (lf 16644776136)) (node (lf 68726792364093) (lf 15235072038) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 918836583665713157) (lf 114361826410556) (lf 33537050976269)) (node (lf 2072765) (lf 1026916379263762478) (lf 2072765) (lf 2072765)) (node (lf 131407277777095) (lf 125352782102606) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309863) (lf 8117243009348296425484) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3375461) (lf 8560027921910960783380) (lf 1597579)) (node (lf 3825606697) (lf 138547525812320) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 8855473082258443518004) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 1135032458879664228) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797112474236461060) (lf 102263507337244) (lf 90170288537626) (lf 9887797112474236461060)) (node (lf 8781442908838841073806) (lf 136347495350300) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1135043453861691446) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1022425977131155478) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 98961818288133) (lf 6936804525309719674918) (lf 1677910037)) (node (lf 65424633159703) (lf 131949851967516) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555767837) (lf 1026932871938080844) (lf 53332555767837) (lf 53332555767837)) (node (lf 3195139) (lf 1044959920468590648) (lf 3195139) (lf 3195139))) (node (node (lf 12819062927) (lf 1116994971095728186) (lf 8560226106682844512324) (lf 12819062927)) (node (lf 12819243169) (lf 1135002772065714222) (lf 12819243169) (lf 12819243169)) (node (lf 66528037642343) (lf 138546787303508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473719) (lf 8117360102938608271372) (lf 3473719) (lf 3473719)))) (node (node (node (lf 319495) (lf 3359083) (lf 7674701299961603538964) (lf 319495)) (node (lf 3959775243) (lf 126452293746693) (lf 3959775243) (lf 3959775243)) (node (lf 51132727140365) (lf 1080966172666970166) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 1022408384273760268) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 125353386082332) (lf 7969849208440028119066) (lf 3288473613)) (node (lf 1974449) (lf 112155958018076) (lf 1974449) (lf 1974449)) (node (lf 51133264076821) (lf 1026922976333381690) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147479) (lf 1022407286104293408) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563877013) (lf 98965107228724) (lf 7674692308155511570480) (lf 14563877013)) (node (lf 12416622745) (lf 1116988373153005614) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401323098144) (lf 9298185946023162839116) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244303) (lf 1022425980218163268) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164750401552) (lf 125351037091847) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13624729795) (lf 8412553066105004310580) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 126452293746772) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178821) (lf 6493920524759159963662) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1106053) (lf 3375481) (lf 7010483406417541988374) (lf 1106053)) (node (lf 11879620749) (lf 837765192095219740) (lf 11879620749) (lf 11879620749)) (node (lf 130306960629901) (lf 5772050486) (lf 130306960629901) (lf 130306960629901)) (node (lf 1085498367919587504) (lf 1022418280012775438) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812111379) (lf 95666571755566) (lf 8117414157129253093408) (lf 1812111379)) (node (lf 33538661834773) (lf 5772050460) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713788950) (lf 1080966172667199546) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 13872496542763149099064) (lf 1022420480512458788) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 18143888236565) (lf 125353251864630) (lf 7969849224932702535736) (lf 18143888236565)) (node (lf 855787295844155546) (lf 95663149400110) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 107598678076773038304280612) (lf 136347495596110) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195163) (lf 15235481688) (lf 3195163) (lf 3195163))) (node (node (lf 10773348921001831055364) (lf 125351037140999) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026932878649892996) (lf 98961684283444) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 909411) (lf 125352782102614) (lf 909411) (lf 909411)) (node (lf 3408207) (lf 7969714093854136991758) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 8117243013746342936596) (lf 286731)) (node (lf 8486285992611741450374) (lf 136348502523990) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 98964502921268) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 1135039055815114848) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885804043) (lf 3506559) (lf 7674701301061115166742) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 1080962874132037660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395921) (lf 1035953265466703926) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023651) (lf 1022435872601735188) (lf 2023651) (lf 2023651))) (node (node (lf 810731505810817156) (lf 98959670804485) (lf 96768029491236) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 8456503324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354006106264) (lf 9298239979323086733370) (lf 136354006106264) (lf 136354006106264)) (node (lf 14020088513050138345532) (lf 1022431476434206768) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 85837127663780156267462668) (lf 102260353220615) (lf 127555966140476) (lf 85837127663780156267462668)) (node (lf 69823216705591) (lf 95665968119854) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 126452293746766) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178801) (lf 8117261023746805940236) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 7010555462912068419604) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1080989263820882020) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 9150666023434607001652) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 1117019159881777254) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 112159112134684) (lf 7969741122048971030554) (lf 1171471)) (node (lf 1450033) (lf 102259816349724) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 918836584202731578) (lf 5839151171) (lf 5839151171)) (node (lf 7852564533) (lf 1044959918186889238) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797333) (lf 1026919677798285319) (lf 7010609516003201613862) (lf 2214797333)) (node (lf 1515577) (lf 810743594062610478) (lf 1515577) (lf 1515577)) (node (lf 68725718556749) (lf 1135019264605585484) (lf 68725718556749) (lf 68725718556749)) (node (lf 3514795) (lf 1022431477239513148) (lf 3514795) (lf 3514795))) (node (node (lf 1237135) (lf 102263507894330) (lf 8560226107782356140102) (lf 1237135)) (node (lf 12416589985) (lf 98961684086836) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227529) (lf 131948912312404) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277113) (lf 103363488743436) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3375473) (lf 107762072190996) (lf 1368199)) (node (lf 1532075) (lf 1135039056419192944) (lf 1532075) (lf 1532075)) (node (lf 100344827885064449117683724) (lf 112155823800374) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992464) (lf 1022425976460066828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 131950455947292) (lf 120956614574106) (lf 5436219409)) (node (lf 3691421747) (lf 1080976068271767580) (lf 3691421747) (lf 3691421747)) (node (lf 64327672045589) (lf 1135009369000886330) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523800631) (lf 1022420480244023328) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 102263641554998) (lf 104465416306736) (lf 1269787)) (node (lf 1116994424494424216) (lf 837765193840148526) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 827491) (lf 9298194953222417596492) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 1022438074980466758) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 131950455947342) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 9297996781644673400884) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803273) (lf 1135043453861691476) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293509) (lf 7305586271203111387150) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646727) (lf 3473785) (lf 87970996813846) (lf 1646727)) (node (lf 12684927117) (lf 95663283355676) (lf 12684927117) (lf 12684927117)) (node (lf 8707854109071898132620) (lf 136347495596086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1085497268139327664) (lf 1022435872199081998) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5570256915) (lf 918829990421299246) (lf 7969849211738563002400) (lf 5570256915)) (node (lf 33538661720085) (lf 131948912214044) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1026922976333529146) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 1044959919126413348) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15944730714125) (lf 131950321729590) (lf 114361557975096) (lf 15944730714125)) (node (lf 33539064504349) (lf 95665967972398) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 125351037157454) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178785) (lf 5903597691702104670220) (lf 3178785) (lf 3178785))) (node (node (lf 12148056227) (lf 136348368306260) (lf 12148056227) (lf 12148056227)) (node (lf 56630151012419) (lf 1080962874132250676) (lf 56630151012419) (lf 56630151012419)) (node (lf 811051) (lf 1117024657037197398) (lf 811051) (lf 811051)) (node (lf 3244369) (lf 91268994875406) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 8117261028144852451348) (lf 1335429)) (node (lf 1384489) (lf 8456421381) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1116991671688233012) (lf 7047159881) (lf 7047159881)) (node (lf 8389501005) (lf 138546921832544) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 95666571690012) (lf 7969885235038023893014) (lf 13624254603)) (node (lf 97318524477583) (lf 102258474139676) (lf 97318524477583) (lf 97318524477583)) (node (lf 101553901283135817486237712) (lf 125352782102582) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859763) (lf 9932922900) (lf 1859763) (lf 1859763))) (node (node (lf 98966248267908) (lf 918833285130780677) (lf 104464611000356) (lf 98966248267908)) (node (lf 9002857885867424645268) (lf 1135032458745249820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1135009369135480890) (lf 1810587) (lf 1810587)) (node (lf 139104597409980) (lf 15235153968) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10805764239) (lf 1026922976333217797) (lf 8117504245614475083838) (lf 10805764239)) (node (lf 1564859) (lf 1026916381008625710) (lf 1564859) (lf 1564859)) (node (lf 8781695141208057757862) (lf 1135043453861691470) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 7674566187574735667212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 303109) (lf 3424615) (lf 101165002326036) (lf 303109)) (node (lf 12416524453) (lf 1135032459349426276) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1116991672091082804) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 1135039055949430896) (lf 8523735143) (lf 8523735143))) (node (node (lf 11745239183) (lf 9060384796) (lf 8117360110635189665818) (lf 11745239183)) (node (lf 11216124826914795094032) (lf 1026922976333217820) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133264076883) (lf 8486421110491804434490) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712114357) (lf 1022418280818081818) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 1080962874132037639) (lf 103365233573926) (lf 5972959257)) (node (lf 66524279136281) (lf 810743596881182766) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353229) (lf 1117004865827684428) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 1044959920737026108) (lf 3227913) (lf 3227913))) (node (node (lf 1318945) (lf 1080976069681348684) (lf 118761215164496) (lf 1318945)) (node (lf 104466222547104) (lf 1080962874132054068) (lf 104466222547104) (lf 104466222547104)) (node (lf 108807751456828358694338600) (lf 1035953265466703956) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 8117459182130410602508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335879) (lf 3482023) (lf 118757188632596) (lf 335879)) (node (lf 11745452171) (lf 131950456062064) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301387) (lf 1135019264605519926) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312604388730732592) (lf 1044959917515800588) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805715085) (lf 138546786828293) (lf 7969741125347505913888) (lf 10805715085)) (node (lf 12550840499) (lf 5637783580) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400632852) (lf 1026922976333430842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 1022431475360464928) (lf 16712130791) (lf 16712130791))) (node (node (lf 1270030489893355530) (lf 9060335670) (lf 118759067680816) (lf 1270030489893355530)) (node (lf 34638576115739) (lf 8486340039101441851438) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876195) (lf 1080976069211586636) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 990906273875329104) (lf 3326229) (lf 3326229))) (node (node (lf 12013838499) (lf 8926511182) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 918833285802065972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855486620552901755048) (lf 126450683084886) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3293511) (lf 7010456380421731205134) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646725) (lf 3375485) (lf 8117315072439892623382) (lf 1646725)) (node (lf 1062952877965000868) (lf 1116988373152940060) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 12322920481182758551622) (lf 125351037157430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 958515) (lf 1022399588717477908) (lf 958515) (lf 958515))) (node (node (lf 14161191059) (lf 95666572017710) (lf 7674737335355692335136) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 6443155484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526963769431) (lf 1135009369001033786) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 1022420480646676518) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51129237069837) (lf 138546787041285) (lf 8560145037491505184828) (lf 51129237069837)) (node (lf 1423171021246464028) (lf 1080959575597416494) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 8707908163813707907236) (lf 138546787303502) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3178789) (lf 5682263784414951669772) (lf 3178789) (lf 3178789))) (node (node (lf 15369314469) (lf 138547391594580) (lf 15369314469) (lf 15369314469)) (node (lf 98531217821732469624815622) (lf 98961818550324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941731) (lf 136347898544214) (lf 1941731) (lf 1941731)) (node (lf 3277139) (lf 7674692289463813898254) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 7010483405318030360596) (lf 1335431)) (node (lf 7046766631) (lf 136347495694341) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 8855464075059188760628) (lf 15638012103) (lf 15638012103)) (node (lf 1974509) (lf 9298240002412830916708) (lf 1974509) (lf 1974509))) (node (node (lf 42333143965709) (lf 8925921308) (lf 127553416003606) (lf 42333143965709)) (node (lf 105015105872015) (lf 5771804700) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912656949392) (lf 126452293746742) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389599349) (lf 1022407285433204758) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517546404981246148614) (lf 98965106835508) (lf 120957285662756) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 1135033558256893980) (lf 31339772698647) (lf 31339772698647)) (node (lf 120960373571738) (lf 1117004865827618892) (lf 120960373571738) (lf 120960373571738)) (node (lf 14093884496544902529086) (lf 1022424879901212728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1319055) (lf 1035930175722176519) (lf 120959030493246) (lf 1319055)) (node (lf 12819341489) (lf 9298239972726016966702) (lf 12819341489) (lf 12819341489)) (node (lf 62129454243941) (lf 125351037157460) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506485) (lf 8117306059743079727116) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1351813) (lf 3211625) (lf 8560136008302017871892) (lf 1351813)) (node (lf 15637881001) (lf 125353386295396) (lf 15637881001) (lf 15637881001)) (node (lf 51132458688581) (lf 102260219002934) (lf 51132458688581) (lf 51132458688581)) (node (lf 8523735087) (lf 1022399588180606988) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 6442680327) (lf 101165404979226) (lf 2214731791)) (node (lf 16174686383) (lf 1135009369000722460) (lf 16174686383) (lf 16174686383)) (node (lf 51132995624981) (lf 918836587021303866) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982748852) (lf 1022435873004388378) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12416393367) (lf 1135006071070359604) (lf 8117459196424061763622) (lf 12416393367)) (node (lf 11511308765289750364184) (lf 95663149203502) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332555735073) (lf 1080976068271931468) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 1022431477373730878) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164750401552) (lf 112159112544332) (lf 127558113624156) (lf 10625756950164750401552)) (node (lf 4765294659) (lf 837768491972378676) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 125352782102612) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195197) (lf 8560280119092047478796) (lf 3195197) (lf 3195197)))) (node (node (node (lf 335889) (lf 3424627) (lf 7969687076654419230742) (lf 335889)) (node (lf 11879669901) (lf 138547391611004) (lf 11879669901) (lf 11879669901)) (node (lf 114912724033677) (lf 6443089974) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 1022405085873045518) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027071633) (lf 8926511132) (lf 96767761055776) (lf 14027071633)) (node (lf 12550824083) (lf 131948912164892) (lf 12550824083) (lf 12550824083)) (node (lf 48934106587159) (lf 1135009369000935482) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466164312) (lf 15235022880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269899) (lf 5771804679) (lf 7674692312553558081592) (lf 1269899)) (node (lf 94905178115550791936065562) (lf 837765196658720814) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876069) (lf 5772050510) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 990910671921840216) (lf 3277079) (lf 3277079))) (node (node (lf 1351717) (lf 8926265428) (lf 1351717) (lf 1351717)) (node (lf 918844288368394372) (lf 8855355988668131672116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909421) (lf 8456503382) (lf 909421) (lf 909421)) (node (lf 3440973) (lf 84671925010446) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384601) (lf 3473789) (lf 7674674279463350894614) (lf 1384601)) (node (lf 1062952877964951692) (lf 837768490630152220) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712209) (lf 138546787303478) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 1022408384810631188) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 1035923580867362862) (lf 8117504229121800667168) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 136347495612444) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769369) (lf 9150611983537613340730) (lf 66526963769369) (lf 66526963769369)) (node (lf 1024123) (lf 1022431475763118118) (lf 1024123) (lf 1024123))) (node (node (lf 51129505521685) (lf 8456159237) (lf 107764756545596) (lf 51129505521685)) (node (lf 12685107381) (lf 95663954772014) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 138546787385422) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 7010429357724455305228) (lf 3309861) (lf 3309861))) (node (node (lf 56628540153895) (lf 8456404999) (lf 56628540153895) (lf 56628540153895)) (node (lf 126457260597382) (lf 1116991671688134708) (lf 126457260597382) (lf 126457260597382)) (node (lf 1958091) (lf 1117018059967332448) (lf 1958091) (lf 1958091)) (node (lf 3473749) (lf 8117423154432903200782) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 118756785979406) (lf 90119)) (node (lf 88859811120685952419553286) (lf 126452897726550) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 1080962874132316212) (lf 5973286983) (lf 5973286983)) (node (lf 1071986468854513834) (lf 1135033558256894048) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1812045835) (lf 3408255) (lf 7969840199041750106134) (lf 1812045835)) (node (lf 34637904994319) (lf 98962489376796) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412305) (lf 136347495694390) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007267) (lf 1022425976996937748) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 1135002772535476270) (lf 91270471270436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 131948912312348) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564262040) (lf 9298194943326812946490) (lf 14564262040) (lf 14564262040)) (node (lf 14020088513050675347548) (lf 1022418282294476848) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237020685) (lf 918836587491065914) (lf 8117540273311982485564) (lf 51129237020685)) (node (lf 16980091061) (lf 1080959575597514798) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777063) (lf 1080990361923141710) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162411) (lf 82472767504396) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3391845) (lf 90169885884436) (lf 1335443)) (node (lf 7046832169) (lf 8926511200) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 9150620987438333214772) (lf 15638077641) (lf 15638077641)) (node (lf 2072813) (lf 9150666050922397696102) (lf 2072813) (lf 2072813))) (node (node (lf 13758472331) (lf 102258473926663) (lf 6494001596149522546714) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 138546787041308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 136347898544182) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1022431474689376278) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 98962489376773) (lf 7674674288259443916838) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 1135043453861691420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 1035940071327039564) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260675) (lf 15235219512) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 1135009369000722437) (lf 114362363281476) (lf 1269903)) (node (lf 12685090993) (lf 837768490630168628) (lf 12685090993) (lf 12685090993)) (node (lf 66527500755017) (lf 8456421460) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178809) (lf 96766418878476) (lf 3178809) (lf 3178809)))) (node (node (node (lf 581639) (lf 3457387) (lf 7969849205141493235732) (lf 581639)) (node (lf 10994520702000933650442) (lf 126452763705446) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132458639373) (lf 1116994970222805046) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957436235950) (lf 1022418279878557708) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5435957261) (lf 126450682527749) (lf 104463939911706) (lf 5435957261)) (node (lf 16174686377) (lf 112156629106716) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610181) (lf 1035930175722340410) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147447) (lf 1022408385615937568) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416458905) (lf 102258474139653) (lf 7969840213335401267248) (lf 12416458905)) (node (lf 16711622837) (lf 1135002771930923054) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401323032608) (lf 1026932873683042380) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260687) (lf 15235317828) (lf 3260687) (lf 3260687))) (node (node (lf 1319065) (lf 126450682937349) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 8486340042399976734772) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803301) (lf 1117024657037197396) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195205) (lf 7010429358823966933006) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1187975) (lf 3408249) (lf 7305631311597431685142) (lf 1187975)) (node (lf 15906250917) (lf 918829986595848220) (lf 15906250917) (lf 15906250917)) (node (lf 8707854109071898132676) (lf 6443139126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8892402629997261095088) (lf 1022420479036063758) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5570207763) (lf 837765192095219717) (lf 103364830920736) (lf 5570207763)) (node (lf 33538930286629) (lf 6443139100) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511405016791359471638) (lf 1116994970223034426) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456473) (lf 1022424878559035428) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236557) (lf 125351036895239) (lf 8117423177522647384120) (lf 18143888236557)) (node (lf 846779546229620890) (lf 95663954706478) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598382910851810972958756) (lf 138546787287118) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244315) (lf 1044959922884509788) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414891845003001860) (lf 126450682986501) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 98961818501172) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1080990361923141718) (lf 909387) (lf 909387)) (node (lf 3440975) (lf 8117288046444081840142) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 548875) (lf 3211609) (lf 82473304375316) (lf 548875)) (node (lf 1035920284480454790) (lf 138546787303429) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028805) (lf 1026919677798645812) (lf 7047028805) (lf 7047028805)) (node (lf 7584194637) (lf 131949851967584) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 3539327) (lf 8117423158830949711894) (lf 9597722763)) (node (lf 97318524510375) (lf 1116991671687872540) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192777) (lf 1080989262411497526) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 990873288526495764) (lf 2023635) (lf 2023635))) (node (node (lf 83572884127876) (lf 98964972421172) (lf 8560118002699601379364) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 1035953265466703900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354006106264) (lf 1080966173606936634) (lf 136354006106264) (lf 136354006106264)) (node (lf 114852565098911132447113276) (lf 1022438073504071728) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805797007) (lf 102261024309253) (lf 8117450202418946539582) (lf 10805797007)) (node (lf 69823216705583) (lf 8855464071760653877294) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 1117024657037197390) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211569) (lf 84671790792716) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3539301) (lf 8117360107336654782484) (lf 1089541)) (node (lf 12416524455) (lf 1117018060839911524) (lf 12416524455) (lf 12416524455)) (node (lf 5167996939) (lf 9298239976024551850036) (lf 5167996939) (lf 5167996939)) (node (lf 8523751535) (lf 1135033558391292006) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961448974183116652550) (lf 112159246352412) (lf 7010555466210603302938) (lf 9961448974183116652550)) (node (lf 62125695688745) (lf 102260219002908) (lf 62125695688745) (lf 62125695688745)) (node (lf 12470386349580669698066) (lf 918836584336949306) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 7852433461) (lf 15234940950) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410069) (lf 1035926879268028468) (lf 7674692302657953431590) (lf 3825410069)) (node (lf 31339772813337) (lf 6862999539014284247086) (lf 31339772813337) (lf 31339772813337)) (node (lf 51132995575837) (lf 112158642438220) (lf 51132995575837) (lf 51132995575837)) (node (lf 3383707) (lf 972880880249536572) (lf 3383707) (lf 3383707))) (node (node (lf 1564823) (lf 112155823800325) (lf 114362497499206) (lf 1564823)) (node (lf 855787295642878112) (lf 98961818304564) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66527500738633) (lf 136347495694420) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309881) (lf 8117423153333391573004) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1630343) (lf 3408241) (lf 8117504222524730900500) (lf 1630343)) (node (lf 1400971) (lf 1135039055815114759) (lf 1400971) (lf 1400971)) (node (lf 100344827939109294114947084) (lf 112155958018102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992432) (lf 1022431474018287628) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956877) (lf 136348368306204) (lf 127553684439066) (lf 9731956877)) (node (lf 3959857203) (lf 1117004865827602460) (lf 3959857203) (lf 3959857203)) (node (lf 64327135043605) (lf 102263037739066) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 1022421579755667488) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397651) (lf 112159112134710) (lf 107763951239216) (lf 32437539397651)) (node (lf 1531963) (lf 837765193974366254) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 1035940072937799756) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 1044959921408114758) (lf 3227925) (lf 3227925))) (node (node (lf 2885984291) (lf 136348502523982) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 837768495193604148) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803241) (lf 136347898544212) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342661) (lf 82472901722126) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1187973) (lf 3506553) (lf 90170020102166) (lf 1187973)) (node (lf 15906152589) (lf 95663954444316) (lf 15906152589) (lf 15906152589)) (node (lf 8707854107422429315212) (lf 138546787287094) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974965) (lf 1044959917650018318) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 95666437734446) (lf 8117423164328507850784) (lf 10134659219)) (node (lf 64325524299797) (lf 136347495596060) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287348821) (lf 1035930175722487866) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 15235055652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025429) (lf 131950455947318) (lf 118759604551736) (lf 33537051025429)) (node (lf 68723570860085) (lf 95663283666990) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705543946405) (lf 126450683002958) (lf 134705543946405) (lf 134705543946405)) (node (lf 3211553) (lf 7674485122781442850828) (lf 3211553) (lf 3211553))) (node (node (lf 15369281699) (lf 136347495596039) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 1116991671688085556) (lf 56630687948871) (lf 56630687948871)) (node (lf 614443) (lf 1135039055815114838) (lf 614443) (lf 614443)) (node (lf 3260753) (lf 7969786151448175050766) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 84672327663636) (lf 1597573)) (node (lf 2751782949) (lf 8456421383) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 1135006070466150452) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 8855473108646722584676) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 98959536390149) (lf 8117504223624242528278) (lf 10403045515)) (node (lf 131403519221927) (lf 112155286749212) (lf 131403519221927) (lf 131403519221927)) (node (lf 132505178579145) (lf 1080990361923141686) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 15234924564) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 918833288956182580) (lf 8560172045895129923620) (lf 47832447000599)) (node (lf 34638441930803) (lf 125352782102556) (lf 34638441930803) (lf 34638441930803)) (node (lf 14832722075) (lf 112155823816780) (lf 14832722075) (lf 14832722075)) (node (lf 139104060407996) (lf 11812167728) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12819112087) (lf 1026922978548154426) (lf 114361960628286) (lf 12819112087)) (node (lf 1564847) (lf 9150620984139798331438) (lf 1564847) (lf 1564847)) (node (lf 9076843046387410583718) (lf 136347898544206) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375413) (lf 8117288045344570212364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3457383) (lf 7231970434992514236436) (lf 565253)) (node (lf 15637749925) (lf 1135032458745249799) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1135006070600597556) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 1135043453995942008) (lf 7449927759) (lf 7449927759))) (node (node (lf 783705509597364358) (lf 9060401180) (lf 96767358402586) (lf 783705509597364358)) (node (lf 1369155862660448272) (lf 1035930175722176540) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 48933972369477) (lf 8855355991966666555450) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980549861) (lf 1022420479841370138) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 1116991672560844852) (lf 7674701309857208188966) (lf 5973155865)) (node (lf 66524279119913) (lf 8855247898978539700270) (lf 66524279119913) (lf 66524279119913)) (node (lf 16913244364) (lf 1135019264605601868) (lf 16913244364) (lf 16913244364)) (node (lf 3260681) (lf 12617277500) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777241) (lf 1135019264605519877) (lf 120960238452816) (lf 53328528777241)) (node (lf 104465954111648) (lf 1135006070465806388) (lf 104465954111648) (lf 104465954111648)) (node (lf 108807751488355205487591464) (lf 1080989262411497556) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440955) (lf 108861046964236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598023) (lf 3506545) (lf 120956211920916) (lf 598023)) (node (lf 12550758563) (lf 1135043454465704056) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 112158642372662) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192074449) (lf 15234859020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 138547391594524) (lf 91270202834976) (lf 11879456909)) (node (lf 12148170915) (lf 5772001308) (lf 12148170915) (lf 12148170915)) (node (lf 102762974708232082422267924) (lf 1035930175722389562) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16645021926) (lf 1022435873407041568) (lf 16645021926) (lf 16645021926))) (node (node (lf 1270046982567772170) (lf 8926167094) (lf 120958090969136) (lf 1270046982567772170)) (node (lf 94905178124558541550665770) (lf 8855274920576303972398) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 9298276018015710412876) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1022438075651555408) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 9060728910) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 918833286473154612) (lf 112713432342723) (lf 112713432342723)) (node (lf 9150634525732254580904) (lf 131948912312406) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342663) (lf 7674539167076483022862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 3391869) (lf 91269531746326) (lf 1253521)) (node (lf 1062946280492531852) (lf 1135002771930857500) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12322920481182758551566) (lf 126450683002934) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974947) (lf 1022401787740766228) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 95666572099630) (lf 7969885240535582031904) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 125351037157404) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 102263037886522) (lf 53332287348761) (lf 53332287348761)) (node (lf 9187586568371679461560) (lf 1022421580158320678) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 51131384569883) (lf 138547391594550) (lf 104466221613116) (lf 51131384569883)) (node (lf 12685107381) (lf 1116988373153251374) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 8456421454) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3195173) (lf 5903624713299868942348) (lf 3195173) (lf 3195173))) (node (node (lf 15369412773) (lf 138547525812308) (lf 15369412773) (lf 15369412773)) (node (lf 109964519030918) (lf 98962489638964) (lf 109964519030918) (lf 109964519030918)) (node (lf 1941707) (lf 138546921832534) (lf 1941707) (lf 1941707)) (node (lf 3375445) (lf 7969840194643703595022) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 7674566191972782178324) (lf 1597575)) (node (lf 3288670245) (lf 136347495694343) (lf 3288670245) (lf 3288670245)) (node (lf 14027399365) (lf 9150611980239078457396) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 1080989263351119972) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887580933094851559428) (lf 3624108039) (lf 6936696432321592819738) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 6442893340) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757008) (lf 1117024657037197366) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121131109) (lf 1022408384944848918) (lf 8121131109) (lf 8121131109))) (node (node (lf 10256777044238889312262) (lf 98961684070405) (lf 6789194543922755797030) (lf 10256777044238889312262)) (node (lf 34638307680279) (lf 126452293746716) (lf 34638307680279) (lf 34638307680279)) (node (lf 1810525) (lf 112158642389068) (lf 1810525) (lf 1810525)) (node (lf 1720444884832141374) (lf 1022425979412856888) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1564833) (lf 1080966172666970117) (lf 127556100358206) (lf 1564833)) (node (lf 12819341473) (lf 1080959576537169966) (lf 12819341473) (lf 12819341473)) (node (lf 66527500755045) (lf 126450683002964) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 90169349013516) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1613957) (lf 3228009) (lf 103364025614356) (lf 1613957)) (node (lf 1400875) (lf 1117019160351539302) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 102260353220662) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1022401787203895308) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 9060483100) (lf 7010609509406131847194) (lf 3288473615)) (node (lf 1450153) (lf 102263037575196) (lf 1450153) (lf 1450153)) (node (lf 46734814781461) (lf 102260219166778) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 1022438072027676698) (lf 2023543) (lf 2023543))) (node (node (lf 14563877015) (lf 98964502642693) (lf 118758396592166) (lf 14563877015)) (node (lf 11511308765289750265880) (lf 95663954509870) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287299617) (lf 1117004865827766348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 972881979761164350) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455658008) (lf 112159246762060) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 5570601027) (lf 837768492375031860) (lf 5570601027) (lf 5570601027)) (node (lf 136905372803303) (lf 1080990361923141716) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244349) (lf 120955675049996) (lf 3244349) (lf 3244349)))) (node (node (node (lf 598033) (lf 3506547) (lf 84672461881366) (lf 598033)) (node (lf 11476967565) (lf 138547525828732) (lf 11476967565) (lf 11476967565)) (node (lf 121510062301325) (lf 136347495546934) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057660081) (lf 1022407284896333838) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027202705) (lf 9060728860) (lf 6936804522011184791584) (lf 14027202705)) (node (lf 1482805) (lf 136347495546908) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 102263037788218) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164280) (lf 1022408385884373028) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1532059) (lf 8926265398) (lf 7969840217733447778360) (lf 1532059)) (node (lf 94905178124557991190806554) (lf 918829987132964910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 64328477483077) (lf 6443139150) (lf 64328477483077) (lf 64328477483077)) (node (lf 3293463) (lf 1022438076188426328) (lf 3293463) (lf 3293463))) (node (node (lf 55528894275619) (lf 6443139079) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 9150503893848021368884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893027) (lf 1035953265466703958) (lf 893027) (lf 893027)) (node (lf 3457357) (lf 6936696425724523053070) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646745) (lf 3506557) (lf 7969822184643240591382) (lf 1646745)) (node (lf 1433647) (lf 918833285130780700) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 8456421430) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 1022413882368851988) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1080959577006932014) (lf 114359947362336) (lf 1220629)) (node (lf 103916265447589) (lf 138546787303452) (lf 103916265447589) (lf 103916265447589)) (node (lf 103971162662587912732344344) (lf 9298185936127558189114) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 1022435873809694758) (lf 1040507) (lf 1040507))) (node (node (lf 33537319477261) (lf 8926511158) (lf 8117459208518689669180) (lf 33537319477261)) (node (lf 16980091067) (lf 1116988373153267758) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 8456503374) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 7674512144379207122956) (lf 3162407) (lf 3162407))) (node (node (lf 56628540203047) (lf 6443155463) (lf 56628540203047) (lf 56628540203047)) (node (lf 126457193447558) (lf 1135006070466052148) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958059) (lf 1135032458745249888) (lf 1958059) (lf 1958059)) (node (lf 3490133) (lf 104463134605326) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286727) (lf 3473751) (lf 120955809267726) (lf 286727)) (node (lf 127005338427555) (lf 131950321729622) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 1116991671688151092) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 126452293746784) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3441023) (lf 8117414151631694954518) (lf 2885787659)) (node (lf 34637770711055) (lf 1026919677798285340) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395977) (lf 138546787385398) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 1022431474555158548) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 95666438127662) (lf 6789194542823244169252) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 136347495694364) (lf 103915996881045) (lf 103915996881045)) (node (lf 16644776088) (lf 1035930177333149754) (lf 16644776088) (lf 16644776088)) (node (lf 14020088513050675347516) (lf 1022420481317765168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 51131384569877) (lf 102263641718842) (lf 118759872987196) (lf 51131384569877)) (node (lf 1564735) (lf 1116988373153349678) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 1117019159478976590) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359023) (lf 5903651734897633214476) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597587) (lf 3424613) (lf 6494001592850987663380) (lf 1597587)) (node (lf 7046897705) (lf 9060728928) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9298194940028278063156) (lf 15638143177) (lf 15638143177)) (node (lf 1941709) (lf 9298240003512342544486) (lf 1941709) (lf 1941709))) (node (node (lf 13758505101) (lf 102263641554972) (lf 7010510430214329516058) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 8456159260) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933443) (lf 138546921832502) (lf 5704933443) (lf 5704933443)) (node (lf 8389566517) (lf 1022435872735952918) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 1026919677798285317) (lf 8560118003799113007142) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 136347898544156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 1080976068271833164) (lf 53332555702301) (lf 53332555702301)) (node (lf 3416479) (lf 1022421581634715708) (lf 3416479) (lf 3416479))) (node (node (lf 1564827) (lf 1135009369605242938) (lf 120959433146436) (lf 1564827)) (node (lf 12685090977) (lf 918833285130797108) (lf 12685090977) (lf 12685090977)) (node (lf 66527500754985) (lf 125351037239380) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211577) (lf 101164465455116) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1171591) (lf 3506539) (lf 8117423157731438084116) (lf 1171591)) (node (lf 1433771) (lf 126452293746695) (lf 1433771) (lf 1433771)) (node (lf 100344827939109294114947140) (lf 1135009369000722486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 1022420478901846028) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 126452897726492) (lf 114359544709146) (lf 3288604689)) (node (lf 16174686353) (lf 1026932871938015260) (lf 16174686353) (lf 16174686353)) (node (lf 48933972254741) (lf 1080966172667134010) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800679) (lf 1022413883174158368) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563942553) (lf 102263507337270) (lf 8117414165925346115632) (lf 14563942553)) (node (lf 16711622825) (lf 95665967775790) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401054597152) (lf 8855473095452583051340) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326223) (lf 1022431477910601798) (lf 3326223) (lf 3326223))) (node (node (lf 1319057) (lf 131950321729614) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 8855274923874838855732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388457) (lf 1135039055815114836) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227973) (lf 8117234003248553295886) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1253511) (lf 3424633) (lf 7969714098252183502870) (lf 1253511)) (node (lf 12685025421) (lf 95662746484764) (lf 12685025421) (lf 12685025421)) (node (lf 8117504253868195217548) (lf 125351037141046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1085498367919390896) (lf 1022425976594284558) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812127763) (lf 837765197128482862) (lf 7305766425083811184672) (lf 1812127763)) (node (lf 33538930286613) (lf 125351037141020) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419557713690646) (lf 1135009369000951866) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775456441) (lf 1022425978070679588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537319477275) (lf 126452763508790) (lf 104465953177656) (lf 33537319477275)) (node (lf 855786745484361882) (lf 1116988373153202222) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 107598678076771388835266596) (lf 8456405070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277083) (lf 15235514460) (lf 3277083) (lf 3277083))) (node (node (lf 10773348927599102173188) (lf 126452763508820) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 47834058006599) (lf 98962489589812) (lf 47834058006599) (lf 47834058006599)) (node (lf 909355) (lf 1135033558256894038) (lf 909355) (lf 909355)) (node (lf 3457359) (lf 87970459942926) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 5903651739295679725588) (lf 286739)) (node (lf 1035923583082487942) (lf 138546787303431) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973352521) (lf 1035926877187604532) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 1135043453861691488) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403029131) (lf 138547391594503) (lf 104463671476246) (lf 10403029131)) (node (lf 97318524510351) (lf 1135006070465789980) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192721) (lf 1117018059967332406) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023603) (lf 1022438071625023508) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 837768490630152197) (lf 101166076067876) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 1080989262411497500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 9298276008120105762874) (lf 1810643) (lf 1810643)) (node (lf 14020088509751603462204) (lf 1044959919931719728) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12819112091) (lf 102263507648570) (lf 8117459209618201296958) (lf 12819112091)) (node (lf 69823216672815) (lf 9150611976940543574062) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 1135039055815114830) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 6936696424625011425292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3359079) (lf 96766955749396) (lf 106501)) (node (lf 15637749927) (lf 1117018059967332359) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1080962875072053300) (lf 13758980291) (lf 13758980291)) (node (lf 7584211023) (lf 9298276037806919712880) (lf 7584211023) (lf 7584211023))) (node (node (lf 9961593089371192508422) (lf 9060335644) (lf 7674638252865355120666) (lf 9961593089371192508422)) (node (lf 62125695688721) (lf 102260353220636) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728707) (lf 918836585008037946) (lf 1728707) (lf 1728707)) (node (lf 16980582645) (lf 1022405086678351898) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893717) (lf 1080962874132037637) (lf 7969840207837843128358) (lf 5972893717)) (node (lf 66524279136309) (lf 7527082325669036064814) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718556701) (lf 112156629188684) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 990895278759051324) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 112159112200268) (lf 118760544075846) (lf 1564815)) (node (lf 104466222612656) (lf 98962489393204) (lf 104466222612656) (lf 104466222612656)) (node (lf 66527500738601) (lf 138546787385428) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326265) (lf 8117450174931155845132) (lf 3326265) (lf 3326265)))) (node (node (node (lf 139271) (lf 3441009) (lf 114359142055956) (lf 139271)) (node (lf 11745452195) (lf 1135039056553410672) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939107644646129676) (lf 112156629106742) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510795824) (lf 1022435872064864268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715087) (lf 136347495137287) (lf 90170691190816) (lf 10805715087)) (node (lf 3959873587) (lf 1135019264605519900) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 102260353433658) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 1022424878290599968) (lf 7986798647) (lf 7986798647))) (node (node (lf 32437539397643) (lf 8926117942) (lf 108863462883376) (lf 32437539397643)) (node (lf 34638710399003) (lf 837765194645454894) (lf 34638710399003) (lf 34638710399003)) (node (lf 811075) (lf 9150666036628746534988) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 15235334214) (lf 3277077) (lf 3277077))) (node (node (lf 11208532131) (lf 138546787237893) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 918833285265195060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9150666052579048063176) (lf 138546921832532) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 6125012664882062114830) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253509) (lf 3187075) (lf 6936723451720333836310) (lf 1253509)) (node (lf 15906349197) (lf 1026916379263352860) (lf 15906349197) (lf 15906349197)) (node (lf 8707854109071898083468) (lf 8456405046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958563) (lf 9530269710) (lf 958563) (lf 958563))) (node (node (lf 10403094675) (lf 95666437783598) (lf 104464342564896) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 138546787287068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526426882133) (lf 1080966172667281466) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 1022413883576811558) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51129237069845) (lf 136348368306230) (lf 120958627840056) (lf 51129237069845)) (node (lf 68723570860061) (lf 95663954755630) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041039229124) (lf 131948912230478) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244321) (lf 8117206980551277395980) (lf 3244321) (lf 3244321))) (node (node (lf 125906229436579) (lf 136348502523988) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1135006070466002996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133264657432618) (lf 131949851967574) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342673) (lf 96766553096206) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 6789122476433113088020) (lf 1138823)) (node (lf 3288670247) (lf 126450683084805) (lf 3288670247) (lf 3288670247)) (node (lf 14027399367) (lf 98964503003188) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 9298194966416557129828) (lf 16980517101) (lf 16980517101))) (node (node (lf 7453250302387237781643) (lf 98965106622492) (lf 114359276273686) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 5234933788) (lf 131403519221903) (lf 131403519221903)) (node (lf 132505178579089) (lf 1117019159478976566) (lf 132505178579089) (lf 132505178579089)) (node (lf 1108019663920054450) (lf 1022401787874983958) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632912558071889926) (lf 98961281417221) (lf 114360215797796) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 1080990361923141660) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728667) (lf 112155958034508) (lf 1728667) (lf 1728667)) (node (lf 1139544861982818492) (lf 1022420481854636088) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1319063) (lf 1035930175722176517) (lf 8117540274411494113342) (lf 1319063)) (node (lf 12819325103) (lf 9298194936729743179822) (lf 12819325103) (lf 12819325103)) (node (lf 9076870067985174806694) (lf 138546921832526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 87970325725196) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1155205) (lf 3506535) (lf 7969840197942238478356) (lf 1155205)) (node (lf 12416589993) (lf 125353252077668) (lf 12416589993) (lf 12416589993)) (node (lf 1663115) (lf 918836583665713206) (lf 1663115) (lf 1663115)) (node (lf 7449927727) (lf 1022395190134030348) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 6442680325) (lf 7674674281662374150170) (lf 1187857)) (node (lf 1450159) (lf 1080966172666970140) (lf 1450159) (lf 1450159)) (node (lf 48933972369429) (lf 9150503897146556252218) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549813) (lf 1022425977399590938) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893333) (lf 1116991671687872519) (lf 8117423167627042734118) (lf 10268893333)) (node (lf 66524279119897) (lf 9297969756748374245422) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800657) (lf 112158642454604) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293449) (lf 15235252284) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 1135019265209892940) (lf 127557308317776) (lf 53328528777233)) (node (lf 103366442483872) (lf 98964502659124) (lf 103366442483872) (lf 103366442483872)) (node (lf 108807751488355205353373736) (lf 1117018059967332436) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 8117504218126684389388) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139269) (lf 3359091) (lf 127553281785876) (lf 139269)) (node (lf 12550758539) (lf 1135043454599921784) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 5637783606) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507192074417) (lf 1022398488803180558) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 138547525812252) (lf 6936768493214165762080) (lf 14026940557)) (node (lf 12148170899) (lf 6443089948) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 1080966172667183162) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2039929) (lf 1022438072430329888) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 9060384822) (lf 127555160834096) (lf 1269907)) (node (lf 94905178124558541550665754) (lf 9150422825756193669166) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859779) (lf 1117004866230616140) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 1044959922079203408) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 5772050439) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 8412634130898297126964) (lf 125907840311491) (lf 125907840311491)) (node (lf 9150666052579047833768) (lf 136347495694422) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375437) (lf 7969687072256372719630) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1384593) (lf 3416479) (lf 96767089967126) (lf 1384593)) (node (lf 1062952877965000844) (lf 95665967710236) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12322920481182758518798) (lf 131948912230454) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 974931) (lf 1022405086275698708) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1026916381478387758) (lf 108862389141536) (lf 12013723795)) (node (lf 103916265447603) (lf 126450683002908) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769429) (lf 8486529196882861523002) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531562716496056) (lf 1022424878693253158) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888187405) (lf 138546787041287) (lf 7969876248729490063420) (lf 18143888187405)) (node (lf 1548475) (lf 1135002771931168814) (lf 1548475) (lf 1548475)) (node (lf 9003074083391570215076) (lf 131948912312398) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 6789068428839538032652) (lf 3227941) (lf 3227941))) (node (node (lf 8412526037914533249156) (lf 8456404997) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 1026919677798547508) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941675) (lf 1035953265466703968) (lf 1941675) (lf 1941675)) (node (lf 3391829) (lf 8117414147233648443406) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 8117288049742616723476) (lf 1204363)) (node (lf 3825541157) (lf 138546787385349) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 9298185932829023305780) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 9298276031209849946212) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000833945388945089052676) (lf 9060139036) (lf 8117288053041151606810) (lf 81000833945388945089052676)) (node (lf 7010555477762724118670) (lf 125351036895260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131955422724240) (lf 1135039055815114806) (lf 131955422724240) (lf 131955422724240)) (node (lf 8121131093) (lf 1022418280549646358) (lf 8121131093) (lf 8121131093))) (node (node (lf 83573018345606) (lf 98964972666932) (lf 8560081975002093977638) (lf 83573018345606)) (node (lf 30239992635415) (lf 1117024657037197340) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767885) (lf 112155958083660) (lf 53332555767885) (lf 53332555767885)) (node (lf 1720444884832075838) (lf 1022431476971077688) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12819062935) (lf 1080966174076698682) (lf 7674737355146901635140) (lf 12819062935)) (node (lf 12819308721) (lf 9298276001523035996206) (lf 12819308721) (lf 12819308721)) (node (lf 57731273498697) (lf 131948912230484) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 8117315066942334484492) (lf 3408183) (lf 3408183)))) (node (node (node (lf 122887) (lf 3309929) (lf 7231979442191768993812) (lf 122887)) (node (lf 3959808043) (lf 1135033558861054054) (lf 3959808043) (lf 3959808043)) (node (lf 51132727140421) (lf 102261024309302) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194343) (lf 1022405085738827788) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 125351036682245) (lf 8117414153830718210074) (lf 5435957263)) (node (lf 16174686377) (lf 112155421147164) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076869) (lf 102260353384506) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523817079) (lf 1044959918455324698) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780629) (lf 98964973010996) (lf 8560118009296671146032) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 1026916379263418414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1585320401323098192) (lf 1135019264605683788) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162383) (lf 1044959920871243838) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471455658000) (lf 5772001287) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 13356277955) (lf 837768492509249588) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404873) (lf 1117019159478976596) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 127552744914956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335897) (lf 3539315) (lf 6789122477532624715798) (lf 335897)) (node (lf 12684976269) (lf 810743593928343580) (lf 12684976269) (lf 12684976269)) (node (lf 130306155323533) (lf 138546787237942) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789224625) (lf 1022408384407977998) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 810743599364210734) (lf 7969822190140798730272) (lf 1204243)) (node (lf 31339638579237) (lf 138546787237916) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 102261024538682) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872496543863466033208) (lf 1022413883442593828) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627475) (lf 9060483126) (lf 103366441533496) (lf 12550627475)) (node (lf 855787295844221098) (lf 8412634127599762243630) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 57731139018789) (lf 125351037141070) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 1044959922616074328) (lf 3326231) (lf 3326231))) (node (node (lf 55528894308389) (lf 9060483156) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 9298077846437966217268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893003) (lf 1117018059967332438) (lf 893003) (lf 893003)) (node (lf 3490125) (lf 7010483402019495477262) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1646761) (lf 3539325) (lf 101165136543766) (lf 1646761)) (node (lf 26941189349391) (lf 98961281417244) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434573) (lf 125351037239350) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 1022418280415428628) (lf 679987) (lf 679987))) (node (node (lf 46731190509587) (lf 1116988374025961518) (lf 118757993938976) (lf 46731190509587)) (node (lf 103916265447573) (lf 8456421404) (lf 103916265447573) (lf 103916265447573)) (node (lf 103972048106303450790821912) (lf 1026922978078392378) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 1022438072832983078) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521677) (lf 8456159239) (lf 108864268189756) (lf 51129505521677)) (node (lf 1548469) (lf 1135002771931185198) (lf 1548469) (lf 1548469)) (node (lf 108203214782563847118798886) (lf 1117018059967332430) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227943) (lf 8117234002149041668108) (lf 3227943) (lf 3227943))) (node (node (lf 88858040197222780681601030) (lf 9060483158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 98964502904884) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 125352782102624) (lf 1859787) (lf 1859787)) (node (lf 3539285) (lf 107761669537806) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p34478 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaec33148338aa64ba23f2c83310d21f92974c6b10b8a15ba414c853105102be01f80ae8e6721843998060a5774aec03052e7904e21a443c52e582760202971c80b0eab21bc3aa52c5828a4b1242cc87710b21a02967d2cf0eb12036406874b90e21d2a970c78d05694b7e9648730a5bb1dbc0e152db81c2046296cc7a90f1d48ce0dc873ba4661cea96bc38f16b14b0662392c1194d4b5616682cf17691e8643487a0a5a71aac42dc86910b61a023cbc8770f2d203e430880ea5a31dac39fc86f0e7d4b3e430876ea59b49243db52cb8712329a403c6cd09c2201c2be52c990e21cea963c147258b036404052c387164b061c68b44a57f0f2426752bd8fea134a95dc73310c21faa95cc3a50cc54ade02382a88eef21843bb4a3b946e28ec04052b5874a1bc2959c0d101014ac60a48080a55f0b1c1628080a55b0ae432082a4a5570f141fa52a9a526146c30284b1095e0934124802aa54f1bfc1c5881ea54b09040f0480590d220123f4c8210fd14a8e0a4823725430374040529f8f821ee294ec2b705414a6e3d1924990a620d22f7c5ef24921eda923c6ff0716491a440c8810f621c6e37e871b0cf20d5294ccd8510e51f663ec929790ee20623f0c8830fc1492e2a6924aa52b1b1c3198718a52717fc348851aa5230fb42be51fba3f60d7a947c6170e254a362108080a51711ec2cc8660a4cf0574125839306c547068df836523820b6493352898ed61d864378760a50f1dc439ac73500c146fe301825504ae46fa942c76f0f5321843d447ad902a1eb218fc31f05154a0e3168718a50319043334845908a17ba93fc6a517f51c9e3938874a4fb11fc327472d8e5a21cc383527b84a20e441b1527985b20b6c21986048e3f1bf438f527784ae05841b2481f8d961c72395c72b103d48e60309239067d49d631686cb0e31141e27684e28a07140c03e85068f0f49043c352738c761bf4365838f0e3549c637e870524a249be37e86c70c661c6a2c0c54d0b011c3e352870ea4db08bc1148570a4d715542ac820aa4d31c34421c5ef10e6220c421526785b610dc21a802a886710cc217802aa4cb0df43128272a49f493c44352638aae156401552618d921c6292fc87b0fbb214c3ee525d8c9a496e43a8877109949668e1884aa4af189c91252558c5a494e37e871aa4a34904440524f90d220ca926c3832405492e1f68580900f20d44298806a493214c4225247859e0d5213fc5e10bda193c13f8474a48b08fc167835ca487129427047198dfa1c62920c88310e51e264298788a47f0824321820ca47b012c1048643241148ee19e806124731eac39ac8490e6948de1df83f68b0b012c2c2829504150c4e01d8229039e07da184c3090d120c4a148c04b04560a4410452358e9648ce438876c81e703040dc40f181e603c434b523185a60d7a87cc0390d66044a87ad0f321ea100c87c50f3880a103c879522f8072050404043f98b0e106c1fc522d8aaa162c3025229809a48a2915c22b045209ca914c3c307e9489e20a841708c948961258604a44705242139220a42b091c90a43f980960fe2910c04b045a0202085c0ef0215487e077814102154876054921b848e189c90cc4310c090fe6106802907f1485e20b849ea42b190c1515213809a106c0405211a206192487e520f806e03bc180810aa41b02a43138272a4170e841d5914a8eeb21c43ba52098452012c0e7820ca40f0a44025822b041d00160068005000201841f7872f0f9f21bc3e75205849609e41398365011e035405452038c3a1ad43895201868e0d2404051ff884a02028fbd1f70e1a21cc39687b110ae0d542f58680a3ef17742f0868106aa216c43487b4a3c305748e8c39323e9425607681109c2b01d428248478fbe17bc3958846992b129427684e08e532c5c71486fd0e520e1c64a86cb0e3a2204396887323ee0e4c8ff8d009bcb055c0ad802a9b0b220c3d847298e5238a26a3c6fd059e1b2c1ae91d50e351ca658b92010e5248040ae8d010dfa144c8f088810e5a21cc8e88e270c460e0c38b91f71c291ca66c28639162e351c24c852708fa10ac0d0851323c2425444088891bca1cb439488170fce14fc26e8472893b476c29f4499893201e424e5201a3ee4804396888123c1480637e91f51a0221cc8ffd1d11c4e38548fe4e2588fa10ac2264e158dfa21cc8e88e2710c61fd43ca86990d5e1adc35a8e25184638546de86bf09ee0dac16681010db613642af82f4a3fb18948f751d18a520dbc8e851fb8d121c4a8fcc47d0a8947de2918dbca3eb092c1bb8362a3e718941c1827686b31bf41c6863b047e1c7c8ea8358a3e3040426951ef87061c4a8f6c2d3062147ae276853ea3d3154c2b751e786c20d8c34485f70e2d47963ac88610e85478e218851aa3c31bf46f28d850d9218e438c51df868a0c328eec41f0ddd476e8e18816a3b3189438951d78e1617841aa51d18e121a946de51cb8dfa475a3d9c6fd23a21cb443991cb0f661c9c44291d78e3a1c7c33685db0e0d472e1ab86732395475644291d390ee1eca8e8c6fd0f6222041ab86790e39473e1668354a39b11f429f51cb86b2178438345d78842175a8e4c273073e0c2a8e3c2cf06b547161df84150d620f7a8e1c8831101470628d869506c946fe28d84af096200aa8dec3c307f9174621583ed08e5173e2e7807f0ba1) (ReplayFast.packedGroup 6 0x475e307870ca39f13cc36d51c7847e0d7280dc1312475351e27786da814700bc051427f8c7a09fa441c6fb23ed21de37d91d690e3154c96648078a9a201a437c037243921a601b920c8adf154c2b748678d9a4a42430c38b1a8d174631a85d090bf153497e485d82f6406a2f7c1790bdd215e37f91ce90a7010496d48518c364c52424c61b2619211611b92c4908300cc952483d8712491240fc6fd103d15862a58560820700c4081457d8a9a15f20f1c03303c5079601981e483c300cc0f043d1806a0f421e7c035079d0f4e01a83d2814300bc050409d805e027204fc02f013d046e020811a8233010408c411d8082047208bc041022d041e0188106815b00fc05640b1807e02c2100c0430401080e021820283ff010c0ff4109806204220f3c03303cd08160218204820b00c4082482f8dfe471a1f8c04507e10fce02283f287df01141f7471d8dfa1c722bfc54d0afd1fde43b87f6904b21dc412473991061ce2410c883105d200644188008023212400847c990921f223c0c8490f011de642487788f2321243c8474590921d123f6c8490fd91f4642487d08f8f218441e47c190c21f1a3bfc8610efd1d6643087588e9b21843a6479d8f821e72404c82110111ff641087fc8fbf20843ef476990421da241fc8531089209e4298850902b21a4433479990d21e623fcc8690ff11f3643488268f7f1efc3e648138f7e21023f9c7bf10251fbe3df87ee8fab1efc3ea47f1902a20fa3c9c8150f251e0e40a87828ef720543bd472390e21c8a3e2c8710f891eee43887ba8ec721c43b1473790de1cda122c86f04891c8643787208efb21bc3be468190be1a023c2c85d0d011ce642b8680895b1fcc25647378fe212b2122c7850489018639c80608e631cdc030472f8e620182392c72f00c1004639280108e471c8c008531b879a1844354844f013209e40ed856686ab1bfc1aa435d8dfe0d721abc6ff06ad0d6e37f835a8e0b1bec382470d8df61c32385c6fb0e15158e2a585628acb152c2b245678a96159a820c55720814bb62aa92eca557013495552ad848e4ab22c2c22b0b0948f6114923ca47f012c91f526d8aa649b291bc04d246d49961259264a63318e4930521f8072487a1fcc22f07f1042e01c810aa41f0504907420980960822105c04b04150836025820c8423012c10843fd809a0ff21fbc04d07ed0fd602683f487f701341fd51bd809a46f2107c04b041d02a601b80a883b315640ec43c78aae0f1a088c0390221043601c810c816b011c05a45978aaa165a84ac0392129047e024811e821f00e408741138072044a2b8c5530ae115d62a985748b2b15542ca45938aaa164a2c8c5550b21163e2aa858e83ef00ec0fb43dd807a0f721edc03d07b50f8601e83e087bf00f41ef43e3807a0f8a2b9c5530ae515de2a985769fbf00ec7ef48338c2a20ca97dc61b25f549ae025926aa38b00f48e247218e420042988c69701f64c42989d0e5230614f48c353118c0217fc04b9262a5fb18cc2bf52f38d62171437752cd8ab218040fb8274a52f152c2a68e16a3bb10ac23e8474a1d31b1c3648de6a08f3ff414191388adf1ac48ee856e8df342d40b28fa48def1bdc34186f8a0873eb4823817721d9410620c841f078d406e0b181771f153f7e034801b03ed3e467c8901b030a43b24cccfc5208611c482048f9a1ce3f7c23890e8906b0d141844063a5f6018a3dcc7b90f824bf2396c6fb0e59018e01c803b25f2018a21dc54d0c6e1b3c98c4063a59a4c4401e8833262e018c46f8929122224fc30786a3047e10ea031d2cd262e018a21dc38d2625018e98886fb007a20cc03188f7132a28dc16192f3071a18ec9808599239e28a43db854d0d8e214c41a857f03fa258a031c6a7262200dc0318013007601c4307843b04124c1c4cc88e7120e23e41618275071618cc11e909c93334c444cc8389071e26aa4ccc06300e2004c1049307133110ee21d88e090eb4a5c43a443ba62210ec4a3838d12f910ee30786a7262200dc01d843b0c760b0c13a823d213a4c444a34999a62200dc01d843b058609d411e863b0c1e1a9c84e8998a63307f42bf49999332263c451852924e14c5e01b803b06d24c56161827aa62718ec84ec6fb213929164c2852b131110ee01e8833146e0b0c97993010b3210ec5225311807600dc986530f8d46183c383c6fb0e0d4c1e2aa9306a61b0b0c1258274a617444481e82e922bd4c260b58eae92bb226c294895c8e131bec38451cf847e473a983c5bd0da64bb2982c1f905560a22981d0211f2e05ac85053018b7a490631f8662a13b1c1c440d24111011f9e42987e68f6317bc7c7816b213917be0b181771f1110ee307854b0d4e1bec01b803d135617bc483823f059a0d5421487b11106208c43985610e1a147421d846d13751cb639687b08bdf26ac483823f059a0d5431b85eea5ff1bfc11f838906a94bf6446926ea59b4b3497dc03700760ae41238274a59b241401c803b259a24ec97cc34525df0dfc18452cda5de16f451f86370b3200f44198a330a9600dc01d82c304ea09ec11e824b06d2269c37f82cd12ea1b3c0fe83890afe4b341aa52f78bfa199a96fc2151e01028e03092df01454bd608088d4a5e700dc01d86630bfa09d2977d2ef25e30b0c33152ef806e00ec2fe82c304e94bb631f8590a5d7147c8f552e98c82)) (q (ReplayFast.packedGroup 6 0x2dc416986b911e223bc0fa91c129a3057c8e4d1ed06160504086484d8c161c149dd86990d361a94598884d05a64722a67c1f50c4209ca8e4d1c903ea2dc28e4c345061521361698b8f049618848e44825904a2132a66d447110d532e2d48563298e1b72a64c5a90ac1531e4128864a98b192c29b86daa7f320a49fc54b5a386494a995d32b0c1638045ba869b296a1c12995d32b0c1638045a58a69298714a41b7870aa983209c32654b78d1a1bd2995c60b1c0252dc38587050d321a8c3538b7116620b4c1b48345265552fe353836d0e0d52f68ed8718a977496438c54b982861412a5bce0129694f2e31093caa96b14a453454b3969652c61c58b3aa95f49643254e018a421a9438247298e523802a56c5cd00c60202a55c0f1293d52a614381fea94f02ec0dc54a585d207823eac11f01ef03e407b86968e8f1f543a3446f898e119e070810688c711bc2fa846688af118c22b8604a947040c19c87518f5a1d42a50c40107760414a3e83cea93f04fc086549d853a51faa4dc57b040152663108570a92f04ec116834aa92b1d5408b5493805e0314392549181c6058c082548f8602043aa46c7d50ebd522e26383bb079d522603a850aa90f035c24f5485822e003c0ff548388360feaa40c5f10bf611aaa3fc62727c951f63df8752a8f7051c285547980fe01dc24f525d8c164972a3bc4070e6551d62fa860304e551ce1a083aca8e31894a37c6b70e2d51b622a845f0c0951ae10f80330082049c39a546985aa0d2aa33c74d0e8551962b583dea8c70384082546183a607da2b4c56903ed517e1148208a8bb040c004809ca8b703bc08654598dda0d2aa2bc08f015151563bd8750a8a70c6c0e582028ecb020c057809f0e834b243a0471b81ce054c08c87590ec919f68e18d850e3519d633a867d28a3494ca27d1d506a9513604880d70151512e11881f6a4bb497438254498d4a1484384528d807a4a32a23c8150db951166fd84ed1b6d510e35486ab0d3a2feaa20c5db24a550fe39c8862a87b4b9c2b046798cf20d52a1dc0e7022d50e604480aea86f103c7ab54359e923bf42bd8f5ea8671cc43f885b6a8634d0c38453658d4e4d9291bc415246d50be40a8886a85b072c0f0542ba3d24d2491b5429807a00dc2345427894a2be2a12c1430225508e1258362a8430de48fe824b0d120d92a0fd2510e15507627681012837129426954198e961d5aa0bc63b24a550563cc82f0a8270b2ca08c10105e134c623e8d30a81f088439a540d8d361c22a05c61127c5502635f871ca80f50146cf84f71bd5501627984ed1b89500e309870aa803183c9ee53ff998e11f465a53fd8d7e4f729fdc6a910b14fe60ed8562a7ef0b2c42d53f586da215a9f9c2b706fe0eca9f8c37727294fbe3528708a7db1adc1c08712a7d7178438653e9848e09da9f3c24705494f961238604a7c70f342b353e183ea0c429efc6b926554f7638292510e394f6e3fb8884a6d71ac49b548038fee200a9ecc6131a754f5e046802aa7ab1b4c9e653bd87224ef29e9c2b707654d463539350a39307d48e4835ea7a31ac49be53cf89de138a9d7c2cf275d4f3635983450de54f2e0fa8570a793493c21d53c78d9e07f421d929ba5360c929e2c54d0d9e216a9e1c2d306c14f0612b8362a77f16642c853bd84a24dfa9ddc3710d4e1c229dcc5dd0e091ef63de874d02054ede34d86a51b894ed639c8872a50f4a1c0dc53b380fe01ec2864507894a141a9d8c69b263d4ebe1658bc6a3bf1acc8ef53ad8c0609da9d5d3ab185a0dac68553ab86e20dbc5e353a9845a083a9d3c5990ae14e962f18718a5b30ce496c82b4a74701d425053a188f615129cfc1f5273b18842bb539b894a133a9ccc6c909da1c749cbd1db0a854e56125835ea7270b4c34b539190ea150a9c7c411044e4aee95d8492a71b22149c5c7270e094e2630786a30e094e1e125937ea70b07ac139536b8da64daa9c1c6a50d9213b49c0d3770a854dfe1ba9230a6fb16ec377533187224cc29bdc3450de14de62798542a6ef206440b93758e4e470c9b9c7050bb61c629b8c3cd0c221aa425284cf0ff61fd441488010ac213849b7c59907ca163a9b6c50f0d2d4dae2dd935f8b1e16542f8864324da4d7c1045369a4a21c1a9b3c6430b1d4d96080837109ae4d8e38693618ffa21f29afc1cf0ae14d7628191b2a6b70efc1fa53598a4a4c7c23e92db10f94d5e30884ed0d52129428f83cd099e111c3ee87faa6ab43f487b84711fcd4d4e1178208a6a30dc4386534f879e1efc030534d8c3a1ad4388534b90ce1b6c410c82110c5172687f90f709ba41aa2b7c5c90add4d2630f83d923d14d1e42c8884a68b0cac18553238c3a4c8a9a1c72710c94d062159268a67f0524286533d88f611ca99dc23b0ba54ce634e859d0db94cde1419004a66b0a94153824f04191e4e3c98730a6670504087533184a20d7a997c36b10ad4cb63988793056547de30891f6a65707d41855329844e086442f53278e461d02992c7550e494c8e35a91e8a643133c3fe882aa63f149498ec6130e094c5631185330e21174623e85d0a61b0de490152fd8c461c4a96dc72b0a7d47ae29091eaa4d31bec11f836f24d14b360d983b4a58b088c91d52a58472174a948c2c1057a0202922c69f09ee1b6a90ec7310f260ad2906c6130a4a49c28fbc3cd0ac1) (ReplayFast.packedGroup 6 0x512e060808501393b8e2a9855928953a0606580bd1cd130ae18681f68553066c1544c259856309273ccee31d020b9473c4ee385ce0ba4771557b88ba02a2abcc22104363b72abbd57702f2059c73a55779d02058c75a557581820324726545d8e965172ab3c46107c1391eab38e4702ee3a02ab3c1792acd55ce00b8065015155c6139956f8602553aab6c6850e2555ae7ab853d1ebd55a604680b4a45748ac106556782fa38e2787d5671e1e085c7805567844a086c77755659d1614f47434e739d0a13747395563aa423da2a69c60929a554862a985552a41558609f8112aabf36dc2cd8dbeaabb046497184fcaa8303bc0885521aa425504aadc5a30b522c32615c59b1855556605c8734aaab0594aaa55578e7e02b2aaac0c1010a0274aa9c73b03755546a4a876aaa9f154c2ac8a08aa9b007c0544ecf8abe3b3aaa5c1250231552602280411d45551e054801f021d36762a985551b3a16746cd55459ed2550e7b186d91e4955062a98555162e1674587553faa7e14f429d8f5caa7f3d5429c8f50aa7b154c2ac823503ed54ee7a284c71ec554e676784c71da954de2a9855707bd54d6036807701ae037443855338aaa155c1fb55319ec63d6429e8edaaa5f1164a96c41d07b954ae15f823b0cc554a618d8e9893db00e44f655279dd63a441748f22aa43154c2aa951f96222c7c2cd8b18a92f050408947b9871a1ee442b4e51a92e39440bb8e8ea92f05ec0bf8e389e373b842af8f1aa7972c0c2cd8b0493fb3d940b489fc8f271e4c158500381ae126a517c15b02ae498a504c23303ed2806443926e93fb3afc7b2817b02fe3a4472989ed81de023c93149e38aa6155403e807b0ba52776212865f13af037424f49378d6a1c5a495c62d0d7e494a3e3c6b92795013e020804f1f9916ce2f885f705491636174858b821e3f222b6c313027318848f440f9827a047a07bc3bf07bd014e3e48810809f013c0218feb008a40041fc900900a6401407c807d00fe105408f8fff004a03b41068fc901ee131c4f689d709e6277207cc053200a011480080431fd60fe480480f9023e04ec7f886f70db227b450484ed143903e602780452002009c01280ed07ee3f2407b80f90d720f7c7ff84c713da278c36c855f1fe20c0c7f440f9809e010c7f594971fe21b644f68937098e0ba47ff8fe90ada0f7a07bc0452002010c7f5858b0d061acc8e286b12a3e3ffc7f484c70abe278a029c0452002010c7f583f92012013c09e8419023e142407686b3238a1bac3588fc91ffe3fc41898fe905d2157c495404f80863fac02290011ce2013c09e8419023e009c07b858d07ed013e0218feb009e08b411786f71fe2401480486d913da282427689fc809f013c7f3813900863fac029820d00ab009408f405380863fac02290011ce216343ea404fa00a010c7f58045200228042bc85870b1a5484027900880a31dbc0e0404f9ce203dc80180431fd60114800804f00a2015402980f91fe21b644f6811f00fa04dc7e481c1098e1dbc7ff87c7077e16cc2ad83de81f304eca4b811f05ae03e434b4a01a00a010c7f58045200248dc7ff952724120fe47f485752012157c4f18a0109de28baa93c3f92a4e04ec37b5527823e0fe401286f72a4b08b410649fda00a010c7f58045200227f44ee84ef143a548491b8fff098e3f24a91c0ed026e047aa90c5870b1a1bba801c0431fd601148008e710a7a400c20b83f524520fec01380290b0e162c08f807b00ea082490b849b0c32198c146865caa3f07dc18982350b21547616c825506bd546e2cb93530b1d0f5e30f83d70aed54663138278a9931a74a64551781b603741d9551581aa037423454bd89ee1afca5e85428cbb197432c8604aa27480404085cd0ded543e365925294d700940fb466b8cd629aaa7ec63f0b7a1982933c52114d119ae53b866b0d9229b438c88850e4e499c1b494fd2a1e29d2a88d3690e31543ea248a688cd729dc31c8a668cd319ac2f88668aa1b1534433550b8d5e4a3aa84c6950a1e145c8df8366a6871c149a186daaa0f0b2c3688738aa0b53bc325534b8c5e15342d1934aaa0721ec413864aa5bb1ccc96e55018c4209daa7fc5a90db553f68fe8a770d5e29cc53686bf14d213dc35b8a5f0d12536c530832f0dbe0de443191c30e3a0e1c9ca54fba53e223492954f986fe0c2aa63d4c70db515f636d88210af953de3cb8864a9eb0e0c3128714a9e7494c2f38354896f1e6440a885b05e212dc36f54f18dba53be40a884ea9db18fc33054eb8296146aa74c6d9099d539ea179252a9cb113ca71c7df10550b861708738a9bf0b2c39c54dd87da4c6444487e708e5536ea6d8a6f0d5229a2a6dd4dd29b6297aa6ed4dd14ea1874a6f54e18c5a1834244864aa9bf53749f68a74a9bb1a9453454db8d5a29a2a6cc62327d9535e2cc82ab0c99535693681cf0411534e31686bf0b5252bc92954c184e609e4160c2c101512dc621a83dc909b182c426930f0d460dbc382852f16e14d163698644a65722244438829102a158c36e81db26892dc68f08b4a909b4cac305884d16e214bc5b74b718e161c141b786a516952cc6347830a91e35304444484d8c1621341b4870b0e0e14bc353837516612136305884d0a3a14bca6987070d321a9c5988b7111e223bc8e0815f03ea472616991c8a9a714bc28e83711662))) (q (q (ReplayFast.packedGroup 6 0x105c1fb52aba872039cb0842a780f2522214fc2a70bfa0a7a861c4310c4658d43438716926f187449b49f5911a1c7a2e1c2b7075d151e2de86f68983189c23243538aae154c03e83de83d34a0c8ed8546812f0d4c0e2851d09822884218819d2c6a1a1c346869113ea52ac04b81e90a5e22e445e950915622c2c2e19199098641222e1c38b153907be36684ef269507a66d88ae508620674b1a89df13b65424668836f095e12c40158d990d0e07140e381ef1b5a1a6c2e18889110e22149248827102a1c9c861930f0e0e369c9a4808103d2181c2b850c39b5a1a6c36489df0b321b7419590c32556575431c8d5cabab16641d783691aba4c3ca868da70b7236a2955c6190472197c9468464a18736b434d8dab0c1618b4326870705560da41d745c38b8636620f7c4311b3258d4348868d0d0e52ac34a84a3033a58dc0f785c3a63235720f7c1ef13b6277c37d81c7110e1bcc1d392012a3a31942e18cd1059e4f146d450458c1652fa0f7c6a70d462fd46d3834503de0c3a04bca210862056c0cd80969d071a6ca884097814a093404b49f58a3a288421889f49443132c572852b1589132e298852f1a4113060e2851d14422c246d78a230a5a34fc218819d2c6a376434384a30d1a1a44a5581912a12384c6bd8cf30c72130427585050996106421385f10c32187c2c78e0b1bfa201c70244c18d92321c37e82cf0716494c44390c31d064114260885aa18705bc26190c287b308fc43043538a3a0d4c29385290a460f6469549f58c4e132a1ecc4312c6a1a44346868729561a542518da3033a27d44f981c5038e066ca848dcf1aca336c36486392c660f6404092ab2c72166411c823b046a08bc1878c6d17fa0e2c1b592531112221492491d32a1a215c6e095d516ed58e6364868d094606ccb1b8dcb09e64c64443888b100a1cac270854707da120c6e08dc70c7e163a1ecc6c90dfa128c4fa81c5038e01fcb1c8dc70c32125423283d9251a36e4b1b854b1b961a7498c888710b60b3c63656398c721b240d992830906222444592490e56151c2798dcb2c6e16642e1950d1b8158de34686870ddd58ce6d184eb0a0a132c20c84270be2186430f858f1b8e36e46e0880787da166c40343538a3a58cc290851f159e10c41a9868d2c6b064428d4e6fa3864c621a9c52115fa2ca4364835289971414211841f08c90d4e0c886fd0a3a147c2908acf0862067446b88d503664a4c28d819b15fa1a1c251950915be13b4a558abb2632221c44588050e5613842a384711ffa3f6c7e48e6f06a6132c42d56338a3a22c44598aef0a4a2b04218819d033606440cb92930a362bc4343868d2a1252ac556963307162a62b19cffd20924314847808901c2518cb18c1530ec21d22ad1c0e12b45518e091946290231cd44088500ac5b020cb16562f833a0ebab16c0b9013d58ae30f8570ac53097430255eb877657aab13c1cb03fd5896a3680a8ac4700d42048734aaa7554c04f56218a7a0702b0fc419010156fe04495beaba7059401780c9024a574ab0ec6e90dd603c2b0dc04525b9203620b83f489ff041440684feabdf116c054557b81ae55ea13dc0852bdd09c613885f704f5586616e8338ac2f046cb0ad48d07e5584e16e8106ac23479408b560f828e0e12b06c5790419582e0bb960983861d443b6405380a613f2a2cc14928b1581e2c3820cac0b05acaf6560388420f7ab00c13903ed57fe23080a8abfb052437684270a115546aa881b8abf7034c05455f9820657de91a81b8abeb0efc20a83daabe7116c24d55f1883e1412af7c0c50882027aaf6c085013d57ae20183eeabd308ec04055e7824e089c08b95e5867a578e3d6875cab47048cad19578abc3020c05c80aeabbf171430a8662a50b06e4942833cabbb10641fa55db811a033405455d9811e21a2aebc0ef2b4951de0229476a1f343e4086545d81e20432181c30305f21a5a3a8d2c928b904263a88108abab190c15355d380824a1aae8c8591062160287cd0f901e1573e23083daab9b01141dd934eab970be40fb43058476175217dc10f05f60c1434b55c985fe4ccaa48c12b2921571e17f921e812702440498604ab8b108c09e8504a8cb1084a3255c3850e02b2ae0c76f037156fe23880aeab7b0a0c056557f806255faaddcab3150e0db458955b9877615ec1f840a1810611040504385806e034c0404297870a51c2147c28f052e1812adbc4dd023156d607182e90205306e10c8c1aab671cc43d68338ab631e0c10155af80fa043aad6c03302520104209940eab57038c0b7812f098656a6082880d09f9569e10f8319067156960a1810c9c2b01e470a41e5842a072c0f255a3a8320412ad0c49f09361864236535b882a4d6a8ffc0dd23fd567e01a840b0e69567604480ac9ee70c14a4b45ef8bde3dcc0b38f78ab371adc35a81f6a3df189434291eeab331374755433b82620ceaacbc09524c54f2e9e58b00ab2b3aec29e8eb8ab1b1804ac655938a7a3c82ac8ce791dc23c5c1758e7eab1f02ec734558d84f23b8c13b558b9cee04bc76a4db38b4636caac4c2e7025a040aac3c1232af3038408b4c1b862e0ce260cc5530aaa306460e85a318354b7eabc92df1dd5561600781e0ab070baca165581826604ac745557f8e6a1d3c082557d807600dc13c4c2b8c021a4c2a985590d0a09dc13989ed1855) (ReplayFast.packedGroup 6 0x5bee27796f99a8e5bdeb6f84ceadeb1c24b79c79d10fd5bc62dc87c6addf098c1844883859e1a9444156edac721a5ab75c6a50df65ba625296b49107129444156e78abe0f42a5bc687296d5b962088732adc71f1c67f56e1820224fab6fc599079247a2b6ec6d30b1d5b6e344868f0de94d06309863d2681220e3688882896b1b6c25a94c8adb3058c26956d78c0609d23c0c1ff0f021d6a25bc6c5059612dab6ac8292d755b4e31085728bcb179422656d1a5a206eaaa9c08501820594aa956cf8c3e47a2b66c0e302055b2e67b87c717895b26018803509ad5b1eb598cb0ad6b1534b5a56c581e20442129c253049e00aab61c47f2c655b0626796bf8ffa1e126a3c69f1a8d5a5634f9694ad7b18bcb5b56bb879a53226a3c6c31a8d5ae630485a90c955ade23f864aa98307d4b55802329815a36123968d2ba248f413956b58d9a216a9dfc789104e0a2432681f9277d385e2d18e16ad6716643e3567b85aa59eab58c4ef09a512de34f84b6acf70924b3d56af8bea180c13c56ad807600dc13853cf8d864f3ab55d39f0f8e10841ed56a98c1a18246a153e18d724f8290cc61924314fde36293f6ad4f10ac22756a5a0723ea40bb90e2ad47060c0c290e2ad430504a2d527d84960b4c1bd8364a16718bc93e502d9c3616747134fa3a05a42cc0b58fa2a9971824a65569f812602a2412c8250c995a762f885fb08c95a6e2dd96998da61642918c3972461410e03087ef09213e4635885bb26d615c42ba8415077e187c1ed4f7ba0863e440bd817f1ef55a5e5938aff2d2b1b0c27786dead27166c716569188f6118ab47c5a31c315a3613b95db053d574613b95db27cd49b6a8d85fb078d2026936820a83df1a7c0f744e98da215341f695d10f0a0c8440484e8ad1709441cb8366a7f316a434e860911e224ac155888927f209cab44c2c32d0f186c33347a3847e0b3c0fe832505121e243d153058c7e199498292ec96631a0c598538584924e12918c25124615a1632082b90c36198c13985992d07076cb3f56818d7e1b2c635567f8c1e1a8c2b1567d8862495ab3dc1eb03b159e630d824b04e559de2d494cd125523c63168609125616a4478529b83fa4a6cb3ac59d087559ce32082470572186c150831304e549ee43985e724f559c6123861b0c0959be20d83f4acdb1aac2d4965cacd718c431d8dc8acd318443048d26a9e353c4326566780420924a6051fb8c4a092c8fd56658b52598e1c7965d285e24aa9b4d36924a55986a5f929927e9597e2cd843a9b6716a46d9565d865e1b1436e55d18a9a5742a56c5cb29594e36305938cab53182cad440538816014a27fc12f09fd573620095cc85f7050417d4c2b8be630aaa51c12d294553ee36594faac9f04d4b275645882659129cdc6a52735569e09295a69d071afc74155bd811256f2a6ec63929b950ae30f942a8ceb178c33a48718be621c2b23c62d2a1d430e29990c2ab6b04b4ada55bf817e56faadcc40d2b7156de09495b6814302fc05044cb8a52132aac1c2152b0555560929554aa57186ca95476581721d92a45c405291511be094846ea937086ca4d54a5843e529299cc6c12671219e31a8866ac0f08d4b234569846a15a2ae5c2332b95516611d9458ab9f08bcb03558d883e573aa16c215285954d62f99534a9931824a6455578be65632a25c1652895523e0a0948eaa1b18d4a8653298d8e4ca242fc6c710bd214e0918852907b1bfc41e42b3817a0accaab878a94c719ac531565b827e516a027c03f009d03de20a80f6aad30334ab45659883e54da9cfc6b9273d48f60e7923ca9f70e2ca7d9246a71b4e34a87563985ae58e2ad4d3692a1d535609795a8a7d30ae49f4527b9b0a0d52690d5f50b1d15fe6d8927b1b5e182c6d582c30afe348466894d52cb2596c4ed86cb18c9596e1c3838d16de190412382a0acb30b3c63254d586de2b92690d27b1b5e182c6d582c31a42369c303824b06ee09cc6328d5d03b607d45fa8daf15ca0dc416586a729aa221c44287990e4e0bbc384832b2caf025c1db54d5a632366293dcd21249a369a690c6070c22183c6908daf070649e629987148aff15fc6d792791b4e1824b2c8daaa4f315fc9268dae8aff36c42bf8c6493b7176c2f094508aff183c6d3860b1b56181c4ed857f1b5a1714358964925d253524edc60713be276c1c7838b16de3344b2b82510d2649ec6d7860b0c2636ac690864124f149ee1bc815d24f515fe63286cb0bb615fc92956598c0e4fb416183830e2a480c6d383130c222144b1d8d2108ba199a2bfc1f918ca222444392490f4215fc5fa82cb065e0c922bfc1f90bb659646d7860b0c1e36ac6d387c70b3216e42bf8da8acb3181c9f65657870e0e2c9f88cd0acab10c4346851aa56308dc958565390b21e7c1924f7382823dcab15c3db2c560f7a41dc7c51075594620b83fa9ee73dcca2e564f8db20cf202ac07f00fa0154104564d808204a4399564b8436157c0e581e2ac931ac42b856478ad607dab22c227026a1ccab21c61b0cc90006000800302a51cee39d80f2ac83035c22e9456ac7f0e5414f563d8eda06e2b1dc5f10bfa09ca3c8c7910ee147fe11c91feabdf035caf7563985aa00aaa2fc1cf28bd58de068849a80a7014c1e7539b8a564e6ab19c42b088d584692d864eabab4d4416593b4a9131a1c34686f2a697)) (q (ReplayFast.packedGroup 6 0x24aa99ac6d7037e458e30b93ed07060b0c1d983af028a0d2c79ec2332c7654aa690c1fd0f6a1e84192498f8b324ba2370c3831e59164636b85030a963cf42778dd089d314cc1c1977083df06fc34f8cf50b221b8466f84a503de33b43198c3f0dfa185c9f68bc119820b2c27446e1987e33d42c8838f169e1bf40df869f19be129427786e119de1294bc393cf110d1b8632186c50c2e0aec33193ed2eda16645e08ceb065e152ca6f86e08b2333d42c88cef0dfa24ac44388150d3e1b5c2818cdf094a13bc6a38f3d0b3216a49fb87c719d51e5e215864b26de11ca2c8ccf5037e185c4c789910b2233b43cb8b4f057619049748667084a5e7c068849b086214cc0d282528f3f01dc05993348f2f30fc30b93ed17820b2c19786c50d3e07f494d832519d61e7c901879706d25c741784591987e06fc30b93ed17820b2c19786fd0d8a1a7c36b863f0a06337c25284ef1e7a458c42c965310ca07e437085990cc616441d28683251d280630b86b51a4106fe50097a52f1106f60de8059037d4f3e40288152d2a0c649e757a98c6a13a2bd2c69f2f4a321c6388c892f5221cc8e1931918b55ea6ba88a9caf4b0e2c7098ddb07161a7cbd2975116155e96252838b059e1b1437f869f10f2205442d96951a8e152c19785991bfe1f1c60b5789987e1b146798a0119ea337cbd28ced2f1218cc4438718af4b1a7c6798cf51402337cbaf974b195e30fc1c78b4f2f2f1554321921aaebf21cc8e1931919814e2e928931894035e94baf97970dae140c34f9199140213bc9c58af31bb63754bd3c52f2f354fae8e9872727d60d52500d7a7059e1b1437f869f140214bc1b7888313b649c46e94a018dae140c5798b032f262802baec36f2eba5d429c5d38b2f4f2c2cb96cddb0a5e0dbc441538b8d8a1b5c281869f2e5a14d4ba09197271613bc31c8d68ae5b0b3c362863f0aaa1a7cb96938b2e56178c31d978b094a2deab96c61908620b3c36286d70a061bfc28e852f117222f4579972b25525e4c536814b0f6a20f29c5d2532e5a22142f0938aae5b494ca7d888506da0dbc3938a852de25cb2bd2c69f19e62ac461f852f2f4a33b467a8ab119e65e6c9379271233633bc442860f0a6a1c9c67593bb0e122f041b4939f03ea118442857a5987e33cc558852f0d3e33d4bcd8cef2f425e8e43991c3103d5e86679852f27765c5cb788bc0af3f0a7c1179334823f04ec08f576d8c2a5db2bcec42509355d7e36b975eaf3718b49c6575f8a065d7abc9c69f2f255e6612394ceaebf5d7c63857978dae3764281975e896b1a7c2d484b4a98f16a4a6394c8af2b5acc21d5793894a13bc79e885aaf2347541ae578f845e083abc6c31d10b55e2e37d885910b6221443c9440af132054b7583152d295e1e35f9282af0b1ff426957118d3e1294b8857838aaa173c7b456fb894a5beabc0c08f2bf55dfe16682f4adbf20543fc869f09b25b7c36d577d86560ed2b7cc7390fea218cb7c577b85764a02bbcd56107695dd636192bc89ab13bc252869f0ff22054bba84d4aeef058c8295451871a18ec11f9450aeeb5b7c6a352bd8d3e1294277873925790b7e2d486090d7e1a7c44488872ee620a440a856305be1b723f6c7ed0f555dce2d4854b0d7e1bf434f8889110e20a440a84b510b50a9630182a4a7c718449f191f703b61664b1d8662aee3185c38a576f8ff25b62bb6c5b90cc55dae16183b2aed34b3c08e5767844e4a1abb2c5fd04ed52d631d94b4aec711ec23a57518a5e5d42bb0c61b04e95106a208704aebf13bc8cc575d90e6470c6c294f2aeb7186c13b5759871a505ababc2cd2dd55d5611f835aaea71c14ba9860b19dd5d4e38287090c160dbc582575186de1c22ba7c6c309de1294402881509c24dbc6a3574d8c1220fa5f3cd3f1af611fc7054bd597ce2f52ba5c52b26395d260548270ad0b091cb4257478c0610d421b957d00555d1635a857097cf304423f8be6ae872b141e68b009087153431a884283df07bc6775741944234fcb9fc52d16115cf63a280acae7700ec01c8310ae730cac1e6869f0f9a1fe49f191f703b61b6418480fd09b1348631f85b91a4247a2a72c611079a185c32082b927ca091c214947504ee076c04c94e527c55cde82a91b9098e469aae8c2470c360ae4ae8573590b60b3c9fb57338dae13bc281916cae630574b4557298dfa5ca2129d29304a6146ab6cc1692db15c9631d9724ae5f52d4439572d96124e24580572b8c82486ab93c7b52e4d5ca633a868110b64a7cb93c88729e519d62f58674ae4b18e45b25723a30e45ec263903cace31904b385721883e1432b8fc2cd175d5c760808ab082c305840af926283df337c66081ef19d94fde5e093f7187d568642b8b8884a712bc25882530c0950a6039803d006e01b4ad0942887c710741f1571b879a33aab8cc6131a715c5e679938919d55c560ed86b5274d4c969928118ae274f847b993de9f0f060c7c354df90c61b14a6f57118d865c3ea1f8d46a7cb18948f793e4ae1b107c1f14847908e58cab85c51f09ee1a7cb5d85a9264220a433b886b0db55c2601e803b0aed5c061e49700a6431a7c1e693212d754afe34f87f9102a1b8c36f85990cee4afc8f456b1894a5ac2b83c4a5279d5c16218846aae0716646a357018ff2133ab7fc52b0a5e2b42b7ec6c5189153a68fb83cd29d1) (q (ReplayFast.packedGroup 6 0x313e2a583cd2d811546297852b15950f6631d83d885a31544168873898031a7c36b8a91065e5a5a0dfc24b2a01014617981bf18020e641cd839d06d20e1c34f86d719121afc1bb8c3f0a0631c425284ef2e665ca487f9153059a04c4063822306721ea40284c0185e6322460082f3037e0e1c34f86bf2406481463f8c4f24f2320c30b97710a3a0b0ca7293e3167a52d4411527998020bcc9f052478d3e5bea600c2f3190e322435f81bf070e1a7c9238391167a18ec92988850e4e2a7429793bb0e0a4e245d7860b18fe092c6008c82a48f0bcc64386d7187e140c63884ef230e0dbc54e52058c4649e225ac8150d3e152c25a51f593b64da226ac8730bce361492342f385e649340df839309a9300616194ce905b1a7c8fa44d589aa06fc1c38cf516165cb470942f385e618946004515847e5e2a179c4d50d8a06fc1c3869f18024af41c88379161628945c58dff2642305c19782cb02024a6c70385151c1a1c5438985330d123504b5d9205105a076c3ce82f28a2b15541bc863f0a2a5dc2990c4d506f21adc97e8717251e14749908e0ca57b13540df8387279e0e5467a8b8b1bfe1bfc2a592bd1bb54f3e26a8b0a98031a7c0df84d5180112d625a885a98030e1c1c9839519ea2c2c5c58dff1c260b3c1b7823f0c1e14bcbc544d589aa0e4c0df4515a842145491244d589aa1894600532f83ea4e7c23082709803504c1678c0109aa1b140df838727da0e549e7932f2a565c5459953cf837e0e1c53693cf2e2b5c5ca285413980213540df838719de24ac444888710521e64b9a971515621a7c1b4838128262f02b9ac69f0c3a188c6758caf0b5247dab8ac1bf070e3004677892b110e20543cc8ab109aa1a7cb9a8bc1065e0b2cb36965d02020bccb8a8ceaae6b06fc1c38c0119de24ac44388150ff2222441484d50d3e1adc97e8717195e1474b5d8ceb2df6337ab8bc3692405300626a861727da1b140df83952e2e30042c85717969e29b49978b329803135430b93ed0dfa1b1434f86d7110e20542819717180212942778f612e695c5e5798a85065e5a52600cc01265e337a26ac1bf07261352b81d27d03ea1ae4a68467f8a5e2c1226ac4d50dfa1b1433f8cf3059e5e9233fc1bf070e1b1426a83950cfe591c2c88b848cff1a7c442867f0e4e5d4c2979703156119fe2ad86fd0d8a06fc1c3869f110a5c5c393867f2ea614bc9e744d5837e0e4c26a97410d8a06fcbd18cf316120b3c1ca8b89047e18ec2c8945110c2221c0b687f92d623762bd1c4d5037e0e1c34f97412f465d2c3848ac506de32ba26ac1bf07261352bd6c47b08ed5e862aa863f24311356bd897af0c321b14bd08cf317122c24bd68dfd059e08fc31d859128a2305443088870d7205b426a8dd8af4306fc36283870d3e5e84167975d2e070b3c3628a6d16021644a28888706da205454287c72e062bcabd0cab1169e33ac297859111122214924872727765e845e0979519d95ec636281bf0d3e5ebcbd857b5865e5ece080836b05e14af611f82cf0d8a1a7c252885b0f6a20f41aa817502da4af2bd8c3872f66128cbd857b38dfa5c5c2c88b4f171229b4167836f2e515c5e2ad854b110e221442d8727059e2ac4679852f2e2d5ec62ad854b0dfa0e1c0d391e32e4a14749298887110a1c9c9c497171bb20b3c252885aaf5f0e540df57ad99e64cbc584577380325dcabd5c61b0cc55e2e1aa92990e195db631f976cae5f3d849da45e3af1617742f1972f0e09531e34f83cd298d5e9636b8503037e0e1c34f8e131c16376449584a509de5e664438f6110b55e4e31695a8a8531864a1457918d725be2ba7c63f2e9d5ac634f96b0a8270cbca0954818be25202bc4c60b0e095206a40846d083a127abb9c067021d534616994d0ae931ad497e571d892a0f5423254118a964ed49c451f5865e0b2c1b8941082bf0b6c0af8360837f06fc0ae91f4ae1f18b431c8d76a82b505443c44b78df60cbc1b884b68b230e3ca0b41bf837e164464456f989de1a7cb7c41ef856e5e620dfc1bf249a07ba9afd1e92bea4d7a99ac62527d94c866ed8d41094a13bc99041efa66a07bc16786c50b221bfc34f8dff1bb6152c2d484a52e1d5aae31294dea66b164499a8e0ca65f0dac33a4591837e0e0c0df85912d5631fc30e86b5266a320c0f792fd265e0e34a6f8b3ca65f2a7463f892b110a474ca6f8b3d2e3a4cbc5d7571d9256221c40a87c70b32351c63856ab837e0e0c2c89335190606fc9f0d3e12f0d5a3623d8450a7c316a430486bf0d3e5dcc16f82c9175e1adc995459183de0e2c99a8591065e19d41b58b051256221c40a969515e519d6197838b059e1afc37f97270cea12da2c8c1ef07160b3c35f9335037e164435a861d27c230444958887110a2a148e9838325fa537c5999451107a05b426a8c00a7c306fc35a93350dae0e0497e93e10baf4e7cb5587c703ea175c011807704725d229f0c1bf07021ad497e861d273e5aac0fa94df298257d401380290bfa546c3478b3127c20d0c086459183de0e2c16793350b2254ae608936f181916460f7838b059e1afc99a86ff037e1b5c35b838125fa189414b93cf0a3a537c28185912a5624acbb988872f263742a95c2cf0d7e1bfc6ea8b85257a08fc31d945102da2182a6fc2b72d194fde1c582cf0a36052cbc8871ca79f2c14580936faee6) (ReplayFast.packedGroup 6 0x4914b9c93f92f6a371a60fc2470c4e5e5c36b97bd1c2d2b2660f8bfd184e167492242f1910e2054444882703c6219c2c8966d0cea54ac3628ac91b46181c30d82f10c5a40b43259245091234aa816c88b0e5622243ee88670b2219d42d48b1329be350a178cdc722c6354470d869f05e1368e0f188671592221c40a87a1111220a415b82470b2259b433a952b07161b141678273270a076c6d192452e725e8c6954da3856e091c13b95db04e61b142cc8da31c2e15543219215012607e4054832501a60cac94d4e17a05a4fe470b54df8cea59b443385912a56537c2d4848926f3149c6c0849926f1537e33a966d0b2254aca13c5271b1e126423e93799c4a460c0be85449b47576c32086650546035c90480a90aaa024a433c867254e222c3958887102a1644b3686750d8a0b3c0f194270f8e16649228b7715de51441ec817502ce4de46d154278b2259b433a86c5059e2cdc5478bfd0c7651441ec817502ce52f20f1c6a1065e1644b36867507161b1416788870f422054192965d0dbe086c27b81e315dd219ea9581ef0c42154c2c8867507161b14a138bef0c72494c444924929be5cac90d8c2d0c86309c2a685a310ce3022a6fc39529bd509e31082472a560adc13981db0b2259b433a838b0d8a0b3c19786a1284e1e6440a82ef0dbe0dac27b8aeea84f221cb93925306d618e456f54018bda5e92564c5912cda19d4a95838b183e2f7cb8a8c2d12570e54b394591ae2e0db41b7869b2a560e2c362892b0b221474a009713284e5ee42ed86132f32494c3e381ef111216642dc8a6524922b22bdcc51d27b95e66309860f158d509ea138a7cae272b2ca13c61327b950062c8851d12565c5c1b7869b0cea54ac1c586c5059e5004b89932f0586509cbcc5713859e0e2c362869b0b2214742f193dd0c1e5c5c1b78ae7094a2bd2a00c591059e0e2c362869b0a3a178cb8b836d06de2a042528a828b231a6cb36838b0d8a1644309852527b91646b8b836f0d3659b41c586c52f72164456084f70a42510436d85990f8e50045634591af7254ac36284312f760b0c2c88553299e08f49fb86950d1a5c4a2c8d66d08625eecbdc971706de1a6ca95838b0d8a1b5c16786ff2f7a5efc11f859127ee221c251885b0bc6152c2908ae6af7f29a4537852128015ef61618627048e09cc0f897b4af7724acb8b836f0cea5e645f48af8af6b189c16197b504ed2b2621d8ac8af735c5c1b6836f0d3659b41c586c5059e29f42188a810a42178c25193f70bc24f72a20c86510c61c9c8e19440a9a711ec29f54c58f2206e2178c81505e124aeb8b836d06de1a6cb36838b0d8a18b4495860b2f3622244438521104e2054a6994c50b322a043e38ae6a9a724ac443881529a614dca7f566d8cea0bccb36555d82525572194c04300820ca2a6bc7c729ae533aba3c27304ee07ac0159747011e146abdbc5992c855ed632092e92ef6109406b85d50aaa21baa64c54b0c225322bd8c69d0a960e2c36282cf0dfe18a431f864124a6222444388852492216c39384a32f6a5c5c307938906de1474bd88a68af6b3704b3a8b76af6308fca6497a588524fdab36cdaf2cda2b92bcccdc72cda2baab9ccdb915ce59b61b79716a9931bfc31d823f107d0bc627b97390dbd078e44388150f421e641c586c5059e0cbc350836b2cda0bc4192832728a2078c177448d871624ac4448829110e1b1416786ff0a961a74478967729a6532442d80cb06660cc424683bd269d53fe34e94feacdb0e2c36282cf065e1a841b586df102a5c9a9f1c60d091251342a485ed27c55136244854902fa11328b1c51f0a462b2a6afc599061a1a3c9af4675aa5648148b18675266a1264a959203071651344958887102a5e64b368da715ce357c1b5848323055e665fa8be317ee120ca69544d893236ac6938aeb17f2358423e836b230519d68b193350ce92fa602884f70d3e1b1436b82cf0dfe12942819799254d19d6028869f2a56480c31287150a3a19d4bd781b32f4919d61c582cf17d219d41b58adb26de2b625f4cbeb26de2fa28b1c6d7289a06748b157af8c7252f2a26d52b240a1b5c30b93ed251e0b0ca2683b71e7a504cacd8021049202a48f957a580a213dca9586c50dae0b3c37f8513254e140c44391871ec243fc864881510b6059c36f84a5065e2a0abd1c69d0c22158ab7dc61b289b0b0c138963b04e65134b44533988fa4ce20f1c4f303c61d7442941e38396078a99cc52726723892a95c36907160b3c36296fb2e4e2054b8b83832a560dfc5fe832f0d421b7cba9c4f31b455d062098732ae6b091c32082b905415cce1ca82a0adf70dfcb7d572d88fe3592b8bc6c52e2d5bee1c1952b06d21b14b7d8bfd2e2f1a6c26a56fb8d425bea99cc1650a89078e3c1877b04024ce40f157158912534ab7dc3690d8a0e2c16797292e4e20543d087992a560cbcb2e82f10dbe0c9c07081230826136caae486f812621baa95c37f07061b1434f836907160b3cb9484a50cea54ac60456c18c364ba2b5dc4830a7d5a5e30b92e8aa571b1426a55018c72494aa72c69f059e5ed2990c63b26411356167838b13b61c1c26a91f4a84f5e6ca1385e2a96b0dac59b5421abb60a8aa09c07700ea0d2a9f1c16706b94f8612c82650c094f3e0b88f96a64318e45b452bd8b3219a294dc3b705220ec293cc63f0b25))))) (q (q (q (ReplayFast.packedGroup 6 0xb4607f80e929b22ca4291805081ff1a7c07486c50dae0e0407f867b094a2bfc16887012ea20dbc43c887310fa205425b8d850e56302c6d18b8105761904179850309ee49142cc83310a6a0dfc8c243318c32534c33242d181fe12941c08591183d03fe1c086470d3e03a436282cf0dfe1f6c2c885e9282240b45f4887910e61fe440a885b278a361416896c909a6133c36f86db0bd6153c1e4840d066216642d88839147218548f486b91522250407f4a39962a28e407fc36f01fe0d6c0a7872097d34c74ba88ad08bd316443ed83810d3e03a436282cf0dfe307c2f48b291ab22fa499c8c4f0a9a30d471196f11c5917a62c886d70bd20e0430b93ed0b221f6c34f80e90d8a0b3c37f88590e7221943ca8c0129ca49346a14c1f81d22bfc6fa93390c2e533a5f4c38101d21a7c36286ff09de0b3c3ed8d59189e388c30a88592df2219435c8e168fb70e0434f80e90d8a1b5c16786ff0c3216445f48c1f205a0bcc28187db0d3e50445488b150d725be42a685dd163a38042dc88792e0247a260fcc1f17d216441c080e90d8a1b5c1678b29267230d417985031ec2186434f86ff10b65c4440d859929a653b4716859d2f22388a60fc5910dae140c29991b897d316441c086190d3e03a436286d7059e1bfc57f93391816140c9f68df50fb75cbcba8459189ee01421c0c0e90dae0bcc28184f70b22129457f933918162fa41c0853523710e062c884a501d20bcc27b8aff2672302c3628def17d234dca638de30d72183424490b31bd21b5c281861d07021f6c40a92bf2dbe491419580fd1abd1f6e1c08def1a6e12243ed849923011f6e40d87db0f6a0b3c9f1838903de2e025f4caff09ee1b5c28194d91bea0dbc1bf91869593188c9fb45918d3e03a436282cf0dfe2b2442d859110f253ba564c2f309ee1b5c2f4c5031ec1164617984f70d3e03a436282cf0dfe216443286df065e17a47198c351592388c2c8861f0d7236222f4c2f309ee1a7c36286ff059e216c40d85e92e2203a45f48c1f1a8a1ad430e8d889a8b351470e84890a7d2fa6167869f0dfe1b1439c87f510b221942f482f30c462fa435a924697d313dc34f86c510ca1b7c19780e9059e1bfca6c8be88bd30bcc27b86d70a061a7c07486c5059e1bfc6f78aff2672302c2f48df52e5e53ba2f4c6ff0d3e13dc5648de30d72187490a838127ee1f6c40d85331a6e18346c485e9289a3cb26c4c4f70d3e21646c445919c46164461a54ef8e0a5d443058b2289cb011402084e4a9bf1fe440a9246a99f4fb460554c18f6e4924bca546f8c3a5c22a1fc2c306fe4e7c0fa94cf2c76214412695ef2d1150c61e693a0a84f16e42b9540180ea126a9fbc38128dd211e2158846a74311f4b195379904e4c8a9b7c5a929fe53bc99145918c421a7c1bf8590a16718ac2d190b2a6731a7c362832f29ca53dc36f53238c5e120c32552ff8c3a4fb238dc0890e3520864109244a42b187435a84f70d3e1fe440a8d4aa2c70f242cc9322a1675414922502d8d8a0cbc1b694310dbd385e36f832f1869368e16792fe9b131ce443287f51a975bdc9224d439842313c5f04c1f8d3e16a46278d5297d330bc6108ac98a9650fca7f4903847e0d52433c60d216519d631784832d71175e97387048b231b5c0fa87c7273e53042eb96670b3257d42fe82470dba546c1958b30891b092410442a9833a0aa21aed16f22d614ec87043298b325b02193c4830c9d0bc6244860d0c9d078e316864a81d34a9c2c8966d0cea1b144438815064e1a7407492452ea61b6a074c6ff059e221c193869d0d8a152c42d84a305e2189c445872b110a474c0f185912cda19d41c585990b3a16bc2d685a906521234161835d0296478c28e80e90c7651440b38545297a11ecbd8866481d3240c5cb863f01d10d761c582cf07b20d745cb823d2f4112362c886751b8e2fa46f64329864e16a42ce86ff059e221c34e86c50a96216c25182f10862222c395881503c61644b36867515de29d45908b1b09ee08fc161863f0dbe4fdc28e848c864f221c3fc81e310ce164433a86c5059e2c4c5c8945107b205b40ba97392d623782178c887102a22240f185912cda19d436282cf0dfe14d4193854b0d3a216c25182f1280249145bb94c91a550c9e445872b03c6219c2c8966d0cea1b1456442f18dfe0b3c44386c50cea59b42c8886703c6222c3958ac90a961a7442d82f105860e2c2ce85af0b5a307c1938b61136a352ca2883d90c7e05d40744327983e1b1433a966d0b22219c0f1888b0e562b242ce859905e20b0c6a140e98b32590c23d86c5110e1e84194888b0e5612342a2853f064e06d40db84f301d24c926a1c2cf071618446a1852711161cac5b48d8928a20f6431f81672742590a6a1c52711121f74712847d11161cac44291d3267215140be8356983f1b1433a966d0b22219c0f1888b0e562b244448a75159e53242158ade95930b3c5898d431722149ca2883d902ce47e46c042f1959219d4b3682cf0d8a0e2c44387a10652222c39588890fba1644a9582f11aa22c843089426959319d4b36888b0e5622243ee88670b2254ac5898d431c361224b549378891b166436c94d32c850bc62c8966d0cea0e2c167971526de26d424641e3a54e54ac15b824710ce1644b36867507161b1436b888703c6205417886272f2e09cc56481f1183e) (ReplayFast.packedGroup 6 0x14d48da5441a4e631e2a05c6b30d6e5104344940b2546343aa42c4ed1be1502e35986b72882383c3d5940b0d661adca4294af0c5a1acc35b871f11161cac6f88d9309da5aeaa57c38b1945521635b86b30a462c92a20c28b2816182435994411c024e24a26c52f160d51063d5940b0c5a1acc43991c30e321b2c3648c7898cf182429583cd18ce1f6aa05c28b0d661adc717860f0f5638247008873238632766c686390e321b2c64e53418d663172982c62d0e3d4b661b78aeca4bf4ef466c51f18b36543270fc4831c0221d48f54db38a624d02633d25f2d852e461bf8270971b14ac33d92e70e192d7e27691528f571acc35b87ab1c6928d607189c3825657e23d5c6b31b9a38c4145860f1c22380443a8d95138637ca145c6b30d720a2c3d58c8e9387120c8f547ab8d660a2c35c939519f60b3c6db87ab0d323884365838b2eba2c423ddc6cb09a90a2e14586b918ce1a246dd80e92546334a3c6c64124310a2e3d58db30d7e0144145860b1c020ad643991c325050a2e14587ab17221ae434282b50c7e1e343ed87bb16be59f470f47bb8f5636cc028878d1c02176c3038b910d720a2c15a863f0d7e13dc29086990e324ddc29f888708f62054922859923e11ebe11384f70a4214fc20893568f1b1a646d986bf0f56014427b8879102a1b7c92282270a421fe467b887d0e5621cc8e18b910d7215e467087190a7e04c431c80c9082216c440989c300c10ad65c693bd14690a2e3d58db300a218ec35f87af24a622143938e010c16181c2f094490a421a64445872b110e1fe4444878909ee510436f9245044e16645c886b905ba1a0c14580ff1a862c3c98292ed08f607e42a482890262031c96c428b8d321eac2908cf7044e166435c82dd0d06502c98292ed08f607e42a48289051604c406382b5007e1e3490e87bb081a0dcc0bc84d8a81733e49fbc15d24f91ebe6d9863b00a213dc3d585210d7e2e442bc82dd0d320e3c670871926ee221c442853f102a1c9c92286df1c02089c20881310c1616c419c88130f5d4fb63058e00a7c711a429a4db38d7236cc9cac6892545196e32d86049b7318ec11f838d06de22064408d4299ef00c401a84d899870e4c9ca4b9199860e4c5c84cc3a70e2e466dc87ab0d722e4470c8cf70d7e18ec1c69253110a1c9c6a18b0c972336e43d586b90d321b049f18cff00a2148427b8b9127da510436f832b06fe330a9f6c6b927d94f8e35c8db31b7203fc36087ab0d720b7434c838d24de221c44288150e4e350c028852109ee491436f822727c54fb61c78c40a7c72b6431d86bf24a6222c39584f72f5e14fc09880c906721ea4ae04cc399f20b0c1db8cc303665eba9abc5430a7e04c406495b2a5d70dd41b04db980a236e435c8b3f01fe47845a84e1f96a2350c5374db99b721a643d5852109ee2e4436086b91c3e18cc38c93770a7e221c442847b102a1c9c92287050b32181c9de8a35251719048f8c2bb0cc9387e9de8db29b731ae464580ff277a265a5c8c6c10c16168c9a14a3599f203fc64647ab8d721adc71186b70d7247c45c8863b0d66387c35f8db900a213dc5188a3505ba1a64344928b297a1c64443888b102a1cac92286df0a7e089c09880c908221cd43d5833901fe33f4951c39306ea4e52945c523162547c635c86b30d6e387c6dc8c9101fe4ef467e4dbd8d7e5334bc34db3992603fc67f4d079b6a37142ce8dbc9a0b36ccaaf4d038b8a19a2680c47d08564d5a16fc2df2f0d33b6bc384890939338629086a509ee1afc9c04cd588320fda662c62d295e4a0a659c2c32eb515be30a85c52bbe4bcc2b7866125461bc25e2c4252bd1265e6768cc519c2265c683931911161cac66a8b5388fa4baa55ac6c92505265e68393e3196633544cb85231569265e6708cd509da12943fa89970c464fb45e28ab513371ab48f849979a0a4a2c6768ce1132e13b466a49979a0a33b46838ce10d92265c680860b25062214393940a932f34146768d0719c21b244cd899716a614fc2a180c927ee218c439938919ee5134681869b0db61b7c38485990822089c09896cb06e24a1aa26c47b284317141618668a817380466a53f79a0e4f8e67091c3263233125a9c81726ee470c34d86a30e32340c67b86290c76577c15d8b52a78b120c305853f10ea1c12945d28b19d94ce635f8718a6570e0c947528b8a522ad2926d2510fb5075611581d5051a0822923c7590efe52128fdc083015947de3578710a30304fc08550b38e9e041a3cdd7850f3540b627993588bcb17943254f3dacfe4b9c9c44f2d89e614fc94586da9c2f190412382b9284209da6c4c2bf1e79357e217971c9a8b154cbc14d438d4a5d42690c40d2dcd307e0bb96a29803089cb274be9817a56f20f7c37f03dd28e6364950090731aa4a0547db8d4a5d2a33dc6a923ed0df61be91fa8bd7185c9f641d383a6572a2f4c69d265512de35395d4852f0d0414b44b38b3216742c78e2c8703167470e433196fe2e5c1f68b6885e71844a1842d1859e34846d14297846a0c2207fc29701fe1a7c07486c50dae0b3c37f82d1094a13bc17985030a463d8442c886518010b460748aff052e03a460580ff0a3a1a7c36282cf0dfe14bca7293391bea1e54259934d0e72152c6f1429781fe03a4168851d2dfe0cc429682971ab10cc614b8b2885a303fc168852100a1)) (q (ReplayFast.packedGroup 6 0x1adc6e7859100a21a0c14584b30b5238cc2ce8e2d07ca1a0c31f83330d6e373c26a828b0d3237d436184a509c213bc40288010f5e206c43186191e5913be27786c326e112ce2ce85a91c6638b431f84b28f5f0ccc69684d50f5e32ec07f8c548f5f0e4c19986b70d1226f44dd815d0f5e0d9a4c5c0e918b11fb627787d9879a1f6c9b0939a8afb16742be47ab871e5e6a359d1c324e519ae4df92728b0333440748c6489cb16a4b5b4333866613543ec86bf05161a2427286390e32221439393890cd64a8c2c0466b89aa1f6414584e50c72183c7418333171916062c08cd089cb135427280e9066619ac43991c324e62d8c9de8cbc8cd7135427280e906661f64145930f06d21a246618cbc89cb0ccc3ec828b09ca4e246ae852915a5139643991c309aa1afc38c863b06661acc19987aa892716bc10f967e866713543ec828b0c1e139421c86bf05ba1a64199866b2f0e1c6431c80510b2238042908ce110f24ddc29f881501921b7c36d81310b5a16bc19c87ed092519ae14584d50fb22214393860f1c020142199c4d501d21f6435f828b0c1e139421c86990d1201442c88e010a423384335887910e64f749bb853f0ff2201440a91c3019233dc92286df0e3216b42d78333063218e4b8392bb2546262a3ecc9b909aa1adc34487d893732d0c34492a30d6e332c26a86b713712d0e5a184d50d7e0a2c35b86890d0618e40288719110e2054922859d254648640748c98a433339cba7899699333264ba78c7a9b7b186434286830c7e4bb490c81d50cc92d0e26a828b0d6e1a242c8866b25464d024dfd24f2ce91ebe29a91be89cb139426a86b70d121ebc3ecd2a316851ebe26a828b09ca1a2495187ab110a1c9c9c484cb15824ec451047ab89aa1afc38c8639197a03a462b44e58f56191c26a86bf05160b7434c868900a216443ec94f70a42338443d887910e64ddc41487f9100a20548e1853f19ee491436f8719019216b42d781310c724a8c3d784a509ca53a495d47af8d7e1c6431c8cbf137e1eba3ecc4d500a21adc3ec8c5f8a46147c56747d98d6e1a2495184d500a2164414582dd0d321f644e4cccb137303a462f47d98d7e18e438c888711161fe440a872b19ee491436f91cd0b5a16bc4dc8cb901d24d5a3d5c4d505161adc6de87ab00a216444e48d510c220f3428f8d8f27421f648e649c989aa1eac02885911b7a1afc14582dd0d321a24a7b852110f221cc95193770ff220548e18cf7248a1b7c38c86391392331c3d7c0e90f5d1eae6de84d50d7e1adc6938dc71b564ec443991c30e321eac9de8cd701d231a26dec6b709aa1afc14586992f0e182431685a90cd636f444488850656209c393864b0c9a0aac2c8931b2a224e241b49656a683342c0748c9e98a703a4629531bae5a34aa5a4c6390c762d22953c0e9154931ae21594c8971b0dbc0748a989687336c59dc0e918d91eae316863b16e51ace9de8b3a8cd71afcbc3942f29fd16062948aac89ab1eac2c086b318d62e34145866b0a524e2443991c30d920dbc34c84d526324d023d5cc6b051616045c6866b0d6614a49c4887323864a9c3d546b3a72a1acc5c6866b18d61604294828b271221cc8e18c450d961c6431c8cc88f571acc63c466b8d121acc6358581051619ac98788730f565cc45a191c3254e2a8a5a1c6b315711eae635828b0b0219ac987887323861acca57466b98d619aca0587ab26362e34145860f0b02380443991c30d662d0c9398a7296872d0c31d944ca8631b2457d531b971a31ac145860f0b02380443991c30d66533c5ab47ab98d61eac3208b8d0516183ca058e0110f61f74414852106d21acc34282bb0c3659c4123842928ea09dc98d81db159a59fc22a97b6a8171acc576466b8d662bb46358b8d0b020a2c30786b31c0221cc8e193bd281619aa6abd2510e3d1606a8286b3051631ac3078b8d1b9a540443d87dd0a423654a188d570f561a14b958ba10c7a492431f8e2b194a1b3c0fe858107da37caa82c6b3051631ac3078b8d1b9a540443d87dd0a423654a188d5710e62c9c3d586852e562e846c2967d1a220dbc6d18ca4aa031acc5c68c6b1b9a0a2ca7bc60f1c01506e276941a971b1acc5c68e10a89b0e3438f4b8d8d661eac5c6944d0d0a5caca7b4b8d851631ac30787ab0d661a646d68d3d0a560f341bf82c32a022e34386859910f620a43ee883903b62144b1d80992d1a590aa80c6b3289a31ac583836f19e24ef4a7bcb8724e63212a77cb4307162d5aa72c2bb0cd15136442872718d60a2c3599389289a36b2a67d273188952be539940ba4e62a8a33cc71f0e3a179c33c52d98fee2062423c3cd0c22147c4234c6b8d661adc71a86b30d6e31ac5cf92d9071e328a96cc6b30d6e4b649fb8d0ea4bf129492f53478c3658ec33352d98d6e1acc65186b70d66364c16786cb0dfa1adc3598dcb0516152c34c8df1094a4d1c51c4c6b98d61eac342972aa4bf13b4267484788fa211a635c6b30d6e35546358ca3051618446e583cd1c1e207c28f88890fba4e846c94c6b8d6e1acc9de94af1a1d1eae3d586b328163714316925f18d65a043598cd905161adc6e5860f13d627bc34c925326d222141b48727271214740ae91c098d7497c3d586b32816371435b8dcb0d3231ac96c9792a4bf1eac359940b18d60e3c1c5925f16e953361c58c84a98f) (q (ReplayFast.packedGroup 6 0x1c5a179c51f05e50d4671886ff05b237ac3648dc50a065014252852d1c5e4edc2908f61095246e444388850a26216c39390c906a25122296cdc51bd60b6429685331a9e12a4445872b16a63632296cb1f05b237142918deb280a140c8dc44a9993a38c2227c63b137110b61c5888285b338440c5d1e119e253346d686b71c1e062c29982d90d5a10b216cc6b71c1e062c29982d9085b2b2460942d98d6e383c0c582d925fa0da470891e119e20b343b48dd685b3062c35b8e0f0a66384458391e119e21a1c00a91e31826052c166836b06ae4a7c446880083171adc7078b0705b21ff43ef91e119e2287450d8d3d137e304c166836b03160d543db87b510521e646d6852d0d5a0404bd982f5043e1dec35a8dfb0c220f340ee867b09ae136420984a5094e12a409a85011022202c04d8721085a113a3bdc6b723fa383a0c5c6b71c1e4784678823f170e0e0c0c58e090572190435b8e0f27ca2c1c8f08cf1137e304c1b582cd0c2e384470b94751b5a076c18986ad02021dec17a87992e4d26fe35b8e0f031617ac70449bd8b725d120c5cd3d0c1a38443168b0705b21f7c8f08cf11b5a14b40c589bd06d6304c4df96c31af1062e35b8e0f070618946d691e119e208f411f8b87056e09dc6bc847f031526f670891e1137a33c25a1c2ab053d1fb636687ec948f00542ff84372dd91da625286c92e510b4636782d08e5b152cba6461d90e61c2a228c72d06b5062e16c87df013210e4583852d08920f241e68dfb031614d435a861d08a2480a0c5c2d90fbe0264583852d08920f346fd818b126e383c309844d085635e20c5c2d90fbe0264583852d08920f346fd83c90ed20da4523844d085218849cf826b182615dc080868729d6062a523c6070c26383c35a845184d615da224c4510bbe1122500c5550aa617524dfc3c9079a4e7c6fd49bda9f63212410c6b310e51ade70891e119e2533435b8e110c7235e235bce11104221cc8e186b724a526e684e89b90ce6513a4dcd2530cda4272410c821160d211e1c5964685b338448f08cf1299a384416c8e0911161adc92a48418c161c1a417c6cb29e520868f08cf11a8636b216cc2d90c825a24b6084250b32091c30d82bb106e21f46bc88212f2e380ca868dd6904334f4801827723e60dfc7078c130eee2c1a16cce1123c233c45c38c850712222c31d950e84ab0b6412a8366903f00548e44801903e32123f6c63524951f6621a83c68f1f1ab408082f48ef71af43638a011c051dde298861326a10dee1bd97028e6f023c01546b78d9632122f2c9db23ea49ec383457d8b2238442768df289ab005401d8039061d12ce00a830b1ee60c42256d48d022d124e81b84c922ed0ef62a5884686671b142ce88212ce9078664f80ff1a15001e10e82b10f1e1ddc399800703c10a2e1b785292f1503ae36183ed0c6a15f200ac4b3066631bc14583330d6e12cc6e7860f002a1a6426a85e515e203ac256930f10f620a42b0967f10e6361443c88150df6152c16e86c50dba1b6c249840b0fb22de49de8cdd1b620b3c371885b077a0f3c3e587c30ef62104417814d0e6d1f6614583330d6e12cc6e7801515e203ac256930f10e636146d1939519b912b61b4836f19ba0b0cb3c81db2cfe1f3443c93890a5236c2075c4b306662bc435b8dcf01d60dbc9fb8cdc81d70a2c00a83330d6e12cc6e7930f10f620a4b3f81db0c1e1a642b088731b0a21e440a88270bca34b437d84d50a960b74342843118de1b1436e86db0926102c3ec8b79277a3374167885b077a0f3c6d887cb0f921b8c3bd84ad108203ac41747d99b9259ac6d1864d19ba0dfc92b82ab2c75179619984b31b62179423e8d668dc71b0c8e745e585161a6419986b70966373c6d8931f10f61f74292860f0bca38946b345e586661adc2598dcf002a36c429285e508721b8c29a91552376197c8da46e38132135400a828b0d320ccc35b84b31b9e36c498f887b10525e8c0ed82ab1721179614583330d6e12cc6e7860f002a135434c8dc91b624c7c292848910f620a43ee88272f46194c2f281db055602645c844e58c5e13922d6c61b27d112ce14580150966183c26a80511c0221ec414967f03b61a642c88879102a1b8c19585210ff21b6c33b84d301fa4bba259c33309aa1adc65380ff27ee344a00ac4d5051616a419985ad096600546a98dc90fda37ba2d6c015051612cc26a859d066616b46a68dc30b221f646f447af81fe31822d6c63f0b32163e30d92f089df45342af910a802b0a2c259860f09aa167419980151b86381c700887d0e5614842c884ef0a7e032414584b30c1e13542ce8333002a370c7008879100a1fe429084ef1486291c2d785ad0d122c740da87250eaa4a8c6f489970d86141cb5880ff2af113be14584d50b3a0ccc00a8dc30966183c343858f23c614742778e068b1f135414583330b3a00546e1815d132e03fc64d401589aa0a2c2d483330d06166400a858f0c7e37249ca86b9994203fc68644ef8b224e44700401589aa0a2c2d48333002a328426a828b0b520ccc6e480ff272a343200ac5991b7a1a1c2cc86b901ee1a0c97684310c3248b424a83f5002a13bc22e86852e560dfca2f885089df125c24a86190862478c2369635034e097c1d88343244112ce26a83330d6e373c02884b30a462ca2270cd1301fe329a259c4d50666) (ReplayFast.packedGroup 6 0x183c351855517321b3c1b482c70aae14a414593eb0bce17b412187e310622dac1fe8b8107da492ca868f1d1e1211e410c859b05650cb60b4816318250a6e2aa8559045e083209bc7a31c1e20947938137035a3a820cac76b037104de09b82c71e2e1a4c2a985550ab21a14020831b024e3bcc10682110536481c9048213045e3994783830b1e6602f449e8c211e5a167c99641378aaa156409b8ef3072a084209bc2c71e2e0cb416e85530ab20c6c7508b07032a01ec09b81f71cf12c1e16e82c71e2e154c2aa85590aae03b473c953d03ee3ccc03f857b07ee3ca20cac19f032a06a475a8ecb1cca02ecace873f0ed606e40879576904b20943d18693160e38a499890379d4630d45e6836f15213a8e751837106d6344a751cb2906da2af2714cba316720dc453b48258f460b1c3498685061638a44124e9d9d3a3aac2bd8ea2973b17e43009732904b155434282c70d260c2c90481db0bf218048f781f1104a30ac1b2973317462d6c1b78a76904b47bc2a9855505560adc1618b9317462e749cd860f206e2092714c555241217e4300804712120adc1514e23aa523b12412c8252cfd383e2aa8b071c5a1e8c5cc8e0f072a3c9a707c5550d264cc47148996960f17ccab647a38f460e4c70747a3960e15542ac827d04221e8c7814e0f8d264fc2583cb07059e15542a98e0f06d2240c3db929f249221fc21d8e1923de388a707c2c71c1e3bd6b1783b69c1f1a1434582c71c1e1bc437984270aaa154c16192a49c530dbc58e4e0f8aaa383c13e93e501fe4a72711d30f1c59383e2aa855904fa33fe1088f02960f15542ac827d04223c0c3458685058e1664378827d0aaa4f9407f91768f47265c0fe8b5a89c313846e742c79dea3da495c8ef50bf218042f982c719fd18de1a292ea858f0b1c58392b906561804349855505560e7c1af82c31c52328468686cf0c6e0e243d142c7960e4ae497881491dea17e434985f30d0a383c11b8e23068a5cec1c0866125d20b1c21189090101388e11b92f102920d2c71182b71739388e34285f325721c4c9788ef50bf2198497482c700c6108c48492009c1f17cc95c8ef50bf2180467fc5530ab2198c1c08347068a07dc1394b079c1e0d1479685590aa60d1c0fb86850be64ae43898e230c021a4c2aa9339073e0d7c9db836d160e33fa9dbcf3725733bd47b49365276e0e641d28ef525724e6c9b8cf0326e23d029cdc5530aaa2e645ce859b17254bc677a868b0d0a1bbc978939aa7cb38ac65281fd17414ede2fc8601074a0e6415052f19dea17cc2fc92f0a7370e047b45379a6f23b421c0ce0f0aa615541a883811c514e569ca841308223d429cad4371ebd4e462a985572a5d4de6762857b1db14d5e9ab8f68a6cb15542ac95249e873d0c5788b290a422c2a7a1cf431b6214bc7094f438a52148c6e74ee79e86157c7734e499c92393c2638e38a2ef154c2aa91771b754d5e781857b1e9d05860b0968a9c47154c2aa8e22a68354e473b533b85fe525a776cf691e8a157c77653398c0217cc1394bb7994e2edc1b68c48a637069c1b2529d9b8607f46374ef5a6ae17e477a86010aaa156411d820d25393bd698d86ed0aaa156411d820d0aa64d5c1a283491dea4d04212933b26ca4ce49bc8f40a673241c99c53798aa61554212933b0cbe4dc61408f12a6cb15542ac823b041a3c0a77ac6930aaa381c5c58c8903fa3bd41c493f119e94d5e98d86010be60d141cf83992a7a09ca9a0d31b068a54f437686010be654c41d383ab04e54ce648495352a254c6e2aa85530b9e08ec6bc85f92d114916922930982ee059473a52ed847635e2772cee91c82110477252ebaa9e09ca95cc5f90be64ae2959c6010be60b0c13952a380f21254054527baa763a5292bc22f041549169848e76a45b08ac9354edf843e088c76f52198bf217cc33151f58d161a1437951f386fe0eda8e7cef10af63c728e4c45b07b93bde76e855f1ded45de6e1859d1b993b3e7678ec2857f0ae415f926a9c475a4c7114f2d8aa61554796509d85d2528a81bc6310c562e62796cc210b3630a22ebc5d70ac13a0e166836d05dd38c67ac8edb0a763d9a717ceed1e4a0ba474a4e21845e49aa708c5530aaa01e403b85d29c1f155470785a90b3638aa707c5530aaa5a3c7104e098c923c4a701c46b07c137ee2ce8d449bd71bcc21392a49baf03d4acb4dc58d16154c2aa86850b9e08bc3798dbd884e174a253c8150ff2134c26c8677094e0f4436f87c5066a1cba6d6c423093d342668482d8939719044e54d8dadc2236a6bcc4251401353e5938c33020237326a6c5f70bfa198a69ec0c1025605dc0dc4d0980a236c267bccf7214205cc7cb4cf782d205fc7c64c9d993a40840bf8f80993b05ec64e4cf188464aca0c5c051031532760c28f96993344048dc853d2369321629d8539236531562c886de9827505438647e58ba21f94a864b918b9617340404b8d8c724ce25c3c60f252a166c9bc8888963f019c0358504960f166c4cb4ac98b7a5b7250ec3711081286e1b893bb2de60bd24e5c61b05724ab433380ab2ec5271e20c80f9004e0fd24dfc9cb138e00aa4dcc3cd26c9202ea248cd690030adc13a477b8d5e47f2390d69b0c4216eca2f96488e2f02a430d80928d6f0134b0f467b85a64baa1a8c35123c23422296c37925fa1a241af44a98c4a)))) (q (q (ReplayFast.packedGroup 6 0x36747a445a182e63c9c7a2835327224e542a9956b0b4255946bf8f211b3a03dc7a44d9d844e05cc0bb80c11e8a01142a9855707c210e40514d7f82e63d141a993912ad61684ab28f270a7a3c7c11388118a2605cc0bb8f4506a64e4406095951022361c7a34811810a00bc2a9855728ee1cf4754809e8b4305cc060802f1e4e3d141a993910aa6155ca9b83e101ee01f421c945b2b2a02140b2809f0e7a1684a3b8f490a7a3d1a2d0c5a1044e564a1a9cf451c1e0d4a3f5c23b2519025604f962d010a39ac04a8eba8e6f3904ab78e4486a73d142a985570be60d4c2ff8e028b43089c1108f1f2ade3ba21a9c1731e8a1a4c3428e2106a603240638f071eaa3d44785826304ce3ba479581810b423a1c18884c305d62a022d0c5ff0d22025428d435382e63d14710953f0aa615546bf939506a6388c21c953701ee01ac2d088111ebe3d947ab8f4d1d22130c574873718460fb407a84911d7e1fac3a694908e6f130ca6a95ab01be1cdc75f48118b423d147108d7f1d2d16867a283532a6e01ac2a980f71afe38840b9803d13fa16844088ebd02c63a3a408c16902f639d22d0cf2d2b024e54a9f85530aaa03d4aa491ef1ce636747b3852f1bc2379c50685a10b3a2042739cf2d1ce605ec6b54f2d9eba05ec7454d9d8d161a146ce86ef1b410d4e1a9945b25252c1e0248b0686a70d4c7a24d7f9afe3d123c8c79105613ca609981251d4d3be602280431df135ae6b58f4a9e4f04cc78cc1311e413c5e109926b25bd3c26b68959c9e0f0324ac74c259b5216746d34c239ebe56647a645619de2158478c4c19953603a4557429b8aaa3064612829b0b52308a779c0e72ab93aa621c83e082e705cc7548eda9dd708ec9174eb5860e54f2754c19b1ce13a862ac8557008e023401586910d26064c0c680fa984b15546128c189ccb011c9574c9b8cc2558a0b9c17319363d14a9b841d0aaa48dc2ab85532c063994b2c8e978d161a1475086ef2a4139967ab84711e9938a653c80e914f5382645388d101d2227a6f5d591112d326e7a28c9b1c1e3d6232fc5530aaa197c9524c9b993605cc7a28deb1ece11846bf8abf08f62b5c750848915b537ae0b98f450aa6155cb2c8ad507c22b4c56b843909da1d947274d6b9eba137475444d7894a135a64dc17323de2b7c569852115ad05ce7a285ff0d2237ac64d8e2902e533fe2a985572acd05ce757803f0d16154c2ab86851c7e00bc9228173017205c4b2c8ed71d963b549c88d87267643cc7698ed107c2580c76486f508e210e476c81350db233fa64dcdeb1e8a154c2ab8e65252659649c88d87193635acb018ea11c123cdc0b88e549c131a2c342933b07521bccaa283511adb3da47048f589ad73d14055803d0d161a443498685032e4c440359536993738f405c802f1e8a4a4c9c88eb9007e02ac75b8471193654dc7a2803d0d161a44349868500d6065c9884c9b9d6e4e4475c96591d76103c2a985550aae0f84b01952308723afc74b812909ba35ac64d8d6c9d4317e42f986609ccb3d146f585ff0d2238a671184610a35388e2a9855707c138862a98557083a47222ebc6a30c1e175a07ac04901ea1cda707c41d2a6d37ee73b8ed7030a38fa6f5c1911db5361e20a95329aff154c2ab960299ff154c2aa8d871afe326e2cd85a1257503be077953700fa0432471c32111c5318602393d698270e9c8fa4b9988ba14d25b5c143168f108c2854b0781da498a4bfc5f312fd26061a783211525042e1a2810a92ff1a143884095808e02524bdc5550aae4d2a27ec4fd0b22140239bc5590aae00dc39b429384560a4c935483186fe54f2412c0c903751c36349868504c20c3477146cf84320c6c0ff45d38262031ca6282b08b3f3c8c77582e51e650afe2fc85f3057e167c71086628b3f0a2c2f992e92ef60b1e1178d7885171a2c342936505150ace34586851b8a1bc214dc59d0b360d42145c29b0de104de1638f25051604dc18b85550ab233fc09b8387058e0acc7b485f90c02154c2aa829b05420aec23c85ce8ac30c8474f428b8b3e04dc1c385550ab20a2c1089371168d0a2e1638137070e1a2c2fc86010be61a14150829b0de2198c1454137a3de04dc36785610ba60da4163868b0d0a1bc42aa8c9b0aa6324c653860f0d46322441288310e4e31bc290870c904b1664630950d18f9174e3458685058e1bc437984271302154c30085f30aaa1c4c1db8147104a1e8c2e948258bf217cc33380db2959158636781370bf218042f985610516198c3338d790f4708d413945618aaa04dc64d8553192632942ce8d451e820e7409b8ca50d9e17e42f986472432199c6bc82130f460da42a98c930d3a155464d859d12f625fc1638f131e4a3b6c7b180c7026247bc653860f261e21ec4148561081648723d1c3690aaa04dc64d86c10aa6324c34e859d09d61b6c4328727261e47bc65346cf826e167e163859f058611e22cfc2c30517155464d8553192637ec6524137826e0a2c1cd8f4088f31a2c2a985550d0a37ac37843818aaa1564115820c82c305840258380872f388c76443818bf218041cb92b702c31a4c0b0428b85160e541598380812b00e42ac8557012a03bc01543818bf21804150829b1e7d0ace163868b0be61a142cc92e90de20e02145c7a317161e8c09b837f16720b2c53b837716b647bc5d185531726) (ReplayFast.packedGroup 6 0xf242ff86910be61194a2b851a80bb05cc349868500b2154c02e8263061e0d9401b855507523a84ac882c308f2173c14d8e6d017e3d5a1cbc4270de2140a02ec17300b21a44349839700ba144c07d417386ca1a4c34281732ac253e402c836504c6066c1cb417386ca01640b9805d09ab0eac1cbce811cc202fc7854173aade0d9402c80b70c02007c1d383ab10d1017601b85590aae318202cce5500b2030c05c8e6101ea066c763405982e613544bd8e55017203d400283c90aa615541f0839700b20e041d58e991cb63b5476c8ec526f23b4419084dd1d9a377476781a32ade491457b4059872e395405c80f500b20a4c1d58e5a80b30e5c0b983e109aa25ec07a805900ba016c002856107563b5476293791da20eec26e83f32c2e1f4c00795b08ac30e5c07a83ab1d310e5e0b983e109aa25ec72a80b901ea1a2c2aa86850dea0e041cb87370ac23a9c7558e9f1d3a197a39bc68b0d0a1bd476485551daa3b649bc865f8db2325a2b0c3810d160f8434286f512f61554aa28c9718f250d426e819b1ccd0e5e1c083970ac23ab418d8f028ac30e041d1856082e705cc72a44d59caa03147ac8e55018602e41b284d50336398226ac3651caa02e44bd83ab0cbe0f841c08e9d09aa1de47368e670af6397a26ac3810d26154c01d803909aa1e0439b91cf12520ea473c47818d26135401c803b1e02549c791831b1219197e1f084230d26154c2aa83810756197c3bc803b007228a426a8967125a549c00283c90abe3bdc78d831b1d351de6023814708464b1c73294788cbf00142a985551cb239b472f8e63063625a464589670abe4b1c1188e5c86cb03d476d4173818a3d6207ac05d000a030405d817301ea55d471b83e10526394c721897b1c960eec2bd83651c76069471e80e70cbe1de41f9948d2a951de64bd8e4b09ba393c21194b88cbf03d406083651c760174aba80bb1c6e05cc1498e4307c2394c4bd8e4b0af6197c00283bb008e02dc34985550d0a38e43bc84dd1c9e108c958870d1c8a0c3c72082e906362ec23bcd61510a5197e00285530aaa00ec514855f1c810d9607a80c1017606ac71b40f582e6032432f8f0704ce011c1498f2b1df603d43bc81ab06c91de61318ee913da560c74343658192197c75281731e0e0a4c77d82671e5618043498eb906ca059c0d789811e751dce1a78a9281eb032432f817304c63ba478382931df6011c01b808d24c6037c13380590ee61de43a780f51d4a52543c0831b1e760e7c78f40f59e5600dc07a8b072aee3a1c17581028f03016419094948cbf02ec73881a50cbd1cde00283c91dce15ec77b465f811a17fc348957b0a350f86212865e86a70eec1f741c38f02045a0b9c0c71e2503be0bd81691cfa27b4758409588061cd202fc4070e6900167a296591e8a154c2ab9603012a001402f8f5f04364d9477e405f800a02541f0800501de086c0e180951e8a0d4c9c881730e6e3bec29e805e8e6f4d9404a45a1a3ca561a02fc05f00b64d9473d8e4325be553c16e960a81df070c002805f00b602547a28353272205ccab58e9101de553c16e82fd1e6605e42d096091ca5168604a800507c303bc13193651e1d070e00280952ade03be9b292de800b02547a2835327224e540b985530aae00147a880ef2ace0504727945b1d76574ca918ea681df00142d08f4901de05cc7a2835327223d440648f5f0aa6155cac08e8b006251dc3b783e108c2070c72740ef9e8a0d4c9c88173036654c2002cf4506a64e440b988cf000a3d1407785530aae1cdc1f08f4506a64e440b9853d026611844088e4c8e6f05cc002853d012a3d141a99391272a16846c381330656154c2ab95652ace05041f08d7f0e6e393421c84918e5e4b246ce40059e8a154c2ab8ea91e8a0d4c9c88173119e0d4c7a29391272a02542d080051b0e05cc099832b09221fbc39b8e550e5e4b246ce8cff1d0a5a8475b4cffa72233fc0a0945b1d8133fe7438e7508e2069472b47ef99fe3d12248c3531e8a4e449ca80950b42361c0b981330aa6155c01887330ede070cab38e54838705cc0bb81c2800b361c0b9813306563d149c8803d0aa6155ca9b83e100d601f423095750e6e1cbc03092c90fde12447a38e4d1b3a35fc75c8177013e58b40028e6909ba375c7524d9d82ca57b239bc031006600bc39b8e389b0f4d9477c48cf816e3c1caba808d2bfd16866c38f4481df3d142a980f702e63d141a993911eae0324ab58133272a3d3402285a11ca600bc07792dc8b433d1467f8352812b3d141a985530aae168404a88cf2ace394a467cf4506a6168404a868b0d0a1bd40b993910aa6155c1f084611c9e393472286d90a7a0b622d0c6010be615542ac85a1044a089c110821b1e0a3b8477882612455168610985550ab23c8c10c820d1e0102562d081731e4e3d141a99391272a02540778173018200bc7a2855301ee586c7a640ef82e63d140bb81651d2203bc75f409582e63d1404a88cf02ee059473f80ef1d65233e7a28353272202542d08173018200bc79393951b0e586c78e40958b4205cc060802f0d161a1437a8f271e8a154c2ab88cf1b3a3a2ca9b83e101ee01f421c8f4928b651dc75d873d02ca02526cec6d905b135fe743945b1d71233e2d08173018200bc34586850dea3c9c7a2835327224e540bb8d871afe1b6446792dc9aff)) (q (ReplayFast.packedGroup 6 0x1e2c38347ab8d4a5e9a3c5c0370076092c1bb95188e0f478415880870f1623ac47788e70fb621cc8e187068f170ac43c58989148a251c35287aa8f170ac4305838d089e0dbc45588b1056218b4352852b271a226a227c38d089d1c1e42388e08e0b0da4138443d86ee09c221dc525091246d2158c8db105a00dc01d82b106d22142158c43d0e0e1c1431d843b0562184c9b486cb12a91c1e353891e8e0b10ec158808711be1a9c30d8613006e00ec42482c3262e239c13a82cd047a2244298978a887710f438242b1887a0ac446d89af08761c160438037007623bc1c68849131110ee30d8087007600f4382860f11de27842b9878b0b32279c9378889249210ec4aa4705923e00dc01d86a7107e228c44287270e0a1c1c28e83692d5e50a241fc7010d7e20fa476c63f1591236e21e89e89173092cabe483f8c36018c4f542b1856220b61bf84b4889f08fc22744b5806e00ec42842b1807200ec1bf896b06120d14158443d887a20b425a883e9147021ca0b92530c7223b241fc087006e00ec470896f0c761afc41f9253071a21244a3483f92de00dc01e888511161c9c39587db129a1864218818b0b222574a698468905b25ac21ec087087a23f441f835101d249cc4cf888710221e64498882d119120d61b48834907f021c21e88fd24e6221439387db14564e2429788c8887b021c21e84b511fe03a4473803700762122408c039007600541ba91ec8f1700ec01e9426887b12d421e45518c36018a21ec43d24e6221439387db11161cac01b803d0562245449a84310c3211a4a14818b0b2211ec28e853e887b49cc44291d3071e1b2c9fa843d096b186c3808062887b00dc01d843d1092268a21ec887102a1a941978c548563005401c803700760ac4074837f23da21444cf42b1806e00ec1a8837f10a1091694181cda4a25e22043c8111302021c290852f1171021e4c0824511b62044352978910e6470c04382b102020734423889a856324b41bf83771022260435288db048a5e2443991c3010e2444423889b02022432122c245010e260497d8e1e848b00ec25a834500724bba043c0871022260401b803b048e4bec496837f1002181c3138245140e338446489b31262154425289b8848b2044496837f06d212d45d889810d4a236c37e884110f221cc8e18847121a258c4ac82cd094a5ad44a78966810f388c01b803b048e4bec49683771002267c31380871309073664b88a2810f236c408862d13021a9437e827d007200dc01e852b0c265e2443d88271f02412c749843d088220fc3278087039a091410e80c30f160ac2670c4b51c061ac46704a2b945626cc3588e209aff1b246bf4e23807200ec8124811992e388c40889a69c47388c40889749c47236c1c58e229c6f00549bd4e23930212d401c8037007600f41238811125a0adc5d88a3306fe235413a893b0202189c4db83cd072a40fa710c03b007a187c2bb494f929e5e5c4a6494f9302319c4a74e1f926204044644e0f8c5a19325d8c03b007a2ec2701c03b007a4e746704981930212d401d803d17622782514c16502c63e024cac6a3263d26064c0892d10220da498789f2930321cc8e188db12aa4bec4f48847145112d670188db096a325c4c480e912a912d664b84b506d224b225ac9811c061a6c01b803b096a091c97d82b7133e09d442086270c4221ec4c296d5132912d646d89811c061a6c35f86fd006e00ec074824725f624b415b896b06fe09d4420890d0c4221ec43c82cd12c620a425a4e039302236c4f586a525f624b464b835106d2268c42088732386211c4b74de1a3862e324c0c811130128a664b8988930327cc52a8a29277a2604038806f069624ec01c92f52065377601b803d1f7e46a422091b69baf47348ed8b8c9aff18e4a884cff8a964b4a670d2fb1455325e1bb892c9917182c385497d8c16387a408c3831021236e4be88da97631ac49ce497d92fa27e4123893f020200e401b803b007a0adc82582750c42189c5d88a3692fb25f4630c03900764be25d8c3cd137525f64be8968960f3de480c8165202129ee1f69242945325d407f89a693db265446789a6930325d449d832f14a925f64be8a5913f24ef449f832f00e201bc1a5839104a2236c6c68377007200dc7bb8363206206440be901692d325f44fc8a5901fe26aa496c2b72d59233e35a946e9023091c312957c8f231e440e047ef805e00fcaac47d3a94a5154ada47818c9210449964779a47e4f9c1044737817e588a357d425002a517226ac1252aa1129e96781b885374a9c592417395562ac434c868509aa129c4cb817315721abc3588abb155a2acc9ac829b0a4253dc5548ab710fa10c431f85bd159218643958605238a14fc23d866504b611a20b9c4d5157a005453d86990d7e2e34443881502e61b7a253cab1157a005453d88a1114a1a64363873715722e34443888511162054393872b0dbe1b6c19b859d0b4a2acc35a8abb155a14846709359289214fc06482e7094d1cde55e8ab10d5e1ac455d8aad15664a5432fd25129ed13565588abd0c72135455c86af0d622aec5568ab329ee21cc8e187190ac31b2c54944d58b222ab21b2c2e920750a6e29093c482e70cbc549405d8636579a02cc05906ca1a442ff963480b347bc02e8b9900b101761b2805902e60a6c02e84d5006e3a8214dc0b7000a) (q (ReplayFast.packedGroup 6 0x24163548c4e896f1bec25b48ff8df6504247ec5fb290123de014926c91df1a84b3148eb802a5342473c2cd2f65238634e94ca91bf1afcb3b48db8d42599246ac0352b99233e2909382919b1834b6148c98026109c11c92c682070384081409581920252460c4410d650d5639391d3059a52fc2f083549043208498e48b98d5a5072458c529118d228e09981310dbd226e9f69251156922460e587d2911f05b4ac4465d8502085c923430f802a0c3a01cc61911da4c1c2aa930129fa00e40ea92290cb917062e0924090af004c900484f80262f1241fc40705c11246017849087df02ec784400d8e8a1f44057800d07dd20d6304860b192120b609682e906710f4e1dd840107a5208e01780c50e612046119830114d6523a3dbc409006a0324098872e8f2f050caf84795815209a4049478b8d361a9c93f4705a31e3fec23891928d6703046ce46af881210448d0469982861aba33ec6090d8613cc9b746718c5e209c3f3847f0f2d19b6215862f08e515de2bb8e130a4e2ca22bbc5250a622c2a28ac2b727ce0a7c91e963a89b340f40bb8faa89a3034405a443d88160f3a1b2c1792b110b86019940e856304a408c41f7891211fc66041d189b219c426840f98c4a09c413b81d103ed021e00980dd23fe4ac437840738c2a1714b24407180260124972406f81f2009c1fb406d8632561a01ed1931f5a11048c640398c3218fc24a85bf0cc1004e01c82e11022004a01dcfc3204e0a1c815403998c2004a01bc6a706da1452009c2b106ca00e4009808700de01b40388073120e296c52889d30c621bec353860b144a127c2418037137610ac98f887b104e4c8c3278577087a29644d58bb1047e1cb451d40378072004c52d860b010e241c3188037007600f4231851d2f1221ec413864f0556189c3824577802600ec01e85990b525b4c51b443d855600dc01d843c8aa30e24b3044b58b325b4a1b2c365007215421b2c4b506ee0b8600989688563004c49f40638202148c27b90508073018c009877b14b22894037803900e627e428684f71b1a414a031c0130ef629644678a3700da01c403985eb29b217642508a51137616a46ee402d83fa1fb2009c0130ef60ac4016893507061894abe824b1346018c1b588cc80c70b84009877b05620e0c312957d0496268c1c688cf145a018c1a886090bfa08f4b5682ab005a24d431d884910ae1af436387b7277e28f2158c01305620de431288b88563004c016836505620aac41143658d7e018c170899f126221241b588c88563004c46786bf005a0b84158838306ca27b4494884906d623021b2c07100c601cc00988cf0dae176435f82e10c7600e434e86090b5223c432694f1071a213c48887cd06ca158a016d33500270b8415880390076004c4088975134e08fc0748699106a2952009c2b112760ac40098a550d42018c52582e1007600f44588a330c42236c2b94013802600e401d802d0aee4092016c2b100c62ec451986ab14961824016801305c218ec01b803b12ea1b2c93988491112269c414882706ee1e2c2b3864f1f3211044db45778aee004c17082b100760b9c448839f12ea0e3c8894577805a004c01d910a805b004c15882e10c760aacb56836906ee23544d3838d047e0b34424867d0cda1e5444d82f480270ac40318a4b111e0b8431d8039005a00f400982ab055a0abcb56836906ee0dfc46a89a712760e3411f882d29f60b34424867d14aa19b43ca8bb1146627cc08097b3209641241e5839d20364082009c57705c218ec15880390076004c49d8811068a25d44d38309047e0da4a7d40138aee0ac40318a4b05c2021c0098071176228cc30486b3047a08fc4d383772afa08244ba85f124e6222492488272cbe383c51f85992d311ace1588063149615dc5d88a330c1200e401e883f0d66212c707855f20960bac174917b074a45a241fc2b100c6292c2bb8bb114661824170863b007200ec01e902f2d5a13bc17583770c9a269c425838d0cf915de158857714a91a6641f82e08aef0ac40318a4b05c215dc51988a311e115de03182b114960b8401d803d0c424e7c2bb857312761a6446dc5992cc625d2458c6a1056259944ba48ab8c4e11a2359c2b105c21acc4ba48a3871e25d244dc10113e5224601c803b221e0bac8194849859a514241fc63b056220444ba94fb134d018e01b803b10a20ac41c1861b107e018c52a483f856200dc01d882d1092269a416c6bf06d20b841589451059a0dfc49d42e185c2021c158933512090b861588087120a237c17088fd0c2e20b441f8890905b021c46f8039113623bc416903c9137021c158838312090b8604382e111dd20fe043836906d655f412588e690470e0cb5642e1810e237c04382b1120a233c47b86090c5a191c3558039006e00ec0388073070609c4155877b11fe176417086bf0b5253c41b2c2e506c90b8604382b1120a233c47b86090c8e1aac2a586fd007200ec01e807100e623fc2ec86bf0b52532c2b19023222a208c25e82e0905b0404448470786da113a382d6d708d10ac6416870711460ac4043870511de239c470838b2f4e2242382c82d0562182c3828947089e0dbc44d47058e0e228c158862d006e00ec1c7883f2b520aac38248a38d321a943518e2113c120fe38382b10c1618b401b803d24e60e3c444979b104e1474b48864e905b) (ReplayFast.packedGroup 6 0x89410b91269c2f380c88e821b227d380e10c82270446447a6f2c1cf052137760dc92d1015936dea3e83d285370a6c55d4d9d844e5b926c6c6b7084e4d9a6afc22b0411355e10f83192b4e1e943d387550eea561408b4d4babc60ce267fd3c1005517be3d8817d0bdd33c61a884890906346a583c16d02e23dd23d8c7b1160d002e141800a888733c42218fbd087e3ec2221c4410886469a678d1a51f7211148da4ce19fde11c48a74c9781d22c8a63ac1f515cd3186476899698bf066c28a4c5b8d922a6a62ac52115591f663ec802a989f44040c48f96978b44040b790208adf1ac42b744478c1a209c3ee844722c6192a5d8c14501b6213a417cd8523860b3c1c5882e97234f249394013808e004a280c0e7081e3bcc2c8850096e311c4adf874707e11616026841b1dd507ce22d80d7083a04fcaf795730102008c0f9952c8ad7035c20e95f28843073c2c2804b084215ac9f0843316e12b260a3850494d722e49b093ba912b1a7c44a479b859a04043cd878e94b7148c55a93db28352966276849d156929563c287fd117129460eb820c94970e245534a4780fe1282522c6cb0d8e1b2463a4a438a7a431a51fd0e122da14f48b54a3d871a52c2117c04b045e020251dd5070fe90f8e8bd83e3230528de244847d15b528ce5828ac508fe2b5a518c34516620c2434c93cc945f0e3c53141f783ee4ffc67741f783ee32bc2418ca8945b42d48638649219928ae5158a2d07da31c41c58dda945b316c1c58d7c945732041c58e06944b289467a8c8907122e2a512ca25169e0e3c61f4a25871a0e2c59e4a1f80fe01ec2824a1d8abe1034a194a1b90ae0ed250bc6a706da1eea503c36b109127e60e281c713cd278619787cc90eb10d44f045458a8a21d438547cd8d3e31522b1c69d0f9a20542b186dd03b60cac18549f3865e1b1436f49ed86f227b24f8d2db10d927b63448cc2939f0de490249c58a3e33b24dac07d2745269611a823b061d00de1c48036839b073455a499d859a33fa4c9d443183a1ab46db498d85fe42521e0c42107820f7a4c1c247091924e6060816509a9249e071909c924b0c2c16a82088cbb1974ae0492381c2562212ec0d704ba24760499624922700bc0618734921f04a420284dd09f91406094850125c60ac21aac36d06a9234e06486df0db6228c9c7478181ce054a0e1c2250f01002e10b92470e8602b4004800b0385231618c811c917f105cb1b48b7826a56ca44ac4f71a9520ae0e381c50101159606e89dd2692127a217c42f078d0bd61bb88c50ef60da401980310aca0dfc45b88951142243c353882b26a221e43cc8a1705e920ae462802f0c1e182c4c9882b13392256462877b06fe22dc1b488bf112a1a9cb7a86aa917f23143bd837f116e00cc01888bf11a6242e3538a1a9057508441985c508b220aa469c6fb0a9a00c44928923123a1b3435284a52d7e506a45fc2cd059e242a45bca1f11a6269449c8a0d059a1bfc2a686cd13e222a645c86ad14391846305941f156915961bf877b1152184429a85648d571a9c4e24611943e24944c68913116d1596462877b115218441b48927117e15943558a071491249e462802f006620ac493826b2235249e0178033006a3e6c2b58fae9057188435891e9105615c2308c369118a00bc30888bf106601cc2e2882ba41209ac7cf8fbb246e15ec7d946118c221aac41587cd0fbe21e44f98963139d22fe45f892713251aae4f686110d5624e2493ca31124e244e35387772de62712454c033006226d4454891313f2260a50ec4a52d7d285e16589448acb1594a718449805e00d422449ed806600d430789ec940f4b9c4b14a038b8a1f1a2b2c6090ac9112e01780350856183423f844a93fb5434927931893cb0aac92e495d871e25724e2c03300620db4bbf4565806600d42cd8564918b285c46289c50a4627924e2ca0313ca27145218035006213b40e88e6f0fe9112624484488d5700cc01a86ab0acd27e635382cd143527ce01780352d4d27b6351856693d714ccbb8415181ce054225dc0e5097604124f4c20f042201fc01483f68027004c6784161802605824f3c013172127860098a468d6f004c35b456f802615ba4e9c0132e8d26ee0098de484a7004c12949b9802658e24dbc013256126ce00991fe935f004c4fe49ab802628ba4d3c0132a1121c600988709347004c988499f80264a42422c0131089262600991be930b004c954498180264aba4bac013238110ce009843292df004c910496b8026488a4b4c013242500ae009802a8103004c040495d83fa25724b3d4ef071e0e3462249638d46475a4aec7ed249e28e24acc20f275208bc37b49559aae21024a7c6390d921c648ed8b52929b566c38949478026108c950493f824e045a04ac04501291976190865c89ab039c26a4037859a00da272c60909c903ae34e80ea8b0301442c0493b8c36385a47fc6a311fd22e629188b8907f011441f466d88fe19b239bc03f0e6d24d63538e8292631a9c50e492d8a42317a168c38905a1239e35688e691bf1a7446f41038246040a447c0e3111d0d4e200835280df10640374929842a589a48fc0bb2b39245605c91fa922318646af490d802a4e4a185c01506150c4600a8310861b005418646bb802a1aea2b4c0150ad10bee34286870d060bea483c2c306ee59e22f4c0150bd1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2233fc5210cfd403e31c83bc9f773eec8194fcb8c1253c23a0d62d0e8224527cacfcb1f2a120c68e500b863240ca7f0c0bb09a93f663059611191528de2a985550c8e28dc6a24fcb89123e527e3d04705020a147f54b7188062dc27e1cae115ba2aac0748a969f830eec20083f29f7f100c9434fbb82ee3e9a793cf27205d3ede878835321ed04660608118801b214c006875a9c0708841138e030626441a7d9c1250371046609280e7094e04627d8c0e72a951ee67098cf3182a1ee47024faf95ca014416c4fad8d3649724aac62d12a93d1e3458f46867f183c19f48c5824a23127cfc60b264520b610f882c842b0854a2944678246119a7bfc0d31efd046e091811a9ce7088c739430986fe0c224dec61713793e6e3468698810f108c043432d8d4e0cb2400c2471001001e01980069f33050c87c4491818212420e1c0cb03853e566be847f1a813e4e1bf94249f1f2ab4558852115753d167a291949f1706a41da4f898d9629e2150c22f0541160616c85811a1132960cf83b493d3452c83b8319228121762c389e88adb15b442e400ba1b63f9c05e800a8f0302243c048d986320c5c83948258a762092284c4270dca1422152c2a504a5228646c889901d222825d0c967174234441c48ca49743259c5d04e099c122372707d25524b2383a7c0c5f10bee0a8275bcb090c163e02747c3191d1d0b5616a830a935f26bc76c41859d6e061480e4f878d92212275bceb702ee05ec7db4f83a976193a7c0cb0b14da2c24558870715093dbe0af867b021d05ae7e38f6f02d63f6267bccf722023ef40b290ca9eff5534a4f4f6b868a0eda7aecf5d1ed640827aec17b1eb93df6679836b18293de605f80cb1fdd3dde060809e9eab030c062915089b313648724a29a60628a47aa90149b5b38546d64f7582fa05e47c04f6d834e0eca7b5c18120793d760c390e49eb302ec0608f709e8f1a144f186f09cf339e41d84f2782ee3e92005d0db1fce3c34835800b21a93a1e20f88571e4e39e613383b4812b025496e8e791d0d3c36870906b063643525e2cf59178a41540b490149e0f058c0bc90c09def189c12f86049dd7048c096907e9dd33d1c8ab4a2d9dd628b477b81631e0d268e34286930d22268a077cec701de3c32766cbc51dd23b327accbc502c605ec8654bc5978a42827abc16b02da3eaa7aac1771f19192684d90770c92425a7a3d1210af6453a7a2c64923393cfe190831b22cd3cee8479075062e41fa799c2632da53cae1a2830a9e4f0ecc1d880d5136d3c868808ecda312059c8654ebf9d9a3afc8714e93a05e415c324904e84df02f47494093815209bc0494f1fa36a455432491ba9e3b455481784c922993c6e27791569e1f108c2504f0ba512054a784c6470aaa154c6de8d6c993b17ec28d47b1993a1ec2783d02f0c92415a77ed0fd209e058c8634efb9de6436a3d8c7b122013bde5168eeb02c6413a779d02f02c642d2775d21121b53ba60bd818102d2404273dc1271cf53b3eb2c84649d9b3b347678fa902ca42fa766c16703023b32752cea51f8d11962f985ff08c93b9e2f985ff08d933fea8e815f19fd095e12b802a9d2f26e41864e7b8636002a72ec0411cb939e604a8e9725b92c1e022804120c9217673c8e7b220e088489f47b190ba404c0b28f7e8bdf17bc3d88b071f0e403a770d2451c7e4c2471c81631c793b3e0bf81691f113b360be8f8a9d7f3e540b8909e9d7b3e0c0bb900a9d772a14584836d15613ae65928ab906da2a320c2cf93030a43ea75bcf7d02fe4132759c2271d6304c491c42798be6180413c4eab84b609a43024ea9898202a260fc5f527592afe2f8976483133aa455f8c1f1eea062480f4ea99d5205f40bc81811efd3aa6b52817b02fe3de260fc187183e3e5255fcf8f183e406251bc6471d5128ce3238a33146e120c55f4ea9aab6547a753c41907f511ae313846a9d4b05dc0bd8f6e9d4341e48ac83212245254e4af848312a509b613696289d3b17d4b6b4e9b82564a1a74bc40d080e467a749ce5f246a5242748c60b2a061a9c4204e8f82624a1273ad60128c239d2743d1ab0802468a72ec0451cb93a0e0228041212139e673d8e789d0308cc1a54e7f9cfe4584845831b226939fe73f907b062e41c273fc31906424492357c31909a906560448194812b03240dd876f0ee21ccc04a86ae9cfb0494bb481b89cf7089410e82230ada443273cc56d1ce539d62ac869680bb039c02e456d8ada380a739c21f044e4422403c62b100d39c6025822b010139be7898696918342d47d288c1229939b60258080861307c41a083089cd739ac8db8407235939ae2088403236139a61188237061139967328e69018a02fc7b54e699f2602e47f04e658182032405d8f6c9cc7011c06680808ca7466c29d91948ca3194c2ed86509cc314ec8a8433fa61e1a8ca1e4109844604b4084833e9cbf04ac0dc4e5b8096396a32ec1250cb9397601f8fca8237038408d4e5b937200ac0e78310832b02bc39f819480bf011402f4e5985020a147e04e57801e1b3a729c6211c9f1ac48f44e4ba5d20aec2d94e458256058cafb94909c87214ca0c94629c8300d49a74e3b89ba2812711c1472be138861d5826306151d1e2f985ff08d10d4e23895bf0e8e0d4a70fc0c50e4a1ccc39f873d2bc211f404f4e1785224352701ce031c2e) (ReplayFast.packedGroup 6 0xcfc08f85191442189c235846d083a145c38181891f5e0d142bb470384e20c042bbc1a70759125e19f814b023e3d0caa08a210a320624313846b15e611b420e86c921e22a145108c4f1f1e0b3424b85178586275a24bc627157e09dca3f823d14da40441ad433fa1e20cfa249c5771a810cfe24981a50a2e1464047814b023e3d0c51080a70342069c24b970f0a2a16045128345075a0aac1318eab1d462cc418586450b3227742dd90170e3e26e42c188f7111223e41e488270e061ecc19f47038e0606043268b049333477c2c04493a1e2124a33fce0b1c0a095c2cd8dfc8927069408f8f432a82288462781a71932124c22d935b2ed614544cc867f0a5e3ada4cccb0919e630546bd8b8902020e344cc4c999b5e36642bf8bf51aba1a9c6bf4c4f989e3aec2978f7c9443288469f973f1b5d23e6875906321ce23e426e8d688927124c25f84c32069114635382cd08a1313e6d78cd106da2fd25efc4ed15f526d64da8aec930b04a44c249b589e62b8a4c2c13520bd23f64da90d91fc6437c8338e7b21a5213e098812520f91b7605d82e7146909be0748a6082af0e348e3411f82ae09bc08f8ecd190a19567f6851b0d0e1a34a2e856580fa01d424f411f990a055c1378fed0a361a3425885650932189c4c2865509320e7c06e82b711fa55a408f81b08cab17f424c8627076609cc55f839528be035ca438645242e10942ca45659fda146c346868712ea126431389850aca52dc21289dd290e2afa2b2c62908f60edc1d882ab01ba0adc4ee8565070e485c322884f192e16540fc86dc82af055c3bd8fcf04de321490294710ca9213e8838b228fb301f41a5415782ae321235dcc4f02fa06047de4157a1e23f3c0ab8c992d4216267ae910102f241520abc1a702ae069428a415784de3f3c0d3815706923fb423d814b0932189ca8b83b310ae213c155841d1ca611b412d86050c52191436986ef20f62f7c818415784de3f3c0d38fed2a2e0ecc28b9217046e0adc0ad81570932275c4ee862700fa107423687d904b6098c79994690c0a076435d86970b12191283dd07b2335441e5708b1515fe19f459346b98d720d4236ed30511121e24413864f0bc2182414486dca137306457d508b8d921b2c54d503195422adc1c58b229fdb10c424c4fcf834e0ec2751c01521361bd49a293e08acb159424c4bf79d462f341b78c3497bf05cc5ef8ae115e22ca44be8afe97bf2f7c44488270c9e1784430883497bf211c55a8a9a96db14a42918b76967f14a42918dc6948f4eac5458b2106da2ada522ca450e3126d64da80c701763fb24dad0d9017a3f8a4c9cdcf09da37d24a7c12720cd244648884f709da2df2488cb7509e62db243ac6a50d461a9c5fb4655936a504c523834a84df43c41378c84892f0b0c1d68619270a51cc1a189bb12220202199cbdf18122ff44a78bee84df09bc2188619092e125459f91e30caa0ccc42b94888cab1904129433384de10c459f91e3095e12c4346869509461a1c30c97710586307c4c2845b014a18fc32a963b2d9e00ac1d983b7291e07ac1c38ecd0666111443a89929aab4f3434791de988f0b0c7b5426fa1222cfc137810d003e311c60f426f967e5dc48458ecd183e576c2b582c322aa41548659737200e09bc8804c1f8c360b0c60f8abf1309311e9519002967f069cbb54993ad0229a45408aad06da212243ac5212e6d0cce2708b3f252e43a437e88870666264c68792d510b50cce94b903110b64b5466d8b59188e265c1998cfc85470c2c598869510ea146a103c20705451236116848c89c3138471a4c539972314c6aa4b9395763f3c5924b8f8d364ff259fc71d28121b246f846dd97262cfc5a880e9171d1a7634e86dca1f729d4a5a8b58994f27cc65350f99ece3d8c29c8edaa1e71b243658c70a1e305744ba499d8dfe267286acc0b18422fc45f08d0117fd433628f84f71bad429e96c853e8afb15f46d2909f89e613b46e650758a4e34d264cd075231132166428c9883db07b4039509d960214c469c4b6f8afe2dba84dd6db0615425e4f386eea12301f4a004a1d84422872124c2490055422e766892d15de1494560507ba33214e48774c85990a43fc29b90fc83d707ac25941958176065283cc1db00e541d68c3853921c941ce16c80511a1215fc6688b6f1b5d3f167e28cf28d731ae46e44445888a2c9a838c0e901fe3722834c5f50bf6199a81fd03f0a421494693503f9aa2147c6e3502997464b2c6894c97992e0d427f2d39717193f4e30c82470c8209d422e96869d7b3af48344c97956e325c5504ea59d4a3f927e7d2a716510a86161839501660e541504fc5a07e384a72ccb0b153a03a455842839aa611f46c8428185060a041428fce85073f4c14190a69c9b396481482831f8911162228af084af321c7028b91171103ee07d825504ae0d9a222cabd01fe2a9a21fc005088a10fc7264b6f889e2dba832d5a118290a8612396c10c820a8219fccf3067e33aa826c42708461992825c1432e41411e21384230cd13d36002840d08023d3281fc0e9190d40ee6858c2d10922e6a818c6a10d3e2ff2815cdf9079a34ea813c2cf190527d694f89f4a04714a49dd501d879220ca80cc6a717e902ce32080b327cd114e2298666a02f33cc5c483d9190d404eb8d8cae9a07340c22c8832a0234754bac47b98f72)) (q (ReplayFast.packedGroup 6 0x6120c4c77b1b5a575c70a8b1f0312189c2608e872e0907063148b7a8313052c510945703123dec7528ebd1cca06141b4837f17ce2f540fb8547059a0e2c1c6935110e636141ad8243015a1d0c39f87590ed6561c80f812503811a0e1b483c1068a0eb224bcfab092e4622324d75923aa055a314cb8b16ca4e2c42645f58dd20ed22f7caf316161b2456b9319110e201492183e511da0fb458145899eba16248c445c38ef60da47b583c0896f129425b433f867e258c9a88c0c8b675bbc2f74493a8be44421b1cc8b10e6470c1b18ddb19ea32244418db086c74954b2386c918e10ace2118504854b2c2c5368a9d07b22ac201ec503007a1bb40a381c707420eac1a386b7054a411c33488ed10ae004c15942a5828e071c01e8347068a0eac3bd83a1074e1bac37686e915922c7c04b819b03220a941b1836119fe180c24942a588460f048ba82a5144a3c2478f8d8d053e29449b6403d833a00f22b6c0bd1cf5145e34786f089271a5482043979c1a2c146ea8e0b1aee33bc6d5931924a2350a159c04b053e23d20e1c6870d1a1bc201ec16b0079024e2d9928080bb42f48ac908122e60174895403d8a06024c3bd8ac91c46106421385c3007a1bc4344801519860f045129174807b1dec04b83af0336065c3478cc305862894369868b0d1e1dec1d781c30c8a0f045988e2127c214442188705007a34620e1c6d322ea457c844917f063228ac61f4093812605ae2118ac88127140c0cd81970752071c04983970b665dec14f82b310de190c7538e5d02d6147417a86290322274c287851104fa0da42758ac91c460ffc2138e4f0a2e1a643788493002a0c4c0e18e7311f2443410e913e8a2f0ea40cd80930b66388c56484271c9e0ffc50f8197038e0e5cbbd829f056621bc3218ea71cba05ac28e82f50c5206444e9827d06d213ac341868f2d16482410680252b4a0dfc2b681c383860a967068dd51c1636ac641842d19dd070e28b8e930c92048c15281c28a2f376c6be8db11c0e37fc2528806854b192452282a5110e0e2c18e8cf319be265cb758cd08387452c8ca81c323390e5e049816b0a060ea40cd85b30ef614d42188e2327c5024e0498502854b3a4c3248eeb2b0e1d743ad87ad0e6a3de48b5882d222d024e0c889d3038e05ac28785111f2614741d481970a2e0e5c049846307520da42498a25054a3d148a540938d161b4c3228ef70125145e33485bd11ea27e2249c6f115922c7c344904101f5118e2138ac8872f274c29a8e2311550a966ea8e0b19de320c4418daa82d705ac1d4819b053e012c2d98191054a118c2fd839688c70a7c02585b3193a0a920b5c9bb02d61e5c1d4836903224a4c34c8f9b0d1e146c2fa84290c0641a41b385030d061c4435e846312be1b947278493144a5c3c92988890a2e42743518955160a14c469d495f8dca19a423186e51e3e38345c28d3b19060e3c01e416b93760ea44e9819103362b2404b8419084e411c78f8d77160a05ac5c248f5943227fc4af8a271382257447a49d38ef6140a4ddc19101a64a4c4d39635072f1a341cb49a78bea17ec218969e872f58d43438397159105ae382816b050a3e8a4bacd5b09ee35c248fc0b92555243e7ac80b91fcd23e61128e028e8f00141e4874691ef269c28d480f901e13dca42480faea6372a3c8cd6309e6356a262c4c50f211ece66c84f3199d1e4668f84f71a651c0e52190a08cab3e5c29e8fb88bd32afcb4445478c164f6226bc0e32c625b32262c4f309da34a2259cbfd09da30221f7c319127d0cee05385590aae26ec94942c1849632ca0f5cf430a5e2dbc66840a7a1e2029a08fc5a90bd1029e08f8155014d06c6b87871882ab1dec2c0412f885a2a72053c33b12ea04bc0d5811f014e0cec4ba812f035e05541e090bf230a438c8439171026655545128fa904fa0adcaed9147086252740638791042e44c20aac11f014e0cec4ba812f035e4f4cab48a251d7e151a097c11f014e0cec0aa81ad036242541e08ecd207242fc8c290e31fee45c45858ab1025e0e341f741b1823e548c28a8ecd144a151a0aac33b03620e541c380a7023e07ac85f918521c63cbc79890871fee04cc05d81c101ce02243b5873f0eaa1d84a1c891f022e56dcaa581551b460b3c8be86d109b61ed494f935b10b622348bc84c5147236c20f5c387023e0f0400a85471d9a3afc07e865506de337c67a8c3f169e330451c895d110e265c3fc81eb01e21b4c2c041eb83d6146c8f18703086e0b020f5c6950d1a12bc0f584b319a200ac0fa86a509ae029480947038a3617d4301843513a519566ec8e131af63f146438b8912ba0b649ea8e048a8f2c245858af315ae2a7472c8a6d12ba0b6458183450a8e0a8c58281f50c16195219dc1a5034243c408f80a7034e1454512919721da42347fd9171017604cc1e081c105ba1dbc3d4880f121e463c28c85810dae5dac1a283ad22ca3a8c19d831b10ba44da32acb0916162a7458086cb0d464f721e0cebb1efa0d2675d836f06e22f0219fc60f2e31029e19f8975023e3d0c510858123c61a1c34a868d096212bc0538349068a07ac9ef91df296e00ac1e08655014a118a1a4cc4f2d8a3b345848ab115ca2a7458286a507165e4a053d1e30d1a1a1c60f80a729120d2484b451799e634fc5c494c91bf9125e0bf90e488d7396416c433f892e) (q (ReplayFast.packedGroup 6 0x97e1c9837906c21a24947416182c209443c640fda3c203f20aac60d0ce103f60aa80fc84af0aec47685bd0072392c45f866883170aec3f6950d03f216647c092e8830b27e450d40fd81fa00f40c28cf519be26446798cd1031614bc12b975f27dd061607e803d030a37647098a231b5e062c643838b059e095c3b486ad0d5230545018dfc84af0da41e08345058607ae12b8f6a830b06146ed836f01fa322416786d11a1236c47a184a5110623fc5128dff0383190415d95de830b03f40c2838704be1a0c0f58581072a070212fc185070e0dbc01e90f30b024f5412f8362830b03f401e81850592160419f93d50b010cfe15d8641068a1bdc1da819b2f3d0b261b7833f0592097c43c87bb1a8631921b1c7bb2e3e179219fd0f301fa0614320836f0b02097c98386d30f76012c6388c65175e350c2528879133a15bc63f425793f21bda0f5c25f06de07ac2f085db110215fa0f5c5e526d20b343198c0e830b0dbc07e90f3144a061483981c186de070459e87bb0d46280c5c141c186de113c6dc857e830b061416682cf175d0616a2885e50d4e2cca07ec03d030a07047098cf506de03f470383951c1a384c3058387171659840f58c171bfe32245c594c11b4503f61ca8e131c1a182c67a836f070e2e2cb308c1703d637fc2a382d90d3603f442041eba61e03f64398d8501f907060c28387038233bc66f8cf30c5a1b2492988850e4e12dcbc486a519a107060c281eb067e0f041ca8fc504ae070416c433f830a0e1c0f58e0b1bb21b2492a888523a60e545c48da3190d07ae1b78185072a07aa0fbc62d2a2106162c081f71bb633d4706833f1c0e32241678184867f07dc67a8e131bb600f41b185471bfe152c64482cf0da20cfa1b1c6d303ee38346ed803d06c64f446ff4363982e384c3058c890a960d8a0fbc4c103ee33bc66f8cf3132e2ad4444888524921c9c4988bc1187e0e5c67581ef0f8e2d3c2d9c59917210e5e8f88cc083ef0e5c26081f71c0a3764341862d0e32222492485b31bfa1ac42e18599190e0e2c09c8d7b26b60fb48c845c393fa35ea2d9d1f11af507de341862d0e322214393860b06de24c46a1844f2a2221340fb8bf4898300f40e08cef19be33cc55a88850e4e24c45e0854719d64e2425bc52f19a1070601e81c11c16320c1b787bb0d4e1a8c60885471bf1070687986fd007a18b438c8885096e151c0e08dd9190e37f4167854b1b5e12949fd41c1a1e618b438c88850e4e0dbc64581c10a6213022a3c0150da64df2260c36f110a1c9c98797971a7112de879862d0e32221439391d311121b4c1e084b7190e4b541c589db20ca5e5c3218d7b0ce234fa25bc9311a862fd20e0c60b089e07020c2ce131b623d0cb75887903090d8e3688e131b623d0c25b42578cfe5acc12b433f9b621bec35284a5276a350a0fbc1ef03ed0b2612f87bb18e22ebc640975718c907ae87981eb19de18a45c2425f8d4a40620fbc6a50d46369a0f5ca2503d60d8a0c4c63f0da900f601e850282b70e4c1bc91e681fb368c644403d8ef600f40ad84eb15ca17bc5848ae50d4a2c2c57986c9117a2c14316860b156a544444283690e4e36b43ed9789158a147476791e321e21a547cd8999078100f63bd81891bb6056c01e84eb03ee36c42528e130d4a3d0c37d825f01fa33d49fb8c17284a04046448e8d1476134a07ec4a50d4a03f4164425f894a384c3528e0d23a233d40c280fd90f21fe426980fd02023b341bf8c1683ef36c42528e130d4a3d0c37d850f1afa097c0fb82c923a233d2164c6a506de258c6ff80731406076c3cd8c1684bf129409b887910e61fe440284d30202305c00a8c890da2490c1f283ed1c0e1b4c9b586971bfe0b242a5873883ef38346d884a51e86384c8e88cf503ee0f2425286a50df6061443c87f909a6040460b939f1bfe32242a581d98da20b3c42d41898b661dec260861b007a056c70a81892526287c58f82c30a8e170c98090470dca43cc107850506fe1ba40a187b9110a1ec439389a704be09ac28d80730d2a12c425781d900560294510833e8e0b55dc7654547872a151a374d725144a494a372d04710ae0eda0c4c189098110b681e90e502c643020c4c5350c32147470a8b1f007a0b0c2e193010312411c8798387072a215cb9283b724a60dfc44287b90e4e258c6818dd11b4e33ac2168c7e8d071b243638dd2898313042d9c15b23a113062608627086236b401e85b30f2e050ca12810d08d20d141bf82d70616098c7b545b389821dec372839702b600f42758bc50a3a1a0c1a2837f0b663daa341c3c10d051b960d886e50d925e5c6cc8dd919be36e45bd46e583624a543648dd28d07221439388870ff2322c6ec8daf182a12944cd44c182b600f426046498df2436a314d02728a1130670a877b0a6a2f140a1810d003e02a467b42a58d1e1f520adc15b054a057455842a5854a056c5858af30d9222f40d3814b007a13043248a6d1c2a151e15d8188854b056c582815d02b62c2c57986c9034e052c01e8ae5161618b43bd8b090c161a94a888683056e0a92260c2cf153906161b7860b0e1d056e70a8b1f034206940d3803d0a2605740ad8519030a0b0c0c4c3b5208e215a0c2d5d71c2a13ac6d681891bb638346d88cf5094a06141e4877b03ef36c47098f430c160dbc3529363099d061675484c11f2a) (ReplayFast.packedGroup 6 0x37040ab83ed29ba1fb41ca84770bbe07e40558b430c9d12d625a803c8ae302ac23b4449956a222c3958889104e1f9c3ee86390a4e1124a7088cd0cda477443391cd081a011411280bd09ea1e4a25ac6d3156a221c3fc88b91112055c32181552f2e34aa228c03d0d9211446858571132e0fb425a457191da0f9425ac80319b5114601e8ab5110e1fe445c8cda851700f48f0802d006e1b2437e8ccb059a281c5b488f91b1e0aec32095df1b02152c4548d6483170e5414581ec806f0dc481188790ff222e443991c326321a9c65e87bb18ad00b601e802d1bea14a46ba91e119d22fdc0c58de90a9a11446f784b519d237d45fb8da5059a04dcb958b8118fa00dc6d1860f0f6a378c3cc8580896b1a9c09b8d371b6607b45c044518c6a0b342418e910b32166c6f186b11b4a24c443c879910f6209c3ee878f03b615c425a861f1a6d062e47a8d75126221e43cc87f910f6209c3ee862f09063a442948fd9059a369408088e70f1e076c25a8d3703b608943058a13142a1b5cbcb8f911702378c01b82af0b56157c91d84f903a1026e1ca818a805b478401e802d01361304716854d0fa9026e0168d97007a026c719432da6b64daa04dc483115500b68f08bf7007a1c3c016809a83db0b0c1ca8641255a5cd4b3895df0f6100b6294802d059a1304228832d1b860fb409b861b05865cac5bc860712c636eca1086b103da20cc2e288092856116463781fd2275181e31a83ed10f621cc3f392491b0a54343f689030b320a1cbd6866888a30b3435385290df613b425288b90f361fe43fe81db10f21da403989630d9a3862196cdc30f0a34b2016c529026e337445c87fb0ff2492443c877726a232ec30382c32e564c045ad8c49005a265a04dc70f007a47845fb86d701361bec4aa82cd065a1ca46e4854d0d9a22a2196c6a70a5218bc305848312fa4f147ec85451d2227dc4fd832d09e213d411281b71101026e01e870f23c22fdc35385290dae255404d9797065a13b44be84a511721e6c3fc81db10f23e444b18e1c865b0b3435385291b9227dc4fd8b790c5e182c24193c5006e08fc7ec854509e213d422882af0659026e24c809b12fa22e43748d52813714d435385291b9227dc4fd8d2d204618bc3058483278a10ac43d8fd91d223d4c27884f524d21f74413822501352556686897d19b9220613e8792865b4b14196470fa3c2333416686fb007a1c3c6c884c11b16153436688a91acd1c3e8f08ccd007a2204822438584960ddc38794232f0232ca0e9c39304960ddc38782c303a632cc1d781c5208e0d1c1c249078d921ab4080880314b60fb471348f9956a221c3fc88b91ac923d62608dee91573d0c6e789931107429c45c488190f21fe445c8d6690df14a42a747858f0a1742401c8b910063252426c6a113e521065df80ff1759202e35f869b0489201e30b84f32d2e5dec2cc847b13e21b8a3f1cdcd1a9e148c828457f8afe2d622f7c5230a4e2f421accf610691055e0ab835921f60dc41b78b2c86b32db4364835920762cdc5bb81010d5a296a1acc611166a29ac5b941578d9218ec38c8887110a222c3fc91d30e4e1cac2f787e306b24eac19f8bfd179612cc2a1816702f2055c339941a867f4fb419f45ef8a4614a45fe8a0719b50d66364863b0e32222c39588870ff21f8c2f78bfd179612cc252835928a2150c33996d88bdf1b2431d8719110a1c9c30885ef10151f8e364863b0e32221439388870ff2281c45c93bb19b51f566e78e2d094a1b346898c351b9e1bfc16686ad14a91ee638c86838d921a0a3d8d5db06263a723d7c69b2f111e163f187270eed1da643e86a726a217743c2470f86ee5daa1e2c3c52bb91ba69b08776815b4c9c05646e588fe111a34ac0e917511a0e35f86cb18f1093e8728fab02ca4302103c24f040d19fe96190288ce31a6c36d464b82761f52314c6a50d3633622f7cdb9140e2fe22f2c98b1ae1176e61482c3257a54322e1cbb501d230c22decb3b1b95160683c878e8aff2d140748b9e8adf493498c454f971a4944a064349859a0d222a3cd950f5e359a298c08113021702260c63f0b7a163a25bd22707f512d6297862f0c1611fc63388cd0c96378c1e484b4895734cc0748c4c88d71eec62c43c19392364a1cbc1f51f210d8e1b7860b24aa113c1b0c8850e4e213204dc60b0a6210ac23f8867089a026c3c9434982025dd219fc36f1779097e1b8836f177507aeab481a5033628a20d8c54f0956216a07ec15d04bd00f601e80fd025f1dec7d7403d807a4fdc097403d81fa04bc01e81b1117a0dfc161846b068a07aa0d8c0fd156204bc5848b0b15e61b241bf836114da06c4444882906920cfa1b0c0fd160a2c2c57986c9071a505c442872701fa2c2445e803d15ca1a94bc4851d012e0cea1a4c627048e07bc15b979704e62c049e59682867f2c245828b0b156a22143938ac50fb62b92164c3950a2907de34786f2825f0b248e881f701fa2c245428ab1069204bc19f843114da3ebcb38839505170a2cb9a42c982ba03f45848a8515620d2416488bd03ee0cfc53689ab2e550cfe5858f8715e507de07e8b09160a182c0fb42c982ba04be07e8b0916162bcc1a48ab115ca288409741f781fa2c2c5798b09150a0d2435386c903ee2c120e9c393270e241c161837727e20ecc1d7868f038a36240e992f30695)))) (q (q (ReplayFast.packedGroup 6 0x15346c181db137a362a0eec8b90ffe1e743fa91c30202365466486fd0d925d6416688e716ce22a4195839505765de474441b18ef6359c65e8d630d92281c350880716c505562768790815b149c2818499015a3644a0283511ac2331c37e8358815b140c24480ad14b21e448d940ada13e46ca01cc39306fa00b201bc52309da220a016c03d005a00dc5f28c09181614a40aa91e1177e0dbc2a78c07015a301401c8c03252a22148e98727048102b66048bbf06de302c29480ad19150556016803717a600dc0168c09007a302c30991e1177e0dbca6180ad90e620bc5d64037805a00dc8f08bcb186a02b42e1414f9a8e5a5411395b2815b02b40168037007a2fbc61a931911161cac44388050d92053c61681550c322fbc2598bfd0a7e325423d83ed29fa309a0a7c02d006e00f40a781558a462ff20a7c02d006e2fbc01e8c352632222c39584b32d7502b60168037186a0ccc01e4037805a00f42948037015a055498c8887110a1fe439381b123c207741b78bc90d3613cc7f2814f177907763c58708836347842949319110a1c9c9c491d303620774120836906de2f0c41985c50586163ca10845b157d0906a2487090ce62ef443a88770b8a5b0451e41dd978e350c5fc41b18a524c644428727067e18420aac03d005a00dc0568529128224f40aa8c330d861a6c27993c5185e18648f08bf7179a503443c887310fa20546c2872b0dc61b7c29f854303ba10441138485036a2ce46d195b282ab00f40568257185e18640aa8bcd17fe350c43e872b10f649245ff91eb08f653f42ed415584ae30bc4a181d2815b10e42948bf1122e246436480ad17d605545f6869b09e64ddc29f854311a621949ba886282ab09045dd825f0486350c5f140ad8a5202b20a7c179283500de01e8529005a05540d8828b26322224442888b0fba1c9c395803717ba1a6c2a781cd06de2f6c0a78bb885172f8461981ed8d3640b20d8c5290df62fc448b8919179e2fb4364861327621a6c2798b8f10f221cc9bb853f0a86201440a91c30916121c0da86e30dbe4a5411395b30e4a0c5418c87cf03620fc42734155807a14a40aa81ed26322224442888b0fba1c9c3959389006e2f5c1458615106617149ad8ba725d223b4597895d17b10a2e01e815503da4c6444487dd110a1c9c445872b006e14a48f08bdb17720dbc30840378a52184c01b41ed97c2184c0aa842b128604dc01e85290df60a2c0e981ed0586186c5fb8bcd16724c04385823f108630a2145c155007a30bc12bc97d17fd055601e8bf1179e184c0aa8bbb04be530c121c873105e2ea20aac03d02aa090648d81d282ab14a45f580ad8c22478412f40379c4a500c0be91f8805b00b401b80ad02a9077629f86db08f616649454155807a35cc6fa8df1171a221c40a8df10d42203c4f98c7a815b00b401b91e102aa00f48118873238602b40c5c5e5197d055601e8ce9059a05540c586191be6408c43c88150f321fe41b886a70a5215f46d281010f1e134c0e881db0cee0f2433885990abe15cc6f1418b9aea37bc24185030afa36948d981010aca044c8294155807a408c6ba8ce91be621e43cc887b0fba14a469b847d0856184c226809902aa186c0c58b811002076c49a832f18f9062e166902310fa1cac4398d8506e214a4baa81650afa15220aacd371bde126429a843a815b18e43dc4037807a02b401b802d02aa0f0498c88870ff222e40b0c5bd19b5055601e80ad006e00b40aa9319110e1fe445c8dcb0d424c64443881509e627cc3fc88b918d9055e2938dd682ab00f447c8d8f029e1b240b093211aca1c649ed88b8829f0e4c1c240ad805a00dc71a803d09e61a846e788b90ffa21b46534037805a00f437d85290d4e0dc401b86c9039a4ddc811887910e61e6440a91c31b0a4c6494a87190bce478405684f30dc61b7c4f985430a7e0cd419b81b7082230e416686ab06b606c40a6814f02c6242c4a880610e5e204c39181dd0b6102b666487bb18b900de01e802d204621e43fc88b9102a1a9c6e684f313e631ba016d1e1005a00dc0ab8ce7015a13048748a0716fe190415d839514221e7c04d858e815b0dac1668d73141a283c01e8ded090605548748de72506222444287e7104e474c63d8639030a0e2ca7d89db06ae17b412182410c9e0534239847507d602f405641558c720b341b5818516fe37b43698c7b0c86211c444979702aa34d20c2c38d13ea240a0abc037005a478401e902310e6470c0ab8639030a13045224185807a00b48f08037030a055c8118873238618e438c86cb0dae31dc81188790f321aac43991c30c721c64365887d0e5621ec41383710a52182c2418f9f2d7615147ec8413036e0894631895b2036239a0c2c03d204621cc8e181570c721c643658c3c82af0dc4353846b197d026e2e58184806f00f48f0802d006e1b2437e828b0c7211441668a0702ae095c0c586190136200c454833103824a5a04dcdc116ee0fb404d839505761904974977b106e5e7c23d87e90ae1062e01e86c9140e00dc23b818b16c111de0c58b970ba21f9c444867f24dd095e01e88ed07ca200c5bb839504ad055e01e815708ee241c6e344778d9211445038b9b2f2e00f43648451059a1bf424c8d5108fa35442938dc70a6a3d4c4544157807a2ad444387f9117212d455a8889104e49243f384830c72) (ReplayFast.packedGroup 6 0x4d4ca764569a30e414c0b690c88acb391c71f8ecb030639da2afce511bf5153606d9216892f1aec24b45378e064322259d1391e7e423a22bc5c90965029e27980a6887746248c38537230510b62168457087640822a4c5130b11151e20e849a8a83117424c452388ba400a280c40108163d22273cc531ab11366281833a84bf097c427894f21bd11de03b807b2a8d093e23b824e82b333fc0ac802a896b1afca7386de896743d48108fe720d64d5400690f68917086c02f4487a40603e2242c23b0fb2176223ec321225111de23b93cf214111de0b3817d1f1911ae98d835e87d711ac23b826722bd061e870915f030245ba0b7c16f07d605d40c3901482df430481e816f231111de7dd90e088d743840bc903288a35904228433186623a84840831b2255115e783816d2141114626c8f751f2e060c810444d9eb2243c7cb4449a3063ee40b890c68877059c80a43eba0aa432c0b69188867f0cfc8a843858a7a5ddc864436ba05e436c0bd915486b742847db8fe686b30b0c1da4357809a071c0e289691056105c33443499f8e452c89082871fdd0ccebbd8332867f453c7f7914d06a642d219bc5f725ed0cd6899856d22910cce33386690c7e5e3a080c0d502010cc67508319062e41ba080c1012d3d0cbe2c39256865308b43bc43158afe2e8a150c0d712390a2e18c86d92bcd0a0e29e8167216109fe7ee906121ae43442b690dc84bf04cc4c2405d9742017212ec4830a8e3332121c95312d907860f09144848316ec72741eba0b23f5485b90af0ada42a20c2d15b2106450c0c28ff283d301a4033834a83c345748428ff50ada44ba0d8c22d247d062e29e8500830b15b4896415b8b0619120abc1e11b8d053e5aa8b7301fe2d02080c25b08ad03ae0a4850480c71904ae840398a5241d201bc6cd14f500b601e8039006e00b43bd806301d603f467240eb805a1dec01b80631be600b43bd8037180e0b341b58d710c7200e430b818516fa190415d977b01d60e0c8f794f50b5a09747e940eb807200b430b977b25d2109484882a080c700b401c80fd03ba00dc016877b00c6062c6ba4063806e00b401c80eb0ef6140c1c191fd04be480c495810108f6053c2be8063230d053e5c6888911161cac29f84c509ee1ecc4888c6b1b350406b7d82c30cd217a42b482350042175403c80a880c74784605836b19d100e601e8039006e00b43bd8c071b4204042918d7106a2120c28180630a6606c482a4063893246cc8da904f0a2655840888113218e43f400f807502ca02a432a4039806e00e45f991e1108100e636b8503006e00b401c8d5b1ade25d40a791b30912345c29981b100c5053e2b28499022614cc03140398dae140c01b802d029e00e424185330362018c6cf414f806e00b40ee86d70a06126407591b309ee15f4a0384c50c722e342158889104e1b9433a8d9a81d7149c2918d1e814f00e468b84891add00e62418d30806f00b407580a7006e1dec01e803917f6090c3bd8bdd1a02307435a932a81d700e401e80a7005a1dec1a8803717f6148c1208c32814f00b43bd803d0a0613cc01b8039048617bc053847d17c22f445c68fe5094a1a7c44391b90a265dbc86440a7814e00b43bd803d0a0613cc01b803901d6424408983830586480cb7d90d512560c4c0ab81eb227a2cbc99b915281d71dec9ae40a7807a00dc36184f3005a1dec01c8503014e120c23e8481090a30bc5fc8933125e2f6c37e8639171a148c252869f297a14cc44388851eb621640da815b102a4ebc0a740a783d21dec28186c309e603ac29981b10a7e148c4908bff014e2fe20f4c6c31036205c8e18b8d17fe30bc29184a5242a19f461040eb89e612648d94037805a1dec01e850301d600e40f48351090600dc8f0909f1b9a344429188b906d61fe440d8541036609fc29981b10fc509fe24c8383262500de241877b04fe00dc0ee8d2883d300b43bd803d0a0603ac01c828b03ba13cc24c82832365029e0f481b31e5a0e0c053427f8d924a0c445872b1112209c3f386fd090618bc293842b08924734372827f0e5a5112141c48305050a2e01e84f3005a1dec2818039171a221c3fc8815117221341458533070647bc8618957014d056e0ae815a851713cc0ab8c4a81d700b407e802d01d6090c12fc63f0aaa185c1c182c32d12480cb7d85c104ba03e212bccab01d2312a075c02d0ef600f4281803901d6265c0ee825704be22e43fd87f50fce470c1458e2b1a9218e43648a07147210ac5ca838713950a2e276836b0dfe1b841a4425f9b7e370c69284f302ad095e29385231a4903ae01686170ef600f401c86cd07da200c12180eb04ae427c3d984c5140e1f944c7891084af1b341f688030ef6095c66c8cdd02ae32aa12bc6cd07da200c30b877b04ae37346948a070fca263c5ba42578d9a0fb440186a1100e095c6eb87e5070616749018dba84af34b45038b5c81d71474293934d098a34a40758d2284870774016424189062962056c32913f900e601c802d015a1dec5f88bed0d2a2eea056c02d015a077629994f48363550408884b123c502b601e802d0ef6055428180ad1a3a346c68a8ca90dfa148c1ac40ad805a00f43bd81550a06149c05681b10d5a22e43fa87ff23861e740ee86c304821bf44038f610e320d245a442418d86129466686ff059a0dac1a489050f1e)) (q (ReplayFast.packedGroup 6 0x3714a128b9d2b2229e45448a5f172204da17ec0d507561bb42fc85f30cc203bc00283c90aa635b458783452a9e3bb2152c6850d161bcc13fc0d50756085430085f30c6d0856345868504fe085437842938d160a4a13fc27f084e2b2406a42938336065c4d1427f9826035213cc5e7000908561d380d483bf3d340ef85d91d92085476141df83be089c10d8ef083bf3c8c10c8f008213050c34994250616098c118894723de1d1c29a40d5821209e406a869303be0c2c1318601196611e20efc27901aa11e40848ee32565035606a85c3021217cc34280d5029209e4077800507921a2c2ff869304fe0c44131829308da077c0438e310af90a4e13c855902121a4c13f831104c61554a9285f30d0a035411b86ed029203bc00283c90d1617fc152951508d2021c35b8292854b042434285f30e2614d2149c55526ae231a13fc0d50dda17cc08482791dc61a1438980ef000a0f243498553073e4fc479b8eed2b7509e608483b7068a04242f9860125d507ae34585f90aa617cc2aa86850cce0c3c37841899dda2c3a084c10903120354345868503d63b3c1f092b483d7062408480d501de1a2c2f9868523ee2c7c13c86f10292021c0f54279831217cc8fb810901de0f840f5c57d04ce3d9c496843f1581077e00285530a01042606a81df08461a2c342810901d61bc2084c0d503be108ca5c80d50dda06240f58005079209e4773826b000a3a54264810884f303540ef8e152f3907ae0c48f6683bf17cc2fc81df0cca062400283c908ca47dc6b68f67207e09fc6d541898d161a140c4827903d61a2c34281890de220c413c877b0c0217cc5cc827484f30624345868504f21bc213fc0050aa640aa13cc1df0ef600141e485ff0be6099c9f141df81aa109c2fc85f30cce278c282410981de1b5c34586910d261a147378e951e4a38bc08441898aaa155c06a8cd50dda0bf407780050792154c9b293571dda2c3206ac0d523e9050628882931df1042e10c82171e090356152814102164a4c15280d5031255bc34586010be61a1437783e104e90626abd801f068a4cca06ac2a52d4203540c482a52ade09e20c4d531000a0f242ff85f301aa11a423182a52ade03bc2a982ff131a2a145628b011176016413f8ee503be062206ac2a52a624a4c34586850dde03542cc956f028203bc2a985550a3a47bc5848b01117a2c0c3519097160a18ac99d89e526710bf600283c90d161a442a9868504660bf473a43cb9eca14e47af42a5854a0f2c87c40a381ea001401a83c91b0e09ec39780a30e96392471c94911c79157e07a8ec7018638fa1e5c55f075a0d141a39557074a21c2152c3d301de001401a85530aaa2b9458088bb16060a941e580f5068a4d9496e954f150a2a740fd81df1db9179e25f84c91d1515f600285532e862b922afd53101de00141e4927b15c9140646188b3079a22b213dc5010009062600280350e5e4b749648ed31d5e09ec71f40d58bf217cc06a818884ff3ca413f430386063c6476a4511808a00fc7334463800a10242058f5087a75604ac542a5800a0f249a040ef81de00b434982a5068a477c345868507a61bc44fc8019293d0f4e15285110d161a4c2a985550d0a15f437842a58a2203bc0b5851101de1a2c34282a508c61bc2152c5f901de17cc28883a90cce15542ab8cd50ab21bb4a928d6d26ae1ca2077c51101de050c15982a484db1cbc3e283d281df03bc15282110a22108c3458685163e287c0758c2b03d70f8437840ef8a220a94211826d01d6157c1358b1f0bce03bc00285550aae33542f684010a0a04f4aa480590242001401a8f470c8e0afc0f5921c8bdb3b44742817b1e9509b613683ad0549170e1a29424854b00b4152868b0d0a4dea152c511054a050c21385048afb0c2c187c2351b790a9628886ed0bf21a4c2a985f30aaa00b44d2830f1b7a1c3433341eb83d60a921a9c4dd06a515b6960867f25ad144634593cd00590eb68f78b98860704d40998ec8854b3b7c78242839e5a3b5213fced502523a62136c5131dc1084638295771d5e05b473b41eb843a085c76e41898cce384209dc2c3030a548c0f58571030a068476681ad005a00541d6813b0a220a943258189062107ae0c281a10ae2093a0c2c02d0c0e49f4161818483c30b640288c24830b06142e185ed04da117430c86070ae200b400a83430cce10b431f86d528b906162e185ed04da181c01e850308ba186428e8571005a005494783ad070e06bc1ca8211030a078447e880f02aa24442be932f06de18a431e86830f664f7427694bd0c1e377a0f0c16703d614f414190b91fae42ac2b6905a830b07840c2853d04fd09b62e185710bda00b4288850f076e5bec1818189831209b22e1c6070ae23b3426c82d58032170a108d45f05aa0842308c0d708ba1c5a303c2c30ae23db22fbc57b140917b62b885ed049d17be209964c8bdb144c2f4c571092d179e133855e8bcb01ac0348a008bb73b6c74a817704ce395210acec51d32016400280352a921cc43c19379042917662ec8ec9024e3a622ecc12502623a7a2e1c067021916f6a33846688df11bca3e948a8b5701140208e83160e14f484945818cae196a23ecf3b063211f22bfc319213115ce093813120d5114e30c84530c090a9600a82a48ae30dfc016415582aa25d20bfd1b521fa05fc7dc42118422) (q (ReplayFast.packedGroup 6 0x9bc1b48a7714da298c07f8a5f06da29d43bd8a7314d204dc16f8a652e9229ba07fc3db14e229dc53194db095203fc539877b14ea5e2443991c3065112a6536826f06d2005428e84a924ce29d21edc26f06d229dc53183db14ea0db452f82c314c203a453984b7068a58ba1edc26f06d229dc536877b13d65dc45398a6914ca14742c88dd714cd09be53b8a6304de29dc53194db0ef629d43dd8a608653211c530426f84de29ca17cc319024e306c14387a50eaa1df472b893e83e300b430d82c3270a157c2c0819d0ade066c0c8801507b60ca4b7d81f106020be436a82c50a1e05ba1edc2c32c5e157a0f8c2c3038e186c016863f07b621440f8882b0b7e199420b92788b0301ac032957319660b0c24d83368adf00b42af819d0add15f6016856f868a0b0c1d74565a8be24922afc13b0ab300b425bc345096d155e0fe8aff0d862c9a124c24d0491155634d93428aa7144453b8a4b157914461498a93071a2982286c6a50d4636d2280c22122210bf630d82fc89ef1ac42dd862126bd0a961528aa8842b08541a8445188a210b207fca6914c603fc53044b7858647ca23fcafb159a2bb42b78adc800b00143084479800a1602150c0050541114e0028452830b00140c2413b800a04ea080c005020111b6002878c88d700147554421800a1082232c0051461118e0028794887f00147cc43f7800a4f821f9c0051f350f86002869887b7001438b43d3800a5caa1e5c00524350eb60029670870300147b94311800a2432147c005051d0c3e002945c861b0014b0e4305800a52aa181c00528d903c600280f085fb001491242c7800a1812162c0050d2d078e30581e285832bc413cc27915d90afe1dd83f2857710ac466847f0fae1f8423a42a98c16184c56542a5952a03a45664293871628ba141c6a319f509fe0888113004e01f41ed4159aa3a056213dce5b2cf509e654c80e9155909d655c838b15450856634907119ad08461b78628840f496cb5e41fd8d7e50c20fbc63b24a649cc62d41eb8d4a2a020f0c62d0c722b6a0efc68903ed06268de84b68283058c51a413789ee2712085c1251aad04260b287648133026448740b3857202ca07ac0c70cb903be321820681ab0ddc16040a3807e387a043c3931edd017605d8ddc80b300cc50e40538446174a028c21f124d001602c80a3000a25fc04b400580b2021c2aa8005009601342f280511dae4de450c91ef11622902028c00505aa0014033806b00b2021c28680d500ba09e4141853913bd001600280870a05001602c80870aaa154c00290f903c100160028059010e26bc76c83cb1f5d001602c8087000a0f242a985550aae173c077843908ca12541f092ed058e0fdc87c830302160b640288da91aba3d3c1dd88d507da03d40298ed481df01644bf90f91442028a06ac0870bca0134025804900b215547b28eff1e9635ac2fb40a39ece016602c8b1f00b2021c2f2804d009601242aa8f631d5a4d5c71d8f4e80bb021c2f2804d0092154c2aa88b511a2230c463859d184501662f9868500b21c4c06a81371dc6021c01680a3032e0eac1c08059042217e4300869301de56442cf81092302550c0ce846b05523ae402e413781aa028c1d5838100b2084404385f90c021a4c1868109033a11ac154821481df3b8c00283c90aa63bb454340a381de035409b80a300b208440c4808716d6050413180870aaa28dcaa28b1906a216b49168a731e0607f4551418981de084406a80a32ade021c00283c90aa628dc1618188826f084409b80ef80b2144c0f540a380b217cc342871303be016434983ad01460c34aab40a381aa016407781df075a25ec108812107a614d4289843926ca3c0c76d80a304363da2090c0dd0241077e06a805901de084409b40ef8d2600b42b282630621016606a83a901aa021c2b8821100b20e940778b6b04c2050604380050792154caa28eed1621048621189b680b30844077897b1e9a03540a082610ae2001401a827f074a0b1415d82bf1e2e09d44a38121027a016494381de84eb021c00285552a8a2c645768e95098e50d2077c0870ae203bc108c5550aa6035404382c30b9d035610880d504ea18042f9819d2ae20eba085c10b1dde088c77842758422035430085f32ae20eda108c0d50422021c2b885f90be60a4c3338eb51af218042f9837f04ea117423b4211810e15c415240d581aa084404385f90be609ec826947a84f709ec10880870aa615542e781911d2a3b04149816d1e6d0a962a985550b9e0a4a108c2a504f60a4c2898210854b09ec06a80870aa615542138305076d09ee13d85710527021c2fc85f30cc6558a13dc08701aa109c9d98a0081ab17cc2fc80d50be6144c04385f90aa615542e7866712f60eb4149827a81ab198c06a427b8abe021c2aa85530b9e0f4c2fc85f30cce35e410982c70c8e001401a827b1df24874789427f810e176cab140d5810e00141e4927b1a8a021c2a985551a0a035210ad54517423d020f5cedb1e6e059c7604137810e03be2fc85f31935035604385530aaa341a043c21501aa021c00c949f01de1a4c2a9827f23be3f7c6f54087826e0354152814704fe036c2118081042a17cc34586010d0a021c3d186f0826f0a9406a868b0d0a0bf409b88c90de104de10a82a505fa03bc34585f90d2617cc2aa86850de207ac33385990616) (ReplayFast.packedGroup 6 0x1eb4b0c419f832e010c195819f259a436a037d14f00860cac03781cb032e06ec65290b48377065c86d810b008604c48aa84390656084c0ff81bb0a723984ae291528377065c86d955303763e943b5873f045245342b591512b7e08d60d58fee8453011401a840125b907fe0cb90db01763e2c7f741cb80de453c0e58043065641dc09390db0216168485a81ff1fde06bc1da41ffa0ee1c6c83b81e589ba06220e5c1cb032242d20e5c06f22aa052c04b86230e221a1c8f14087873a4522037d14f008a010c109806f1f4a00bc04390db032e41dc09381cb22a23d5420187350e4a06443ad873f216a56fc0738fef07de06648a541cb8086021c86d819720ee049c0378fa5005e453c22c914d032242d407381cb0172066c7f741cb8802011410987350eb656dc0c4ca1f22a5021e0378fa5005e10e48a780450086084c03d81310182021c8a88459229a100424890b528b640bc7938e9a810f453c02284030922524c85a873f010e57840d28fee810f0694670406f8872453c02280430656084c22e846122a2453420480350312436c09880c900de021c392910b19c21df411a82292ad24484774827d035e06ac4f482048313453c021819720ee049c076808703363de2076c19b19c101be8a783bb006a10240228043042601ec03b807f026203243db87250f8a1df46909157045e44840e5808719c255a413e806e810f0114204803504261c943e788d500f601fcaf590430a0a2d7a037c04304261b3c0ff9077062e06a48a54043842601ec03b807f228225bc119823b2242442c8ab81cb010e436c0378407031245440f2914f05da10e40218461229a3c6c1dd83d10f961f0c3c187cf293656e413e956919c1010e77491510192442c0199121008645540858e6125ba0494099812b20ee454c81780ed0f2e0bec78d969d0aea164c6fb42eda2a208ec2038233221601dc03f807b12de4484109807728ae42d42d680c90066010c392873f2b7e0bb20f2d141010e436c0c49151019208ec03784070466442c019807700fe01ec4b791210086084c2d6872f0eea0794afa91572216592c8a641e5a282021c86d818922a216b4119910b0066084c11d806f080e01dc03f807b12de448402180c90e6a1dc4206915703ca1184277440da2aa042c41241e5a28208ec03784070466442c019807700fe01ec4b791210086021c86d818922a2032410985ad0e5e1dd40f282dd005a4a1a0c4d141047601bc203823300ee01fc03d896f042615ac8a68f1b2006521c291843908be191c2e0818922ae453c77483bb0b6220ec1e84407a2ae104420691510ad64532037d141010e436c03b807f00f625bc89080430476455c7d2806f0b7e06b40d39077216a170c20684070add173e9ad914e8b87084c03b807f2ba612448a88439093516fe86d85ad824a04ac2df907680df021c86d8fa50466442c019807700fe01ec4b79121039608ec109914b00de3fbc2d681ab20ed16fea91902e8b5b084c03b807f00f625bc11d8233221644840e58033010e436c7d2914b00de3fbc0609157024a287c8a995ad0eb6028c100c1a5216901be06091210086455c04182872b861d0c3bf94a904020c842bc8ee920ee01bc8a981332e81021e0cb90770466442c03b807f00f625bc89083a724160d048a48321005a29e4175902f243e42d4043877289a31d743ab87ad0ec60ce416e802d02a50be603d807f01b608bc890819720ee134407380e1216a40bc0c6818f23023fbc8a582dd05f113460cb907700f601fc06d822f22420c6c11a910b024e084c08b875d0f061eb4494882d067209f481782dd05ca043c8a4801f073a452c14384d11fdd168608190da8b3f109411744bb844e017a1dfc07f04260fd41dc8e4085df57d48a642edabb63fba116c0e11385040e8aa803d1cc2040c21180eb0b3d040e0d0907722aa454c29c8133045a167c08581b3034e06947f780bb03761db43a58103205e571c1d9422d8b3e042c8aa82dd243e40bc11691530a72130c0de876d0e96518c0d09076845b167c0a482dd243e40bc09580310656042c8aa8f151e22068483b822d070e0e648a482ed05c60bac885823305de06e43b5876d0ee21d543a5958728c612ec78e88530da2594cafe915704364d6c02f914e85df032405d915100263fba116c59f02920b7490f902f065606cc8a583b30b420da442995870da20c8418e9459224208b41a586eb05de02dc064896f08464542177d157205e04ac08591551e2a3c440dc876d0ee21d2ca3184bb0d5a3c74340841f0f3a0bbc0ed883f2c560efc8a745a1a05e04ac08587550ed60694a538fee8b3f069c966436b881a455a085c1b306d6042ca919076821706cc1b5915502d242d40c091492b8e00b4183910b05ba069c8a0810b2295160620184090adf453c2b2d35b22990ba6070946b05d242ca2afcaa516522bf456f895d163512ae90481cf247e5b721a7c34f02a1028e0738321022d00fe041803f018200bc05192dc89530a1402e43db86421684ae14297884e0a5c04043799fd60c6c7e6414f829e0d42194c22b0ac90406134810084df0de4bb84039958600b49fb8cad1a5e00e469b41378ae207c201ccc4d09561b2c1c582cf0ef634d4561836f007203e64ed882f0c39001631f8383240617ac30b838329ea0b0cb4385c1000a03e207fc3db14e2))))) (q (q (q (ReplayFast.packedGroup 6 0xfe00690db01c63ecc83b4013801a436c0719077024a01bc7f781a500da1db40098fa50c9203ca009c06f1fde003486d801322a206bc0719077034a42d4073812500da1d5c08b89e90292452c05191210eda1604064804100020334731896b083e455c8a680350e5e0884885803f037101b60378fef001a06bc03683e10bea140a036c7c50ec6038c83b806f1fde003486d801322a2069485a80e7035e452c0648efb0d5e4504afe915700da3e94042815280db003486d806f1fde004c8a881a5216a03240719077035e452c3579141029200040668e630d6e107c8a7914d07760eccaed826b087234848854013801a436c071907700de3fbc000801302860524817914101c203b48a589e900da1d743ab87550f5a1d2c3b5882d06ca34f4885914904d63e92076c06f035e3fba071c23500df01bc85a80b1801a436c289810280df003486d806f02ce15c48a4406f80de41dc00690db024a02ec05887632c7902c6037878120ed01bea91806e80f71d2c3b68e5e80df003486d902f02963bec05d8e5f205e00340a58efb01c60224785403f8296003486d802d1de6059c183914880230494a1d400d832e41dc0c8819b033a42d47f7914b01ce0044890829f050e0c8400687430eb21dfc1f7958712524504817910b060200ce01680fe801b065c83b819b032242d40ce914b001a0044890803322a6051c7f78287053e0224000959d122a02c405b8f791f4a1adc8a8914f0846127c5a383ed2c1e4c1c47d403386423fbc143812909ba028c8a7875d0eb61e0c3a2959d00b63de410291510af25942008c00d032e41dc0c890b501ce066c7f780410002012c008806f0052072407781cf22160ff4019914f09ba454c01f882a80df012c000882b002209f4006819720ee064485a819b1fde0674020806f22a613748a78417083610548a89157229a3de401a959d0e8659148a081b127cd01be0cd8001032242d47f78423083e10648a8914d229e0eecb068b70807f0224211841f22a24534adf83bb264d00460089153028e012c0cd8fef032242d4000820f0af2071c41586b70846107c8a79151229a0eec5b84011832242d40cd8fef0112065c83b80e7033a452c00080110eb61d9c1f79141091a517c1048021038e0e9c8a4886900de0d3a008c00d032e41dc26e914f10ba455c0cd80010022105c8a88f79007d0046025882a801b064485a819b1fde02240cb907701ce06748a5800d22a60ac43ad8745002245447bc95bf2b8656748a7912104fa21740c890b5032e41dc073800d22a60ac43ad874503363fbc00891511ef206748a580892b864484ace827d00f5021e0168b2280f7455c01fd5ad28be442a008c19d2296066c7f78011009600fa008c011000220aa008c19720ee064485a80e7001a454c158875b0fa2066c7f78089008200041ff8425083a105c8a6914f006a0eec15f80110af23ba40e4820c801b065c83b8191033a452c0cd8fef0002051c043800d01b601ea006c1910336021c000800d009a20aa006c19b22a23de40cb907703223fbc8a7833f01da100c0068797205d021e211841f08320cfa03dce6d0102448414f828711c501be0b88fa48087073cae7403fa2420a7c14388f28003000485a8191007e5df4021403f8002069c85a4001807a000486d819720ee039c021832b0426287c8a9819d075e27a401f84f30ae22a6a01fd077024e0cac8a589e92bca0fba000c07b007e000403b807f0312117c037921680f700fc21c814b00863e9403d90db0c9204c439d86b280f701ec7d2808500860cac1098197033241dc8a589e9024e039c26883ee80f73e94042802f007e10e400080430426013c7f780b900f6436c0cb9077024e039c07b87ef0e661d6c39e83ef013e452c0b8808681ef03dc8a884090ac903de084914d08b203dc8aa934d012d042617c836a80f73fbc0278fa5007e10e40008043042601dc03f81310212554c248848122a2485c30c806f8b820fea01fc001008601dc03f806f1fde067c24d90db0262052c109807700fe454403d81bb21b63e94324803e833f01bc7f7804f000201dc03f819720ee039c0cf8fa5037702a401183f4833f01dc03f81cb017200bc021819720ee049c000821300f61c943aa81ba80f71024177406f8002010c195821300f6576c45f8fa522a200bc7aa806f21b6065c0cc9077229627a4020812701ce0fbc3ae875b0f5a588c39a833d229a103c36b972122a501be00088bf22a2576c7d28213035641dc2c095d28003010c03f914f00de067c85a800121b6065c83b80e703ca1d6c3a281ff1f4a066c7f795bf200645420ffc19f216a00bc021914f0002436c0cb907701ce07943ad812700de01dc03f81ff09363d520ffc045042601dc03f805f0e6a455c20284010806454c8a691512e1a171c25041e5832e41dc0ddc3ef033a452a000c19f229e01140218213026200047d286f9005e03040dd8fbf22a106ee03f80770426010c8a7806f033e00047d286f9037658dc7f741bb826206ec0e5c49b22a106ee201803e8003000403f85230313454401e853d031100060859155008604c40cf90b500de453c022821300fe400c8a88e610806032420692dd0ed61d84000419f833e01bc8a7807728ae06ec0c890da83773e9483b80c1034e07940219077024e0cac109914b13d2231473e875d005a) (ReplayFast.packedGroup 6 0x34a469693f704ad062e2658ac0831300b4560417f866e05fc6a641858dc650bc94a40c382e647f455d4017802e030a058c0170161060e00b829682b3005c0ac4121802e04820bfc017176105ee00b84d882ef005c4154149802e074a04dc0170135042e00b853081f7005c47b40f7802e0cea079c017054503c600b80fa81df005c4fc40ed802e1faa040c017128d01ae00b88c880cf005c4f34065802e094a02cc0171365013600b928c8097005c4cf4049802e2112023c017131100ae00b8432803b005c015401b802e020200cc857002f03b40169335008e0164033819d02160194077804d0032005c00d801d0092294c4b689a1071603c44df404980d6019c0ce810b0096011c07980f700920eac14f80011f8e24244058900809303cc0358067036603b401e860b009205241b784830a8903ce03580ed00ce06cc016803d068a03cc305804906de530c2a288730906254c8e1884713a90126033819d021600f4032804b0092252c0bb898681e703b40168067068a0674079803c80d7025c033c0ed005a00f403280ef00ce012c024806b0306069c2898c850a160d140bd80f306ba39e429488d9048605fa0c1c0ed007a0194033804d008e012403582d50a0a28a42168efd070a099c7bc845682f7194c87740f380ca03bc02580490dae1dec0798a4f13a205de2418e7e82e311c48bf41658b12054e289842c829303bc00c8017003600744e889bf13aa202c4e6406581de0194035849e823711442c440ef807a03b408d8149033a064403582d51592054c077856882a715f407641498ae203b208dc0ed009215640c2410b81da04269fb802c81ef03dc52e41038c5a3e0a07bc979135203a452b40f5893a1c62079c9710ef625e2078d19508e24642077c0ef13de13cc4ec40ef8b2213b450540ed81da235c8f0877b1c1103b607680ef02ba229a077c0ef01da052c46e8047113e285c1ec889711260dfc28a40ef81da052c07788dc81db474444f88bd114e237407688cb108e221439393ed116503be1c98395114e03fc1ec889e81db227c45e88af11ba03b4463929511121f9c45a895d0ba2224c1e988ac81db2374026804b24f223b431f85970b323824468868f0d36227c45a86e310c65cc48e1927301fd038e317832681bf1f1c62040c3802a26e416240b1802a093412480f11d2d028e2c88bde81331ab4b74406f805a2a32036c4611efd01a61ba82d31e55018620c850480b736dc082405980b601847fc80591fce05e416a8fc880b301647f8804b1fd601247e683ab074200047fe829f1f8e238a030c05b00b23fc41d380611fcd016e02c8ff100b63fe41d3806d1fcd016e033806900ca016c00b80a90c4e01647f8804d2002012c7f580491f9a006400d836900de043c44b8fc905d60b8c7f48fdf129a235c1b688a703d2227c9b58321118e3ff42bd93c7072203fa037c0591fe2012c7f580491f9a0b7444f83211ffa0e7c1d080011fce031c16a822d1f91018602c8ff1003257247e4817b02c6401c2898fda80b7016c7f38f7100b23fc40258feb00923f34033801900c2043c7e48177112e01b47fc82eb1fd23f7c90188d706da229c0df889f073e0c847fe406d80b23fc40258feb00923f341cc83a51ffa03d400040619ee2016c04c8fe700b23fc40248fcd05ba018417f8fc901c205dc4e1406180b23fc41a282dd00923f3402d8fe7024a3dc404c804b1fd63fe40be889f11a20c841918ffd073e000410b827103b607d418088c31f9223843a892e080b73dc402c8ff10032016c7e4933306020bfc1d5827080b701647f8804b074e0eac1d08ff900020a7c0c18fc71125016602c82d51f9201247e6805b00960de408d81271fd608646a5405980ce006416e80591fd201841358ff905ce162a030c2dd003601647f4805b009601241bc8feb04323f34093804d2002013c7b8802f00c23f2408d82e70eb63fe413080010186244c02f84012012581c7ff405985ba0162030c2dd2ee5016e0248fcd009a400426e8b1f2009016603380190b1900fe1dd8035008a088403087bf1a42122402c86d70a05004e2539586802355ec291801f2b5d00362c19482800301bc7f7820100de3fbc0089151001a436c0008fa5018200fc964801322a6038c83b812501ce05943598439117e453c25395b68023000401f92c90026454c0719077001a436c05890b51182062c26e85ce8003004c8a9800d21b6028c0378fef0002004c8a980e320ee13748a7935b229a00fc3e288bf08ba203421c9155077212fc21e400180de3fbcaed80010ebe1fcc0099153001a436c0719077024a02c485a818b22a215ac22e914d22aa102c29c84fc800301bc7f780cd0026454c0719077001a436c00080ed00220ac44298fb1229627a419080df205e42d489095c9241e260caec403f81c641dc00690db0eae00fc02d88531f6240bcb5090b480b71d5c076914b01c641dc0088321224201b40099153001a436c0378fef09ba453cab48299053a016c051d1510a7a00f202dc303117d004600690db01c641dc0378fef0022080201fc75701da452c3b687a70026454c00690db01c641dc0929141014600fc02d89e9118a0cf427981bc814701bc7f7806d011a1db40099153001a436c0719077024a042cabd915101925882036c76d001a436c0378fef1f4a030401f81a50c91)) (q (ReplayFast.packedGroup 6 0x4524131911080ab43940b2803d01c6461c9898121034206b48609175035604cc7fc80890952452411b80dd00e2017413e828700aa44ca090c1ad0761038e0d581a1218243940b28ff90112271c8bf9523207a04ac07181ad22ea12a48a48121230611c40ca40e3938e45fc0d090c11ff204f40b280e3035a45d2071c08921ca457c098819500ba12a423882872292460c071913283cb457c10f81e522210596a91816483ef480c29a40c78192031c05d918322923fe4aed862708aa0a3cab44053839e517c148827d00a600020f2d15f0432088c11391332292462c210802728c9062e0b4945b218104e620c8ac8825f0b5c185410388c2040a07ad5b7291a03d2081c9d30a6903d626e8fc081af035c00d40e384560202055cc8706de30fa022c08b01562ca40228b2503ca2bbc866812e815707940fb860d0156038c5c68889110a209c39384e503c61f6c2cc8ae70f8e2a04a5f91e11559038e0558045087211fa055caf10116191c0fb84392dfe1264a634045811607940fb804515e22ca4295860d0fb6319c071887b162a16643ee86b12c660f2409c4045808a079498c80aa808b222c39588850e4e011404581e50fb62bf45a9812e808b022c0f281f715de2b8c01e860d0d92040c98c8889104e078c112842b0c5e1f9c23a80bd08e60f9c02287dd08962214393852501ea265446684f504d9038e30682070fb5022e3bd870103ca18bc0fb860d03f22c9c0978aed0a3e07fc58882f303160f343eb87dd0fbe0aec8e1881d10aa022c38f96bb23f2038c27c84a883ff1c040978aed0a3e10ac3178447111207f494141f987061dec0f2842b0c5e07dc0fc89370a3a111c4448b8d23c211120fcc701025e07940fc8ae7219a2c520fcd70b0cea2bc46f0884a83cb07940f4cadf03d21b5c8f08fc283cb2b5457081e5156907de21c8a3283d31dec56e41e5910a1c9c3ed8ad2825f04bc58441d3847e03fa032c06515fd047e258801c80cb07a40328af9155e2bf408f86190586426c9808ad515ee18e43638719110a1c9c0e981e51505074e57e8a03096e2bd404b9388823f2bf40328af9007207dc07f811f0c26426c15c82470c36190457a86a32ef64c0457b82a10d8e18cc13b81d306d20dfc1899369070e5cd20fbc11f15ea1a8c0328af9155e0e3430d82c318322bec9808af7241a2bca08fc61300ca2be4557811f0b8a426a08fc615023e4ba407f411f8e0e1f1c5414065823e019457941e5942e2a6a0acc15f02b1047e1bf81e515f6155c54d8c19277a0b4c1bd80ff05262bd40fb8609023d079654d81e515ea0e5c3e381ef15ee16645c880fe83cb4fdc3bd8afd0d46152c8458a9b0c160dfc37e8aaf108e0e2c1678ae31112221cbcd882910b612e42b381db08c902c659880b080cb2a6c05588891506079457e806501fe1dec84d8a830ef64c3457d88db15e9079654d8a1723c22aba055d2751535019641380ab00ca00e4a70877b15f616a460c930d15e902ae0f2924915ee217c0fc88270fce18b456a8483264619442ef82ab08ea02acb1f41e595ee168c0f240658c4618b432184310a660b1c032823d04a2052c5578861153507a660c81e58ef62bea0e9c2b9048e5d820e5c77b00dd06fe3bd8444836f00b457541b589061b1c66241b181fe00ce01981b1266a2d620d8c1bf169e14a40d8869b169a13cc36b85430366079443c88150dc606d45a885a903a506d64748b4f0a5206c40df8b4d09e614fc34d854303ca21e440a86e3082206d40db88e50d861b7c11387310fe221cc8e1855b16b6072c94a85b083cb2d3c0d9852903621a6c36b978903a704ec5aa41bf969e14a40d8869b00662d3440d8819102a1c9c37193890b321f1c5a841bb8a524e020d8cb4d16ae06c407f802d16ae2d6c5a7852903962d540dd81bf169506ee9c481ba83970d8455a41bf8d9221e443988052386325494a83e518c106ee5018b5083631dec5ac40a3807a028c4da419f8b2212d20ccc58f084a5a220c5c6fd201d062646f8ae6830b34b4034c06916ba06146948189277a095a0c2c77b1a56062c0c4877b1a5601a45ae8185277a32ac0cc978910e6470c4238c4a833301a45ae877b1a561a8c0f78d2280d306240cc81bf1a5206140dd8d2b0c1606c42cc827d00d232ac0cf844e80d3005436983450dea01a4188945f078a16520dfc185036216642d48d230f8e06220ddc189036206143bd8d290b524bfc69141b1989606c4655838d04fa061436580e91a521dec6958363158106c60d88199030a191c1ba82d318961b2c939888706f6348cb3485631a521dec0348d2b03b61b4c9398889105259fc27b8d22836306145e88c4b11de49cc69488850ef61c9c6958931158106666928199037634ac0d88bd1037e0dc456041bf837634ac0d88bd10d4e34940c2860b0d8e18b49b4838f189506c669281850b36348c0d8837b195506c60c281bb1a56182c692870717a206fc2cc859b036106fe0cc8d24837734940c2877b1a52168c0cccb911895061669381850bd606220c2c1851a4e05246558d2b03122b0429a836f09960dfc8c441859a5634a434d803d033234943608d2d0c66347c2628185252a16642ce85a50b4e221c4458d23102a1cac0c5869b135a26c407a85430192228c94387c7005906c63e38d22833306240cc8d26833f0dbc56041998982) (q (ReplayFast.packedGroup 6 0x10c888403580be00fc01a9183002240f4860805321ca03247224053a182015c01f8035230601548448011207a048c020814700e205bc7ab80d30206014c8bd819b033a00b42048ff922ea0b740c1808907b6119c8c591330e9e0b842494071a18201548448011207a038409181052b461d2439f8761033606747fc9175011201ec1c4815080af015c0c880552112004481e80e1024600fc03881050e921cfc02b827d006a460c860816500f702fcace407180ae09f401f80352306004481e80552112017c8608053033600b47fc82dd0b7a567202fc19100af00fc01a918300aa4224008903d01c2048c87280c91c8a43042a4801e809b00c4abf8735005a1d3cb09403f806a460c27580552112004481e804d00fe0ffc20f8419084e45ec8bf84c9097a13348c4805710a6561c26f850300a600fc0d9805521123ce479a803d033a150c8ba978d103500fe01a801121ca054c8c5917f22f6460c02a9089002240f409180310082017c89984ab2222088401f809480bf00c4020821b1d35015e8c5918300aa4224008903d024600c43ad87550ed6014c02f84bb044a457c8a483ab21ca054c72f4053819202fc0b290e4809b2b2402690c1006a460c872803d0a76144c8c4404da1ca004481e8163006a460c0648055211203ac26a805521124394008903d02c6460c064915f0d5e45d418d91330282014c9854035884600d4872814701b6287c00d4035884600d402480c721820154844804d0a463eac0428011207a048c70a85032466027c21c85352a163c3a026c423006a012486080552112004481e8123231205ac872803d018e01348af86af246645d40d78ff90112015c264851f22f6581406e90031f55015e01a90c102d6439400880c71c8a40f2026c42301d501268608011207a01c40b74035802200d4211811b028e51ec06d801b0032063c0168e69075d00d62118011207a0154844819121ca031c0d391750a26462401a84c90a0603ac8bd86d722be0794747403580aa4224008903d01c2048c00fc07b0209004600880e300aa42240738011003e460c01a816b0022007c8c180db027e015484491872b6e45fc20b96510a9a126c30c810a806b00d48c38011003e05ac8c140358022059402a908901ce004400f918301b604fc044803500ae02e405e8fab22920164024917b083a116caf7801b08ee008c3e383dc8093007c8c18011027e01648c5875d0f5a1d5c02a9089009a44cc050917f082e01248af831b180102862bd80f4809b004400f918301b604fc02a9089008239c4115841722fe0eec07a87230af207241058295051a0c0c23140358112015484481290eb61d143ab80e70022007c8c180db027e0104ace827d009a452402c918b2b5a4444118801b083a105c8bd917f006a0eec07a848b0e4615e489981c90415013602a908902521d14008801f2306036c09f804117d244cc2cf918b08260894ad6959f0fde44448bd81f31f55007e00881192182007c05b80d9019e034c0008ff91f5600bc0269187081e02bc238917f26b645ec062875725920282062c1192182007c05b801101b200040678ff901a63eac017804d230e103c057807908e245fc1fa802900aa422403b80e705620314ace8be904fa082489940c58022007c0698fab0232430405b80d90002033c7fc802f009a461c20780af08e245fc9ad917b088201e41fa83b90e861f0421e84ed007902be02a908901ce50e43a187592c9a56dc112821722fe462c1fc9132809b004400f80791591007e02a9089023243040738011003e50940998503143e04e421386d708ca0d148c584ab22be579c0ce8330803f00440b29187081e01548448041003e04a40268fab29261d5439f88230fe2031408c90c1010a039c0088f39015e56fc158811722fe136c9ad8169007a05c48bd404d803e004409e9187081e015484481290232430407380411e7201b48bd8035009a3fe404480bf06a61cdc392873122fe1d6c39f87f10562045c05784db02d200f40b8d18b033a120c27991750b6e16d418e855d2f5105a6008813f00aa422420d89690b0a08bc11c833522bd01360cd8010803f04f48c381192182004409f80552112084c0268fab00da45ec00f918b12d245fc1a9816583363fe2026c213002204fc0b28439088245ec13f81e5009a0c04280918a82cb084c00880552112461c09481192182039c09f819d033645d47fc816522be0a2c18c918b123e25a40b8416580220eac0008285043a1d048888301005904f623d843b007904ce09f85048233596c00840e3acb64302030c72500bb1d54158401f844a088402e401182424304030801f230e439402a908901c6462401e931300223eac08c84dd014645fcb2884170da60fd41c086f3004e005408840e381c6461a090d6a11f9d0186030801f230e4394289918901c714e401e4061803e4394860824f02d24624030801197324cd40084061a62600f200fd0e500aa4224020814301c6062c089810d2bae0f848c482dd004e007c127850900c25634abd8503231639ac8bd86d7061a031c01a8eb322bd038e01e90e5018e050c02a9089024a0104030917f0a0a1e5c28182b307fe109c8bd9183231600d401f911101c65d9c8af40e3861a523a06ed0e50872116c22c8fab092e3dda063c0c1018e3eaa038c5231ead01560cb805480bb) (ReplayFast.packedGroup 6 0x9c413981730e2a0244123957b01fe4d1c31d838d033e06245754053a40608cc0298a0900421b5ca0992050151001e36b8145000e00441d39335016e185c0bf8e8104e502de36b8007028a4cd41d392030656121405b91e1192d02de0359203007a00340d986bf0c5a189438a81130a3a02dca5e8ae6816f16a447082eb20ad001e01e83a7001a02dc1a091e100d608ec11986d711420a6c1b68d8902e6229452394992b76315400340b7874e0e8462f86d7028a00441a580b705361a6c19580ff0a2218ec25a859104f102de1d0927d277a4dfc0c680ff091a0d22057c7c701da4e7a055c29f069203fa033c0670cd1028629086a5119e1b2498c8095110a506c39381792891027e43c888726e502563fa87f9238621e49b94089805a01aa042c281215901fe0b084e080f70a9456840718f7a0dca037c38b059e1b2c07c406b80d62a3c0e5806f14fa29fc548803d219a2a02037c03d00d62a3c0e5806b151e14cc53f806f04de2a445c68889104e2a2c33a930d150d01be7148a9080d72a0c0388a7f152200f498c8889110a1f74393806b14fa07b43098525132a4e84037901d150d01ae0f58a9114fe00f498c888b0e56221c40288890f121b2403886390dfa01ac2f085dd07a603fc54091eb094a3254283885b08e229e418e831e80d72a4453f803d00d64c62038ca8b007a2a0454886a50a423e24122406b910a1c9c7008a8080d32b3c0228b2080c30dfc1a28043058606741db405f83b65bea02ec4af078d016e344851680b315b481440578dfe076202ac01106ad014e99a8486809b0e0cb554043875e00441d8403f86f23fc2019cf43125a1494034401180aa00b40199335002100ce1d193868023015401682dd038a065c1d48011007e0eac1d180ab056e0af4161804b06520ffc021836f00663122021c97712e6327c9609167211e44e409382192b66123c8ca805901020134021803480670044155836f0a5200cc621863b00ae00d402993df18821a8c0e68c3c80af25244a28fad000e166406f4055838a065c1d48011007e0eac1d1803d154e227444c8055154a4784549804906da0adc15e82c3009614441948aa107fe459c8479139024e0864ad9848f232a0164040804d00862a8a02ac3a306fa00fc5538055056e144202ac03f0ef62a8c1d49203153e0aac47882c3154101265498a7906da2a9201fc057007e04fc1d583a3212a043c024802500a9015e02d803f027e0ea41d583a3012e0434a918057004a04bc02485351abe5e5c904405b807e4cd4ab04057a33615fc8b7404d80b2020437b404988fa12ca01fc3a3075600fc024819708f9012601f83a907460754024805706be0adc07f82930099015e0eb805480930ea41d5802d056e0ca201fc19100920ea400883ab0746459c01f90c5111e1d243b08057211e066c3c08ffc80af0eac1d1916707520044173812d03263ff404484d680ab0adc6af405383be1a24347806b0de101260cb8048809b0e2455e40498746412480683ab2015010e8b391990db2467201fd0c502da412201acca306de3112003c5a90c5a183c35f93890bae3cf47d6855510f621e4439840b043a209c40a91c303c61a7492980cb026a0b94003838f116d00c63079510803f109c117400d801a004406390e48023003405b819b1ff202fc05c80bd23063eac8a480112312007c2f88715012d007e231845508d5004608086590a810036018915f007a00d48c3800d09da007c98980431ff201548448011207a03841d580010322067415890c122ea1d6c04482852e7900c60088035001a5c8c01e918709da007c8c1840f00aa422481e80e1024600c4020832b03ca0182006c0552112004481e80e10246012401a918700aa422402684dd22fe007c8c1840f002240f4091803100821d3c39a803f22be0ba410c8223044e444489991492316073c2c3832f001a09948de828d058d00fe02a90890082004481e8031024600d48c3801f2306103c3a78735009a13748bf803d007e4c4a026c035230e01548448011207a0384026805d0e91013602a9089002240f409180e10093041403d8106803f01548448011207a038409180570092439408d801e809300f402b804d22fe105c01a918700aa4224008903d01c2048c02080db0a9a126c30c8439009213c49ad83f52ca248a48bd83b90c7e0efc72083cf058e006c3df81450ea6457c0838223261609648a4404980ae01548448011207a390c026917f082e0644024404d806a461c02a9089002240f407081230082101426e8057009a017c06d805322f6016c038843908de01ee16e802c80e307c424c405b806a461c02a908909ba1014008903d01c2048c27f94a100b610e42d7979d2315017e008903d00aa422408d8e4280af11ec01a9187002240f4b9184c3098e462422c81f707c5014e20e805e808700f401a804322fe015c029405f842607940a2801a80af00d48c3805521121374068819b006a461c008903d00aa4224872811b0a724624721972308b2151a021c03d006a461c008903d00aa4224021805703364394989853901a2105c24d918908b25c8c7214057808600d48c380552112004481e80e1024613b49ad917b020a1d3c3e4805301a2105c406849b077210e421e4043806a010c029c19b2625010e0d28417009100fe1d58001042e089410e91332316)))) (q (q (ReplayFast.packedGroup 6 0x2dc0e085c501fe154c71b93f500d5041e98c8a9681cb183c03894bf00c201aa061c2c3142e01ac9e69047159212da038c03d157a15840388aad00ca158406186a5028a4ddc5a98aaa80e300c40618aad0d4a05140388ab900ca073425284ed012a2adc26783d3079203fc419863b1566197c9304071818601c4559860f020d01c60618aad028a189c0b98aab0b221afc34d8b8d0a9e5ebc4438095102a4afcb6f8895114603941738070820f2ab40618e0110e6470c5c68aaa81bb07bc1cb87c701fe16cc58b407f86aa22141b686792532472a01ac02d006a042c2b893f703620dbc0064035805a4fdc016837f05b20034099812d020e0e3411f8631006a21840ba816701ba4e6403f4133805a0dfc00682d90a520dbc6888133070e00d43d58cd882670dbc016837f05560ecc02181c7038a259c01a80af05065e6a06ecafb007a04cc2948df301ba33941b7806f18f1037601681330a520374442872727120dec6ef40dd9be651049de8b7c80c73c840ba81812141017e55382cf15e2129408786a50f32017c02b96eb0a962c7458a85bb1f221ac40ed86f1065624d471b806a80bf043c3698b1d154e0b3cb754031986e2aa401889971952037402f836906e22ee40318cb5195e03743058cbb170e5b1c0da408b83de1f1c2d981b080c7265c65d943f2df632c4904893b036201843358cb680bf32a4018899700be32d46578cbb01ba14a44379295196e221439393bb12c62ee45018cb080bf32ec36582b501ba182c0458cae806332ec0c58aa9006232d493a80dd110a1c9c4988bb900be07bc658405f81ba1a8c442872700bd00c6554818b197632a431c86cb01ba00c41b483711772018c0f783871962494c44488292d0900c665d8ca90c721b2c06e818d0b7232c43518030831b32ec5548ca901ba062c365818d196e21bc657418d997632a431c88ed07ca1c6444487e7075a5394214933c831732ec0d8838f031632d45548cbb01ba1eac0c2418b997606c41c78ca90c721b2c06e863f195e494c4438885102a1c9c0c294f7196216e439087c7196e27845dc41898336060c008819d293e140c50f8025087e1b4c10680aa830700442b8802d0a060d1477a415785fe00b206bd63b04e24d1c6c497ab084a035a040c1430101047e07a82cf0201005e08f801680430084012827a800b00140ab407f800a01fa019c005006500d60028034809300140244069800a01a20bfc0050abd05c60028b9282df00141e0416b800a40da0b4c00509cd05960028b9882c7001418a4161800a203a02cc00500b105460028b3e829300145234145800a3e3a0a0c005176d04f60028a48827300145064135800a35ca099c0051be104b60028d0e825300147054127800a2a92091c00515dd04660028b1a822f00145674113800a2c82087c0051651042e0028b9e820f001471a4105800a344a081c0051bd904060028c9e81fb001470d40fb800a363a07cc0051c6503d60028d0a81db001471340eb800a2932073c0051769038e002853481bf00146a840dd800a32e206cc005162503560028cfc81a700146e34047800a359200ec04704aa03ec1b38435086e0b6c00e401f828e007a068c25b066d025e0028096814f029c67840cf9ace13b46ba40cb85ee077a05ec4a50d52015a042c0bd0109031e0488042818b0d340308701206d022e294870a80ef1bf48e193a50e71017e265978880a716642d487c7017101363078b0e802704ac0094005a66a00b40024045947a52cc1c78c3a800b001402294d900d5011600289cf000a013407f8045018a1afc902931506d221240b94005800a0314022838323fa0b0c0298689076e017c06a92772bf500160028acb0c4a0e0c0268005018a01143bd807b152a092c986829327f22b1a026c005018a1dec03b82a500ee0e44026407780ee09441c8852c80ef0e0c3bd807713d6325a03bc77b018a09e4022807700d614cc97e893702e60b7c0634077a77a536402fc0c5000a1dec15240058116185c02291fd002a01ac35a8439018a1dec065817300be03fcb4b977b084a5e7403b80050ba9017e01e86bf0c7621241c6836924a62224414805f219a31ac573405f88722b64569805f1071032e4f691fc81170314022808b007a2b6c8668aea818f03a405c40c5818a47840df40c5a66a00b2022d335005a1dec16c877b018a0d4402281dd159903163bd80c501fa2ae2062c77b018a13a456640c58ef62b7459386390dfa2bb42f5843907065bec9018313162224ec0e983bc817f067402140bd850242941438fd0817331cc05bc0b9192200f46498a9f0a521b244b08965016e323c34d84f3013e4ddc29f81bb102a228c06486db0dbe1044113802d05ba56ca05bc0b919222a7c05b8c4106de15c400640b7816e052464640b9816e32342f5802d153d02de6498a9f18e602dc647803d005a2ad4442877b0e4e324441a94c327ee310205bc02d18e600f405b80b910163144a6c8c90817302dc2798cec816f14a42938c9118a25364016409186860d0400d4053a66a014c1618053055601ac90186bf065600f431287150a3a02445878ae70c5a1f344358827240a0bc456340918d421afc05b862d012102de00686bf15d616443e6886b10ca20a43fb920515960f3441c82eb03a102462d48fca80a7014c03586a124060cac93291d90c4a) (ReplayFast.packedGroup 6 0x1e01e80f9020610e4002835101ea047c00380d30da20e2c38e888b0e56221c40287a11112492409e80eb09da01ec2838c95273214fc07e811507ca0324201936b01da00dc95d932903f60c92003c1510225000e02181ad00a2009413182c3056e004400385730462012c1cd800d073e06bc226800300563e5c7f3802f0106027439e874d0eb2248c08e90210012440c00785c902b659bc1e183f6801f109c02240098082089c6ce85ef21fa020487f40038082098c7d9876b0eaa1df4004803f1cfa24fc001800f00a6086410192870af20fa41ff83fb1f6900fe18d805280131db4964876b0eaa02740048083127e517c01f4053a8be3e82028c02504c600440038573009641ac7c280c103721db4964809d2896020c82e81a31f9900ae6f28f0c804b0e4c0d382c3004a0e6c0154025800e0e6c006839f00220144029805b20da0c6c882929b004a022417381112049016e003839b00ba0032029c04b000e0e6c00881a9212a014c85090cf20421f4c44881c91c2d014e006805d00d1014616182b70096001c1cd800d070e0044155814100a606a484a805100b601a68518fe90dba4092029c39b001a050416182b70096001c1c38011055601a402d906d2146014c49c95691f39016e1728bb301ce2e945d58b2b0c5a08fc02d4069a19e0176172808880a340848508051219d016e10f813106721e9c3d487750ede079ca1681bd29ee1e1c1444053a19e41b47f48fe12145012e1cd8011034e093c016826307360b0c015c4650055001e1cd800d073e0044870800707d6061c0b3817d21763e9cb2095d7147e00f2003c1a7073e001c0d6907e800f0e7c85d83930022438409281af1fe202ec0dc876b0eaa001c7d840458286012a015c01102f6016c006802b02e2004402e81650a26140c01e853702ce01a487f402b80b600ac006836f088a0b0464b81fd0c160adc07f9759110a1c9c700803c8057016c03880450a5e18a4155802b0d7234443059789056e21ec0d888270c621934024c5990b525b8a015c05b001a01c4022852f0c520054024835118860adc0a792731042221c442802b0e4e189c9c48cf929be338a024c52f0c520aac316978924ba21cc8e182b7036249cc0298c44808b016c314821519ba01ac28e8049056e0112035c60b00b6336461d86c5002a00441558497056e09a412d804527f2383c9d38cd280bb144c127405b903e23ac097839f0cf500e60168af880630074021401f866e18fc229401d86ee15c4019401b830600cc1c9801b01c6057400e401b830600cc1c981c70022006c00f819b0155006e0c1803300320e4c28181970312051c0e1805b0a0a107c20c842f02ba03c200cc1470032036c211801b068e0064211947a80330064281402b80620dbc0b440198742051c00881c7068e006403283a7208e00f401986b7083e057ca8e8159004600ac07180a9088600e2015c02b00b900e65658039022e2b4444d818480d3058401e4065868a00b202fc52906de01ba026c02d0065012666e8c3b2f36335a019c065000f001c222800700e2043c019834500d60124591805f2089012603880070066026c02486e72d8203fa019c03d00662c8c02480ff2d820e54077835880932a9c08780c5016500ce02f810f27da2bc2003c0070066049c034804901b207bc3e38397009a03fa024c03300e2049c0248113108e221c091807b8a9602f2034c03300e20124089800700d601a43138127108e221c16786ff00f603fcbcb81190132048a03dc6c902fe048c252899d01b20cb4120404d8b660462024c033000e039408c817f03d202b407f4033800e1b240388033009a01ac02482cd0d4e514407f8a970c725444305860f1542070405b404d8066001c0308aa11532226c01e4033800e01c450b806b068a0dfc1c586c90066013431692550c1622244438885104e474c051803d08621b2403f807b0296091441e809701fe0adc2bb40a3802a07d4a6b83d7016101fe44d86c900f62b9c122854b0a3a015c251851a809b001c0388a1700d6018401e807107161b2438e88850e4e285c035800701ba01347008aea8067001c0388a1700d60e2c167803301fe07bcbcc807b00fe028c05c92712f362ba40728aea81730614292803c81470b3c36484a511fe148401e407f80f61b245738ac7094a14ac2f1407b8d461a945734033800e01c450b806b068a0dfc030927307b20aa4442814b0e4e00f401980e31c024e2463a80f2800f01fc161803d0d9201c400380ff071a18ec929888b0e562214393817106aa01ac1bf80a30582030ca7b87db02f602e4997807a817302e40748b1080ff00f40b88c9711360b02003c17100e2001c03f806b06fe0b241ca819b27e5001e0b88007007a01c41c5824704ea2a5c0f6846d00f5001e01e807103c249844428727000e01ac0b8904506da51245754007870e0dfc9f98043000e09d2085c5210d4a025426941078cde4ee2072c6d30135030e0d980970a850136305804c816700f46d1929f10fe2234a24927315e1026e06180e505860e54b6080b30135039616180ff0c364c040bf40c380ca030c0728b150c1e2a9c01e8071020e03fc320805f132a0f2c568405f80be21e2083c0610aa201aa072caa7058601c435881c10b8a5db407f86f11c6e2c74195816b05a1030e03880c3020e22148e9872701ca)) (q (ReplayFast.packedGroup 5 0x1b5c16e803308f60e14064853d05ea548c99d8307223245b48d785ab043e100c758400b80660014289803d00a600b4287800f010e1b4c0058a29068a01440d68030801700bc019802d086211eca91933b060e1bdc01f80250056014423483df0046009c014810d041a01d401d80b500d2097c005405184be1bdc218847b00f6014402e89592ad2002a007c03d000a144c0198053008e00b4127842d08c2548c035847b0a6e4c4c0b3824f005a120c2e4835b001e023406692310169014e23d80570ae20034241853702aa059c87f4047806600b42878513000a11ec00a8033008e01e403e841b0dde1b4c1fe8027021a28a42168267145a019a023c01500660fec36986f3010e0e04216400f997e04d462c805f1ae900160198571000900260238c8b10e6470c94180ce800b06740cd81910066071c0e2803d0036004423d8005011200bc033805300120034007856881130644016801b090635540aa8568800b00cc01693f7002a00f4008851d08f60c1435e80bf00ca1b540028483001a09740b78211048900ee017803a810f005406582c4806747840194047808e13b409a40858d7e5bf2007c03d122202140b6800e803f0c3ca2d9654800b007c002408381ae0012040c137000901fe32380a680f70344002406780ce0012030c061000901de0cc800480e70bf40024071896e0012037c1f1000901ae623800480d30b0c002405d88f2001202dc6470a81015e09d800480130024002405580aa0012029c093000901462368004809732cc0024045a08e0012020c0ef0009001e0038004807f01cc002403baef6001201cc63f000900de30d8004805f1864002402b8b9a0012012c5cb0009004e24a8004801f393401d400985860cca003c2c31a9900160038009000e0854002800700134fdc0db40058012001c002800f009a367c66b8dc90da20b3c3dd94510a1a07bc5b9400f829200240028033007a0dbc2948ce31a1a003c67c938910e6470c98c8cc6801f022c1cb8996801331a4003c005007a148435280070012129427688cf0d92042c04a9377013e04ac92f91eb100a1024064924309c60eec070800f0026270c0508179289221cc8e1871d252a0c7425683f080270b2c45c8012801f027c37d807710b621cc08340098072002400293f719c60dbc57c4009800a001c3528009180a4fdc67187bb18ed002616e8038800f021c00293f71a1a2c8c00388791a85001e6f784a506fe4fdc686800516460dbc79a86a500ae3282001c003076d0016080800527ee00b40894005820603d407c800507160d440038129022603ec06f802d147222243f385d101da0e5c07e8d0101a5) (q (ReplayFast.packedGroup 4 0x15421740058002000c006801d0306355401b80070096029400282c700721b540078016800b17ec1848004801b000c00e842c800f001c00686030bfa000403980710099001e00680010082001a006c0010006478402b804d061200042fe800580ee05da001c0010006015c030802c800700b400a815700320004008800d0006071c0488013000a112200ac571017d00460718002801b000c09f806d002200b4000801d273e02fc40880828007000c00680010102478c34683f307025222006c00100ad000e001802d002a04fc00f4003810200060108003005a15c40c8819d032e066c00693c3007a00a400081c7038a006c013804307fe0cac011802b00860cac02793c30a2a02bc02c8163218a4664012908f055a0abc0a684fb09e604e49924023804600ae28a8034804714a4011402980220082013c1c7018d008601e80030ae200840068513049e016c281853702ce43fc87e800500fd009606a88df0209008e3d7869b10160dbc43c8049010a511a010c57101ee008400185710bd2023c2c4904b0a320a9c5b58ea880430074031800c800700740108065000500860ce80650085003e01480208017046c0a98c848013000c022933e800b00cc0028513007a014c023802d0a1e14740078369010e1af436980230016120c00490fe8047) (ReplayFast.packedGroup 1 0x66042400e8005000604840008005009a01ac01e80690012002a002c1910007000400e802d00de00040068003061205dc00283d5095e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34478 : (runProg 6 (evenMask 217) (s34478,get4 s34478 0) p34478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h86 h91 h96 h106 h109 h111 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u111 (R u109 (R u79 Z2431 79) 109) 111)
  have u107 := (R u111 (R u109 (R u79 Z2440 79) 109) 111)
  have u103 := (R u111 (R u109 (R u79 Z2442 79) 109) 111)
  have u127 := (R u111 (R u109 (R u79 Z2443 79) 109) 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s34478 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R (R Z7021 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z940,(R Z4599 u107 107),Z940,Z940⟩,⟨(R u4 Z1822 4),(R (R Z5383 u107 107) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z5843 u112 112),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3880,Z7248,(R u68 Z174 68)⟩,⟨Z1134,(R (R Z4789 u78 78) u106 106),Z1134,Z1134⟩,⟨Z2035,(R (R Z5489 u91 91) u112 112),Z2035,Z2035⟩,⟨(R u57 Z2929 57),Z6130,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z459,Z4244,(R (R Z7485 u64 64) u128 128),Z459⟩,⟨Z1328,(R (R Z4883 u78 78) u112 112),Z1328,Z1328⟩,⟨Z2267,Z5577,Z2267,Z2267⟩,⟨Z3158,Z6442,Z3158,Z3158⟩⟩,⟨⟨Z668,(R (R Z4368 u91 91) u127 127),Z7754,Z668⟩,⟨(R u96 Z1539 96),(R (R Z5284 u107 107) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2639,(R Z5741 u103 103),Z2639,Z2639⟩,⟨Z3503,(R (R Z6747 u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7081 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z4666 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5407 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z5861 u127 127),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z251 u22 22),(R Z3993 u78 78),(R (R Z7306 u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1177,(R (R Z4809 u78 78) u91 91),Z1177,Z1177⟩,⟨(R Z2082 u112 112),(R (R Z5505 u91 91) u127 127),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2950 57),Z6194,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,(R Z4276 u106 106),(R (R Z7577 u64 64) u128 128),Z546⟩,⟨Z1358,(R Z4899 u78 78),Z1358,Z1358⟩,⟨Z2360,(R (R Z5665 u106 106) u112 112),Z2360,Z2360⟩,⟨Z3317,Z6514,Z3317,Z3317⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4408,Z7801,(R u111 (R u79 Z744 79) 111)⟩,⟨(R u96 Z1638 96),(R Z5311 u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2670,(R (R Z5758 u106 106) u107 107),Z2670,Z2670⟩,⟨Z3575,(R (R Z6817 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3800,Z7138,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4704,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1937,(R Z5425 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2836 117),Z5974,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4026 u78 78),(R (R Z7361 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R Z4839 u78 78) u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2148,(R (R Z5535 u103 103) u112 112),Z2148,Z2148⟩,⟨(R u57 Z3001 57),(R (R Z6290 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4311 u127 127),(R (R Z7642 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u96 Z1431 96),(R Z5218 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2476 u47 47),(R (R Z5692 u112 112) u127 127),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3384,(R (R Z6598 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4528 u103 103) u112 112),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R Z5333 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2699,(R Z5781 u106 106),Z2699,Z2699⟩,⟨Z3620,Z6888,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,Z7192,(R u4 Z158 4)⟩,⟨(R u86 Z1113 86),(R (R Z4769 u78 78) u91 91),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1968,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1968,Z1968⟩,⟨(R Z2906 u128 128),Z6054,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R (R Z7443 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1291,(R (R (R Z4858 u78 78) u103 103) u127 127),Z1291,Z1291⟩,⟨(R Z2210 u47 47),(R Z5554 u107 107),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3076,Z6358,Z3076,Z3076⟩⟩,⟨⟨(R u109 Z645 109),(R Z4345 u91 91),Z7699,(R u109 Z645 109)⟩,⟨(R Z1496 u125 125),Z5256,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2581,(R (R Z5713 u103 103) u106 106),Z2581,Z2581⟩,⟨Z3441,(R (R Z6685 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R Z885 u22 22),(R Z4566 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1763 u106 106),(R Z5362 u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2725 53),(R Z5805 u107 107),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3680,Z6940,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R (R Z7036 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z964 u91 91),(R Z4611 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5388 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2754 53),(R Z5847 u112 112),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,(R (R Z7256 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1151,(R Z4794 u78 78),Z1151,Z1151⟩,⟨Z2044,(R (R (R Z5493 u91 91) u112 112) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2934 121),Z6149,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z466,(R Z4252 u127 127),Z7510,Z466⟩,⟨Z1335,(R (R Z4887 u78 78) u112 112),Z1335,Z1335⟩,⟨(R (R Z2292 u106 106) u107 107),Z5581,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨(R Z3181 u64 64),Z6466,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z672,(R Z4382 u106 106),(R (R Z7765 u64 64) u128 128),Z672⟩,⟨Z1564,(R Z5296 u112 112),Z1564,Z1564⟩,⟨Z2657,(R Z5745 u103 103),Z2657,Z2657⟩,⟨Z3540,Z6769,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,Z7098,(R u65 Z33 65)⟩,⟨(R u68 Z999 68),Z4674,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5411 u127 127),Z1871,Z1871⟩,⟨Z2806,(R Z5865 u127 127),Z2806,Z2806⟩⟩,⟨⟨(R Z276 u78 78),(R Z4001 u78 78),Z7326,(R Z276 u78 78)⟩,⟨Z1181,(R Z4814 u78 78),Z1181,Z1181⟩,⟨(R u57 Z2093 57),(R Z5521 u103 103),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2954 57),Z6218,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4290,(R (R Z7587 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1367,(R (R Z4903 u78 78) u127 127),Z1367,Z1367⟩,⟨Z2364,(R Z5669 u106 106),Z2364,Z2364⟩,⟨Z3335,Z6542,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z748 79),Z4416,(R (R Z7817 u64 64) u128 128),(R u79 Z748 79)⟩,⟨(R u96 Z1646 96),(R (R Z5316 u91 91) u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2677,(R (R Z5769 u106 106) u112 112),Z2677,Z2677⟩,⟨Z3583,Z6844,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R (R Z7144 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4713,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1946,(R (R Z5430 u91 91) u127 127),Z1946,Z1946⟩,⟨Z2878,Z5998,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z352 4),(R Z4034 u78 78),(R (R Z7391 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1235,(R Z4844 u78 78),Z1235,Z1235⟩,⟨Z2154,(R Z5539 u103 103),Z2154,Z2154⟩,⟨(R u57 Z3011 57),Z6306,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4315 u91 91),(R (R Z7651 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),(R Z5224 u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2480 u64 64),Z5699,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3412,Z6634,Z3412,Z3412⟩⟩,⟨⟨Z811,(R Z4539 u103 103),Z811,Z811⟩,⟨Z1712,Z5337,Z1712,Z1712⟩,⟨Z2706,(R (R Z5785 u106 106) u127 127),Z2706,Z2706⟩,⟨Z3637,(R (R Z6900 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3861,Z7198,(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),(R (R Z4774 u78 78) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1973,(R (R Z5469 u91 91) u106 106),Z1973,Z1973⟩,⟨(R Z2910 u128 128),Z6078,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4199,Z7455,(R u1 Z402 1)⟩,⟨Z1302,(R (R Z4863 u78 78) u106 106),Z1302,Z1302⟩,⟨(R Z2215 u47 47),(R (R Z5558 u107 107) u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3088,Z6378,Z3088,Z3088⟩⟩,⟨⟨Z656,(R Z4352 u91 91),(R (R Z7711 u64 64) u128 128),Z656⟩,⟨Z1500,(R Z5266 u103 103),Z1500,Z1500⟩,⟨Z2601,(R (R (R Z5718 u103 103) u107 107) u112 112),Z2601,Z2601⟩,⟨Z3456,(R (R Z6710 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u86 Z891 86),(R Z4574 u106 106),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1773,(R Z5367 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2731 53),(R (R Z5810 u107 107) u127 127),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3686,(R (R Z6958 u64 64) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,Z7058,(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4616 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1837 4),(R Z5399 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R (R Z5851 u112 112) u127 127),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3982 u78 78),Z7272,(R u65 Z207 65)⟩,⟨Z1160,(R (R Z4798 u78 78) u127 127),Z1160,Z1160⟩,⟨Z2052,(R Z5497 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2942 121),Z6162,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4258,(R (R Z7530 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1339,(R Z4891 u78 78),Z1339,Z1339⟩,⟨(R u111 (R u109 Z2323 109) 111),(R Z5585 u127 127),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z6489 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4396 u112 112),(R (R Z7781 u64 64) u128 128),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u96 Z1581 96),Z5301,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2661,(R (R Z5749 u103 103) u127 127),Z2661,Z2661⟩,⟨Z3548,Z6784,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,Z7118,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z4685,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5415,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2810 53),(R Z5870 u127 127),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4010 u78 78) u106 106),Z7338,(R Z307 u15 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4819 u78 78) u112 112),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5526,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2974 121),Z6246,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4298,Z7593,(R u4 Z563 4)⟩,⟨Z1403,(R Z5198 u106 106),Z1403,Z1403⟩,⟨Z2368,(R Z5676 u107 107),Z2368,Z2368⟩,⟨Z3352,Z6555,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),(R Z4475 u106 106),(R (R Z7832 u64 64) u128 128),(R u79 Z752 79)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5322 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2689,(R (R (R Z5773 u106 106) u112 112) u127 127),Z2689,Z2689⟩,⟨Z3589,(R (R Z6862 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3829,Z7163,(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),(R Z4718 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1950,(R Z5448 u91 91),Z1950,Z1950⟩,⟨(R Z2884 u64 64),Z6014,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4040 u78 78),Z7413,(R u68 Z367 68)⟩,⟨(R u57 Z1250 57),(R (R Z4848 u78 78) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2158,(R (R Z5544 u106 106) u112 112),Z2158,Z2158⟩,⟨(R u57 Z3015 57),Z6322,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4327 u91 91) u103 103),(R (R Z7677 u64 64) u128 128),(R Z620 u15 15)⟩,⟨Z1453,Z5229,Z1453,Z1453⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5703,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,Z6654,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z843 65),(R Z4548 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,(R Z5353 u106 106),Z1735,Z1735⟩,⟨Z2714,(R (R Z5796 u107 107) u112 112),Z2714,Z2714⟩,⟨Z3647,Z6920,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3868,Z7221,(R u68 Z166 68)⟩,⟨(R u86 Z1123 86),(R Z4780 u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1984,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1984,Z1984⟩,⟨(R u57 Z2917 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4216 u106 106),(R (R Z7467 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1311,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1311,Z1311⟩,⟨Z2247,(R Z5569 u112 112),Z2247,Z2247⟩,⟨(R Z3100 u128 128),Z6406,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z660,(R Z4360 u91 91),Z7737,Z660⟩,⟨Z1519,(R Z5271 u106 106),Z1519,Z1519⟩,⟨Z2608,(R (R Z5722 u103 103) u107 107),Z2608,Z2608⟩,⟨Z3472,(R (R Z6730 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u86 Z901 86),(R Z4581 u106 106),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1788,(R (R Z5372 u103 103) u127 127),Z1788,Z1788⟩,⟨(R u117 Z2737 117),(R Z5814 u107 107),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3697,(R (R Z6991 u64 64) u128 128),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,Z7072,(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z4656 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),Z5403,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2782 117),(R Z5856 u127 127),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z228,(R (R Z3989 u78 78) u91 91),(R (R Z7289 u64 64) u128 128),Z228⟩,⟨Z1167,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1167,Z1167⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5501 u91 91),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2946,Z6174,Z2946,Z2946⟩⟩,⟨⟨(R Z515 u15 15),(R Z4271 u103 103),(R (R Z7560 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1347,(R Z4895 u78 78),Z1347,Z1347⟩,⟨(R u111 (R u109 Z2336 109) 111),(R (R Z5656 u103 103) u112 112),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6498,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z739 79),Z4402,(R (R Z7790 u64 64) u128 128),(R u79 Z739 79)⟩,⟨(R u96 Z1633 96),(R Z5306 u127 127),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2666,(R (R (R Z5754 u106 106) u107 107) u112 112),Z2666,Z2666⟩,⟨Z3566,Z6796,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3793,Z7133,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4691 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R (R Z5420 u91 91) u103 103),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z5958,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4022 u78 78) u112 112),Z7348,(R u4 Z335 4)⟩,⟨(R u86 Z1212 86),(R Z4823 u78 78),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2141,Z5530,Z2141,Z2141⟩,⟨(R u121 Z2981 121),Z6270,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4305,(R (R Z7604 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R Z1415 u32 32),(R Z5207 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2467,(R Z5687 u112 112),Z2467,Z2467⟩,⟨Z3359,(R (R Z6567 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4507,(R (R Z7845 u64 64) u128 128),(R (R Z779 u15 15) u32 32)⟩,⟨Z1659,Z5328,Z1659,Z1659⟩,⟨Z2693,(R Z5777 u106 106),Z2693,Z2693⟩,⟨Z3596,(R (R Z6873 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3835,Z7182,(R u4 Z152 4)⟩,⟨(R u86 Z1103 86),(R Z4726 u127 127),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1961,(R (R (R Z5455 u91 91) u103 103) u107 107),Z1961,Z1961⟩,⟨Z2895,Z6034,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4045 u78 78) u127 127),Z7429,(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z4853 u78 78) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2162,(R Z5548 u106 106),Z2162,Z2162⟩,⟨Z3072,Z6342,Z3072,Z3072⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4334 u91 91) u107 107),Z7688,(R u79 Z639 79)⟩,⟨Z1471,Z5233,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5707 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,(R (R Z6670 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨Z859,(R (R Z4556 u106 106) u107 107),Z859,Z859⟩,⟨Z1750,Z5358,Z1750,Z1750⟩,⟨Z2718,(R (R Z5800 u107 107) u112 112),Z2718,Z2718⟩,⟨Z3672,Z6928,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3876,Z7238,(R u68 Z170 68)⟩,⟨(R u86 Z1127 86),(R (R Z4784 u78 78) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2003 u47 47),(R (R Z5478 u91 91) u107 107),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2922 57),Z6114,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4234,Z7474,(R u65 Z428 65)⟩,⟨Z1316,(R (R Z4872 u78 78) u107 107),Z1316,Z1316⟩,⟨Z2255,Z5573,Z2255,Z2255⟩,⟨(R Z3104 u128 128),Z6422,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z664,(R Z4364 u91 91),Z7744,Z664⟩,⟨(R u96 Z1530 96),(R (R Z5276 u106 106) u127 127),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2613,(R (R Z5735 u103 103) u112 112),Z2613,Z2613⟩,⟨Z3493,Z6738,Z3493,Z3493⟩⟩,⟨⟨Z917,(R (R Z4586 u106 106) u127 127),Z917,Z917⟩,⟨(R Z1815 u107 107),(R Z5378 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2742 117),(R Z5839 u112 112),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3710,(R (R Z7000 u64 64) u128 128),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R (R Z7026 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z941,(R Z4601 u107 107),Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z5385 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),(R Z5844 u112 112),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3881,Z7251,(R u1 Z176 1)⟩,⟨Z1135,(R (R Z4790 u78 78) u107 107),Z1135,Z1135⟩,⟨Z2038,(R (R Z5490 u91 91) u112 112),Z2038,Z2038⟩,⟨(R u121 Z2930 121),Z6133,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z461,Z4245,(R (R Z7488 u64 64) u128 128),Z461⟩,⟨Z1329,(R (R Z4884 u78 78) u112 112),Z1329,Z1329⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),Z5578,(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨Z3178,(R (R Z6446 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨Z669,Z4373,(R (R Z7758 u64 64) u128 128),Z669⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5292 u112 112),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2645,(R (R Z5742 u103 103) u127 127),Z2645,Z2645⟩,⟨Z3505,Z6760,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,Z7093,(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z4668 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z5408,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),(R Z5862 u127 127),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z254 u22 22),(R Z3994 u78 78),(R (R Z7319 u64 64) u128 128),(R Z254 u22 22)⟩,⟨Z1178,(R (R Z4810 u78 78) u91 91),Z1178,Z1178⟩,⟨Z2083,(R Z5506 u91 91),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6206,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4277 u107 107),Z7578,(R u4 Z548 4)⟩,⟨Z1361,(R (R Z4900 u78 78) u127 127),Z1361,Z1361⟩,⟨Z2361,(R Z5666 u106 106),Z2361,Z2361⟩,⟨Z3319,Z6526,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z745 79),Z4410,Z7806,(R u79 Z745 79)⟩,⟨(R u96 Z1640 96),(R Z5312 u127 127),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2671,(R (R Z5759 u106 106) u107 107),Z2671,Z2671⟩,⟨Z3577,Z6825,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,Z7139,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4705 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1939,(R Z5427 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z5978,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4028 u78 78),Z7365,(R u4 Z346 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z4840 u78 78) u107 107),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2149,(R Z5536 u103 103),Z2149,Z2149⟩,⟨(R u57 Z3002 57),Z6294,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4312 u127 127),Z7646,(R u68 Z587 68)⟩,⟨(R u96 Z1432 96),(R Z5219 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z5696,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3385,Z6602,Z3385,Z3385⟩⟩,⟨⟨(R Z784 u32 32),(R Z4531 u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1698 65),Z5334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,(R (R Z5782 u106 106) u127 127),Z2700,Z2700⟩,⟨Z3632,Z6889,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3858,Z7193,(R u68 Z159 68)⟩,⟨(R u86 Z1114 86),(R Z4770 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1970,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1970,Z1970⟩,⟨(R Z2907 u128 128),Z6058,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u91 91),Z7449,(R u1 Z392 1)⟩,⟨Z1294,(R (R (R Z4859 u78 78) u106 106) u107 107),Z1294,Z1294⟩,⟨(R Z2212 u47 47),(R Z5555 u107 107),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3078 u64 64),Z6362,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z653,(R Z4346 u91 91),Z7700,Z653⟩,⟨(R Z1497 u125 125),(R (R Z5258 u103 103) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2582,(R (R Z5714 u103 103) u106 106),Z2582,Z2582⟩,⟨Z3443,(R (R Z6686 u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R Z887 u22 22),(R Z4567 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1764 u106 106),(R (R Z5363 u103 103) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2726 53),(R (R Z5806 u107 107) u127 127),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3682,Z6941,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,Z7049,(R u1 Z13 1)⟩,⟨Z966,(R Z4612 u107 107),Z966,Z966⟩,⟨(R u4 Z1833 4),(R (R Z5389 u107 107) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2755 53),(R Z5848 u112 112),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3885,Z7259,(R u1 Z187 1)⟩,⟨Z1155,(R Z4795 u78 78),Z1155,Z1155⟩,⟨Z2045,(R Z5494 u91 91),Z2045,Z2045⟩,⟨(R u121 Z2936 121),Z6150,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4253 u91 91),(R (R Z7511 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1336,(R (R (R Z4888 u78 78) u112 112) u127 127),Z1336,Z1336⟩,⟨(R (R Z2293 u107 107) u112 112),Z5582,(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨(R Z3182 u64 64),Z6470,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z677,(R Z4387 u107 107),(R (R Z7768 u64 64) u128 128),Z677⟩,⟨Z1566,(R (R Z5297 u112 112) u127 127),Z1566,Z1566⟩,⟨Z2658,(R (R Z5746 u103 103) u127 127),Z2658,Z2658⟩,⟨Z3545,Z6775,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,Z7109,(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z4678,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z5412,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z5867 u127 127),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,(R Z4002 u78 78),Z7327,Z281⟩,⟨Z1182,(R (R Z4815 u78 78) u103 103),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5522 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2955 57),Z6226,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4291,Z7588,(R u4 Z557 4)⟩,⟨Z1394,(R Z5193 u91 91),Z1394,Z1394⟩,⟨Z2365,(R Z5670 u106 106),Z2365,Z2365⟩,⟨Z3337,Z6546,Z3337,Z3337⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4418 u127 127),Z7821,(R u111 (R u79 Z749 79) 111)⟩,⟨(R u96 Z1649 96),(R (R Z5317 u91 91) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2678,(R (R Z5770 u106 106) u112 112),Z2678,Z2678⟩,⟨Z3585,(R (R Z6847 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3826,(R (R Z7151 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4714,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1947,(R (R Z5444 u91 91) u106 106),Z1947,Z1947⟩,⟨(R Z2880 u64 64),Z6002,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4036 u78 78),(R (R Z7394 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R Z4845 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2155,(R Z5540 u103 103),Z2155,Z2155⟩,⟨(R u57 Z3012 57),Z6310,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,(R Z4316 u91 91),(R (R Z7659 u64 64) u128 128),Z599⟩,⟨(R Z1444 u91 91),(R Z5225 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5700,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,Z6638,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),(R Z4540 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5338,Z1726,Z1726⟩,⟨Z2709,(R Z5786 u106 106),Z2709,Z2709⟩,⟨Z3639,Z6910,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3862,(R (R Z7201 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),(R (R Z4775 u78 78) u107 107),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1974,(R (R Z5470 u91 91) u106 106),Z1974,Z1974⟩,⟨(R Z2911 u128 128),Z6082,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4206,Z7456,(R u1 Z405 1)⟩,⟨Z1305,(R (R Z4864 u78 78) u106 106),Z1305,Z1305⟩,⟨Z2242,(R Z5566 u112 112),Z2242,Z2242⟩,⟨Z3094,Z6394,Z3094,Z3094⟩⟩,⟨⟨Z657,(R Z4354 u91 91),(R (R Z7722 u64 64) u128 128),Z657⟩,⟨Z1506,(R (R Z5267 u103 103) u127 127),Z1506,Z1506⟩,⟨Z2602,(R (R Z5719 u103 103) u107 107),Z2602,Z2602⟩,⟨Z3469,Z6716,Z3469,Z3469⟩⟩,⟨⟨(R u86 Z895 86),(R Z4578 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1777,(R Z5369 u103 103),Z1777,Z1777⟩,⟨(R u53 Z2732 53),(R Z5811 u107 107),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3691,(R (R Z6970 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,Z7064,(R u65 Z22 65)⟩,⟨Z970,(R (R Z4617 u107 107) u127 127),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z5400 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2761 53),(R (R Z5852 u112 112) u127 127),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3984 u78 78),Z7273,(R u65 Z208 65)⟩,⟨Z1161,(R (R Z4799 u78 78) u91 91),Z1161,Z1161⟩,⟨Z2053,(R (R Z5498 u91 91) u127 127),Z2053,Z2053⟩,⟨(R u121 Z2943 121),(R (R Z6165 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4265,(R (R Z7538 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1340,(R Z4892 u78 78),Z1340,Z1340⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z5586 u127 127),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6490 u64 64) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4397,Z7783,(R u79 Z736 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5302 u127 127),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2662,(R Z5750 u103 103),Z2662,Z2662⟩,⟨Z3550,Z6787,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z4686,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5416 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R Z5871 u127 127),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4012 u78 78) u106 106),Z7339,(R u79 Z315 79)⟩,⟨(R Z1207 u32 32),(R Z4820 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2137,Z5527,Z2137,Z2137⟩,⟨(R u121 Z2976 121),Z6250,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4299,(R (R Z7596 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1404,(R Z5201 u112 112),Z1404,Z1404⟩,⟨(R u109 Z2382 109),(R Z5677 u107 107),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3353,Z6562,Z3353,Z3353⟩⟩,⟨⟨Z758,Z4498,(R (R Z7836 u64 64) u128 128),Z758⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5323 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2690,(R Z5774 u106 106),Z2690,Z2690⟩,⟨Z3591,Z6865,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3830,(R (R Z7166 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u117 Z1065 117),(R Z4720 u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1952,(R Z5452 u91 91),Z1952,Z1952⟩,⟨(R Z2885 u64 64),Z6022,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4041 u78 78),Z7418,(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4849 u78 78) u103 103) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2159,(R Z5545 u106 106),Z2159,Z2159⟩,⟨(R u121 Z3027 121),Z6326,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R (R Z4328 u91 91) u103 103),(R (R Z7681 u64 64) u128 128),(R (R Z621 u15 15) u45 45)⟩,⟨Z1459,Z5230,Z1459,Z1459⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5704 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z6657,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4550 u103 103) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,(R Z5354 u107 107),Z1736,Z1736⟩,⟨Z2715,(R (R Z5797 u107 107) u112 112),Z2715,Z2715⟩,⟨Z3649,Z6923,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3873,Z7223,(R u68 Z167 68)⟩,⟨(R u86 Z1124 86),(R Z4781 u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1998 u47 47),(R (R Z5475 u91 91) u107 107),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2918 57),Z6102,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4220 u107 107),Z7468,(R u65 Z422 65)⟩,⟨Z1312,(R (R (R Z4869 u78 78) u107 107) u112 112),Z1312,Z1312⟩,⟨Z2248,(R Z5570 u112 112),Z2248,Z2248⟩,⟨(R Z3101 u128 128),Z6410,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z661,(R Z4361 u91 91),Z7739,Z661⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5273 u106 106),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2609,(R (R Z5723 u103 103) u107 107),Z2609,Z2609⟩,⟨Z3488,Z6732,Z3488,Z3488⟩⟩,⟨⟨(R u86 Z903 86),(R Z4582 u106 106),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1789,(R (R Z5373 u106 106) u107 107),Z1789,Z1789⟩,⟨(R u117 Z2738 117),(R (R Z5815 u107 107) u127 127),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3703,Z6995,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,Z7073,(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z4661 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z5404,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z5858,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z243,(R (R Z3990 u78 78) u91 91),(R (R Z7292 u64 64) u128 128),Z243⟩,⟨Z1172,(R (R (R Z4804 u78 78) u91 91) u107 107),Z1172,Z1172⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5502 u91 91) u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2947 57),Z6178,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z517,(R Z4272 u103 103),(R (R Z7563 u64 64) u128 128),Z517⟩,⟨Z1349,(R Z4896 u78 78),Z1349,Z1349⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5660 u103 103),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3233 u64 64),Z6502,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4403,(R (R Z7793 u64 64) u128 128),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u96 Z1634 96),Z5308,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2667,(R (R Z5755 u106 106) u107 107),Z2667,Z2667⟩,⟨Z3569,Z6802,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3794,Z7135,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4692 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1929,(R (R Z5421 u91 91) u106 106),Z1929,Z1929⟩,⟨(R u53 Z2821 53),Z5962,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4023 u78 78) u112 112),(R (R Z7352 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1217 96),(R Z4824 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2143,(R Z5531 u127 127),Z2143,Z2143⟩,⟨(R Z2998 u106 106),Z6274,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u68 Z580 68),Z4306,Z7614,(R u68 Z580 68)⟩,⟨(R Z1417 u32 32),(R (R Z5212 u91 91) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2469,(R Z5689 u112 112),Z2469,Z2469⟩,⟨Z3373,Z6578,Z3373,Z3373⟩⟩,⟨⟨(R Z780 u15 15),(R Z4510 u127 127),(R (R Z7851 u64 64) u128 128),(R Z780 u15 15)⟩,⟨(R u1 Z1663 1),(R Z5329 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R (R Z5778 u106 106) u127 127),Z2694,Z2694⟩,⟨Z3599,Z6879,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3837,Z7183,(R u4 Z153 4)⟩,⟨(R u86 Z1105 86),(R Z4730 u127 127),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1963,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1963,Z1963⟩,⟨Z2898,Z6042,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4046 u78 78) u127 127),(R (R Z7433 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R Z4855 u78 78) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2193,(R Z5549 u106 106),Z2193,Z2193⟩,⟨(R Z3073 u64 64),(R (R Z6346 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R (R Z4335 u91 91) u107 107),Z7691,(R u109 (R u79 Z640 79) 109)⟩,⟨Z1472,(R Z5234 u127 127),Z1472,Z1472⟩,⟨Z2560,(R (R (R Z5708 u103 103) u106 106) u107 107),Z2560,Z2560⟩,⟨Z3427,Z6673,Z3427,Z3427⟩⟩,⟨⟨Z864,(R (R Z4562 u106 106) u112 112),Z864,Z864⟩,⟨(R Z1760 u106 106),Z5359,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2721 53),(R (R (R Z5801 u107 107) u112 112) u127 127),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3674,(R (R Z6931 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3877,Z7242,(R u68 Z171 68)⟩,⟨(R u86 Z1128 86),(R Z4785 u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2030,(R (R Z5479 u91 91) u107 107),Z2030,Z2030⟩,⟨(R u57 Z2926 57),Z6118,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z436,Z4236,Z7475,Z436⟩,⟨Z1317,(R (R Z4873 u78 78) u107 107),Z1317,Z1317⟩,⟨Z2261,Z5574,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6426,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z665,(R (R Z4365 u91 91) u127 127),(R (R Z7747 u64 64) u128 128),Z665⟩,⟨(R u86 Z1531 86),(R (R Z5278 u107 107) u112 112),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2623,(R (R Z5736 u103 103) u112 112),Z2623,Z2623⟩,⟨Z3495,Z6739,Z3495,Z3495⟩⟩,⟨⟨Z926,(R (R Z4587 u106 106) u127 127),Z926,Z926⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5379 u106 106),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u117 Z2744 117),(R Z5840 u112 112),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3712,Z7005,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R (R Z7030 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z942,(R Z4604 u107 107),Z942,Z942⟩,⟨(R u4 Z1827 4),(R Z5386 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z5845 u112 112),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u1 Z180 1),Z3882,Z7252,(R u1 Z180 1)⟩,⟨Z1137,(R (R Z4792 u78 78) u112 112),Z1137,Z1137⟩,⟨Z2039,(R (R Z5491 u91 91) u112 112),Z2039,Z2039⟩,⟨(R u121 Z2932 121),Z6142,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z462,Z4246,(R (R Z7500 u64 64) u128 128),Z462⟩,⟨Z1330,(R (R Z4885 u78 78) u112 112),Z1330,Z1330⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z5579,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R Z3179 u64 64),Z6450,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z670,Z4374,Z7759,Z670⟩,⟨(R u86 Z1544 86),(R Z5294 u112 112),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2646,(R Z5743 u103 103),Z2646,Z2646⟩,⟨Z3517,(R (R Z6763 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R (R Z7094 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z4670 u112 112) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),Z5409,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z5863,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u86 Z264 86),(R Z3995 u78 78),Z7320,(R u86 Z264 86)⟩,⟨Z1179,(R (R Z4811 u78 78) u91 91),Z1179,Z1179⟩,⟨(R u57 Z2086 57),(R (R Z5507 u91 91) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6210,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4285 u112 112),Z7582,(R u4 Z551 4)⟩,⟨Z1363,(R Z4901 u78 78),Z1363,Z1363⟩,⟨Z2362,(R Z5667 u106 106),Z2362,Z2362⟩,⟨Z3323,(R (R Z6530 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4413,(R (R Z7807 u64 64) u128 128),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u96 Z1643 96),(R Z5313 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2674,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2674,Z2674⟩,⟨Z3581,(R (R Z6828 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3806,Z7140,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1044 u22 22),(R Z4706 u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1942,(R Z5428 u91 91),Z1942,Z1942⟩,⟨(R (R Z2857 u103 103) u127 127),Z5986,(R (R Z2857 u103 103) u127 127),(R (R Z2857 u103 103) u127 127)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4029 u78 78),(R (R Z7369 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u96 Z1226 96),(R (R Z4842 u78 78) u112 112),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2150,(R Z5537 u103 103),Z2150,Z2150⟩,⟨(R u57 Z3003 57),Z6298,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4313 u91 91),Z7647,(R u68 Z589 68)⟩,⟨(R u96 Z1433 96),(R Z5220 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5697 u127 127),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3386,(R (R Z6626 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4533 u103 103),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u65 Z1700 65),Z5335,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2703,(R Z5783 u106 106),Z2703,Z2703⟩,⟨Z3633,Z6892,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3859,Z7195,(R u68 Z160 68)⟩,⟨(R u86 Z1115 86),(R Z4772 u78 78),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1971,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1971,Z1971⟩,⟨Z2908,Z6062,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z396 1),Z4197,(R (R Z7452 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1299,(R (R (R Z4861 u78 78) u106 106) u112 112),Z1299,Z1299⟩,⟨Z2213,(R Z5556 u107 107),Z2213,Z2213⟩,⟨Z3086,Z6370,Z3086,Z3086⟩⟩,⟨⟨Z654,(R Z4347 u91 91),Z7701,Z654⟩,⟨(R Z1498 u125 125),(R (R Z5261 u103 103) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2583,(R (R Z5715 u103 103) u106 106),Z2583,Z2583⟩,⟨Z3445,Z6694,Z3445,Z3445⟩⟩,⟨⟨Z888,(R Z4569 u106 106),Z888,Z888⟩,⟨Z1765,(R (R Z5364 u103 103) u107 107),Z1765,Z1765⟩,⟨(R u53 Z2728 53),(R Z5807 u107 107),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3683,Z6942,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3726,(R (R Z7052 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z4613 u107 107),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5397 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2756 53),(R (R Z5849 u112 112) u127 127),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3886,Z7261,(R u65 Z202 65)⟩,⟨Z1156,(R Z4796 u78 78),Z1156,Z1156⟩,⟨Z2047,(R Z5495 u91 91),Z2047,Z2047⟩,⟨(R u121 Z2937 121),Z6153,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4254 u91 91),Z7520,(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,(R Z4889 u78 78),Z1337,Z1337⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5583 u127 127),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3183,Z6478,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z733 79),(R Z4393 u112 112),Z7772,(R u79 Z733 79)⟩,⟨Z1568,Z5299,Z1568,Z1568⟩,⟨Z2659,(R Z5747 u103 103),Z2659,Z2659⟩,⟨Z3546,(R (R Z6778 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3783,Z7114,Z35⟩,⟨(R u68 Z1004 68),Z4682,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1881 53),Z5413,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2808 53),(R Z5868 u127 127),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4004 u78 78),Z7334,(R Z302 u15 15)⟩,⟨Z1189,(R (R Z4816 u78 78) u106 106),Z1189,Z1189⟩,⟨(R Z2105 u45 45),(R Z5523 u107 107),(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨(R u57 Z2956 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4294,Z7591,(R u4 Z560 4)⟩,⟨Z1397,Z5194,Z1397,Z1397⟩,⟨Z2366,(R (R Z5671 u106 106) u127 127),Z2366,Z2366⟩,⟨Z3341,Z6549,Z3341,Z3341⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4473 u106 106),(R (R Z7822 u64 64) u128 128),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u96 Z1653 96),(R (R Z5318 u91 91) u107 107),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2680,(R (R Z5771 u106 106) u112 112),Z2680,Z2680⟩,⟨Z3586,Z6852,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3827,Z7159,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4715,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1948,(R (R Z5445 u91 91) u107 107),Z1948,Z1948⟩,⟨(R Z2881 u64 64),Z6006,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4038 u78 78),(R (R Z7397 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R Z4846 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2156,(R (R Z5541 u103 103) u127 127),Z2156,Z2156⟩,⟨(R u57 Z3013 57),Z6314,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z605,(R Z4322 u91 91),(R (R Z7666 u64 64) u128 128),Z605⟩,⟨Z1447,(R Z5226 u107 107),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5701 u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,Z6646,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z817 1),(R Z4544 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5339 u127 127),Z1729,Z1729⟩,⟨Z2710,(R (R Z5787 u106 106) u127 127),Z2710,Z2710⟩,⟨Z3641,(R (R Z6916 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3863,(R (R Z7214 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u86 Z1121 86),(R (R Z4777 u78 78) u112 112),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1975,(R (R Z5471 u91 91) u106 106),Z1975,Z1975⟩,⟨(R u57 Z2914 57),Z6094,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4210 u103 103),Z7457,(R u65 Z415 65)⟩,⟨Z1307,(R (R Z4865 u78 78) u106 106),Z1307,Z1307⟩,⟨Z2243,(R Z5567 u112 112),Z2243,Z2243⟩,⟨Z3098,(R (R Z6398 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z658,(R Z4356 u91 91),(R (R Z7726 u64 64) u128 128),Z658⟩,⟨Z1507,(R (R Z5268 u106 106) u107 107),Z1507,Z1507⟩,⟨Z2606,(R (R Z5720 u103 103) u107 107),Z2606,Z2606⟩,⟨Z3470,Z6725,Z3470,Z3470⟩⟩,⟨⟨(R u86 Z897 86),(R Z4579 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1782,(R Z5370 u103 103),Z1782,Z1782⟩,⟨(R u53 Z2735 53),(R Z5812 u107 107),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3692,Z6977,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7067 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R (R Z4619 u107 107) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z5401 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),Z5853,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3985 u78 78),Z7279,(R u65 Z212 65)⟩,⟨Z1162,(R (R Z4801 u78 78) u91 91),Z1162,Z1162⟩,⟨Z2068,(R Z5499 u91 91),Z2068,Z2068⟩,⟨(R u121 Z2944 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z503,Z4266,Z7544,Z503⟩,⟨Z1342,(R (R Z4893 u78 78) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2330 109),(R (R Z5653 u103 103) u106 106),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z6491 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z737 79),Z4398,(R (R Z7786 u64 64) u128 128),(R u79 Z737 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5304,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2663,(R (R Z5751 u103 103) u127 127),Z2663,Z2663⟩,⟨Z3563,Z6789,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,Z7129,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z4687,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5417 u127 127),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2818 53),(R Z5872 u127 127),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4016 u78 78) u107 107),(R (R Z7342 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z4821 u78 78),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2138,Z5528,Z2138,Z2138⟩,⟨(R u121 Z2977 121),Z6254,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4302,Z7599,(R u4 Z566 4)⟩,⟨Z1409,Z5204,Z1409,Z1409⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z5678 u107 107),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3355,(R (R Z6565 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z771,Z4505,(R (R Z7839 u64 64) u128 128),Z771⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5325 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2691,(R Z5775 u106 106),Z2691,Z2691⟩,⟨Z3593,(R (R Z6868 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3831,(R (R Z7169 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),Z4722,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R (R Z5453 u91 91) u127 127),Z1954,Z1954⟩,⟨Z2891,(R (R Z6026 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z372 68),(R Z4042 u78 78),(R (R Z7422 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4850 u78 78) u103 103) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2160,(R Z5546 u106 106),Z2160,Z2160⟩,⟨(R (R (R Z3050 u91 91) u107 107) u127 127),Z6330,(R (R (R Z3050 u91 91) u107 107) u127 127),(R (R (R Z3050 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4330 u91 91) u106 106),(R (R Z7684 u64 64) u128 128),(R (R Z625 u15 15) u45 45)⟩,⟨Z1469,Z5231,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5705,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,Z6658,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4552 u103 103) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R Z5356 u112 112),Z1739,Z1739⟩,⟨Z2716,(R (R Z5798 u107 107) u112 112),Z2716,Z2716⟩,⟨Z3651,Z6926,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3874,(R (R Z7226 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u86 Z1125 86),(R Z4782 u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2001 u47 47),(R (R Z5476 u91 91) u107 107),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2920 57),Z6106,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4228 u112 112),Z7469,(R u65 Z424 65)⟩,⟨Z1313,(R (R Z4870 u78 78) u107 107),Z1313,Z1313⟩,⟨Z2249,(R (R Z5571 u112 112) u127 127),Z2249,Z2249⟩,⟨Z3102,Z6414,Z3102,Z3102⟩⟩,⟨⟨Z662,(R Z4362 u91 91),(R (R Z7740 u64 64) u128 128),Z662⟩,⟨(R u96 Z1527 96),(R Z5274 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2610,(R (R (R Z5724 u103 103) u107 107) u127 127),Z2610,Z2610⟩,⟨Z3489,Z6733,Z3489,Z3489⟩⟩,⟨⟨(R u86 Z908 86),(R Z4584 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5375 u106 106) u112 112),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u117 Z2740 117),(R (R Z5816 u107 107) u127 127),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3707,Z6996,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,Z7076,(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z4663 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1857 68),Z5405,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),(R Z5859 u127 127),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z249 u22 22),(R (R Z3991 u78 78) u91 91),Z7297,(R Z249 u22 22)⟩,⟨Z1174,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1174,Z1174⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z5503 u91 91),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2948 57),Z6182,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4273 u106 106),Z7567,(R Z518 u15 15)⟩,⟨Z1353,(R (R Z4897 u78 78) u127 127),Z1353,Z1353⟩,⟨Z2348,(R (R Z5662 u103 103) u127 127),Z2348,Z2348⟩,⟨(R (R Z3234 u47 47) u64 64),Z6506,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4405,(R (R Z7796 u64 64) u128 128),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u96 Z1635 96),(R Z5309 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2668,(R (R Z5756 u106 106) u107 107),Z2668,Z2668⟩,⟨Z3570,(R (R Z6805 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3795,(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨Z1931,(R (R Z5422 u91 91) u107 107),Z1931,Z1931⟩,⟨(R u53 Z2822 53),Z5966,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4024 u78 78) u112 112),Z7353,(R u4 Z340 4)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z4825 u78 78) u127 127),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2145,(R (R Z5532 u103 103) u106 106),Z2145,Z2145⟩,⟨Z2999,Z6278,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z581 68),(R Z4309 u127 127),(R (R Z7626 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R Z1419 u32 32),(R (R Z5215 u91 91) u112 112),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2472,(R Z5690 u112 112),Z2472,Z2472⟩,⟨Z3375,Z6581,Z3375,Z3375⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4512 u127 127),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u1 Z1668 1),(R Z5330 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2697,(R Z5779 u106 106),Z2697,Z2697⟩,⟨Z3601,(R (R Z6880 u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3840,(R (R Z7187 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1108 86),(R Z4732 u127 127),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1965,(R (R Z5461 u91 91) u103 103),Z1965,Z1965⟩,⟨Z2901,Z6046,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4048 u78 78) u127 127),Z7434,(R u68 Z379 68)⟩,⟨Z1288,(R (R Z4856 u78 78) u103 103),Z1288,Z1288⟩,⟨Z2198,(R (R Z5550 u106 106) u127 127),Z2198,Z2198⟩,⟨(R Z3074 u64 64),Z6350,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R (R Z4342 u91 91) u112 112),Z7692,(R u109 (R u79 Z641 79) 109)⟩,⟨Z1473,(R Z5248 u106 106),Z1473,Z1473⟩,⟨Z2574,(R (R (R Z5710 u103 103) u106 106) u112 112),Z2574,Z2574⟩,⟨Z3428,Z6674,Z3428,Z3428⟩⟩,⟨⟨Z873,(R (R Z4563 u106 106) u112 112),Z873,Z873⟩,⟨Z1761,Z5360,Z1761,Z1761⟩,⟨(R u53 Z2722 53),(R Z5802 u107 107),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3675,Z6936,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3878,Z7243,(R u68 Z172 68)⟩,⟨Z1129,(R Z4787 u78 78),Z1129,Z1129⟩,⟨Z2032,(R (R (R Z5480 u91 91) u107 107) u127 127),Z2032,Z2032⟩,⟨(R u57 Z2927 57),Z6122,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,Z4238,(R (R Z7478 u64 64) u128 128),Z440⟩,⟨Z1325,(R (R Z4874 u78 78) u107 107),Z1325,Z1325⟩,⟨Z2264,Z5575,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6430,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z666,(R (R Z4366 u91 91) u127 127),Z7750,Z666⟩,⟨(R u86 Z1535 86),(R Z5282 u107 107),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2634,(R (R (R Z5737 u103 103) u112 112) u127 127),Z2634,Z2634⟩,⟨Z3498,Z6742,Z3498,Z3498⟩⟩,⟨⟨Z935,(R (R Z4595 u107 107) u112 112),Z935,Z935⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5380 u106 106),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2745 117),(R Z5841 u112 112),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3713,(R (R Z7008 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3721,(R (R Z7033 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z956,(R Z4606 u107 107),Z956,Z956⟩,⟨(R u4 Z1828 4),(R Z5387 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R (R Z5846 u112 112) u127 127),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z181 1),Z3883,Z7253,(R u1 Z181 1)⟩,⟨Z1146,(R Z4793 u78 78),Z1146,Z1146⟩,⟨Z2041,(R (R Z5492 u91 91) u112 112),Z2041,Z2041⟩,⟨(R u121 Z2933 121),Z6146,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z464,(R Z4250 u127 127),Z7501,Z464⟩,⟨Z1331,(R (R Z4886 u78 78) u112 112),Z1331,Z1331⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),(R Z5580 u127 127),(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,⟨(R Z3180 u64 64),Z6454,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z671,(R Z4380 u103 103),(R (R Z7762 u64 64) u128 128),Z671⟩,⟨Z1553,(R Z5295 u112 112),Z1553,Z1553⟩,⟨Z2649,(R Z5744 u103 103),Z2649,Z2649⟩,⟨Z3536,Z6764,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7095,(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R (R Z4672 u112 112) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5410,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z5864,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u86 Z270 86),(R Z3996 u78 78),Z7323,(R u86 Z270 86)⟩,⟨Z1180,(R (R (R Z4812 u78 78) u91 91) u127 127),Z1180,Z1180⟩,⟨(R u57 Z2091 57),(R (R Z5508 u91 91) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2953 57),Z6214,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4289,Z7586,(R u4 Z554 4)⟩,⟨Z1364,(R (R Z4902 u78 78) u127 127),Z1364,Z1364⟩,⟨Z2363,(R Z5668 u106 106),Z2363,Z2363⟩,⟨Z3331,Z6534,Z3331,Z3331⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4414,(R (R Z7814 u64 64) u128 128),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u96 Z1644 96),(R Z5315 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2675,(R (R Z5768 u106 106) u112 112),Z2675,Z2675⟩,⟨Z3582,(R (R Z6838 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3808,Z7141,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4707 u127 127),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1945,(R Z5429 u91 91),Z1945,Z1945⟩,⟨Z2859,Z5990,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z351 4),(R Z4032 u78 78),(R (R Z7387 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1228 96),(R Z4843 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2151,(R Z5538 u103 103),Z2151,Z2151⟩,⟨(R u57 Z3010 57),Z6302,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4314 u91 91),Z7648,(R u68 Z590 68)⟩,⟨(R u96 Z1438 96),(R (R Z5221 u91 91) u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5698,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3390,Z6630,Z3390,Z3390⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4538 u103 103),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1706,Z5336,Z1706,Z1706⟩,⟨Z2705,(R Z5784 u106 106),Z2705,Z2705⟩,⟨Z3635,Z6897,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3860,Z7197,(R u68 Z161 68)⟩,⟨(R u86 Z1116 86),(R (R Z4773 u78 78) u103 103),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1972,(R (R Z5467 u91 91) u106 106),Z1972,Z1972⟩,⟨(R Z2909 u128 128),Z6074,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4198,Z7454,(R u1 Z398 1)⟩,⟨Z1300,(R (R Z4862 u78 78) u106 106),Z1300,Z1300⟩,⟨(R Z2214 u47 47),(R Z5557 u107 107),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3087,Z6374,Z3087,Z3087⟩⟩,⟨⟨Z655,(R Z4350 u91 91),(R (R Z7704 u64 64) u128 128),Z655⟩,⟨(R Z1499 u125 125),(R Z5265 u103 103),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2585,(R (R (R Z5716 u103 103) u106 106) u127 127),Z2585,Z2585⟩,⟨Z3446,(R (R Z6698 u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R Z890 u22 22),(R Z4570 u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1770,(R (R Z5366 u103 103) u112 112),Z1770,Z1770⟩,⟨(R u53 Z2729 53),(R Z5809 u107 107),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3684,(R (R Z6945 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,Z7053,(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z4615 u107 107),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5398 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z5850 u112 112),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3967,(R (R Z7264 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1158,(R Z4797 u78 78),Z1158,Z1158⟩,⟨Z2050,(R Z5496 u91 91),Z2050,Z2050⟩,⟨(R u121 Z2938 121),Z6154,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4257,(R (R Z7521 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1338,(R Z4890 u78 78),Z1338,Z1338⟩,⟨(R u111 (R u109 Z2322 109) 111),Z5584,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R Z3184 u64 64),Z6486,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4394 u112 112),Z7778,(R u79 Z734 79)⟩,⟨Z1571,Z5300,Z1571,Z1571⟩,⟨Z2660,(R Z5748 u103 103),Z2660,Z2660⟩,⟨Z3547,Z6783,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z4683,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R Z5414 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2809 53),Z5869,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4008 u78 78) u103 103),Z7337,(R Z303 u15 15)⟩,⟨Z1192,(R (R Z4817 u78 78) u107 107),Z1192,Z1192⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5525 u112 112),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2973 121),Z6234,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4297,Z7592,(R u4 Z561 4)⟩,⟨Z1398,Z5196,Z1398,Z1398⟩,⟨Z2367,(R (R Z5673 u107 107) u112 112),Z2367,Z2367⟩,⟨Z3351,Z6553,Z3351,Z3351⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z4474 u106 106),(R (R Z7826 u64 64) u128 128),(R u111 (R u79 Z751 79) 111)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5320 u91 91) u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2681,(R (R Z5772 u106 106) u112 112),Z2681,Z2681⟩,⟨Z3587,Z6859,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3828,(R (R Z7162 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u117 Z1062 117),Z4716,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1949,(R (R Z5447 u91 91) u112 112),Z1949,Z1949⟩,⟨(R Z2883 u64 64),Z6010,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4039 u78 78),(R (R Z7410 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u57 Z1248 57),(R Z4847 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,(R (R Z5542 u106 106) u107 107),Z2157,Z2157⟩,⟨(R u57 Z3014 57),Z6318,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z607,(R (R Z4326 u91 91) u103 103),(R (R Z7672 u64 64) u128 128),Z607⟩,⟨Z1450,(R Z5228 u112 112),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5702,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,(R (R Z6650 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z840 65),(R Z4545 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5352 u103 103),Z1734,Z1734⟩,⟨Z2713,(R (R Z5788 u106 106) u127 127),Z2713,Z2713⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3866,Z7217,(R u68 Z165 68)⟩,⟨(R u86 Z1122 86),(R Z4778 u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1976,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2916 57),(R (R Z6097 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4214 u106 106),(R (R Z7460 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1310,(R (R Z4866 u78 78) u106 106),Z1310,Z1310⟩,⟨Z2245,(R Z5568 u112 112),Z2245,Z2245⟩,⟨(R Z3099 u128 128),Z6402,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z659,(R Z4358 u91 91),(R (R Z7729 u64 64) u128 128),Z659⟩,⟨Z1510,(R (R Z5270 u106 106) u112 112),Z1510,Z1510⟩,⟨Z2607,(R (R Z5721 u103 103) u107 107),Z2607,Z2607⟩,⟨Z3471,Z6727,Z3471,Z3471⟩⟩,⟨⟨Z899,(R Z4580 u106 106),Z899,Z899⟩,⟨Z1787,(R Z5371 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2736 53),(R (R Z5813 u107 107) u127 127),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3696,(R (R Z6981 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7071,(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z4653 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1851 68),(R (R Z5402 u112 112) u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),Z5855,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z225,(R Z3988 u78 78),(R (R Z7282 u64 64) u128 128),Z225⟩,⟨Z1165,(R (R (R Z4802 u78 78) u91 91) u103 103),Z1165,Z1165⟩,⟨Z2072,(R Z5500 u91 91),Z2072,Z2072⟩,⟨(R (R u121 Z2945 121) u125 125),Z6170,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4269 u103 103),(R (R Z7556 u64 64) u128 128),(R Z514 u15 15)⟩,⟨Z1346,(R Z4894 u78 78),Z1346,Z1346⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z5654 u103 103) u107 107),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R Z3209 u125 125),Z6494,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4401,Z7787,(R u111 (R u79 Z738 79) 111)⟩,⟨(R u79 Z1593 79),Z5305,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2665,(R (R Z5752 u103 103) u127 127),Z2665,Z2665⟩,⟨Z3564,(R (R Z6792 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,Z7132,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4690 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5419 u91 91),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2819 53),Z5954,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R (R Z4021 u78 78) u112 112),Z7347,Z334⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z4822 u78 78),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2140,Z5529,Z2140,Z2140⟩,⟨(R u121 Z2979 121),Z6266,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4303,Z7601,(R u68 Z574 68)⟩,⟨Z1410,Z5206,Z1410,Z1410⟩,⟨Z2465,(R (R Z5679 u107 107) u127 127),Z2465,Z2465⟩,⟨Z3357,(R (R Z6566 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z773,Z4506,(R (R Z7842 u64 64) u128 128),Z773⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5326 u91 91) u127 127),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2692,(R Z5776 u106 106),Z2692,Z2692⟩,⟨Z3594,Z6870,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3833,(R (R Z7172 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u117 Z1069 117),Z4724,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R (R (R Z5454 u91 91) u103 103) u106 106),Z1959,Z1959⟩,⟨Z2892,Z6030,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z373 68),(R Z4044 u78 78),Z7424,(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2161,(R Z5547 u106 106),Z2161,Z2161⟩,⟨Z3052,Z6334,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R (R Z4332 u91 91) u106 106),(R (R Z7687 u64 64) u128 128),(R u109 (R u79 Z638 79) 109)⟩,⟨Z1470,Z5232,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5706 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,Z6666,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4555 u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5357,Z1744,Z1744⟩,⟨Z2717,(R (R Z5799 u107 107) u112 112),Z2717,Z2717⟩,⟨Z3671,Z6927,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3875,(R (R Z7237 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u86 Z1126 86),(R (R Z4783 u78 78) u127 127),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2002 u47 47),(R (R Z5477 u91 91) u107 107),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u57 Z2921 57),Z6110,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4230,(R (R Z7473 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1315,(R (R Z4871 u78 78) u107 107),Z1315,Z1315⟩,⟨Z2254,Z5572,Z2254,Z2254⟩,⟨(R Z3103 u128 128),Z6418,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z663,(R Z4363 u91 91),Z7743,Z663⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5275 u106 106),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2611,(R (R Z5734 u103 103) u112 112),Z2611,Z2611⟩,⟨Z3491,Z6737,Z3491,Z3491⟩⟩,⟨⟨Z914,(R (R Z4585 u106 106) u127 127),Z914,Z914⟩,⟨(R Z1814 u103 103),(R Z5376 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2741 117),(R Z5838 u112 112),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3708,Z6997,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,Z7078,(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z4665 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z5406,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),Z5860,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z250,(R (R Z3992 u78 78) u91 91),Z7303,Z250⟩,⟨Z1176,(R (R Z4807 u78 78) u91 91),Z1176,Z1176⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z5504 u91 91),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2949 57),Z6190,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4274 u106 106),Z7576,(R (R Z543 u91 91) u107 107)⟩,⟨Z1355,(R Z4898 u78 78),Z1355,Z1355⟩,⟨Z2359,(R (R Z5663 u106 106) u107 107),Z2359,Z2359⟩,⟨(R (R Z3235 u47 47) u64 64),Z6510,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4406,Z7797,(R u79 Z743 79)⟩,⟨(R u96 Z1637 96),Z5310,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2669,(R (R Z5757 u106 106) u107 107),Z2669,Z2669⟩,⟨Z3574,Z6814,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3799,Z7137,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4702,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1935,(R (R Z5424 u91 91) u112 112),Z1935,Z1935⟩,⟨(R u117 Z2833 117),Z5970,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4025 u78 78),Z7358,(R u4 Z341 4)⟩,⟨(R u86 Z1221 86),(R (R Z4838 u78 78) u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2147,(R (R Z5533 u103 103) u107 107),Z2147,Z2147⟩,⟨(R u57 Z3000 57),Z6286,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4310 u127 127),Z7641,(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),(R Z5216 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5691 u112 112),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3382,Z6594,Z3382,Z3382⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4519 u103 103) u107 107),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u65 Z1689 65),(R Z5331 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2698,(R Z5780 u106 106),Z2698,Z2698⟩,⟨Z3613,(R (R Z6883 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3841,Z7191,(R u4 Z155 4)⟩,⟨(R u86 Z1110 86),(R Z4768 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1966,(R (R Z5462 u91 91) u103 103),Z1966,Z1966⟩,⟨Z2904,Z6050,Z2904,Z2904⟩⟩,⟨⟨Z387,Z4190,Z7439,Z387⟩,⟨Z1290,(R (R Z4857 u78 78) u103 103),Z1290,Z1290⟩,⟨Z2209,(R (R Z5552 u107 107) u112 112),Z2209,Z2209⟩,⟨(R Z3075 u64 64),Z6354,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4344 u91 91) u112 112),(R (R Z7696 u64 64) u128 128),(R u109 Z644 109)⟩,⟨(R Z1495 u125 125),Z5252,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2576,(R (R Z5711 u103 103) u106 106),Z2576,Z2576⟩,⟨Z3430,Z6682,Z3430,Z3430⟩⟩,⟨⟨Z879,(R (R Z4564 u106 106) u112 112),Z879,Z879⟩,⟨(R Z1762 u106 106),Z5361,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2724 53),(R Z5804 u107 107),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3677,Z6937,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3879,(R (R Z7247 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1132,(R (R Z4788 u78 78) u103 103),Z1132,Z1132⟩,⟨Z2033,(R (R Z5488 u91 91) u112 112),Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z6126,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z447,Z4242,(R (R Z7482 u64 64) u128 128),Z447⟩,⟨Z1326,(R (R (R Z4875 u78 78) u107 107) u127 127),Z1326,Z1326⟩,⟨Z2266,(R Z5576 u127 127),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6434,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z667,(R (R Z4367 u91 91) u127 127),(R (R Z7753 u64 64) u128 128),Z667⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5283 u107 107),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2635,(R Z5740 u103 103),Z2635,Z2635⟩,⟨Z3501,Z6744,Z3501,Z3501⟩⟩,⟨⟨Z938,(R (R Z4596 u107 107) u112 112),Z938,Z938⟩,⟨Z1818,(R (R Z5381 u106 106) u127 127),Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R (R Z5842 u112 112) u127 127),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3715,(R (R Z7015 u64 64) u128 128),Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34478 ok34478)
