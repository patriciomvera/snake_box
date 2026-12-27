import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s28786 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457383) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 1135024766324490298) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 108861046964236) (lf 14698602707) (lf 14698602707)) (node (lf 16175194343) (lf 122059750096976) (lf 16175194343) (lf 16175194343))) (node (node (lf 11610988683) (lf 16911859719) (lf 11610988683) (lf 11610988683)) (node (lf 31339772813353) (lf 1135033565236215908) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584816600607743361050) (lf 7674539171474529533974) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2072821)) (node (node (lf 14832328845) (lf 94561624293420) (lf 14832328845) (lf 14832328845)) (node (lf 1026932878649893058) (lf 1022413882771505178) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944727638820388896) (lf 10335256602) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227907)) (node (node (lf 8486285992611741450374) (lf 119852807667764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 124809065988156) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 120957285662756) (lf 136905372803301) (lf 136905372803301)) (lf 3309881))) (node (node (node (lf 106663500660870) (lf 3424627) (lf 106663500660870) (lf 106663500660870)) (node (lf 7010555477762724118670) (lf 1135024767532449868) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 8559964868217642598414) (lf 52232775721031) (lf 52232775721031)) (lf 13577312605488242360368)) (node (node (lf 5435957263) (lf 138550947823623) (lf 5435957263) (lf 5435957263)) (node (lf 94905178115550791936065562) (lf 1022395190134030348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305051) (lf 90170020102166) (lf 15101305051) (lf 15101305051)) (lf 17114783975)) (node (node (lf 1288081172622163990) (lf 8855473077860397006892) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 5973286983) (lf 1022438072430329888) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 91270202834976) (lf 843875) (lf 843875)) (lf 3293453)) (node (node (lf 11879653543) (lf 138553498271796) (lf 11879653543) (lf 11879653543)) (node (lf 16040845521) (lf 15235334214) (lf 16040845521) (lf 16040845521)) (node (lf 892971) (lf 999895880608219184) (lf 892971) (lf 892971)) (lf 3162439))) (node (node (node (lf 335889) (lf 3441023) (lf 335889) (lf 335889)) (node (lf 97318524526737) (lf 1144052857508446284) (lf 97318524526737) (lf 97318524526737)) (node (lf 9076798002144061571270) (lf 8560009904213916385294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 958563)) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 17114325179) (lf 1022399588314824718) (lf 17114325179) (lf 17114325179)) (node (lf 6510338139) (lf 936853186164686870) (lf 6510338139) (lf 6510338139)) (lf 1121531563521933496)) (node (node (lf 11476967587) (lf 138550142484526) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 1022413883576811558) (lf 15638077641) (lf 15638077641)) (node (lf 9003056068993060733092) (lf 7674728328156437577760) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3277089)) (node (node (lf 3959775267) (lf 1008908577555300406) (lf 3959775267) (lf 3959775267)) (node (lf 62128917192781) (lf 1044959923018727518) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958059) (lf 127555697705016) (lf 1958059) (lf 1958059)) (lf 3408215))) (node (node (node (lf 2885804043) (lf 837765197262700590) (lf 2885804043) (lf 2885804043)) (node (lf 3959840803) (lf 9371954915616207143002) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987383320) (lf 882809990099271694) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2023635)) (node (node (lf 5972959257) (lf 138553901244518) (lf 5972959257) (lf 5972959257)) (node (lf 5570650179) (lf 1022401787874983958) (lf 5570650179) (lf 5570650179)) (node (lf 17114587351) (lf 6789122479731647971354) (lf 17114587351) (lf 17114587351)) (lf 1139548161054703836)) (node (node (lf 125355601207458) (lf 8855446057362144362542) (lf 125355601207458) (lf 125355601207458)) (node (lf 14698504387) (lf 1022435874480783408) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 127554087092256) (lf 66527500755045) (lf 66527500755045)) (lf 3211569)) (node (node (lf 33538393350157) (lf 1117012562409111606) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 7674566187574735667212) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177933) (lf 8191291225207982391364) (lf 16175177933) (lf 16175177933)) (lf 3277149)))) (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 11142328842871013457934) (lf 1135030263882711098) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1810643) (lf 8191345237617185357836) (lf 1810643) (lf 1810643)) (node (lf 17114718439) (lf 8560289168072744091736) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758734477) (lf 112159246352438) (lf 13758734477) (lf 13758734477)) (node (lf 66524279136281) (lf 1135043460841013348) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350171) (lf 84672461881366) (lf 122610379350171) (lf 122610379350171)) (lf 8121147495)) (node (node (lf 1810573) (lf 8264979109117012951084) (lf 1810573) (lf 1810573)) (node (lf 12027736542807803314182) (lf 1022431474957811738) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025179297) (lf 12751945754) (lf 123710025179297) (lf 123710025179297)) (lf 3547567)) (node (node (lf 1384489) (lf 1008908577555300404) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1859644) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 101166210285606) (lf 136904835899561) (lf 136904835899561)) (lf 3473723))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 8412724216084984234060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151174) (lf 855768601125404686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 132507191877809)) (node (node (lf 3288604689) (lf 1117004866834595916) (lf 3288604689) (lf 3288604689)) (node (lf 1126004372998078634) (lf 1022407284762116108) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353243) (lf 855780696290361366) (lf 16980353243) (lf 16980353243)) (lf 2039929)) (node (node (lf 1318945) (lf 9372026947921477763116) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 16845635616) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 8191147090228696973344) (lf 1859779) (lf 1859779)) (lf 3244303)) (node (node (lf 12416524453) (lf 138553766740020) (lf 12416524453) (lf 12416524453)) (node (lf 14966939791) (lf 1022439175163199568) (lf 14966939791) (lf 14966939791)) (node (lf 811083) (lf 114361021104176) (lf 811083) (lf 811083)) (lf 3293511))) (node (node (node (lf 79791760605869320014184452) (lf 918828891043889196) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686383) (lf 8412724221582542372950) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061472918) (lf 8191102044336818536462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 974899)) (node (node (lf 1237015) (lf 138553095569415) (lf 1237015) (lf 1237015)) (node (lf 12819308721) (lf 1022408384407977998) (lf 12819308721) (lf 12819308721)) (node (lf 69825364451415) (lf 8117450180428713984022) (lf 69825364451415) (lf 69825364451415)) (lf 1121530463204868280)) (node (node (lf 12013887651) (lf 8855274920576303972398) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 1022425978204897318) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798918) (lf 7969930276531855818784) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260709)) (node (node (lf 12550774955) (lf 138550947823670) (lf 12550774955) (lf 12550774955)) (node (lf 12396716465226405969936) (lf 16846225512) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056363) (lf 13959299132) (lf 2056363) (lf 2056363)) (lf 3211609))) (node (node (node (lf 13624254603) (lf 1008901983103090734) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286629) (lf 1135043460169924698) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930391) (lf 107761669537806) (lf 136904298930391) (lf 136904298930391)) (lf 1859795)) (node (node (lf 6107127819) (lf 138554572333168) (lf 6107127819) (lf 6107127819)) (node (lf 8338874188302428700867) (lf 1022413882503069718) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051153) (lf 8191075029336124031002) (lf 53332690051153) (lf 53332690051153)) (lf 1720444884832141406)) (node (node (lf 30239724216359) (lf 9150611976940543574062) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 1044959919931719728) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 8191147092427720228900) (lf 66528037642341) (lf 66528037642341)) (lf 3375413)) (node (node (lf 90673421184014633310388236) (lf 1117018059967332406) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132506252353681) (lf 8191093036038052151308) (lf 132506252353681) (lf 132506252353681)) (node (lf 15906676909) (lf 122058944790596) (lf 15906676909) (lf 15906676909)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3285391) (lf 548883) (lf 548883)) (node (lf 97318524510351) (lf 1135032462905999418) (lf 97318524510351) (lf 97318524510351)) (node (lf 1810649) (lf 5682272792713718054926) (lf 1810649) (lf 1810649)) (node (lf 17114718383) (lf 127558113624156) (lf 17114718383) (lf 17114718383))) (node (node (lf 3154239499) (lf 131950455947318) (lf 3154239499) (lf 3154239499)) (node (lf 11511308765289750265880) (lf 1135039062928654438) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675162) (lf 855771900197208086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523800663)) (node (node (lf 6375612443) (lf 1135019267826745388) (lf 6375612443) (lf 6375612443)) (node (lf 15503794375) (lf 792721501991600160) (lf 15503794375) (lf 15503794375)) (node (lf 123709622460577) (lf 120956614574106) (lf 123709622460577) (lf 123709622460577)) (lf 3227913)) (node (node (lf 7046766631) (lf 1008918473160097844) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 2056382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063144) (lf 12752044070) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277117))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (node (lf 62125695688745) (lf 8855464088253328293964) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038389123694614) (lf 84671925010446) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 132506789224625)) (node (node (lf 10805715087) (lf 981902375571374166) (lf 10805715087) (lf 10805715087)) (node (lf 9224227823600260169882) (lf 124803965485068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218701) (lf 7969822184643240591382) (lf 139103322218701) (lf 139103322218701)) (lf 13872496543863466164280)) (node (node (lf 1319057) (lf 1035923578652360750) (lf 1319057) (lf 1319057)) (node (lf 13490512069) (lf 124805576097828) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 101165807632416) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277079)) (node (node (lf 15637881001) (lf 1144040757645852724) (lf 15637881001) (lf 15637881001)) (node (lf 1071978771065159878) (lf 1022439175700070488) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958125) (lf 1044936275599523896) (lf 1958125) (lf 1958125)) (lf 3457357))) (node (node (node (lf 1384593) (lf 1080958477629521964) (lf 1384593) (lf 1384593)) (node (lf 132503030833297) (lf 8486529212276024311894) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769431) (lf 96766553096206) (lf 66526963769431) (lf 66526963769431)) (lf 111830139851395718072385586)) (node (node (lf 5838921751) (lf 1080987064931844192) (lf 5838921751) (lf 5838921751)) (node (lf 104465954111648) (lf 1022425976594284558) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025195735) (lf 114359276273686) (lf 123710025195735) (lf 123710025195735)) (lf 2072827)) (node (node (lf 88253503491431971867082756) (lf 1135019267960963118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175256454401242972170) (lf 1044959919260631078) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 135805189808295) (lf 8117540257918819696672) (lf 135805189808295) (lf 135805189808295)) (lf 3309863)) (node (node (lf 12550758563) (lf 1117004865827602486) (lf 12550758563) (lf 12550758563)) (node (lf 15101206733) (lf 7231799293808627335180) (lf 15101206733) (lf 15101206733)) (node (lf 7584194661) (lf 15570108476) (lf 7584194661) (lf 7584194661)) (lf 3342681))) (node (node (node (lf 11476885643) (lf 1116988374160179246) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 1135032465456136288) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711885001) (lf 8560280120191559106574) (lf 16711885001) (lf 16711885001)) (lf 2007157)) (node (node (lf 14698373275) (lf 139654889193477) (lf 14698373275) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 1022431474689376278) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332689952801) (lf 8191102050933888303130) (lf 53332689952801) (lf 53332689952801)) (lf 140203773386943)) (node (node (lf 56628540203047) (lf 1135033561612337198) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 124807321944120) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 999889283538452516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408183)) (node (node (lf 130304007577765) (lf 138553900974134) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151171) (lf 8191147079233580695564) (lf 5839151171) (lf 5839151171)) (node (lf 9298240007367613317292) (lf 122059079008326) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 105015240155279) (lf 1135043458022441018) (lf 105015240155279) (lf 105015240155279)) (node (lf 2007237) (lf 855766402102116366) (lf 2007237) (lf 2007237)) (lf 62129454063665)) (node (node (lf 1187857) (lf 16912539702) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1144052859253276774) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 8560009908611962896406) (lf 1810525) (lf 1810525)) (lf 7986667575)) (node (node (lf 1812127759) (lf 1135030262943186988) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 1022424878290599968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976714698912) (lf 855774099891585056) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178765)) (node (node (lf 3825606697) (lf 138552827101236) (lf 3825606697) (lf 3825606697)) (node (lf 14966989003) (lf 1022435875957178438) (lf 14966989003) (lf 14966989003)) (node (lf 9150666052578913616040) (lf 122056931524646) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795126800) (lf 9150621000632472748108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610110881943) (lf 855771899660337166) (lf 122610110881943) (lf 122610110881943)) (lf 1085498367919390896)) (node (node (lf 11879456909) (lf 138552827101189) (lf 11879456909) (lf 11879456909)) (node (lf 173726931304492) (lf 1022438071088152588) (lf 173726931304492) (lf 173726931304492)) (node (lf 16980353229) (lf 972859988790181910) (lf 16980353229) (lf 16980353229)) (lf 136905775325369)) (node (node (lf 1335331) (lf 837765192095285294) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 1022438072698765348) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 882809991307231264) (lf 128108474179749) (lf 128108474179749)) (lf 3522847)) (node (node (lf 3959791659) (lf 1144050653250650164) (lf 3959791659) (lf 3959791659)) (node (lf 1071978771065127054) (lf 1044959922884509788) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1941675) (lf 114361557975096) (lf 1941675) (lf 1941675)) (lf 3260753))) (node (node (node (lf 1138699) (lf 138550008930348) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1135039061854912598) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 104463134588942) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2007251)) (node (node (lf 2214797335) (lf 1117018060974129252) (lf 2214797335) (lf 2214797335)) (node (lf 12349472928) (lf 1022439170734014478) (lf 12349472928) (lf 12349472928)) (node (lf 17114603743) (lf 120956346138646) (lf 17114603743) (lf 17114603743)) (lf 1139548161054703836)) (node (node (lf 125905692565667) (lf 8855419035764380090414) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980235) (lf 124806381404208) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 8560280130087163756576) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408175)) (node (node (lf 26941055131661) (lf 1026938369496236086) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948553) (lf 855768600991186956) (lf 16174948553) (lf 16174948553)) (node (lf 7315693613) (lf 14497071192) (lf 7315693613) (lf 7315693613)) (lf 3473755))) (node (node (node (lf 9887652990688889487364) (lf 1144009971924451374) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512781245968695318) (lf 1135039062526001248) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398278171) (lf 127552879132686) (lf 51133398278171) (lf 51133398278171)) (lf 16980582645)) (node (node (lf 10805797005) (lf 8264925065921484406828) (lf 10805797005) (lf 10805797005)) (node (lf 15369543875) (lf 1044959918186889238) (lf 15369543875) (lf 15369543875)) (node (lf 53332287299617) (lf 8117396139432208695322) (lf 53332287299617) (lf 53332287299617)) (lf 1148555359906676926)) (node (node (lf 96218610196643) (lf 1135043457217134638) (lf 96218610196643) (lf 96218610196643)) (node (lf 100344827939109294114947084) (lf 15235268668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 12752027684) (lf 132506789404873) (lf 132506789404873)) (lf 3522871)) (node (node (lf 8707655931444491223180) (lf 1144050653250650166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12470404365078690807826) (lf 9395732492) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7584210991) (lf 118761215164496) (lf 7584210991) (lf 7584210991)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3539303) (lf 155653) (lf 155653)) (node (lf 26941189349391) (lf 1135026965347778618) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430134467) (lf 8191291194421656813580) (lf 14430134467) (lf 14430134467)) (node (lf 17114734831) (lf 127557308317776) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 16912539700) (lf 13758472331) (lf 13758472331)) (node (lf 31339772813337) (lf 9371981942711529554020) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825607806998102042) (lf 8117261029244364079126) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2007269)) (node (node (lf 1319053) (lf 963864884029063212) (lf 1319053) (lf 1319053)) (node (lf 1630279) (lf 124804905009178) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 882809990904578074) (lf 123710025212121) (lf 123710025212121)) (lf 3326211)) (node (node (lf 1035920284480454790) (lf 16911876148) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 124809334456380) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 122056797306916) (lf 132506789388489) (lf 132506789388489)) (lf 3359035))) (node (node (node (lf 106501) (lf 3506547) (lf 106501) (lf 106501)) (node (lf 8781505959783715651750) (lf 8412697194487219961932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 82472901722126) (lf 52232775720983) (lf 52232775720983)) (lf 13577312604388730732592)) (node (node (lf 2214731789) (lf 138550948454458) (lf 2214731789) (lf 2214731789)) (node (lf 11585104749883086422042) (lf 1022399588180606988) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14832853197) (lf 855775198732140566) (lf 14832853197) (lf 14832853197)) (lf 17114783959)) (node (node (lf 1288081172622163982) (lf 1135033561478119468) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 7047028807) (lf 1022439171941974048) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 6789194540624220913696) (lf 811043) (lf 811043)) (lf 3326221)) (node (node (lf 12416524455) (lf 1144037459110920244) (lf 12416524455) (lf 12416524455)) (node (lf 14966988943) (lf 16845946950) (lf 14966988943) (lf 14966988943)) (node (lf 909411) (lf 11811651632) (lf 909411) (lf 909411)) (lf 3211591))) (node (node (node (lf 598033) (lf 3473791) (lf 598033) (lf 598033)) (node (lf 132503030849709) (lf 8265123247394833252438) (lf 132503030849709) (lf 132503030849709)) (node (lf 8191327264458147414166) (lf 87970459942926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 958547)) (node (node (lf 7674638256168252850316) (lf 1080983766396960858) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325167) (lf 1022401787338113038) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701911) (lf 999903580947988502) (lf 69825498701911) (lf 69825498701911)) (lf 1121531563521802424)) (node (node (lf 12013838499) (lf 7896044228741662457902) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1022418281623388198) (lf 15638143177) (lf 15638143177)) (node (lf 9003074083391570215076) (lf 8117450185926272122912) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522851)) (node (node (lf 3959775243) (lf 1026922976333217846) (lf 3959775243) (lf 3959775243)) (node (lf 62127843418129) (lf 15235530846) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859787) (lf 1556540) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 9597722763) (lf 918829990555516974) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 1135032465053483098) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 936853185627815950) (lf 15101272279) (lf 15101272279)) (lf 2023603)) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 855771900465643546) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089087)) (node (node (lf 125355869642914) (lf 1135030263077404718) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698504331) (lf 1022438073504071728) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498697) (lf 855775199671664676) (lf 57731273498697) (lf 57731273498697)) (lf 3244337)) (node (node (lf 33538124849165) (lf 138553095569462) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353741) (lf 8117288045344570212364) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177901) (lf 114362363281476) (lf 16175177901) (lf 16175177901)) (lf 3293533)))) (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (node (lf 11142328842871013425166) (lf 9371954898024021098554) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728709) (lf 120955675049996) (lf 1728709) (lf 1728709)) (node (lf 1958119) (lf 122060286967896) (lf 1958119) (lf 1958119))) (node (node (lf 918828891648401546) (lf 123154362794038) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 66524279119913) (lf 9372063007504822370404) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245066907) (lf 6493974572352735019030) (lf 122610245066907) (lf 122610245066907)) (lf 8121147479)) (node (node (lf 120957017735308) (lf 1135009372221947948) (lf 120957017735308) (lf 120957017735308)) (node (lf 98531217821732469624815622) (lf 16845586458) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025113761) (lf 114359544709146) (lf 123710025113761) (lf 123710025113761)) (lf 3383707)) (node (node (lf 2751782949) (lf 1080966172666970164) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 2056252) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803273) (lf 104464745201702) (lf 136905372803273) (lf 136905372803273)) (lf 3506491))) (node (node (node (lf 122887) (lf 3408249) (lf 122887) (lf 122887)) (node (lf 8781505959233624260750) (lf 8855446073854818779212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 7674539167076483022862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507057856721)) (node (node (lf 5436088337) (lf 138552155930629) (lf 5436088337) (lf 5436088337)) (node (lf 1126004372998078618) (lf 1022408384273760268) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 8191147084731138834454) (lf 15101305037) (lf 15101305037)) (lf 66528305946681)) (node (node (lf 6509830169) (lf 1135043457082916908) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 1022408385884373028) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 96767761055776) (lf 1859747) (lf 1859747)) (lf 3293455)) (node (node (lf 15637749925) (lf 1144039658134208564) (lf 15637749925) (lf 15637749925)) (node (lf 16040845511) (lf 1044959922079203408) (lf 16040845511) (lf 16040845511)) (node (lf 811051) (lf 120958090969136) (lf 811051) (lf 811051)) (lf 3342663))) (node (node (node (lf 1187975) (lf 963864887317676076) (lf 1187975) (lf 1187975)) (node (lf 11879686313) (lf 9150593984532266614870) (lf 11879686313) (lf 11879686313)) (node (lf 9076798001593970114710) (lf 91268994875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 811091)) (node (node (lf 3691192343) (lf 138553095938138) (lf 3691192343) (lf 3691192343)) (node (lf 12819308705) (lf 1022413881966198798) (lf 12819308705) (lf 12819308705)) (node (lf 6376087639) (lf 107762206408726) (lf 6376087639) (lf 6376087639)) (lf 1040507)) (node (node (lf 8338730055520019054755) (lf 9150422825756193669166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5167996939) (lf 1022431475763118118) (lf 5167996939) (lf 5167996939)) (node (lf 108203214782563847118798886) (lf 8117504229121800667168) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 11611234443) (lf 1008918473160097846) (lf 11611234443) (lf 11611234443)) (node (lf 12396716473473078722576) (lf 855762003921321996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1663147) (lf 14496235580) (lf 1663147) (lf 1663147)) (lf 3227993))) (node (node (node (lf 10403045515) (lf 1026916381612605486) (lf 10403045515) (lf 10403045515)) (node (lf 64325524332597) (lf 1144052858447970394) (lf 64325524332597) (lf 64325524332597)) (node (lf 136903762043081) (lf 108861181181966) (lf 136903762043081) (lf 136903762043081)) (lf 1859763)) (node (node (lf 6107389979) (lf 138555109081093) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1022418280549646358) (lf 1613893) (lf 1613893)) (node (lf 53332690051105) (lf 8560009910810986151962) (lf 53332690051105) (lf 53332690051105)) (lf 1720444884832075870)) (node (node (lf 56628003282983) (lf 1135032462100693038) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 15235153968) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 96768029491236) (lf 66527500738633) (lf 66527500738633)) (lf 3424565)) (node (node (lf 97318390292645) (lf 138553766740022) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609772716176) (lf 90169349013516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484301) (lf 118760544075846) (lf 16980484301) (lf 16980484301)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 1135033562417643578) (lf 105015240155303) (lf 105015240155303)) (node (lf 1777861) (lf 5903633721598635327502) (lf 1777861) (lf 1777861)) (node (lf 1958063) (lf 127558247841886) (lf 1958063) (lf 1958063))) (node (node (lf 9961448974183116652550) (lf 136348502523958) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11511308765289616048152) (lf 9372026979807314968678) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9224371956933029609626) (lf 7674566193072293806102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8523800631)) (node (node (lf 2214780943) (lf 1135024765384966188) (lf 2214780943) (lf 2214780943)) (node (lf 14430036163) (lf 1022413883174158368) (lf 14430036163) (lf 14430036163)) (node (lf 1013431976714764496) (lf 8560289133987883630618) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260681)) (node (node (lf 3288670245) (lf 1026932871938015284) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1022431477776384068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 118758396592166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309885))) (node (node (node (lf 1171591) (lf 3539321) (lf 1171591) (lf 1171591)) (node (lf 62125695688721) (lf 9150611993433217990732) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110882003) (lf 6125039686479826386958) (lf 122610110882003) (lf 122610110882003)) (lf 1085498367919587536)) (node (node (lf 11879456911) (lf 1008923973335646294) (lf 11879456911) (lf 11879456911)) (node (lf 33539064504365) (lf 1022425976460066828) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 8117396137233185439766) (lf 15101305037) (lf 15101305037)) (lf 13872496543863466033208)) (node (node (lf 15100813457) (lf 1080959575597154350) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 1022425978070679588) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076773038304280612) (lf 104464342548512) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408159)) (node (node (lf 8560118009301034123428) (lf 138554572144692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 999913480043151502) (lf 1044959922616074328) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941731) (lf 12348522552) (lf 1941731) (lf 1941731)) (lf 3490125))) (node (node (node (lf 1646737) (lf 1116987274648551468) (lf 1646737) (lf 1646737)) (node (lf 16174686377) (lf 1135032464785047638) (lf 16174686377) (lf 16174686377)) (node (lf 53332287348761) (lf 855785093800067086) (lf 53332287348761) (lf 53332287348761)) (lf 2023669)) (node (node (lf 84023517546404981246148614) (lf 138553498591328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12752191664) (lf 1022431474152505358) (lf 12752191664) (lf 12752191664)) (node (lf 15101321435) (lf 118757322850326) (lf 15101321435) (lf 15101321435)) (lf 2089211)) (node (node (lf 88255274378863047984037892) (lf 8486466139891008454702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679563) (lf 15235072038) (lf 1679563) (lf 1679563)) (node (lf 9076870068535266394310) (lf 8191327234213792120864) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326247)) (node (node (lf 12550758539) (lf 138552155930678) (lf 12550758539) (lf 12550758539)) (node (lf 16174948557) (lf 7674521151578461880332) (lf 16174948557) (lf 16174948557)) (node (lf 7584194637) (lf 13154893892) (lf 7584194637) (lf 7584194637)) (lf 3359067))) (node (node (node (lf 13624369291) (lf 138550142418949) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950764785700) (lf 9371972933313251541088) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136904298930377) (lf 120955809267726) (lf 136904298930377) (lf 136904298930377)) (lf 8121131109)) (node (node (lf 120409073868939) (lf 139654889193479) (lf 120409073868939) (lf 120409073868939)) (node (lf 11953940561512800755716) (lf 1022435872735952918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332555800657) (lf 91269800181786) (lf 53332555800657) (lf 53332555800657)) (lf 1148555360443678942)) (node (node (lf 88858040197222780681601030) (lf 9371981913024715604014) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 1044959920468590648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404901) (lf 11006345252) (lf 132506789404901) (lf 132506789404901)) (lf 3424567)) (node (node (lf 130304007577741) (lf 138554572144694) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 96766418878476) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 127556637229126) (lf 1957999) (lf 1957999)) (lf 3391845)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 131403519221903) (lf 1144052856300486714) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269854691524) (lf 7674521152677973508110) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 13577312605488510992464)) (node (node (lf 1140973581) (lf 139647037456438) (lf 1140973581) (lf 1140973581)) (node (lf 11585104750433446281258) (lf 1135043461646319728) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332555817037) (lf 87970996813846) (lf 53332555817037) (lf 53332555817037)) (lf 17114800375)) (node (node (lf 6375563287) (lf 9371954890327439704108) (lf 6375563287) (lf 6375563287)) (node (lf 1646665) (lf 1022425977802244128) (lf 1646665) (lf 1646665)) (node (lf 1013431976446263456) (lf 8117306070738196004896) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195149)) (node (node (lf 7046832169) (lf 138553095569460) (lf 7046832169) (lf 7046832169)) (node (lf 14027415695) (lf 1022438074980466758) (lf 14027415695) (lf 14027415695)) (node (lf 909421) (lf 127554489745446) (lf 909421) (lf 909421)) (lf 3195205))) (node (node (node (lf 598023) (lf 3359103) (lf 598023) (lf 598023)) (node (lf 11216124826914795094032) (lf 1135033563625603148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 7674566188674247294990) (lf 119311441649815) (lf 119311441649815)) (lf 1085498367650955440)) (node (node (lf 14026940557) (lf 138552827101191) (lf 14026940557) (lf 14026940557)) (node (lf 1423171021246464044) (lf 1022439170599796748) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1826911) (lf 990874387568099350) (lf 1826911) (lf 1826911)) (lf 136905641238713)) (node (node (lf 2617548835) (lf 963865983540707374) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 1022439172210409508) (lf 14564270277) (lf 14564270277)) (node (lf 130307497435301) (lf 936853186835775520) (lf 130307497435301) (lf 130307497435301)) (lf 3178785)) (node (node (lf 3154468899) (lf 139654889193524) (lf 3154468899) (lf 3154468899)) (node (lf 1071978770662473870) (lf 14764761180) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958115) (lf 118759604551736) (lf 1958115) (lf 1958115)) (lf 3342673))) (node (node (node (lf 1006739467) (lf 95661135872005) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 1135043459901489238) (lf 3691421747) (lf 3691421747)) (node (lf 12691792317210438467608) (lf 972855590743670798) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2007219)) (node (node (lf 3825410071) (lf 138553767026788) (lf 3825410071) (lf 3825410071)) (node (lf 4765294659) (lf 1044959917650018318) (lf 4765294659) (lf 4765294659)) (node (lf 14967070935) (lf 8560289131788860375062) (lf 14967070935) (lf 14967070935)) (lf 139105000128748)) (node (node (lf 125905692598437) (lf 9150566940944269787182) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 124807321878576) (lf 1663171) (lf 1663171)) (node (lf 9076870067985174806694) (lf 120957017227296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440943)) (node (node (lf 33538124898341) (lf 1117010363385823286) (lf 33538124898341) (lf 33538124898341)) (node (lf 16175079633) (lf 84671790792716) (lf 16175079633) (lf 16175079633)) (node (lf 7315497005) (lf 14765506652) (lf 7315497005) (lf 7315497005)) (lf 3490139))) (node (node (node (lf 9887797105876965343236) (lf 9060139060) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512781245968597014) (lf 1135043460572577888) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357961290) (lf 5903651740395191353366) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16712114405)) (node (node (lf 14832378011) (lf 8486285994806401679404) (lf 14832378011) (lf 14832378011)) (node (lf 13758963909) (lf 15234940950) (lf 13758963909) (lf 13758963909)) (node (lf 12986944728738600517712) (lf 8191183115727181119514) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 127005338443943) (lf 9372062977818008420398) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114897932) (lf 124807723647036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 8117459195324550135844) (lf 132506789404841) (lf 132506789404841)) (lf 3211577)) (node (node (lf 1062946280693907596) (lf 139654889193526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761491) (lf 12751831052) (lf 1761491) (lf 1761491)) (node (lf 8523735143) (lf 8191345275000580702288) (lf 8523735143) (lf 8523735143)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 26941189316623) (lf 8412724206189379584058) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 114358605185036) (lf 14698569923) (lf 14698569923)) (node (lf 1974511) (lf 8191345279398627213400) (lf 1974511) (lf 1974511))) (node (node (lf 11611021453) (lf 139646432870405) (lf 11611021453) (lf 11611021453)) (node (lf 66524279136309) (lf 1135039062794436708) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350227) (lf 8191048005539336503318) (lf 122610379350227) (lf 122610379350227)) (lf 2023543)) (node (node (lf 1810593) (lf 138550008250412) (lf 1810593) (lf 1810593)) (node (lf 56630687899719) (lf 124807321698330) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212065) (lf 936853186433122330) (lf 123710025212065) (lf 123710025212065)) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 918836583665713204) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960662733) (lf 124809468690492) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 127554355527716) (lf 132506789388457) (lf 132506789388457)) (lf 3391803))) (node (node (node (lf 303109) (lf 3539315) (lf 303109) (lf 303109)) (node (lf 8781442908838841073806) (lf 9150566957436944203852) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 5903651735997144842254) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074449)) (node (node (lf 3288473613) (lf 1026932874287022156) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276699) (lf 1022401787203895308) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 8191102048734865047574) (lf 1810651) (lf 1810651)) (lf 16577781975)) (node (node (lf 1288081172622131214) (lf 9371981911925203976236) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 5436416069) (lf 1044959918857977888) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 855780696961450016) (lf 1876195) (lf 1876195)) (lf 3162383)) (node (node (lf 15637749927) (lf 1035953265466703924) (lf 15637749927) (lf 15637749927)) (node (lf 16040730767) (lf 1022435876628267088) (lf 16040730767) (lf 16040730767)) (node (lf 909387) (lf 12752126000) (lf 909387) (lf 909387)) (lf 3227975))) (node (node (node (lf 598041) (lf 3506559) (lf 598041) (lf 598041)) (node (lf 11879702697) (lf 1135026967226826838) (lf 11879702697) (lf 11879702697)) (node (lf 9076798002144061571222) (lf 855774098683625486) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 958515)) (node (node (lf 1812127763) (lf 1117012563415990362) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866543) (lf 1022405085873045518) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338135) (lf 12751912982) (lf 6510338135) (lf 6510338135)) (lf 9187586568371679461560)) (node (node (lf 11476983971) (lf 8264979110216524578862) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 124805710315558) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 107762877497376) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 11745468587) (lf 1080966172666970166) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192777) (lf 16846143582) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859755) (lf 13153894460) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 10403029131) (lf 963865986829303854) (lf 10403029131) (lf 10403029131)) (node (lf 12483715234) (lf 1135033564565127258) (lf 12483715234) (lf 12483715234)) (node (lf 14564384969) (lf 999903580411117582) (lf 14564384969) (lf 14564384969)) (lf 2056419)) (node (node (lf 1269787) (lf 138554572144645) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1022407285433204758) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 7674566195271317061658) (lf 1843297) (lf 1843297)) (lf 14093884496544902529118)) (node (node (lf 125355869667493) (lf 8486529190285791756334) (lf 125355869667493) (lf 125355869667493)) (node (lf 1679437) (lf 999895880944042032) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 91270471270436) (lf 66528037642343) (lf 66528037642343)) (lf 3260721)) (node (node (lf 59927477723173) (lf 138553498271798) (lf 59927477723173) (lf 59927477723173)) (node (lf 132505178579089) (lf 87970325725196) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484325) (lf 8191345268403510935620) (lf 16980484325) (lf 16980484325)) (lf 3318163)))) (node (node (node (node (lf 286731) (lf 3506539) (lf 286731) (lf 286731)) (node (lf 11142328842320922066958) (lf 8855464078357723643962) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14832836805) (lf 122055186694156) (lf 14832836805) (lf 14832836805)) (node (lf 16040911023) (lf 127557845188696) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 125353386082358) (lf 1171471) (lf 1171471)) (node (lf 66524279119897) (lf 1144052859119059044) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245001371) (lf 6789122477532624715798) (lf 122610245001371) (lf 122610245001371)) (lf 8121147447)) (node (node (lf 2214813719) (lf 8265060173910305767468) (lf 2214813719) (lf 2214813719)) (node (lf 13490512067) (lf 1022407286104293408) (lf 13490512067) (lf 13490512067)) (node (lf 123709890961617) (lf 118757591285786) (lf 123709890961617) (lf 123709890961617)) (lf 3178761)) (node (node (lf 3288670247) (lf 138550947823668) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 124808529952848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803241) (lf 11140562982) (lf 136905372803241) (lf 136905372803241)) (lf 3522875))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1135030265090670668) (lf 1450033) (lf 1450033)) (node (lf 103367511405016791359471638) (lf 8117261024846317568014) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 132507057856689)) (node (node (lf 5436219409) (lf 138552155930631) (lf 5436219409) (lf 5436219409)) (node (lf 1126004372998013082) (lf 1022413881831981068) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980386013) (lf 96767089967126) (lf 16980386013) (lf 16980386013)) (lf 66527500640313)) (node (node (lf 6509830161) (lf 9372062976718496792620) (lf 6509830161) (lf 6509830161)) (node (lf 7047094345) (lf 1022413883442593828) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 855785095008026656) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 12416589993) (lf 1080990361923141684) (lf 12416589993) (lf 12416589993)) (node (lf 14966907023) (lf 15235416144) (lf 14966907023) (lf 14966907023)) (node (lf 614443) (lf 122057602613296) (lf 614443) (lf 614443)) (lf 3195211))) (node (node (node (lf 1384583) (lf 981879285827190828) (lf 1384583) (lf 1384583)) (node (lf 11879686289) (lf 1135030265761759318) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 855780695753490446) (lf 1777753) (lf 1777753)) (lf 811059)) (node (node (lf 5838675991) (lf 1026943869403299936) (lf 5838675991) (lf 5838675991)) (node (lf 12819243169) (lf 1022418280012775438) (lf 12819243169) (lf 12819243169)) (node (lf 8523604059) (lf 108861718052886) (lf 8523604059) (lf 8523604059)) (lf 1007707)) (node (node (lf 1351717) (lf 1135009372356165678) (lf 1351717) (lf 1351717)) (node (lf 6107521091) (lf 1022435873809694758) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 8191291205416773091360) (lf 131407277777063) (lf 131407277777063)) (lf 3227943)) (node (node (lf 11745452195) (lf 1026932871938015286) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 78074720927756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9224444023323630321834) (lf 14764703804) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277145))) (node (node (node (lf 11476787339) (lf 1035923580867362862) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 8486529217773582450784) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272265) (lf 114358739402766) (lf 15101272265) (lf 15101272265)) (lf 1728691)) (node (node (lf 12550627467) (lf 138555109081095) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 124804636573718) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 87971265249306) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544902529118)) (node (node (lf 30239724199971) (lf 8855473078959908634670) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 16845766704) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 101166076067876) (lf 66528037642313) (lf 66528037642313)) (lf 3473717)) (node (node (lf 97318390292621) (lf 1080990361923141686) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 91268860657676) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 8560280150977884684358) (lf 16980484269) (lf 16980484269)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 1135039059975864378) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007257) (lf 6493929531958414721038) (lf 2007257) (lf 2007257)) (lf 1974385)) (node (node (lf 11745239183) (lf 16911876101) (lf 11745239183) (lf 11745239183)) (node (lf 16711622825) (lf 1135043460975231078) (lf 16711622825) (lf 16711622825)) (node (lf 9224362949183415074970) (lf 8117288050842128351254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 7986798679)) (node (node (lf 6375612439) (lf 1135026964408254508) (lf 6375612439) (lf 6375612439)) (node (lf 127008023044291) (lf 1022418281220735008) (lf 127008023044291) (lf 127008023044291)) (node (lf 8302034753247350751392) (lf 122056126218266) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3293449)) (node (node (lf 3825541157) (lf 1080976068271767604) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 1044959921273897028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 8560280133385698639910) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (node (lf 62125695672337) (lf 1135032464113958988) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881991) (lf 6493974567954688507918) (lf 122610110881991) (lf 122610110881991)) (lf 1085498367919587504)) (node (node (lf 14026940559) (lf 1035945571099918422) (lf 14026940559) (lf 14026940559)) (node (lf 1423171021246464044) (lf 1022431474018287628) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1810637) (lf 101165136543766) (lf 1810637) (lf 1810637)) (lf 113643491687329514818043960)) (node (node (lf 1843361) (lf 138550142468142) (lf 1843361) (lf 1843361)) (node (lf 14564270279) (lf 1022431475628900388) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076771388835266596) (lf 990879885126238240) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440927)) (node (node (lf 1400875) (lf 1144046255204073524) (lf 1400875) (lf 1400875)) (node (lf 1071971074081079438) (lf 15235481688) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056429) (lf 999903583229689912) (lf 2056429) (lf 2056429)) (lf 3211601))) (node (node (node (lf 1646761) (lf 138550008184837) (lf 1646761) (lf 1646761)) (node (lf 16174686353) (lf 8855473100950141190230) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769417) (lf 8117396132835138928654) (lf 66526963769417) (lf 66526963769417)) (lf 2056437)) (node (node (lf 1237126) (lf 1035953267681312868) (lf 1237126) (lf 1237126)) (node (lf 12752191648) (lf 1022435872199081998) (lf 12752191648) (lf 12752191648)) (node (lf 15101321431) (lf 8191345243114743496726) (lf 15101321431) (lf 15101321431)) (lf 2056411)) (node (node (lf 88255274414891845003001860) (lf 1135024765519183918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 16845684774) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 118757993938976) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457325)) (node (node (lf 6862972516324592599178) (lf 981902372551442486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432081) (lf 8117243009348296425484) (lf 14027432081) (lf 14027432081)) (node (lf 7584194605) (lf 13289111622) (lf 7584194605) (lf 7584194605)) (lf 3391835))) (node (node (node (lf 7453250302387237781643) (lf 138550142418951) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 8855473106447699329120) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 8560289127390813863950) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8121131061)) (node (node (lf 119859250946186) (lf 139654889267326) (lf 119859250946186) (lf 119859250946186)) (node (lf 13758931139) (lf 1022438071759241238) (lf 13758931139) (lf 13758931139)) (node (lf 53332555800609) (lf 8191147086930162090010) (lf 53332555800609) (lf 53332555800609)) (lf 1148555360443678910)) (node (node (lf 88859811084653856798556166) (lf 1135039059170557998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344237589254090412032012) (lf 15235219512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835916005) (lf 990896382632755236) (lf 136904835916005) (lf 136904835916005)) (lf 3473719)) (node (node (lf 792728653582860428) (lf 1144046255204073526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 104463000371212) (lf 6107586627) (lf 6107586627)) (node (lf 7584211047) (lf 8117540284307098763344) (lf 7584211047) (lf 7584211047)) (lf 3424613)))) (node (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 105015105904783) (lf 8486466156383682871372) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 8117243010447808053262) (lf 1761367) (lf 1761367)) (lf 13577312605488510992432)) (node (node (lf 2214731791) (lf 1080966174210916410) (lf 2214731791) (lf 2214731791)) (node (lf 11585104750433446281242) (lf 1144052859924365424) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 191321466445900) (lf 855774099220496406) (lf 191321466445900) (lf 191321466445900)) (lf 16712130791)) (node (node (lf 6375563279) (lf 1135032461966475308) (lf 6375563279) (lf 6375563279)) (node (lf 4899528773) (lf 1022431475360464928) (lf 4899528773) (lf 4899528773)) (node (lf 1013430876934635680) (lf 90170691190816) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244301)) (node (node (lf 7046897705) (lf 1026943867054456884) (lf 7046897705) (lf 7046897705)) (node (lf 14966988999) (lf 1022439174492110918) (lf 14966988999) (lf 14966988999)) (node (lf 893027) (lf 101166881374256) (lf 893027) (lf 893027)) (lf 3227973))) (node (node (node (lf 335877) (lf 3383707) (lf 335877) (lf 335877)) (node (lf 11216124826914660876304) (lf 1135039061183823948) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653068487) (lf 8117288046444081840142) (lf 135804653068487) (lf 135804653068487)) (lf 1085497268139327664)) (node (node (lf 11879587985) (lf 138552827502678) (lf 11879587985) (lf 11879587985)) (node (lf 173726931255340) (lf 1044959917515800588) (lf 173726931255340) (lf 173726931255340)) (node (lf 53332690034775) (lf 10066821142) (lf 53332690034775) (lf 53332690034775)) (lf 136904835801273)) (node (node (lf 87650737709102135901454371) (lf 1008901980485500974) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012101) (lf 1044959919126413348) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 999903581619077152) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211553)) (node (node (lf 3959808043) (lf 963872580610506806) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 15235514460) (lf 1712209) (lf 1712209)) (node (lf 2056431) (lf 120958627840056) (lf 2056431) (lf 2056431)) (lf 3227987))) (node (node (node (lf 1812045835) (lf 95661135872007) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 1144052858179534934) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987498008) (lf 990869989521588238) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2056439)) (node (node (lf 5972893719) (lf 1080990363466727526) (lf 5972893719) (lf 5972893719)) (node (lf 5570601027) (lf 15234875406) (lf 5570601027) (lf 5570601027)) (node (lf 140202699612375) (lf 122055857782806) (lf 140202699612375) (lf 140202699612375)) (lf 139105000128732)) (node (node (lf 94569275629730) (lf 1135026964542472238) (lf 94569275629730) (lf 94569275629730)) (node (lf 1794251) (lf 1022425978875985968) (lf 1794251) (lf 1794251)) (node (lf 1908841) (lf 8560289137286418513952) (lf 1908841) (lf 1908841)) (lf 3457327)) (node (node (lf 33538393350181) (lf 138552827101238) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206673) (lf 855771899526119436) (lf 15101206673) (lf 15101206673)) (node (lf 16175177957) (lf 14899724382) (lf 16175177957) (lf 16175177957)) (lf 3539291))) (node (node (node (lf 9887797121270128132100) (lf 131950455947316) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512780695877238806) (lf 1144052858850623584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 6789095455934860443670) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2040053)) (node (node (lf 1269901) (lf 9150368781461153497132) (lf 1269901) (lf 1269901)) (node (lf 15369576645) (lf 16845553686) (lf 15369576645) (lf 15369576645)) (node (lf 12986944728738600452128) (lf 101165404979226) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162371)) (node (node (lf 127005338427555) (lf 1144052855495180334) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 124807857881148) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915977) (lf 8117540260117842952228) (lf 136904835915977) (lf 136904835915977)) (lf 3227961)) (node (node (lf 1062944631225090188) (lf 9150503897146556252218) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1794259) (lf 8191237151226128269324) (lf 1794259) (lf 1794259)) (node (lf 7449927727) (lf 8560280156475442823248) (lf 7449927727) (lf 7449927727)) (lf 3408231))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 90119) (lf 90119)) (node (lf 11142328842871013457958) (lf 8855446063959214129210) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777875) (lf 118756651761676) (lf 1777875) (lf 1777875)) (node (lf 16175194287) (lf 120960775323736) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758505101) (lf 102263641554998) (lf 13758505101) (lf 13758505101)) (node (lf 66524279136297) (lf 9372026978707803340900) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610379350219) (lf 8559982887014198624278) (lf 122610379350219) (lf 122610379350219)) (lf 8523817079)) (node (node (lf 14832377997) (lf 138550008266796) (lf 14832377997) (lf 14832377997)) (node (lf 12027664485213765386246) (lf 1022425977399590938) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025179345) (lf 999903581216423962) (lf 123710025179345) (lf 123710025179345)) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 981886979388424244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 127558583386172) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899593) (lf 96768163708966) (lf 136904835899593) (lf 136904835899593)) (lf 3440955))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 8781505959783715651726) (lf 1135026966555738188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641372183) (lf 6789095451536813932558) (lf 52232641372183) (lf 52232641372183)) (lf 132507192074417)) (node (node (lf 5435957261) (lf 1035940073541779532) (lf 5435957261) (lf 5435957261)) (node (lf 105015911211163) (lf 1022405085738827788) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 91269531746326) (lf 14832853197) (lf 14832853197)) (lf 1144050661371723990)) (node (node (lf 1288081172219478030) (lf 1135039059036340268) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 5973286981) (lf 15235022880) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 8117360113933724549152) (lf 1892579) (lf 1892579)) (lf 3211535)) (node (node (lf 11879653541) (lf 1080989262411497524) (lf 11879653541) (lf 11879653541)) (node (lf 14966939847) (lf 1022438075651555408) (lf 14966939847) (lf 14966939847)) (node (lf 909355) (lf 108863462883376) (lf 909355) (lf 909355)) (lf 3260743))) (node (node (node (lf 598057) (lf 3539327) (lf 598057) (lf 598057)) (node (lf 11879702673) (lf 9371927891819419615318) (lf 11879702673) (lf 11879702673)) (node (lf 9076770979996205891734) (lf 90169483231246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 974931)) (node (node (lf 5570256915) (lf 138553095569413) (lf 5570256915) (lf 5570256915)) (node (lf 139650796044462) (lf 1022407284896333838) (lf 139650796044462) (lf 139650796044462)) (node (lf 8523620447) (lf 7674728322658879438870) (lf 8523620447) (lf 8523620447)) (lf 1121531562716496056)) (node (node (lf 12013854883) (lf 8412553062806469427246) (lf 12013854883) (lf 12013854883)) (node (lf 5167996995) (lf 124807321796646) (lf 5167996995) (lf 5167996995)) (node (lf 57731273252903) (lf 108862389141536) (lf 57731273252903) (lf 57731273252903)) (lf 3227941)) (node (node (lf 11611234467) (lf 1116994970222805046) (lf 11611234467) (lf 11611234467)) (node (lf 12396644407632368042000) (lf 15571116136) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056395) (lf 13288128572) (lf 2056395) (lf 2056395)) (lf 3539287))) (node (node (node (lf 11476770955) (lf 981880385338818606) (lf 11476770955) (lf 11476770955)) (node (lf 33538661834789) (lf 1135039062123348058) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711885015) (lf 12751847438) (lf 16711885015) (lf 16711885015)) (lf 2056403)) (node (node (lf 3959644171) (lf 138554572144647) (lf 3959644171) (lf 3959644171)) (node (lf 14161600707) (lf 1022408384944848918) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051161) (lf 8117288053041151606810) (lf 53332690051161) (lf 53332690051161)) (lf 1720444884832141422)) (node (node (lf 1368103) (lf 8855464071760653877294) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 1022439173015715888) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129454243881) (lf 855780697229885476) (lf 62129454243881) (lf 62129454243881)) (lf 3309873)) (node (node (lf 90673421238059478307651620) (lf 1035953265466703926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353737) (lf 855774098549407756) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906676941) (lf 120959433146436) (lf 15906676941) (lf 15906676941)) (lf 3375457)))) (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 97318524510375) (lf 9150611983537613340730) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482329) (lf 127552744914956) (lf 16443482329) (lf 16443482329)) (node (lf 2089199) (lf 122060555403356) (lf 2089199) (lf 2089199))) (node (node (lf 3154255887) (lf 126452897726518) (lf 3154255887) (lf 3154255887)) (node (lf 11511025036863824265240) (lf 9150666050922397696102) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 720658407778156566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8523800679)) (node (node (lf 2214813711) (lf 9150503889449974857772) (lf 2214813711) (lf 2214813711)) (node (lf 14430052551) (lf 1022408385615937568) (lf 14430052551) (lf 14430052551)) (node (lf 123709890896033) (lf 8191345245313766752282) (lf 123709890896033) (lf 123709890896033)) (lf 3211529)) (node (node (lf 3825541159) (lf 1144016568389681204) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 124809469476958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 999903582021730342) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244349))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (node (lf 62125695688749) (lf 8486529206778466173004) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215052822) (lf 8191048001141289992206) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 132507057660081)) (node (node (lf 9731956877) (lf 138552156414028) (lf 9731956877) (lf 9731956877)) (node (lf 1126002723126591642) (lf 1022418279878557708) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 855785094336938006) (lf 1843421) (lf 1843421)) (lf 13872496543863466164312)) (node (node (lf 1297089471455625232) (lf 1144052855360962604) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 1022418281489170468) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 8117396142730743578656) (lf 57731139018789) (lf 57731139018789)) (lf 3227927)) (node (node (lf 15637815465) (lf 138553900974132) (lf 15637815465) (lf 15637815465)) (node (lf 16040845455) (lf 1022438076188426328) (lf 16040845455) (lf 16040845455)) (node (lf 109412288176133264657432618) (lf 127555160834096) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391821))) (node (node (node (lf 1646727) (lf 1008900883591462956) (lf 1646727) (lf 1646727)) (node (lf 16174686381) (lf 9371954913417183887446) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348809) (lf 8191147080333092323342) (lf 53332287348809) (lf 53332287348809)) (lf 679987)) (node (node (lf 47832447000599) (lf 1035951068658057312) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416589985) (lf 124804099702798) (lf 12416589985) (lf 12416589985)) (node (lf 8523604055) (lf 8117504223624242528278) (lf 8523604055) (lf 8523604055)) (lf 1007675)) (node (node (lf 55528894341157) (lf 9371783754641110941742) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 1022438072832983078) (lf 6107521035) (lf 6107521035)) (node (lf 131407143297191) (lf 114359947362336) (lf 131407143297191) (lf 131407143297191)) (lf 3260711)) (node (node (lf 12550791339) (lf 1080976068271767606) (lf 12550791339) (lf 12550791339)) (node (lf 14027432137) (lf 855766401967898636) (lf 14027432137) (lf 14027432137)) (node (lf 1941613) (lf 14898937916) (lf 1941613) (lf 1941613)) (lf 3293529))) (node (node (node (lf 13624270987) (lf 1080959577141149742) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 8855464099248444571744) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711950553) (lf 118756785979406) (lf 16711950553) (lf 16711950553)) (lf 9224480056518695862450)) (node (node (lf 14698111115) (lf 138555109204088) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 1022425977131155478) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 90170288537626) (lf 53332690018337) (lf 53332690018337)) (lf 140204310257855)) (node (node (lf 56628540137507) (lf 9150620984139798331438) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132727140365) (lf 124806918275128) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642281) (lf 104464610983972) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 97318390243469) (lf 1117019159478976566) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 855780695619272716) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 120959567364166) (lf 15906480301) (lf 15906480301)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 9372026955618059157562) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810629) (lf 6789077437138304417806) (lf 1810629) (lf 1810629)) (lf 62129856913457)) (node (node (lf 783705509597364358) (lf 16911876103) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16644513960) (lf 9372063008604333998182) (lf 16644513960) (lf 16644513960)) (node (lf 9224371956382669815962) (lf 8191075027137100775446) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 7986798647)) (node (node (lf 6375612431) (lf 8855446056262632734764) (lf 6375612431) (lf 6375612431)) (node (lf 15503909063) (lf 124805307662368) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764448) (lf 127553684439066) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326217)) (node (node (lf 7046766629) (lf 138552155930676) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 15235317828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579047833768) (lf 120957419880486) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 8855473095452583051340) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653084887) (lf 6789122473134578204686) (lf 135804653084887) (lf 135804653084887)) (lf 8892402629997261095088)) (node (node (lf 10805715085) (lf 1080981567373705302) (lf 10805715085) (lf 10805715085)) (node (lf 173726931304500) (lf 1022435872064864268) (lf 173726931304500) (lf 173726931304500)) (node (lf 2072797) (lf 104463671459862) (lf 2072797) (lf 2072797)) (lf 136905775456441)) (node (node (lf 15100813457) (lf 1144009971319865390) (lf 15100813457) (lf 15100813457)) (node (lf 15638012103) (lf 1022435873675477028) (lf 15638012103) (lf 15638012103)) (node (lf 130307766132933) (lf 10737909792) (lf 130307766132933) (lf 130307766132933)) (lf 3490079)) (node (node (lf 3154485291) (lf 138555109081140) (lf 3154485291) (lf 3154485291)) (node (lf 1071978771065159822) (lf 16846094424) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1941707) (lf 12752191544) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 109962438246534) (lf 138550008184839) (lf 109962438246534) (lf 109962438246534)) (node (lf 8855234388183685070992) (lf 1135033564296691798) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769369) (lf 101164599672846) (lf 66526963769369) (lf 66526963769369)) (lf 2007267)) (node (node (lf 14362534022) (lf 1080989263955099748) (lf 14362534022) (lf 14362534022)) (node (lf 12752126112) (lf 1022438071222370318) (lf 12752126112) (lf 12752126112)) (node (lf 140202833862871) (lf 8560280124589605617686) (lf 140202833862871) (lf 140202833862871)) (lf 2056379)) (node (node (lf 88255274414894044227608580) (lf 8412697177994545545262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698520779) (lf 1022418282294476848) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 8191345248612301635616) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359023)) (node (node (lf 1417261) (lf 1008923970718318646) (lf 1417261) (lf 1417261)) (node (lf 15101206729) (lf 82472767504396) (lf 15101206729) (lf 15101206729)) (node (lf 7315693645) (lf 13960200272) (lf 7315693645) (lf 7315693645)) (lf 3440987))) (node (node (node (lf 1155085) (lf 138550143148078) (lf 1155085) (lf 1155085)) (node (lf 11437512781245968695334) (lf 1135033564967780448) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1794139) (lf 122055320911886) (lf 1794139) (lf 1794139)) (lf 7852564533)) (node (node (lf 1319067) (lf 783720896652492844) (lf 1319067) (lf 1319067)) (node (lf 125907840311491) (lf 1022439171270885398) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555735073) (lf 96767358402586) (lf 53332555735073) (lf 53332555735073)) (lf 1148555360443547838)) (node (node (lf 88859811120682653817520134) (lf 9372026949020989390894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827885064449117683724) (lf 16845832248) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 999903581887512612) (lf 136905372803303) (lf 136905372803303)) (lf 3506487)) (node (node (lf 1062946280693907620) (lf 138555109081142) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586579) (lf 999876089398919180) (lf 6107586579) (lf 6107586579)) (node (lf 8523751535) (lf 8191327260602071187536) (lf 8523751535) (lf 8523751535)) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 105015105872015) (lf 8855401037858544992332) (lf 105015105872015) (lf 105015105872015)) (node (lf 48934106587159) (lf 8191029986742780477454) (lf 48934106587159) (lf 48934106587159)) (lf 13577312605488510795824)) (node (node (lf 3288473615) (lf 138550947823621) (lf 3288473615) (lf 3288473615)) (node (lf 11585104750433446215706) (lf 1144052860461236344) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101305051) (lf 8117306065240637866006) (lf 15101305051) (lf 15101305051)) (lf 16712130775)) (node (node (lf 6375530511) (lf 9371972904725949218860) (lf 6375530511) (lf 6375530511)) (node (lf 5436416071) (lf 1022435873407041568) (lf 5436416071) (lf 5436416071)) (node (lf 827491) (lf 8117315077937450762272) (lf 827491) (lf 827491)) (lf 3260685)) (node (node (lf 11342766245) (lf 1080987063388209204) (lf 11342766245) (lf 11342766245)) (node (lf 14027382927) (lf 1044959921408114758) (lf 14027382927) (lf 14027382927)) (node (lf 893003) (lf 104465416290352) (lf 893003) (lf 893003)) (lf 3342661))) (node (node (node (lf 204817) (lf 3408255) (lf 204817) (lf 204817)) (node (lf 11879702701) (lf 1135043459230400588) (lf 11879702701) (lf 11879702701)) (node (lf 122609976533143) (lf 8191075022739054264334) (lf 122609976533143) (lf 122609976533143)) (lf 974965)) (node (node (lf 14027071633) (lf 1026940570868416602) (lf 14027071633) (lf 14027071633)) (node (lf 12819325103) (lf 15234859020) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701915) (lf 882809990636142614) (lf 69825498701915) (lf 69825498701915)) (lf 1121531563521933528)) (node (node (lf 11208532131) (lf 1116988373153005614) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 15235055652) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 12751994912) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244321)) (node (node (lf 3154468875) (lf 981886979388424246) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418185) (lf 16846127196) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958091) (lf 122058139484216) (lf 1958091) (lf 1958091)) (lf 3359063))) (node (node (node (lf 1812062219) (lf 95666571755566) (lf 1812062219) (lf 1812062219)) (node (lf 3959873587) (lf 1135030266030194778) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 9529950222) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2023651)) (node (node (lf 3825475609) (lf 1117019160485757030) (lf 3825475609) (lf 3825475609)) (node (lf 5033746499) (lf 16845488142) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 127553416003606) (lf 17114587355) (lf 17114587355)) (lf 139105000063196)) (node (node (lf 1026915284316102818) (lf 9371927869829187059758) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1663115) (lf 1022431476434206768) (lf 1663115) (lf 1663115)) (node (lf 62129454243941) (lf 122056528871456) (lf 62129454243941) (lf 62129454243941)) (lf 3522863)) (node (node (lf 26941055082509) (lf 1026940568519524406) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948497) (lf 7231844329804901122060) (lf 16174948497) (lf 16174948497)) (node (lf 16980517101) (lf 15570813032) (lf 16980517101) (lf 16980517101)) (lf 3244381))) (node (node (node (lf 9887797121270329483268) (lf 16911859717) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1515577) (lf 8855473108646722584676) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 855768601662275606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980549861)) (node (node (lf 1810587) (lf 1135002775152082988) (lf 1810587) (lf 1810587)) (node (lf 15369609413) (lf 1022405086678351898) (lf 15369609413) (lf 15369609413)) (node (lf 12986944728738332016672) (lf 990876586591354906) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195139)) (node (node (lf 783718705347707014) (lf 117653515976756) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 124808529051708) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915945) (lf 118758262374436) (lf 136904835915945) (lf 136904835915945)) (lf 3277113)) (node (node (lf 1062946280693858444) (lf 1135019268766269498) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 107761535320076) (lf 1728707) (lf 1728707)) (node (lf 8523735087) (lf 120960238452816) (lf 8523735087) (lf 8523735087)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p28786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2630085549747181c124863496db149433d85810a79217e24d8efc903f206c3fb472d8bf61522388c8270e22012232acf250091171e79c8bc90b1a16f432a86390b8e095402b471b906a1cb2333c839103e194232acbc91e720f7c32e865510be1b0c3188e53176e2db4333865d0b9216f401a8033006e00e457e8adf16aa08945d18447040a1094432423d8e36399411e4f51809201e47a7cf3f0e1d2dde39f812e90bf0f7c35e86310b1a015c2de80330b9200dc112803516ee2db457e8adf16aa09d4102885e9ce739cc38d4f4d86320eea7a5c3e900ad3d2612e825f13053d1e41787729e8b19dc410c82f104219423e5c8270f951c9641a87249e831a3c2fd84471e8211127a1c68f0bf60edc1da8f4189760c0c37687ff0a913cee40087888b8f171c2de8f3a9e7f20dc38d4f3d817a015a79dc03300720ed25e4cf390cca19742de86550c6a18cc36081ad0182015c73480390aaa23845e48b550a8e2e8a79cc65d0b7a19542c586331e6f0cfc35f4f3587be015a799c0bf00ad3cc61ef8638917f22fc02b4f2f919a015a796c9ed0ee13cae230854d809215343e64f259e4a1c42794c32b01c213e423083cd1e4f1f2c792c8270f6d1d1e41387469e4702d402b4f2184aa094c02b4f1f8c0e089a78ec29f1e2e120a78dc1cb038e008278cc6cd04be03ac720847d1e2f1e343cb87dc9e2b1b4c35086090de93c4e3678e189ddf1a647774e1b8da2386a370c6d10d021b82154c2a90de91f0e41787c29e2326dc2da86dc9e1f06b4786c0c100ad3c2e3cb878c9e1308fc1114f07847e089a782c7751003206c4004e7f8d9e39fa3c1c83d0f06387a781c3170aa53c061a48efc9dff0fbc25e847a9dfb1b3c07584c108fd3bee3f384fc9df303c47634ef781e238aa77ac68f0bf61b92779c5c30cd21252778c35d0b993bbe068827c9ddb196c1318eeb88363ba617a80209dcf184c2e646db8bbe1b6a772c3d307693b8e1a9838c9dc30cf402b4edf86ae0ff425184949c2f1b5c70a82af1c2e098c7534edd8a9a012270ac6d70b9607440e98e148efb209c3be47818fca1e0276dc3ef08553b6623185169daf178431942a98cc60aa276ac5f70dc93b4e30386389017202c2d74ed18c061bca767c5e31d6f0d7475b4ecd81a23372765c6a30de53a9636b866d04c63a9424b4ec98dae124433682b09d8f1b5c0e782bf05593b160e785cc9d870bfc1c64ec187a2145275aceb50f853af62f78ebc9d7f072475ec08903f51f4e41e87d29d7717fc72846eb8d961baa079c6d703a603cc15746dd8d021b72651c6030df11fb60688cc28e0f1c1c3f643ff87fe0082224c0d102e2328a221c4490cc2110a75cc5ff0dcf1b2c34986e69d6f18142e64eb5905e2102759c29705b13ac6365868f0bf61b9a757c5270c160c5c352855a9d5b0d4c74b4eab834a067c29f4e218a4e14ac0c048079c421b92385c70b100e16ba3edc7070fb53aa641c87d49d4f0d8c752c36100410d561ac835500413a8e1af835b00411c1638287d49d43157c2a547ff8ffe210274fc5290a5600823d8c81b0f613a7625885eb0dbd3a6e70e88129d331754744861d0eae20f44094e978bde39b274ac5f71d271b2c3734e91811a0ed23afc5250bd239b2384c7090ebd3a3e2a58e8d8eb61ffe41787fe9d1706f41034e89836e08bc1034e878b8216f41544809901216ba742c6ed1cf6081a741c5af0fb2206c4054e81811207f273fc25f053539f60de825f05451b9636586e49c3712b470d475d90361d7273dc75d1036210a73cc17f0c1a060a389c29100921dfc2a6c8110e25085e01b854d042e060273bc19f027e058273ac0370342084c0bf4e73906e1cf2738c401092100f6020803d00ba01e2219c433086e19ba2a7c5270a9e1732737c5250a520c02736c6d703921732735c60b06a61732734c0370346015a000c00d000206540a84e67838a17bc1ab85cc9ccb20dc3b04e6380720cdc02b4e619ac218646a74745906e1d1272ec19f1cb9397e1658d909cbb00dc09f81829cb7084c01b81a103091e8641a87a09cb31b4c34d8e568f0b0a8c093878510721cca72bc61105861bd272ac6d10bca19fc36d4e53852a015a728c6cb0d261bb2727c34100ad3936410882f0f0d38d62378516893f0ff424f86d509a638d2725c83d0f053926365825f0d260a8c52a86e69c8b38fc27d47058e0a20fa2c8c591092d38ae36b8e2a9c63147c33b85d91c612a3e292853c907720ec7228a8e8dbb12dc36e4e4786761afa722ca911c8712dc71d4e4181d60a8a71fce1d0fcd38f606881209c7719e471cc6d10db938de36a840109b638d61ae848e9c671b5420084db06ba125a53fc52505fe150a52ac83f13db20e43c2483b952220ec3398a7f0bca19c4490c6d10dc312dc370483b935a2a4c26386870d961ba441d870b10522a4449086b3050a27b2490c83b0e161fc4368844d08a2295434083fb096e1b8420d85cf0bca17b41758a7f1242147c718c14f0a6938be36b82a89c5b0cf42cb4e2b83920ab2713c0eb037a389c23e4e29850a1aca713c64f0545389636586e9107e1c143ea83490bb6388c325847a9c471b2c2ff81b70dce38862d7883f101320e44044e1f8d9a03ac14f4e1d907a20ea70dc6810dc1386634986e89c2f125433682ae9c2b12542c8c4050041163e2c780550b21) (ReplayFast.packedGroup 6 0x179433f86d89fc319cc2984fdf904e0ed27eec7bf10513f6e25a838c9fb335546a38425193514f62c3853c9faf04d428e47438fb61d0a7eac06b012d3f4e33e84710d853f4606a84469f9f06c42c94fcd8ce615843584fcb83920aba7e4c227045207340c14fc78f861f5a7e2c7670e1d3f0e3c6829e9f8335846aa86ad1a613efe387876704753ef60e78e2e9f770d741fe84a5091d3ee636e89f289470ff425182ff08351c6e069871b0e053ede3418a8e9d870f441a985e709563b0a7dac5e71d853ece1e8835307610916123824500ad3ec61ab84a3091d202e24d834910153ebe2518fad87fa123a7d0c49b1f413eae16186110df13ea612e82a29e53179c7944fa78d46395a7d2c4511c1512e625c85eb0dbd3e8e21a84749f430d2423d4f998c1e13643794f778d4613847204f75834e05927b4c1af0b253d66126824b00ad3d4e2008f4b81aa112a7a1c0d508893d061a4847e9e531a0c17f8a8e9e3b03542214eff837a0a8a74cc1af0b2d3a3e34d8e409d131f0c2144e85811e38621d9c5bf076537ae6c985471bd53a0617183189c83183c3794e198dfa1c0a41ec6771ed120e63658f40906f1b2c7a1483580463d4a417c6cf1e3920b63658e848f0b1b3c3c2482780663e62364c0150d9120961f38f4a904708bc74c45918daa164229ec5250a7920762908e8e903702ac79442a98da60aa240cc6cf1c811bb636586ec90231b547ba472d8a421cb2407c5e31eb120360d68f3c90171b3477f47fb8bf23a223fac5ef1d011fce3658e188a63147c29845498a4215220a9c02502a50556012815482a300940a842ef804e0bba176c02705d90bc601382f080fb008c03e4079804601e203dc02300f501fe011807e81a700b406940938056024a0bac02f02e905de017817682e700bc0b942f3804e0bca0abc02502ad0c260188308861700c4185430780620c1a374c6cb0dd1152e290854a8f5f20e43d747ef90721fca38bc83d0e2d1efe41e87fa8f7320f43df476f907a1dba3a7c8110e9d1d2640887488e3f204438f476590221d923d3c8110f711e9640887a687f3209c1fc4701904e1c023cec8270f391d36413874c8e5f209c3974797904e1e9209ec79702791de63cb87788e731e5c39c47c58fde1f123d9c7ef0f651cde3f787368fcb206c40547d1903620623dec82f10591dae417876a8f3f20bc3fa47958f2a1e7a3ddc7950fa11eb63ca87ba8f571e543d547938fca1e4a3b3c7e50ecd1d463f287508e971f943a54351906e0d4237fc8370dfd1e6e41b879a8dfb20d437e4651904a19423a1c8230ca11c5e40e86508b5f203c2d74715901a16ba1fcc7bd07f10d463d68350827b1d0c09e40498e2e0122387c71500911c3638780488e071c3402440138e06004a380c70100251bfe37f80129d43053429a478d8f1a1e5c42386e48fab17d42908ea0853f1334075829d0c9e1b2c14f85ad0c92169c372883f10721f54241429b8d9e0a6a151c6cf05450a76367829c85431b3c150447f8d9a11fa241c6cd090511ee366847a88fb1b3423e44818d9a1202299c51f0a6514d628f853484a3178c1284f678da63d9a79cc6d31e712f262938bc89ee30f4c7bb4ebf8bc23dc2368c5ef1d7d171e36885c699471b4c65146db8da21b6a768c6d31da13b2e3698eca842f068410b4e79806e39e236ec6d10db93aae2928eaa9d3b1b4474e4e718daa39c272bc6d31cad05fe01b817e830300dc0c04183806e060a0c3c037030d0c6601c83188def1b4c37b46f58da61bd237cc6d30df11bce36986f28df71b4c37d4185806e0612249c6d50925124636a849085631b5c15844978daa125a247c6d5091d125636a8494829714ac0a542e98a520ba22adc5270ab5035e01a80d6812f00cc04b40d5806a035229fc5250a7d150629285408ab3149c2ac45578a4e155a2aac5270aa9154e293855285571b5c15542ad8dae0ab2157c6d7055d150e29285428dbf1b4436f46d98da21b6276fc6d51dbd2db62ee8b6c9de71b547794e21806e38827cfc1e103ba2faa37ec6fd00253e7634d8f9b8cfa1b027ccc09700da01bc2e64f9799e634840878c4a9f2b31e40878d169f27114466942e7863214a4173866e9f23100c01040758b8a170c03a8e9e9f1f195c32f86be9f1b00cc01b82249f171b343678a029f1319ec7c3c5810d7d079e2ec814f03cd3e1626384cd14bd3e0e36686cb14d53c0e34f86050a4e15dc7814f818072110a376c5fd0d1e1bb2128c2511e61391e63382051b2114f633d8e470a793dfe34f84450cb21b0a7bec69f0cfa119c3614f4d8bfe17ec4b84d1b9a8614bc68d46c9803a0d7c7a646c78d8e194c3644f7b8a3a3de623980569eef18141a983b69eeb19f41fe866e9ee7013400b8160987b339c64a811918793dc630283d30c713cc63028f309edf38743f84f6d8a4217f434b81710a953dae74682069ed3147c3f887690a6609b42ae827f0d813d962938f649ecf1a6c79c47738d320344417877304f11d5640d87549ecb15dc34e8bc89ec708b41034f618c0a0f6c31c4f5f89921b927aec2650cdd3d6e36781bd05353d6612781fe8fef09b43b6c7f710361db27abc5c10c71393672686509d1f17f434b81711d1e082a3abc83d0ead3d560c58b509e9f3d3c0244f5380923d3c03f4f398c061bd2792c60507b618ca732c6050c69)) (q (ReplayFast.packedGroup 6 0x1aba2a4cfdd0a914436358910b8f7a205a884c6031d95441e26c86f2a20b06ac0b25103867a0c02880c0eb01a23222322c6450c7e190c3388f470f8609e4215827f089a1b0a87fc5f70ba643f61e0861aa1f706e414d50f9827e05fa871c5f70d0e15a48718e92a02f19b486d9017055d43de1e88ee2a1d743ac42150f58fde205284fd09f108143ce2b4853321e343bc35845318ad214c2877c7ef105543b62af8530a1d71f4430e50e99c3a1b92873ce9b0dc93a861758ea0a1cb151c70850e39d36186a41dc83b14e943867b6817110061de413e4fe58afe3f942ad50df8b1a015a86ece6b06310e5e2c990030b310e3e1cb85b7071d436e13181d1055d43660ac90d78bd214fa86ac5b90b960e4a869c0b11dc1189631586250b9914de19e85e10a6d43462ee859487730b6c17643b387660ee2867c6090df5433627c8e0aa1971e5439150c981820faa6f5cdeb1c190e261c483eaa047129c8114faf86ae3eba863c5b10b7e0e4a862c6191c25430e1918710a183034406b8cd2a17f16dc2e581f687130df41c485cca17b11d433e869d0cdd42ee1a98392a17306c414b45378a6e0c02851c0af214542de0eb815ca16b19bc859c14302c142c635e8296a15f1d2c39050ad8e3a01e2855c275027605da854c05b0125429e7498a55053542960d38160a1173a8c84547ab9dba012439887ab01a6004418350a380c6022a850c3530966402a84fc7bd0d6142763458451097a10a284dc6730d0e1ac44188829103e3874298859b1d25426638b8828a03f062c80f47ff97322d342a38bb28e5b1a3c75887ff0e59425e331866d088942560de82089d030cc474050938f7a2102848c13b02a1423e0f7815ea11b1bac71f84fc8fdb12943f684b714cd422e30585cca113046461c50878ed609ba842c2c121070aac15686630b821bd222fcedd08bd420634386e8a05f21143f942c5858a40ba22fc7cd08bd41fe32385a508f541f612d8278a0f7034413c4e1f837a387a3f6c4b70fd919263ee87db1e16211432450798bda2482416c5ff105941de30586a5062e154a83ac14f0cee14ca839c25b10411fb623b87eca0e316b4151506f907e27b440c506d81d6192637586e90b4e1924151506b8bfe1baa834c1bd1031419e0de87dd1e16206282dc1c503f5416607582a0a09f053c136501988de1afa780c6090ab539e61de83b48fdb12647dc8a671cf2285412f80eb0fda2a7450f847f0b5a169440c8a551ca1287e12f905a8fdb299c73c8fb9143e3c0416187ed20313c0650a80eb0d9a12644ba8e7d095e12d43c58a79147a1f6c78047ed8d461fb452c4e79895e3ee450f8e87153a1a4c533849914f239e454d86e9108220fc7a38ea9096a28f41a4847f08f6193c8278dbf050a26ca73ccfb91d0e2a7434986cd1366096c25a867d1e8628f452c880b07de1f5c3ed90590f86211433b8e51150a17ec73c8a90a0cb1c1423f46f98c1e1be2831c1711ddd418675185cca0bf1de432847ed81ae1fb2827cddd04fe0b2c8278d5e9e870fec34f84671e8540461e883530c1640422acc67b0ab141760b88ca49d0f0b0437b86f90cc63a1a813c063004140663089026a0071a742ad4a1f895e287a712c5ff12d9287e50f84e309323ee45338a79153a1a4c8018a9b0fe6210441f8f470f7a3aa44f6904d142a12d41fd8a3d069211fc23d80e50c86193c76389751c4a249c0e482af0cc626cc14286b304f209dc22680c902e2406282dc7dd0fb63c2c42288190b4e3942801ca9d08ce19f41fd869f0d7e400c2ae8a910a4220e421f8fd0a0b31a4c3eb87db104221142d18e50a0af1ffc7b650558d4a1552829c69702e23db4782cf0504ed3f1e7e3880aa0a3074c156504f821a09e27e3cfc70855413612f904b81d60a8c2d68efca0931ef43595047811217bc822c1c5047e07ea821c27f1ef9287e50f8a66a073097c7774a1fa0723c5424c8fb9096a40fc8218a1f147a29e45488a9b12ea0d2434b8e571dfa1a8c3eb8a590f8603442288eda943f1b3450f8a78a087285430786f50cc603fc155504182e2364281fc69b207b183c37a5039a072299a81dc1670ab540e61608f8b058612647dc84b52072281c4b08a2b01d60d2473e8f1708fd40e616182c11f7225d450a8a1f81d606f473e8f190f160fbc3ed8efd0692138450f50378b9607ea81ac0d10d323b6a819c3ef037a3c62818c1a3030940be30881cf055140b60e88e2ea0570ff4814c35d091d409e16186faa04b17a42a1502386ae402a810c1c91c5d407e32a83c8a03b1a44374501b8fb62114374501990760c5c223501783a60ffa80ac6a5062e0fec2318440a02715fc36045598d3a1562808c31707611bce35086090de5403e15f8fbca01b06b414b500b8bde02241c95009872a071c77450079c3a1ba2802ceb50855400e34e831707f6119c7e845598aea15627fbc3570bce0bfc2518507071915662a985590b6218347558ff702fd400622686ae9fff0ff420d4ffd828605727fdc0f11c2d3fe62f885cc9cf31a742ba86bf0d82113414a84290606154c2ac85b11cf23fde09f853e9feb0d0c23a4ff38c121a8419a83430aa53fc630486a10ab6154c0d285989fdf193440c4fed826614727f5c3fb08353fa60868cc49fcf06940bf4fe5828e05fa7f1cea908f53c761878f1c8cff0bb43ca80488bcb) (ReplayFast.packedGroup 6 0x44fc2b490ea9e0b05c478292078ac23db2902c1c50bc61732901c4cd01d61bac37485a70b4a191c41750a187a24282852c6770ad247e26b8c5ef1ae242940fd510da21a1872877c5d90cee15a48fc90ef20e91fbe2e8855f0fde47f2900d1f923ff424c89f51fd8abe3db287dc25d056643ea8fdc22d04fe0b4a8fcc2850d1a1ac21c4c0bb0711437e2c590dea17b149c85e508b8a4e422a001c02d000520e62908838906f148441b4eed8cda3bb28c7c31d231d42be0c590ae82ef06440bb4fe58cc63f92173c03905cd389e3678e26a2271a4c88951e5865e47928cbc0a3232d470e26791c29c7b133c71e50e18d2e43827fbc4ab1fed3f0e2668fc2904717e441151f784be43ea8fac60923e91b9e2fb86e685df06bc1774f33806a3cca8e5c1ad23950c261948308a1a706c486947ed89761fb27e6c4c70fe5287e2668a1e8a471a247e6413d8a4604f28f3c1ab23cd3a661a08e98a16306c4858509183164242298c5d10a6145b62d9916ca153026c854508f834e423a251c683094539f63678e7ca2eb02bc8ba50f9833e43e289ec02b2279433e35090ce8b8f16d42e35113a22639fa8fac6a1225d47ce34d8ed0a3e306b402b47cd8c1a155a3d5c1a702b911760d7859888b31164022845c8e631a0c2a044198816106433740058f9a116a001c7ab000a000c39880d2a3df00b406e8710a3db064429791eb8276054a865c67b0a7d0bbe31681f104ad011e023804100fe432c17751e98c260ed28f3c53902c147960ce91e381c61c42004c0270f3a1c4400482eca3c302cc7ea51df8b82172c1dd51dd9fe2163a3b2c7650e81393e0d78e4e80e701cc03885cca3b70f4c2c751d9818206bc3188256a3af02fc1f54e998c623a628eac60506a617842e6426fa2ca09ba796c25f04fa3cb414d51d38d463ce28e8c0ed1d3d473e10891cd8166209a8e5c1a903e9386e2ef8e1a8453014c23a42218452170411051c98bf208228e3c4d913c938e671c86df0cf23c428e2c8470dd5470e71e8739108e39428e0c5770d8d46f626791bca37f0d5c51650ed8ba243b28dec7f31c7a46ee39b88449e3f092478f4ee18bc206bc3188ee1071946e60de8e48a36f0dbc8dac05b236929fe2f38a7ea36b026c03d4edd804e0c9476e51b3866a015a0ffc7ad078d07d60fa85b903fd46168c282f0860f0b6c18351b182ba44d40b051af814e0db403d51ad86de01ea8d5c05d00f51bde35184e10ded46a618f8306a34f06c402b51a5894a468e1fe8494a34316042ee8634a33f465c39e812ea33b06ac73151979e7e1e6c8cb519b87fa12428ccc33f0a2211d28cbc37105da003c03d50c38062430a8cac14304c9464e00a8056a3230dc403d42e585ca0c028c7c03105b619fa8c6c1b10b2901a6305855480cf019c03485cc86130b6c2a38308895b12b48c5c6811c7146261fd844a816f02dc02b5187863a0b6c18382ed230b1e6c3d151758c2645d210dc5dd1e490846108821b0b990df605d837d00d2022a857c07d215e424221cc43901ad1e063878781051d05de01783230a8e1c3c3a88176a3070d7424a51818036025a0aac18b027605523d2c1b1035214fa002c7a51dba00141834e4f8182393a8bfc027064e3b723f7c5330fde1ff28becbb309de2f028bdc06b1d3d45b62e2916ca2f30274569516d83fa45bc0fd4f558bda2e5632b89209473157c51c4b9397262e541928baa967b45b47aa8b3ca2ef02bc8bac063012d45ce76e86ad0efe0a4a8b8c0a300ba01e28b7c5250a5642928b6c19703222caa5c9c32d06522e4a8b5c0a301562ad2885d10b0c3945a68b48b69031a2d428b4c19b03222d028aac33522a92ec65d88b1f164613b458e4bb197622e942778ba8976313e42788bb0a2cf081456d50e38ba2438a4d6c9a70ac226b253ac5250a562e72536d16714da15a453a51678ac2159453751659c961da258cc52f1631458e018802d15dd458632f8669088e0e742224b75978e2ed43568b74a2bf0d0c2ca4ba7974e13e427b8bae974f2e9c27a8ba4a2bb16b4240515b8a4a14ac0d58160a2b312f48abc3ef08f939be25c8e6ea2ab149c29484350631454e5da8bad09f22c9a1bfc37f22a30ce4180514f84ea2b8a179c0490f2a0bca8a6c33901760e0c1f5514b8a4a149c46788cd0abe23428a4cfc5046d451e73b82229e6f197c32b83411e6d2e760d4816095ef2e745d8842515ed4516121863480cb019474f51438fba3c2c14e514181de008289fc5f70d0e3a4a89ec02d01aa308a2a6c54d08b544ee2d885b9044d1f363d287cca27309a462f5137828e099289ac5e9151d44ce1ae83b6a263068c0c1509d87de4272816c263205944be2ad8fe70aa536862a181ab151d35c62f781fc8a6319cc2984bf797ee35c40ef8da0a25b02c47ea512b8c5e18a42e64ea58cda3a922c8c5cb03a2074c2c8512987de120a824d0491081449e31d82cf0d8d163672980570b1a1b1a892c24f0c6943a68748828a24706a40b2463d9e4218ee31e85b10c7544862f083e30c651216336848509163854158511f84b61a6438b511d862e3d2a752c49706c63a9288dc40108813d7e3488f5e96ef1c445bb51198bd207ea88bc5690d5d39ae2938e6aa22b21043de86aea2273c2c4238e9294ff1a0c53f4e7189a239c2888d0ef0a651d86052823700f23cfc3b0510fa1de))) (q (q (ReplayFast.packedGroup 6 0x17740dc81d704be086c41f89ed0546039409a84af02164c841fe8edf092a20942df837d0c71086e2ee8e93043609247b053538dba4d4c53892d113414d4e36e9351107e27b487d934ca6a312bc09a934f9e2612ec1ed8518a69b127c4cd534b849e3d8210dc21b1e994d26197845aa68f149c77853458a4e4a8a9a1c1bd266a4d061a2848e90bf0d2442f533f84be06e440c52d58ce644fc41f89ed108617dc2ea92d4a67b126c826533b8372206478588472673133478953378b7e0e5299ac6cf0bfe06f43f252d18ce6097c142814f21f60acc9688786a667131c78953318cea47e2997c6cf037217543f2532da27e210c40f88410d1a097c367851f0ce643ac90490e30a6220840568289050e0f1416e867ea6570efc1e1854ca5ab4b548fb51178ce6445a994c67325a94c9e48c90fb13414c9687d89b2a64704d41ed84af0a3a4b9c858863a904b094c12a924b002a464c412846d0a394c8648a90fb13354c7e12f82a31cfa06e447f531d81a2244a98dc0d114893b662578ed8a63315ac17653178ce6175c2995315a40a0e6c11253138d021b6a988c1c503ed4c3e22884faa61b0cbc3885203a4060a7a985c4cf1489480e78588472405086e2b9821aa6133c2c423878b0fb60fbc26486e50b4a120a983c4bf1f414c161fe835d091d4c0e1e090e2a603266c48a92b514cd4bfe97a82d8a5fb071411252fb8752173297cc5b70b7e18d297bc6a50c1a155297ac051052d4bce09a82d683d707ac0f885cca5df07142f186071da62e8c0fb8f8d25dd4bc609a82d8a5df06ac41252ed85b239d416a52e9849e4ba2975c6010aad4ba62f18f60a5cf0b6416a92e584920b1a714ce29120946e62ff91b8a5c741dc532501189aa404293cc6af0c36113493c435981060d641c9511983924462249c0f1092541f6142907ca5c315940b88822a5bf034466941e9836e08bc0f452dda3f248c413852518d4a49428aec25f0545120612f86cd01d6495c240915ca487137c1ae924325154b6e2f18634a567180495952d9821207d296bc5250bd23bc296ac56924314b4e0e391e6a5a31dac13644a989523fea783c6111e0d3a0e29085fd1d054b1e18982e8a56b4ad489f448f84be123c24a84bb01ca4b1c37452cf89524af2889c1b922254b362b28f3b9cfa3cec7b652cb8c0e2e8c11081a51f914ace2ee92b28803100426d911ca5933974111515da2ba0a8a887c569221e14c2963ca5505454476352911c8a9705c42a552c58b5a16a47268818a4af097c0759256a5871a1c76a47058e0a3d7a960c5270b1e2f1a3b6c76d04e50a8612e81b9029e0a848b2d16504e53b4e1248ed2a14f17fc0de90a6a57f1e9c1e352bd8bbe1b7a95dc2a12573392c3f84b65845e2d9295bc0eb0d9e41a492b878724ba120a95ac83f13da43ea959c5730c694ac612782d6a55f17a473b4e899d12210207dce3701f638ca956c4a71c6d4aae2e081faa553177454752a78bc607ea750c3951d42203a908c4a724214a960d08256a547071477852a19cee089294fc0b51fa9137626e9108a53b03c47194d25862e1a94654c60b225d31366928ca90226313237dc6630df54a6e2b99076a53303ac266864908f9290e2678a4285371b3c4f6829aa52f17fc74952959c3a44fa949cd5519a60434686529187ca39a2947cf8514f948163039204a51b0cdc2214ec58da61844762528b89be390214dc29b0ccd4a262b98636a50f0d4c1c85285838a3af2941c3d306a6402a940d253072949fe3048552a4fb0ef41d9527b8aba41da250c7b106e5124e2508492853716ac326829aa4f30ef428a5277865a1c4293ac613076d41ee34c907aa4e70cb41e352718d3a154a105c02f0056082a937c65b0cc61b12936c0370072156a935c1710ff549a609f81808a9717d42b286890a95499e1de900aa4cb159434486b089270d7426984929ebb007c7ae4ef18c263bc2931c6130761498687a861aa4bf068c11044818f0e120492ec5a910413a361038e8d0a95442e2e885692216429292dc6090d42155292cc60f1d49495e36787d70fba208478585ab054520be075882ea4ab02040854c419aba310408f8c98a4a716dc2e581fc9d4b0d4c752525182ce1552927c3d121754936043838ea0e71a348394bc98d4a2f22925c0b90115305608b8c14a49305c47ee4ea587a20eda2c8c5911d4a0aba923ca9b150a158454852458ad22a52921c661092d49060a68270a47f1a7c22250f38ba243ca91ec76f10511c5e38b87f0a47716c42df838ca4730bac29852378bf2187291ac57524671a742aa4d3598ba34d40898cba96cb1d742ea85f9036e1f948e48b11022e2d920ffc1ff009148c62ae814d0a7d0c5601c8315004115262a486b0a45f157c54c47bf8f7e204a7efc5c10b8a172c7ef522d8aca2a0a764cec90b96124a7eec6890bea15942a58fdd0d6148ae1aa8392a453150c6d0815c9fc73d7c1f784c91fc620fa913c24f244b178c31c5223837a097c0b8922184ee081c90fc75d0ee948766bc81e317f5486e87591fb2411486640f87d10a66077430e521781ae308a036c06d055d485606884cb19b9484e909914109260d8c0105213880a0d84247521186ae0224907c5ef072948362e88569103e1f44298836b0c35482e2f181c903ed48262b4909fa13e44fa7b5c1711ed647f2875c5f70ba2) (ReplayFast.packedGroup 6 0x54c36e80c70c8619d44cd84bf1e2620fc75489ed1f420af412f906912690af68238996818f054c36e868d04be031c83788411e8e1ef415e895d13360a148fc82770d6615740b884512482299215ec68d0dba054c063906f107e27b475487952099031e0a984e50dba486c06385e9038a08fc0fb814d0f2a1b7412f8841107e1dac75489ed20e241cc4cd40c78f2a16740eb81530dba1a3412f86cf251e231c4648a63144e147c2eb91bf20de25744218841214e46e499a88011e8e1ef441080c7068e0d2c9038a65083e0af43c783f90e0205b477751bf82a6139436e921b0dba1e549478a630a3e1a3412f86cf10823d1c3de8821237e266a947c153097e3c4c41f8ea913da4132944c975179225c220fc68d050a47e413c86b30aba107c920d077148946fe346828523f209e413b86b30a46157420f816714ca4bdc5224ea7935224d475389968f2b16740a986dd0d1a097c3ca85e9237e4904837884113361ef48f3c683050a47e42ae853f029a479a920c6dd0b3a054c2728795237e17a412f81c5047e07dc4cd814d050a479c420921b9f0a3c4a8f3c76b04e146fe0a986dd04be12fc24d8f13108220fc3b589ed237e41a44a851bf8bd2071411f81f7132e0534839c28504e11e5636e859d02a61a3412f879514c641cc837895d108621044008f470f7a266c90391f9050a29942ae827920ee4c6a839c6dd0d1a054c531829d14ce178c1278a2709ca097c0e281f7133605341428f851e26210c420881f1e8e1ef498b82790a461574971931a8f2b1b742ce81530d1a097c36784bf09363c4c51a88ad1156210c420883f0a3e0a7440f87bd13da208451e847907ea0fdc12785e3054606d42d081c3038207dc0098997029a1e548fc93190a69167625a859d208e1b8c14c82c71bb541c682681528b3b022424c859d20c317bc17f8ea186a60e522cec4990d1a1b740a9904720de20fc4f6884104be1b3c75085a10b3a0a8c410847914c60a749418a669d43126434686dd02a6411c8378843103e20fc2f7808920c2298c4ae851f053a4cd453383451d4141be7899297097e2572830c9ed0932411c94186dd0d1a097c371829920d20b1c4ba921b12d5400630092889fef007407a4faf8bd21b5429292a29db31a0c79482ff0aba400420d48058c0a418224bc35d092d1e96252919a8dff178c12781c50dfd1d4e36a8ef0853b44fc42087bd21c613cc88b41538dba097c0a9913f10821dac3de829d0ea60a1433a90a5256a47e42ae891914e217a434188048ea71b744d0829d8f4a03ac3d28153227e20fc4f68ea904be0a8c2d6829d0c861334241429d84be054c89f883f13da0a8c0dc81c1038616ac14e91b90f4a1a344208f471ce21ef436e86cf10420fdc1fa83ef1db20a148fc926504f209dc359856f0ada03740ba845b0f761d4a76cc2bd0f1e21fc3804eb18cea2412738c02f005a09f23d2c1530f4a39c42f486830dba44fc42087bd0ed6097c9a682850cea4b72738c4af227e21043de8f470dba1a3412f8eb101ca4d3414290a504f2298c73880d114a53ac636e934d04be44fc41f89ed054616ac8dc88410f7a3d1c34686cf050a19d485291f920e6499413c82770d6625ac2ae8a81083e059c97b8a528f4b12bc09a86150dba1b8c35482991d6214943418ed901ca042c98086d507fa3ebc7388495214616dc2e585bf06c60d843d2924b01160b4402582c7004208940a3817d0d4e19ba76cd13f107e27b412f82a30372127c48a4eb1a27e210475892b525aa26a2758c7bd123a42944824805a48214fa3e4d07109051bfe0fd80810daa3a7c7784571837a4c1210dc13f23cd054e36e868d04be086c47288e714f2127c5338135095e054c4ba9339108220fc7a387bd1d5227b49928927208e28f41a49203099a03ac40c84830386070432183f707ea0fbc38086ff0f1e1f2415e828523f209e4359832f0196116a0a9c68d04be4a5c8dc8843108220fc072876b1e8e1ef44f6810b264a249c4d98089050a19d48fc8271147a09dc3598191065e04ec1a481711d4e15c40a9874510093a9e28f85d726691346339868d050a47e4291827704f21574548816701a24bdc52c421b8dba097c10d84d11d62093c2f18ed912c63a9c0e2884103ee1dac0a689a1050a19d41384ed99db2086a758c6dd09a2086c12f891903723ac276cc0eb23713ac68378ea788ee1b8c9478f1289a3134410d47a58d061e9414b44d18dc60a642688249264520962ae92f689a3134425781350dba1b8c14c934f107e27b441282c72561209612f906911fd134612f933a84371b7434688250436297c48c86d507fa093c25284d10a4a3a9c902848f037a258a753c8d3217e056475344d18dba209410d8a5f094a1a3448c85e309a2210c40f824f07fa1b545388eb112c6071482381f7145a053498b8561268e29da758c51f037a4d0c24785d7237d134636a8eb1252e29dc9a2896284371b7434693510a4a177410d88411e8e13449a5891489a304d436e86e30d1a097c14c86d525ce09fc13b827902ce134498e824f25620b1c30381c5262a3b4a268c4d11db13ebe7fb8faea6a31b74346825f0d9e04d49a888411e8e1ef424f8a63122a147c339824f10420b6413f827704f2148c35986b102ce299420f855d17922912412c6dd0d1a06e49a9882514be4d562529304904b)) (q (ReplayFast.packedGroup 6 0x15dc9385363834605fa9b0d2350bd215d487c90caa6bf0844413535d8dd2295477f535b869a120a8d9c03923654d661a982f5258d4d5e2528e368f0b097c3c2535590821dac12e82b326a719dc9a8c14f04e52a6e36e8a9a9e97198c3368f4aa69f0b049a6c4d90df14c263489308a69706b412b5051812e3f5482853478c1e0eea9a2c4c907de4c241fc82a3268720fc2d386e4a3f7097c74591fb04ed49d61a99274a6830ccc18c533d81a23cb282cc4a5104b0ff44124f098f0e41621bdc08307290dd61bd859f06e934ce29385250b2929ee36e8a7a996f071478442b184c607441584c5998b234cc0898cb6a67732f40898c5e85ef0bdc1ca52e38c060b041544f098c223c2293dd01b08fd208e0b3927b10451e3632786470f1a3bfa2aac55b25c6155299cc2c10ded4cd662b8cb5022634c2940c5ef25014cce1f780eb09054cb61ce82e883ab05040ea51258bc644928ffc68723fd4c9650180c713c547fe8ff9116a64727cc0638a14a64348347f1501192aa40444b8531f858e0b5a98cc451085d424e34392c32126445a98bd07714254c56263906a949713042658a4a9c9b1b2c12f8e4d1cfd4c4611983c30c3d4c162fb86eaa60306dc8e4c22f23911e160688784a5ef157c2d5449789be125a973c2c31e714b8e19b81ab0b3118b631685cca5bb02c404b47498e921e4296bc5650abe2a2296ac46f258319f4361453d8cf6180c34d853ca5634b0c1e08e44a547183c1d8529787624a3e19a8318a5131a7c362527fa422071c17a9140a4fb093c9534f0f820a106a29ec5dd0b02468429e86331e1e1b02932c07301e9490603580f4a4370f3c02b51f98682469a8f3cc7702263372509c6dd142546fe27d830324f9451626186911da94426237851c8a7f1a0c29f4f878d061a7c2338f869fb717741a982ff07a63f6a87ec14904c9434e1fd84670889429e27183b09cd739ac107c1a1028a083c0bf46798cf21b6284cc35307a60e323d7c3491d521ebc23d84ed1e251d0e366880b07de1d0a76bc3d30c0a3b5a773c1cf1dcd41d63b38236a0e71574998507186921f92837c5252581399e36a8e66a02b135480a50018bba4002826c5d920e940a601990d29f5f050c5ce4fa1847e0b627c6c23f26213d6e02885989e270d2424d83788fef176483a814f0fed3bc62f086349d8312dc7534eb18ac22a1a753c5ed0dbd38a6350927e934f0acc497482589be40a23e4c145030d1e5630192268e1315942b089a68e03097c08682a28dff28f42b48a348b5b056485f45ab8bea186a106c7090419167612f8f5a8a47135476044d18a3e426488b448f89ae442220fc32f0a990b8e171830087f327b475487c8857b1a0c89a41538bc6181c8a240c78dba054c27282bd018e486a1a5c6050769031e41f89ed06960af406386dd0372097c40c9320869720fc4f682bd018e1b7448a834b01d64c7a1a5c0c70dba0af448a88410d1a097c367834b123a147c339882107de244c1fc828512090fe633987bd1e8e1a3429182770d62248c0b388248697031c36e88410f7a0d2c794855d266224121a5c0c70dba054c15e8915107e27b4754933d12210af634682bd03724d521a3c3c10ba6187a15ec6dd018e0af434684d111fd0af60a99333107e27b412f868d10823d1c73883470d9e147c3398821057a1ef406381530dba0d2c0dc89050ce61a3414291f904ee1acc291855d02ce11444918bc912250af61f680c702a61b7434682bd06ca129c1ab848f037221549968926857b031c36e82bd264a249a1a3c6d5018e1b7434686a9068e0d5c1fc81b50372247429285e714fe128c79485cd03560d0c303860d0b2d0fe61ab84a707fa123a1a3c347018e1b7420f83f90695107e346815310861f4406386dd26aa16842d381b9124e43f4488437d8bee186a1a3c6dd0d1a031c2ae8347094e0d5c1fe8f29091e06e448e43478aba031c36e868d068e0df424c83fd07f2123c2db8ba287f31b541fc437d868e0924303855d108a1c1c41f89ed018e054c12f841f0546039425283fd2336125425d85b70c6e0ef41be84fd0252042a20fc6d5018e1b741fcc1b50372247429285dd1de10dde2e98910868f1b740a980c704020d1c1a5c68d26a90d1e42087bd10861f443d8868d04be1b3c2d085a70b5616b40e181b9124e2474488856f0782187c3b0837906ee12641758683068e3ac441043478d1a0fb4321841b089a38a215ec1530dba4c0c455932c818f1b7415e86730cea26a434686dd018e0af433a8faf06950af606381530dba1a3415e83f9068e107a2b8c3a10b99107e20f868d0dba12941fe857106ae123c0de89348ae31a3425283fd0ae2107c36e815307f23a9c42145718b5a4d0220fc6dd0d1a054c1fc88410f7a47e42ae8f4704be0a1413b81670d66114420f84d1837a4d5220fc28512d62554852852325110fe67498f13252e3d34261840112a90d1e06382bd0bd20d1c36e868d069712942b88934868f21043de825f23cd0af606386d5038a4b5c0a99333057a21043de86dd02a6031c142825f0d1a3d1c13b816723f215743598451068e429411f81c509a2181c7c686fe868f236c52992f70dfe2a049328a84857b071406386d525ae411c063823f038a1b540a986dd1352265c98189b30bc607dc0a684c71e263bc44218527103e26bc2b09316818f) (ReplayFast.packedGroup 6 0x2e3211dc303011a08ec02d805f171a0e0c318c0f7154908ee0468303168e18c42928529067a0c041b2802b01261cac39387671e7e01ec5c68383155a2abc30a823b137206345554aaf8a4a0cf429385931f9e06240d58aaf155200948f18413156d2e362dd85c307692d1e19e85bb0b862d0c1da463184024e1c3188b4b040a2d7c1668b8c8c6308049c3833d07062d0c3188023155608145564b438a4a149c8a746318c6208049c3802b16822d1c1658b430332478c2098b4c8c6300ac10291d10c622d6c8f282cb16ad47960c791e308262d828f1c32123c54746292833d0cbe149c32b858f1f9e104c36150278a4a149c2948b1d06720e0c1808aa706ca008c02d809b00f61c7438c8725012608048139387161e0814589914f8c623da2813cb25204e104c58f5027864600ac8f28b1514ea2c340cb91ef1da703545714e79860602342dd85c31cf13ac65d7842515e92bde2e185250b6614a41c98301009e4e4a21fc08d0b76170c2938e81076e10fc4424423978e4e0c5d643838a4a14a419c838288432bdc758842108462bba758cb99084e2bca72ec03500c92e562e185bb076d2de651380eb13fd2dbe32f8669006a00e42234a6d852229ea3bfc6690cae106a3a7c33f08e90a46292852714d905ce06d827502e60a443a7877e952f00cc8bd4a938a4e14a49a04a8b834208547104a8380ba029403c4a1784323f52006c00d00f105ce0c7827502e527e633b891c93eb02740548aca937316ec2d9939f13724e1c31a49b9937216cc5d18ed3034a4de24dcc65f0cae238c43c86c09363197c32b937d0d8126ae2b0855f15352216442810d021e2b0248fc033006e08aa2b1c563123e27ea4bdc5bb0b6618e405f90de929f197c29285270cae4dfc36049298a4e14ac0d08182924b26c458a488595c6046456248798a4e14ac0d281828ac721e44bd894f16f226e4492892916de1494293852b005a09d406d8b450306061c10f8e5b031206945678b59170e027c44289ab2712158c7df492592522dbc49285270a560a044fa8b45030e087c72d8e5d159e2d6459880d515da046458180651562077c02d876093eb24a45b78275137303545764925806a00dc492494f8b66253c37088f4929f21e42dd85c50b66149c2958529123e26e48b6897d047e253c0fb49b98b8a19ac4d3900f23a20aba4d3ca1b134e26ea4dacae715f2151c57749b1a29e2c3a4bdc527123e2a624a7ce5d204e089248fc5b3172921e6293852b0402061c5a9891f0a4e080443c9394923f247c293852b0402061c4a78b52924b2bb413a8b44923f247c4bd93b11eaa24924bdc2990a4e14ac100818702e226d2492c5250a4e2a0c49292b91361247e293852b0402061c5a9865f0cae24a42ae86c1151616cc2dd8635049e247c10085250a4e05c44bd8a8325a226e24dac2c7168d253e5098171129d24a64da8bc711c626d42dd85c50a4a16cc2938eb1152e27e431a8a9313ea05c453a8b2b03ee24a24fcca971d6209fc2e2866b0a4e08b41648e2f13f22a4c4fa8a170d2e17f491149f993f2195c2d98921136a16ec319833f11ea3c8254bca970cd617141648e2f0cae16cc490916f271d2a5e32b85b3124226d42dd8635152d3ac632b85b3124248ba54bd22f153927e64da865f0cae1afc9d98eb092f72a5c4fc817112f54ece4da85b30b7618d412986570cbe1afc14b4eb195162f1a5d0cba116352a2e54585250a4e2a6c7588a92a2630c8c1908bb286ff1494294837e97432c3c2a38b249137226c5e348e38a4e14ac898489b96a6151c5d048799136238c0b88878a45f1494293922ea75f14bc59b4b7f978e2e5c2978b3e950f2c6459249b5a75e456c2e285b30cae24840fb8b7e92532a1c49489b496ff14945bf53958b8a19ac9ca53af8362456c293852b03060b245a386570b6624844fd86570b6624849d793b18a4e2a629d7c6570b66248433585c51c5e05c49c7c52512fa26ec50d823f271d2dfe5bf8b3ea75b12bc28e52b9a09a4ae487d53ab868624b29d4c1b126f124b60d78d32923f1494293892d123d4e06292852b27014e3658981dd162d2dfe9c689ba96f72ac45bd836d16fd474643c91d095c32a9c58981df16192b0e5708ac302262bfa9d3c3431a654e9602980511a654e8e5988b5903be2ac29d0c19503322cb29cfc5270a56094c1248180a73b197c32b86c2a73718c416c438387060c029ccc5270a5210ec18c53978d5a1c4a496c92d0ac224929cad1d1055d2c6658c8b0ca727040c07b8074a723126c535522fa45e2a329c7d38d125e0acc598538d951a053c49753898a4a149c9c4437b8b8616cc1bd538b835646741a18396a45b14ac294922ca71326ac2af89b096d72cfc5b581df157d4e1e0d28e20a70b1494293805300a2164a545c527151548b68a08ef295172a2c2b4855f152d2a2e2928527245a2a2a9c1c61916d54e060d3815e9253053c494537f8d860d0c7b4537d8cbe149429386570b1e069436191678686164a5a8d16716a14dee12d8276a6f30d0469949b9937226ac2b089b0a6ef16e42e086349e470cfc79153759ab637fc2788e0ea6e7356c70384f91bfd4dc627b84f51bf14dbe23386bea6db130423f534786ba4d1a772c605007200cc1a98ee4a6d71824350926c9f2b3e546b053698c0a16dc1cc8632a6cf0cd419f83b0a6cb)))) (q (q (q (ReplayFast.packedGroup 6 0x19a400284d50889001655f80a50136010404982eb0cd2195c18485050e52142c002872715c5142e0498527163e2b545b0850b0a1e1cac5458421175e1ffc1b88a1c8e53024c17585c30b660e542878b26800b1394052809b008200fc02180930e522b145898b1b0e562a2c16d842517420014185472981260bac33486570e4f143c20d450586122afc05380410b76170c58e83590a0a0ec21acc09305d61dfa184cabf0136029c5498af115a60eb45d4811b152e2c22020c0a300820274550803322f60104051809d154245ac55283a302222aea020c04106b2055601980631d3d0106049809d0e5221e456882db0e4e1cac56d852b0a4a423c563852f00860264020803502aa0cfc02b82f103421e6456487a106110556394852b0e4e1494847809d158e21e4020803515a21cac56d8043013205543a88ac913eb068402b475181260b6c297918506110556394852b0e4e1494847809d158e21e40208e5d15a2024c3958adb0a5e1714335852707ae0f643a888e315922b3c15783090a8e1e8c509874502aa0acc8f64751813a1ca456a87270e562b6c32f86570d8a29b427a810915ad010604e8ad101261c9c3958adb0a5e197c33485251582010419f83d715aa111c212812d1491010604e87270e562b6c04e8ac1012614bc393804101321494293892915920c242a387a911aa1d448f890ab159921e604e872906660e74084809305d619a432b88792732106a43ccad9022a2b02394c7290066019240dc69304be4d12394c72700c60e8c394809902220dfc58247298e4e0264394472b86822d0a394c09704322e3a393c0a915ee27d40558b5f0e4e04541d18b668e4f2ba472e83a3160204445b3443f978610e457d4383815204ba049cb970826024a1bfc219012d0a46292852b22d2423c59e423b8166285a049cb97082e024c5cb85250a4e14a4148833d06020d948ad837f070603f4043843f047634cc2c98e63006a00cc01480370d52185457383590e4e2e9459b8b99169a0c7c012901e8e4f206c584810d15e10dfe1488529172e14948ad833d0602024c2e185b307260dfc5a18af70e522d845b18b2d01c213d443c872703162d02393c33d16862d84293887901aa2d048b08ae9005e3a043938b5c8e5303545cb8291067a1494294830122b616cc2e1839315561ca40498b4315ee0dfc1b2852722c22b9c740872b17692aae5a185250a4e06249d08193031a164c597929116551cae8b1872b03be2ce45728b3309ea1c9a395d163106a01fc1908f3f17361cf427a812e8e53024c1488b97067a16cc29285290602170c1c98ab7157213d4394472786421c9a394cb97067a2d0c556915b1552064c04980e115ee0dfc3948aa10e562ac40ee8765825e1d9411b4729812603845cb833d16862bdc1cf8ab300620c845bb429181aa2e5c14883390a4a14a418083830b8a14ac3948aab1ae2058a555c093013a149c5cb91611d022bbc573916307060dfc5558abd156e2ae45518ab3155213d421281970a992aae5cb838306fe024c04e85250a520ce418083650a4e14ac8da871d0e2206240c18b3c8e53149c5cb829122c23a041c180930a4a14ac5558a970e522abe8b681629557024c5cb83830a4e45847408aef1556149455787291ee601d2557c0930146008c2938b970672458474091630a4a14a41808365070614ac01980b50042015c02c8189155d2aae5508aa3152e2aaa57bc0a901462ab2557cae7155d2bbe8988b99065e2e7a573c0e101b22bca557c70d1e7e01ec5518aab821a2a92394c37f22c62b6c56a8ad7158e2a845608ad1065e038427a819701461c9e212854c8523024c094851d01262e9c2dd85b305211c66018802f169111067588b9a85233e3c53d863305222f1a21fc055009a08ea1bfc02500462aa21acc0ab22f108ee29285b30a520c041ac8e9e8127024c5938b9708262e5c1bf823b087e40a456e443f8a52149419e83010cae197c29386c323b508ee19e823a86ff0dfc09a81050b6616ec3198f8f176a2eb45e38bbd09e629b211dc5c30a4a16cc2948301096a08ea1bfcb970a4a16cc294833906fe0e0c180924f0cbe19a456e83a3073e11042938b971d020dfc06b8bbd08422e5c19c8e6f149a2ed42738bc28477040c1c94181831a0784102876081272e5c0498181163608ec1ce8b23023e3b4a11dc5250a520cc418080390476019421f8afe8477170c2d98417072506065cb81810476023438c8aef006a4e4a38cc11901ee2c1a11dc383011a03dc01c807483032e5c046818081272e5c73c8093204d0606081810515ed024e04981810b860c0c2dd8e908303060411d8719059e0b2c5ad471996ae18c61668b708477104c89886310a4a14a419c830106ca46d438c87252152080479f871d0136008c015852b04763ccc7108161167a1c348f180db15e508ee046804d2725060631885250a520ce41808365236a1c6439290a904021c7479f809b004600ac04685270a56081411d8b510302068c0c48b7323c6104c5d9423b8646066c386838301ee08ec1c1841300ea00dc5a680dd15cd18c607b8383154a18c408c8aa28c63023411dc03500e9024e181833d0126026c04f872707062d0c55640938a4a14a419e830106ca0c0c11d871d0e5246d4393838316862ab4395809300be18c2395c201040a4e1c5554727811a) (ReplayFast.packedGroup 6 0x350e25f88450f1641b268dc4bf108a41aa36fc5df097e21148408d4313ed177e2ef86df13e712dc25f8845210227cc3f989f693e712fc42293051a36350c6a68cd713e5353625f88452039350e25f902e88531a7450b857706061afc22684289a3712fc42287f3097e211477a89f099af3c0c4ee419f833e49a2033c0670115331e1a083ea996f08bc91b4c978d9a41c2638c08924a6402a61fc2c11ecd307609890de83d317540f443758046009c1ba4c138d361b0a600cbd7180e10946004be387d23fb25e8c4cf01a240145e84bd58bba3c947b085831e412f462678e5097671af416c437587820dd23b6c76d1c6114d601280270cee14d25d7c46f1fad2ea62528ffa83d3008c01281e8974f02940c68f4f15052e661b68bd4972f2fe40ef8d72830b061481881a50d8d2e3e28f867704b6199a5b9c33f1e191ebe24d87ae96e317649944237813e08da5b3c03123c505ce0c7817296c71a449a24b438b922d0a566c49b15992d8636b8ee68f1b17fc3c64b5f899640d2150c2b3054121ae339886a860f0c74183437f81660dfa225c21508952d761fa935a8807100c9634b5b88064d625abc4df268d2d4e1618cb682d70b0c0b54b51805a33725a6c24f24152d262e89218853b1a1c14e4b4784864bba5a1c5b91fbd2d0633a9200967b17d47b54b378d2e3c1255bc41d21811fde33b87f691af19cc88742a18cee0a82468c67321e521b6343909e90d71a1c90446ed804e463a0b5c1c51e0d01ee1a181af1e79001e1b680090e3a01ec003800f156d000e019803916422cdc1d9800309c60d748f491a301ca03c446b86df10ee46e444c40039c6e00cc01c8b2100061b7c46540038dda000c59b803300722c841d984bb11a221ac3ed88451dea1fcc98a816b0c26182c436416b82d6223a582ccd918e6044c6ad486b800600cc01c8b21076612ec582847f069221aa582c033006a336408c8c7291b3043c60e48d78dbe228a468c49b10d71b7c45746ed806600e459086df11a505ae352926c80070d4c7da86ed007200cc1da860b0be62c841c682eb23d23b9459b83b309760fec582841d000605ac438886b0fab4b0c7b7853082d70fec582804f009a16548358843103e05ac46a853111bd05ae83588430fa2200440f83fb160a00cc34787d502d623623eac5d10abe1f5430e820518e105ae298854b1119000e027804d0b2a00e401b8033006a21bc41d88d7153615846f68c711bfa365466b909b063e02840b8816b01b6000a376c03900660d4c1da860b16420e3417591e91dca2cdc1d984bb167a234443488cf0dda210c40f804b009a013c1fd8fb5160a3cbc2988a7a967b00e40198353076a182c7728b37167a238434783fb1f6a2c1446d88e9053a23ba59ec03300722c8436f4b3791ea00cc01c8b210dc12cbe01c803516571a7c2338b2387f6111a590c5b10b6e0ed258fc18d1f8a08da58dc6530cb2111a583cbe31a960db46a14b05807200d42338b018d3e111a57fc0e101be1aca57dcbd106de331a57bc4f31a992bce25c88f495e3040c28e4aef87a23ecc1d99175218d2bae76b8ebf035e0f4c30283531ee20ec40598e6295d30ebc97d4ae7875e4732572c1e115050bc616d831d05e12b8e011809b0e052b6605180ab18092b5e3458451222d1b2603586c895ab1a7c33e936e959b0f0440584bd0fa61f9c9874acb84b60a145244ac9839e088a563c1f503f605040b04ac580ae47c40d786c09583030472791f10d812ade013836d064a19fa559c5b10b8207f2555d2b70c8a1e1a552c0d11989294634d8f98907b43ec0a78e4b1079292633b904e943b35ac5f981e31b45285e30093648ea3096c3a849e78a0e0e3a4dac8430fa20df2494c5f70c39249634e85770d7d21e63498e4c84db0a1412d826c8e3700b438d47ff8c8e3b523bfc4bf25851d4628f8f448e5307846b44727823a046464b4631987e046c609450f99c64224648450d81d6450c23e450b9a363562282c0370066172c2df822a889702cc95242e386620b8a11bc205046d109e30c832d1f7d108620384150cdd0c262d986570db100160208005020603f457f815511090016020809305d619a432b8abf014a00141848f0f16250c26184800522c22a4c020809305d61494293872b084224a41678ae3163e2c945d08b1b084a294453a8b1888430c24395800522c22a4c55f809b0082197c29386570d8a24a4213842115e62be457589b50d5a27ba210c9290cbe1cac32b86c522c22a4c2938b7513de276c3ff842508420e8c5684427925224943188afb04ea2d4a184c505157d001655f80a7175a024c0028abf014a026c565839f16ba2ba41d18b67084e461c1b8841116c500161848005157e026c225839f15b9112e167850b0e5624a42258adb15a2151c564450b8e560cfc49482cf0a16112e395833f0cbe19a432b86c108ea0e8c225450b812614942938ac115b62b245668275111e279c2978f3d034e2b1a184cabf014a026c0208ac516260e8c1cf80410e562a2c5d08b25163600cc571809305d6197c33485250a4e2c8c225842714a22c640d38f22800b2afc052809b014e010404982eb0b8616cc2938005061214142888a930a1a141c5718ac516262c6c5908b230e562a2c213837117420e5450e4505814e2eb2184cbad0cbe19a42888507158a0e7c22540058cbe)) (q (ReplayFast.packedGroup 6 0x36ac30c8e1099270cfc1f54c4f989e324c61881131911324e087810d184530f60598ac49877324c61d811919c914361f7850c97c342a467b48d9a2f22f8446c8c3c9a1f39846954cd59a1e043466a401f803e4a3a774c06b171a01ca6aec3531f6930868478c20871b16cc2e1838c99d716cc2e1839486ab0d5477490ec993332646ae811b19d526164c283c113110c663079367063145e65f08c82a2e7015423a4b8da2aa2e320fec353241d07ce2d985c503f907b60f681f30b9940de2db9036a2d716c49554a2f8ad2159451750cfa19e184496451698bde0e4a888c5d10ce6444488b50d78d06435a8b1c611044945864cb83c11341443e4e983c1238d4306887919519ad26960fa916d080e4302384c6150e1215a44d2514394f60f0451f50ed80420ffc17443778baa0dda7fcd2d7248a2a02689c67721d9318e0898c629a0704346814cdb86863e8c8ee4c8785d6024c1728ff886330c649514c758abe15a44f74c2198ea04546104b6996d204340888cda96d3321c08a8d1296b30ecc19a9142965b2a1c5708472955b024c0fa8aad16b22da47928b2c9f470cd47d1515b86a60ed28a7c4752053015414b467fa2ee143a2a0c0b92052006c04087ab1e0e19fc2a05029a49640a48124f5d8a523d72608c1171821450e30783b707660d6c18c513181560cb45bb50fda1fa19ba893c10d022a341a3b2c0a90ec943068ca866e8cff06bc860400f804e1c4438e83712322003c33f510f8286058c295866e95c730b407a42f3804a14bc19482f28e4b1c9457149f5806e27d2240c3ef0901369e1d68da698a3314467b8119195942a6695810d19593cbe6338d3f022633126fccdf91e5d0e5e19e82e3072d41fe0ce907e9a53006c07a4c8ba32603d2523c033148d307e8c9808a8e4b1c94854450f8a1e307a627cced1886046464d4c3582260454627462398da044c66840af806602bc02b4621986a322c08f8d28826704cc02b459b8c46166c310510389ee36a2879cc511a56044c65650d38baa2162866c2cb20793a8675083eaa19732d467e811918ad426e685909b1a9d413e82782d8a183165c9b58056a15717c4033509f80720cc402b509b821a3342640c113190101fe0f0807e9e1b077c786509999be044c63c508f822e044c66d5089816a3fb23c0c31b0f0141fe1979172a0e30804163506d81760faa832c5e121312a3e2f4867b151d415e19a843b08e9413e0988056a06b1b4c36a84e2a05f16cc2e18390a05307bc9254d899b1206346ce5027827e39d280fc19d24ed407610a81a1834205fa5e8c69117a128962288b5e895312a451250058d4a111a7cfc4bf20ca35326f1c28519d305c476b4c7b851209e406e86b296c30afc5b0902d1d4530962b492b8905f0d244174c1f98fe338c0898c288a1f143c087810d18311c9e3188727021a044460f4631984a1c9c3184c25984a31ec08f8ce897ff378c7cf8c0b06d62ffa7cfc36d06de379a6f1cde3180a0dc46ff4d6b832a06646b54007864a001a50eca1d172f3e7c5cb470b837a1c2a7f6c33907d53f7e05c934a903703ac40d4fd7817e47e223ec3ef099611f27e2c1c51f7f14942f485cc9f67415c75c4f2380663c8a7bfc339219105060a0815c9cbb183491a4d419f720a1454d4727821e1c9a38bc51f04ba1b3c34a87171cb930b600d826497c3032461e810d022630b24dfcd4106e22f82173c2e7137e0c627b5c05507d52f6652a91f694c313e46854a4f9a0634141b68bd8948f02cc02b4a43948e290c52784cb14c13d3e29c91049e8b0bac88180931eb93cf61a9860b07693cce18185589dcf00dc0d2805697d32fa47bf4e459c8a4c120a1c14302c520f612e82b310792fde0dc915c97e30f741eb805697d31a7c2218ee70d7e0c5c7e74a43899a290a394cbf70e5207740f18bf08e531ca45f44f2fa19a38023a1c6990e853c960f18f0d8a5e11ca783c05300aa095a782c69f21a53bc667b8d0b0c32345a523c4c7098a13045234ee78d3e3b9a6fcc4f109de37e2773d28d0d7d247e2dc85b1123d3b5e3498276937f007c1324987990a044c617439b930e096c4df421d843a0e6c2e64ed38692126c23f4ecb8bbe1f6c9834eb1894a24761ae91a28c7b131c982452388c6148a239c6dd123904de09b8eb121be11cc288863c9d6304dc2c690df07ce449a755c25f207203ac75544d789ae3b2a755c3f90ee13a460cc8b769cf319bc20d82eb012539be06b8cc49cbb157c8264e4d850a1a343594e4b8ba60f043114e259c4a05fa385c5f90e1538960d181a50d8138861a4849b26d937f6755817e9bdb0f6c28e4da399a20db45eb4d95964218e22d5c5d3078216aa120c09504824bf26bac573255135c62f1824f0c6a47e41694d698986132452f4d598bf617dc7124d4d8d0e12fc3724805855e436c33588049a870d242fb8f5f2642210a68dc4cd08f9335e292867b0cdd2d3625f85df0dd21bac3ed907e93e717a486544278336109a3fcd1f124bd1b7e349869f08ce3df41fd8ad504fe157413c80c91071089e0e782bf044d177e25f88450dd212fc42293050bbe1a4c7dc45df8ff21b7c2ef8845097e335a3fccd1b1a861b7c2ef89f3097e211477a87f912e2284c0e78607057e092411191a1135e39dc5408b4d124641340a7855d1aea3bc424d8a3a99af1ba43f9869119ad) (ReplayFast.packedGroup 6 0x28226f0cc23040a329a6dcc6050775365e534932514d50cee1a1833f0c7505e60bc8224858b0cec1624d5d81260ca418e8b9e99cf1a1c33a8fcd050a412266ac0c713c932de181872c99573c2c8e24c99806600e41d94c899bde43946cb4c8394aa3bd24c0c25f04ba260241ec5d910793106485898d1426284477a8f6f1c61226e44d88d484230d4c1089274987b00cc61e4c3586260082615d3751856353c2758e00985713a427b8d5e98430e8c2874c1198ce331408c8d08862b0c548c449879d46498a3d0c7a1061518c63938631130e04546084b0b9616043457e49b193620d7e1af91e6800f029c003472781ca1c9a5cac5d5196d08de0c68236971b2e345ca4c1b89b2496260ac18b23d520962c4882488070d6c2014b1f805e2c7a560c33f1581134633984d0884f02b42134c099a42329c0898c4a980730ac6eb4bfd8cf616243604bdf9c0243146d6491d923a138a583d2610a6528e65ef8dfb18120db46f24a2f945e28e2494ce951d3624a221fc43f160d2f7e5ef8bfd06d6300a5efc36f06e237824dfc5b10b72088a21fc43f137d2da60ad90d6965b03c42714b218d221b9475a842e84cb0acc4ff4149a32a09940a481f693e70a94163482582b627ca37cd0e70c3d1b262e885d508e508a61148cd502220454641422999ce325408d8d568287050c37c84110de6209416082290c1e490407a8b59067e1b22114c1430452035c154cb21055204340888cdc964333b464d811b1abd28e651c8a32956703f4627435f822e0454611422982863eac11486f30c1e46645ac80b1012e00741af929693cf308462049b19936357c08f8c42843b0874413462196d232622a1c0a5014e36a21dac6191b710e260ca818f1ac90cd63108c35182a32aa154cc89022a3452114ce8f0287050c07e8229028603fc154841313ce0962162c33f071d0aa636981430d3608a407f8413082a101c6758c1b0cde1bd4152838884530cd48478143082a101c26f84d904523e8c154806b24820b1404b42a989be183c3698b8d16420ed477485cb01ea0aa437786d30de22aca19ac14301fa0cd221fc36f06d62f7a19ac69b02861b4c20a8407066a2a5c337860f09be1bd41529240866b101c20a846f0da6050c34d8b2d0c2a26c421f8543066a1bc42f884df15664e146498b8c965b03fc71d4335887e1b4c34d840719ae050c2a182a50a4a15d4378847108de185459690c909be0cd2685d33b1a6d2cb60a180f7176610fa2a1c43f0d7a26c42388407082a104c34d86d30c2a3c5437a85b10b7619bc2a18f6905a5150e2c48ffd0a8510fe81f869b082a1b04164814301ee26c434d84150d821b4c20984071fd2448c81f86f101fe38ec30a85f10976137c21f8ab38cde0a9493249b18c2a2acc35e903f0de22cb468585b30b8a4e144a789b1271607e2685cab30c2a40fc5968471080e105434d86d30cde336c0fa8f6926d63d6266dc1ab21652cb60a18407082a104c34d86d319ae409415291949567101c20a84130d361b4c15e86c115661bd45968a7503e52cb620384150cde3ebc16481f49567472c2dd90b5156505060a085cc95c742646b0453b828214ec2e64add97ca356c1b78d4e958702740518bcc905f09a485746238936257221fcb2d15ba044c21f4421837a20ba1c4c4df15c50cd67fb9265251e2c82173c6231a9d050e26c814282ff34c464d82751a4105160a2817e82870b9c3a780d702860cd43778103181d0cd630a82e7084212d46ae8cdb01ae45cc0a1808701120d4c307903d1cae342c8bb9185076a0cd485442e78842050c04383530c1e1b4c30a869b0cfa11c48428e5922ee035c17383b50206221420390fd07110b9e01c91b305ce394c8094143884212d40a182598e9e104c1c74143884212d476f8353097212ec369869b0cfa11c42098407071e0e540fe8ceb0cde179c12c8143210a396413280171582287447f8907120a242c48a891313f23982442c885158532062f781fa9877036406f8cb4985b337c656861919a130ae30c8dde983716c499b49a584ea36da2a0cc3b0a82043c64045419856043460d44218822136421084150826042c30a89a50dba45cc23a8ff51fe630b4161829722ee0b642a08ff91f2930b614b82d48843269484786dd0a1242a47fa8ff306761084166810317fe377c51f8565147510864d285091fea423c211908522e608a436e86d301ae0a5c16986ef0586430404b8c2d084143066368c5122c2443c30c9143050a37024d2c9a50216035c72c9177189d2696237869b0cfa1b4c30a90851cb210e40988c93134a430404b8c2d080e2eb433750c188de324c63650bf91a622bc24d88caa157126c48a49a58c2a11bc34d903d059a04c46498e59210a42ac8bb89a4a1571b4c238846f0d3640f437882cd210a19f486686c1026243042bf82e70356162430a8c930dba2e344d290ab217e0ed2860c6dd00ae234c1e088ae934b19f434d86dd0da62694209840721822ffc8dcca1d1221464e89b826502920892685c2c304ad31b66368d0b023233428c7c3ef256d3fa67f48cd6958b02e456251859a1e3bc4086909b17c2186466f4fe9951e1cc40d48ffc981f3fa469f4c0597e6303c30c8c049fd33fa4684517b809e11d28bcc3a926bd42a62848474a11f0cfc28384749f6b08140b94e6187de1a6495b4ce59bfe))) (q (q (ReplayFast.packedGroup 6 0x44420bec30302f936e67fc924682f705ec2bf92329b6313248494d879306031c4db4d659282031c4bc417d8c1a05f42ad4d5981ca4d72682c5e71a091efe3df861a9a7b182c9194d078cc61b0a682c2ff0d0648a2676c5692099338e12e8b629313197c4c44cd58c0e09248d046118c222b2265cc16716a5319605081fe98071a6412f88208487181c1219224965b11c4122472580561c92549c5bb15260eea572c6630d8129ce32c86610d8129be75190ec94c34da41a54a0b8eba3d1c8fd4a07980636920b2c1651a7928161ac8ce293474d8c976418180b606024cfc18f0332361a4cecac30136310a24ac09305d640ba242c4850929262632b866b0cd239e24c0c199033636c2484c2e316d2427a2c2c1a902b901c603880f485430a8469d43b1876216123b3ca6119d91c867e281c5228d1c160cc8760876337e41d845859bf2355211cc0a515ca078439087670471160e2c2858300ad017e02e805f179908f60f0823d15c91aee33e8f0e8d6f31946838119198514ee8b591a10a7515466eb84f31bb505960b284eda24e31fa246c6bb0d6e19ba20cc1f50bd2336a1d8cd5f09da353a1acc11b19210a86682810d198105960868cc281df0d648c5848d01de3fec521414b87fe3baa077c48d054203bc763810b01ae45dc31840ef891a03b47fd80ef1302052c776900e829703bc150848d1ff603f406b8909130203b436b8eed0e0a0e3c86390d505ea0bfc20c802113623f541a9805107620594740855102951c1624680ed01ae0f5404b87049303039453e8a4d145a297c34883ef0692406c241448b98ca330c0898d3c85cb0b94245490981fa035c484491b8dae0afc11f900f05a207d481b916b1f8a3eba484c48d039249f407280ef1ab21c1615089b08bcb466c521448d81de0a84246919b141238ec2f2448d891a03bc07285e594fa28244d0825d1971123681582a185422cb470b84e285430a8448e439b93020e6a150c0ef0976123475392bd1c8603942718a7b0bca1a047ff82eb0542246c9618843103e1c14298899d256a11ca150ca07133e245c1508a6e8e0b24244c48e3114091236246891c8ae30d048364381870215c2246c0ef09762cb424687049237282c48d89a3054229ca382ca7d0e0a3792246c4e301fa123436a80e5097603bc66a8613240a38146acc08d149a29f453c89e50bee034472891bb024d335625d8b2d01ca03bc66a4d35a3960a5a66aca4d1412268453e89630d2237da65cca5f16c62932647c9a112320acc5044c89831a064c6b24c87833a430a62dce0719b210946f74a5587b23cd24fac2e320023a024dad0ab1221203e330841a81df03bc40744a38bde40dc2518ebc907734a40b0480f89c6352229dc24f0bc6203c0fd91cb038e0582251c1cb2011122e1718db886af0f541e78e52829305243374355936a4c12112c0531eb503be0778d4a839b4c7448341798aba1cb2077c53b06ae468c07783a31a9103be29d80ef018205e40d6921a82f314ec1ab8fad01de14ec7fd822509760e841ce83cf0972128c060822d077a393c7ac89f5048a1b1c2ab8cd502f2269c52a88430fa23fe42cd417990762a6c6448deb09ea3f02077c53b06ae3eb429d83d5079e03f41ab8ffb074203bc1ca848b0b72015c0bc931e81df0e741d0853b01de0d5c7fd86d50702173498f81cd06a914ee29d849089170d74909914109164cb2620c0e320fd29566ac86ea8a77089429d8ecf05aa4bd47b5829693af3c1c864453b9cc2089407e8fbb07420e8c25d80d706ba3fec7748a551972390c7bf83391fda464c02888110d0a1a7462d80e50daa1ba4420883f1e8e27b462089d70a76450450e81cd0296242c489890702ce40e262dca5d134e27ec0688d3518b6323a620c2eb190e31040da8f49054529567dd83a3073a0e847fd86dd14aa393c97f8cc694ab33544d380d715c629542ab821302f63aca52ac3fd0daa1a9c52a89ab1e3e1a0c7ff8e791efe464a78fcff91509398607e8fbb07420e8c7fd8e609dd33fec1634e6181ae39847974ecf99723dfc16b4e618daa0d741638e05847e07140fa8fbf254108967fd82249bf7073c15f8f1e9bef09749ae42e986720ccc1744df5810a030a6adc9ff147e031c4e94225844a094c12a805707b2352a112c2d71a92352c16c83a307b20f7c30291a71cd24ddc11282c69aaf16e41124a559426248c4d78a551529354e34390e90d61354633986b093af1a0c17c8ffe8e0b1a4434989d689e317dc382848287cb0f942784cd599aa37326a5cd5326e535267308d5a997319f47ff4af78cb2198435f44f195ee37dc27784f11be92bde6a88d5709da352a1f2cd4915ed0f861f283e100ad316e27a8cb90226316a6fbcdfb09f238126adcd5b1c0e13bc707449187fa24742484d53a6e235542798d4e95ef37dc57b8d529d6b1b547674e619cc23ad26a4c4e709d613a46a44df789ea13dc6fb40678176019a75acd5f09ea382a74dc80b0fb6177a730c4e709d6355266acdcb09ea34da599ccd5141129b6536906e8ddb024c17986ed1665335666a8a7c956b024c1b8836b1569395e04982eb011233aa52ac4c714a937c63b5935094ab43ec52a90809b33180c9124ce1999a337c2a38ca698fb37c470985471b31188e3118950984f31f4613811319c138ee0758a5e9bcb1ba441f89ed264e) (ReplayFast.packedGroup 6 0x1ec04985250a4e0dac3328a31146e1edc4d5879d07722e7a33cc5110cd301ec9d586688ccb0dac1e645118cca00c44c444b7977a00c60828030884712d47b74031806200d401980ff110900c625b8031020a1444257867908221cac03d84230e3206b452a442380f6108c5364679820a04248b686788e332dd42118a7a8a2312dc0828109006212bc2e285250b6614ac0fd939508221c640b185c50b6607ec292880d155a226c5588aa908e614446474679806203fc9ca84af08222ec46478679162d1446049917d09de4eba211cbc3164e13bc5da41f380f64e9203ac5250a4e238c2c7403180ea00c4084872b22de07ca018c105096e01d48b784af00ea4e5408481f300f616ec29285272756163c49691530c2a0cdc018922713724e040848c8f162e0104288439181820cfc8f84075820a104425781090e320e4407f8109074601d21c8c3910b6616ec31b85c503f6149453a8aad092a2aa42d985bb0c6e454c211891691c74ea49cd480d8b8a16cc0fb809305d61494490471980f6149c292858f1eae16ec2d9939b0c7114465d2809305d62dec56885108cf32c0c0888b848cd301ec2dd85250b66149c31c858e892b125403d809305d614942938b7b0a5e2e1c5178a308a2314445c0812f0e821e9c1e68b348a23024c013804916ee1eb41e68b1c872301ec2dd85250b66149c31c858f08462dd454d407b91c619a403d839101260bac2e185b30cf21c64288880d072a03dc77990bf101a45b4292807b1ee6238c2d9867917062ae459c81e310b1203608183908e3319a44a7807a8d830dac5d6407b91c620341c8871900f602fc19f85110b66024c175865f0cae2b04360897b150d1c6638c939c950f040c750480d872201ec05f8719067e394a38cc39100f602fc8fc8f8e80f70e4432f86570cd21c6403d86c10cd20e4438c847110191c6647186690e322a1a44dc89b17092a1e04982eb071a16cc33c83910b8a2d2c0fb8103177a2ad48dc47198cd21af41c88a7502061c62471c1050721226e049852517822aec7928b3a8cd3195c1c8809305d619a4787452f81262cc42978b8686f70dec74f43919516197c32b889b0d821cac4718391129f00cc5c648e39516197c32b889b0d820e441a18f21129d226e54583910cbe195c35e81ad14ea2a1c06088e3158246cc04982eb0a4a149c5bf889a950f2a1c1c886bd167e2b1459385bb0b6618cc5e38bad177a13dc8a54ac58722197c32b8a8b0d7a11c453a8ac503e52cfe1c886bd14ea04240f9c1f3012614945c48bc7157e3c9459f4a8b87222a2c04982eb16d633ac07e846702aa2d122b1c4c70ac52dae25a8a8a9697197c2dd85250b66149c32b86391efe1b025a2c0d711092a2e1c8865f0b7616cc32b8a8b0c6a1b0453a8a87168a0cfc8368718955307740f08aa8968b2a2c32f86570d8216cc2e28b4503f63efc38c4b4587222a2c32f86570d8229d42d985c503ee428c5c64a8b97660e42543c46f07211c662e285b303f2024c175852516d50e461c8939c806300c4545871887233e541c84921961a2a1c9c6847287230e4432f85250a4e195c35f8f3703623f3c52a8035006622121c8cf95072119ae0f980930a4a2d2a1c8c09305d6170c2d98f0d072229d47d6915303e619ac58e8b0d154e2c5c1b681e3121919ae7868a7503e616cc32b89210b8a19ac1579153174a3eb404980270082238c6478b4515a22cc4017818b16ed3c36332810913112ac6049852515622cc47868b869f7f14ac2c24b1380822c740568b129f5b197c32b86c3275a197c29285b30a4e195c35f8f370e563d847e74f958cca03fc4c44b81961a062c5874ad1962e03845c04031806200ac5684ba581260c941938ba49eff06ac8b34b4b961a2c5c5538f2516492cd65a5818b16693dbe027804b07d53dae19d84749ed3151c45a4f5b865e47ba466ca7b119a15844674b6b96fe2dac2394f578b7616cc7ab86349a67013c0268d329eaf4ea431c4f3da2764b2a79ac3a90c0a0e8c8e786389e4f0d2493d462d9bae13e46ec46278c4e18b2731c0db01be326a1f1c60307c530de81a8c36844b163c11285991cc60d0479e4d898bba178429b91510c75267e4cf8d889d6f45ac0fa90370ebe058249ec93f1276114449e4d1f8bba48a2646c2751a3d30de75b84e2984f18142e683990c71305e6138c17186e04646464c17821e043460b47678ece34324d2cd91134a331278fcdcd1b9613cc6e44145834a05126adc63b21a218e22a8c5511bb126766ad8a408ec707d496981fa8e9b0c5c80244b1896217ac9274237958626745f24175831a081411b81750e9a1d8a104c5ff0411391e7238da485e716e47ab42e3888e0b8c20d4197832e0bca20fc4f5083d35964be8d6512993bae2c18f288797116c79383ca8cb319b422344458ca619642224ee9815a2c7a767c61907990c5635283149d6711ac02b45ed9eaa17b2753c1ab02b925962b2856912c92c7e195854c813f027c58f45ed839217b48b590370b9926b64d68a9a958f17bc5634141a20a06ac2f381409c9b11447264df98aba37e2751c5650b553a0633a8e4c9cf31b2c2ff8e61836e201a583c5d1160d2a3e2c382fd151d13c61f784f09c7708bc2394e0794b60a144ee4e058d321d426fccf291b7137de33e901887c7177431c439387c617841c94de58ad2)) (q (ReplayFast.packedGroup 6 0xbd428984bb09aa04d428e844d08de163c44287831ac231e408980d719bd144e25583d115de144c231852a913745dc60d813509720f448bb8ea509760e4c76184ab0a3a1134237889a914b21043f9489b92d625d44bc909312f922164ab895912b6424c4af47838f0626ac4b9896d12de36c44a9478392d225944b3468f9d86127c25583d1113606e41c98e9d12d625744ba868f110a294460d897922ee0e3c17585310f061fc2347c95d12ea25f407585f7110a0a7c7e193090d1e4042442c2b312690e4e2558353110a0e4a44dd0a1097223fa442c4ab06a617843028ee51ec2448405c8ee0904f49fc76f481180a23f5218cc2d504760b62037cb59012e007403783188d631ac4154480d9bba34fc08a8cc48a370f6c28d480581ca49ea3fcc1671eca29923d0c1b70dd905ee18b817a8ea70afc763900f205a03b461a8f4a8e571a3483e44b78d3212da38cc55d0aca4c5a38bc7d70d36191238ac5f90c99146e26c851a8e072f6477a46ed8a4217f438a464d837a41a43268c968db34ddc15746c1a52a204a358cfd5136119e694f89b08cdf184c5644005800a3cd2312c0050c49189e00286268cd7001461b4669800a309a0a0c005028105260028148891b00142464381800a0e020f6c00503d9019e00280668ccb001475a4211800a084210ec0050439197e00291788caf00145b04633800a2b9a311c00515d107ae00281ea8b9b001493245c5800a3ab2039c00500e5170e0028ec48b77001473345b3800a1d4a2b1c00523a914be002912a8a57001486e4529800a209a293c005102114960028e96886700142194511800a39b2278c0050b9913b6002866e89d706f47d444b78a42417c831449582e230221ddc5f70bf62a420b2c16507750ee61dc8a68890b024c9a44445899a3c9a220c5e3039200c21ddca5d099629aa1dcca1914b627dc819897882cb1334985415f82ca057c2768a04871b1a1c358437b8cb6341a1acc32d1d9d0c2626484f085cb130c7d2429194c20eca132c4851d9108f67b882e483f332644c341f384b6378a014c055005105ee7f2927082bf04441ac41558c1a05ea049c68d18f501ee2228be880eb35c4913406580462e9a020c6770e2d00c636b8804805301343fc400f8c46258a002c6570b66170c04982eb00620014014800f096e03dc08186d91de60e5485f402980520014007865f0a4a14ac0329393020645b49ca816300820e8c44d8e410ac5019603280290b7616cc3194065806201d4184806480eb0014288800f0062024c17585b3017e0cfc5434065806200a425b800501260bac292852b071a040c8b69395156a24440b1899704ca1252014c005096e024c081802906e22afa014c03101260bac2e185b300f614440028103072a4e5432b86d922da19940d593ab132e244413293a2804f029411e400f826a001603d809305d61494293852b001e013401b80391a6600145d08b2511aa2c640af8f5511c100160078035000a01ec6998039006e00a402683b90062024c17585250a4e14ac03288cd004e0d946758e570522057409586ec804f009c0078065006600d4049867906e201d45518113154101d6018800f004e0ee4025804d009e307c07e8f551de642fa013c00f077201ec2208027083a45ea032c00f00f634cc01a8af90066044c56d402780f634cc01c8d5d006a001401b80290062024c0138af5169e2e6c5dc80d903220b6c2a387a10e05003e018809305d60dec292852b001e15740328075155e19aa03ac075006248b425b800f0b66195c0f986d902a907ce25b807509d601940078031245a157428885250b6614ac32b86d9272a042c8b689b5132e2a5c0b1889b04ca10e4567811315d901d603283b9001e15749ca916d0081019603d851100620ee425b800f00ca1d3c20e852b0a520084916855d0b66195c04086d9272a01044da8155132e01d413284eb162d055603d85250a4e126c53483bb14c901d632b80310b661b640499187132e09945be91551709019625b800f0aba16ec2d98065156a1b02032c52b0a5200c41dc84b7001e0084916855d012616cc32b806502aa020436c9395008226d403a8b1d162e0dac132899680eb13dc584810f15a50106295852502c6195c01885b30db2323c2978a70801f2f1c03d80750a2212dc1dc807b0126171429285b30a4e14ac2948041164a2c749d581f306861994773832506d62c4c8c6818903562c3c58a8b0d005e008402c8669154e2b840fc800f215e0a344874669806216cc32b80810db24e34488404181260bac2958529008219a45c98bab06d613dc0108719157a465c3da83c68e3300c42d9865701021b645c39395191d199603d93a68777158453143b98772199428885bb0072170c0198507077511065b7807b1a6600e401b80350062149c5dc8b4f173611047b4467980f6149429388a9114e158445246658cf20ee428884b70cca16cc2dd8635067e3c82332c03101260bac2d990f70a0e170c04984630cca0dc455f81551525199603d866520dd19e603d85270a4a163c2d9851127563d821dcc5110a4e14a41dc8463251d0ee633c84b70062024c175838d0b7616cc1dc8b25163a0dac360c6330ccb01ec2938525145e28c44d58a368773010433c84b701261b0427285bb0b6618cc04982eb172600c41c6807b0a4a149c5e38bad145e) (ReplayFast.packedGroup 6 0x48413c8b5f08aa29ec27a83b888ab0fbc26586ab08a24adc4b143f580de0b0c16684d9092a0c64883897514b22a4472d80d701a2132c82e4147895e126436e8481044a01bc12f82c305820fd40a38a6914960ee21faca5f12c62934075906708f9051e24c86dd09020894037825f058608b40a3845108ae11544aa88bb117229140de84c120d23c643c4878b07ea0fdc3ae87db1dfa16941a78e8b212a05a40b68e84828f1b74240822500de097c161814712aa2914834878b0fb6217c25a889a828f01bc34686dd0902089412f82c301a213140a3895d01d63b6c1f7840f87f21f020a3c06f01a21a3424c86dd0c1e1204112825f05920b0c116851b07da0fbc28b842f0606051c53285fd02e2418c90f8e8a828f1b4c350855b225e051c276899b01ae103c1428cb08a2f01bc06886dd0902145a28dc225037a01bc068868d0dba12042158f190a2f1f1c3bc872b1335137613c86ab0855120626f8480891f03443954481893e123c240860f25162d5c899866106663ec4864448f8476490a240c2c304aa0b3406a86b0885b039462741ed8d3212020f3c4cb231d01be16182cd03da01bc26e8255085901be0f6825505860b340f384e5091e386c8e383db0a36441c03741e783da4c4c11282c3128207b4127890713c606f44f2822d1e92260c83482b30f121e2c3aa87db03ce217c4f58fdb13a507b61648fb903da117634d851683db3ee416681ed06333ddc26c854083db07b4107c6dd13c907b67bb8fb9059a0b0c1648225063217442a78fb902860b3416182c9044a0c642ea85d30b9e1b4c4a089f713ba274c4838451098a382c6e58dbb0de218cc1a98c6f09e207ac0f68091041e35fc603882f1b250c667dc845d1eee050c2a789f713ba11442628e0b1aaa137c4f180eb1a1a0c6406b8c6f02263e4a2a7cf77028639544f489d908a2131470584df13be2b3425c89cc88bb3ee4116845d128227dc2fc85690c3a205c3de8ad71eee277222ecf771f7211744ed84c5127e17e4369822d0a9e18741a3855d18ea274492d85eb1cd5153e49f81bd045a20544098ea913da1d5c84a808d0a9e27840758e271f52126471c445d8a5a3ee42b4855310b621747bb893b127a050c3458dcb1c1a35546dd8de508ba037c0968269032a1e022a9c569045a17e430e8817102a204c3de89ed0eae08b42fc9095011a2b5c0de8f770a9e27540758fa912fd153e30784df085a0304899422585860b0411682251272153c4e089c91c8639544e389c3262627142fc85d10ad2187440b87bd15ae3ddc4de454f895a27222a0c143074d12561ed84d90a31089624a82251c861a6c16482c1142a145e7bb81432581125613e822505921a6c1e3442d89be035c35843a7895e145a188c3a703d50a3606a8ab2844b0b0411286a114261a8c342865305920b0c1668311049e1b6c4858a19129a28040db81710bfa0344146875b1e8e41f44c64311858208943508a131cb61bbc16482c3059a03542168e550b1e12544d5831114191256310831913cd10b61168a19129a285424a8565011a2072188c5650abe283a112c0d505860b04166842d1426089450c93130de618243808a9b220e29ec25c89fd07820b9c8648341066638a2112c2cd05820b0c164842d142609f431387592516441c72a86f30c121c042a78055062244bc2a98d291c9e089460b87b70a81153e3798e550da611747f8925b074e0e74976820f1a52153c60b85410bd61ede142898513151d6650a8f77028628040688f93220e2822313c2cd05820b0c2168a130de61824380928b189e1bcc3698d2900e247d44d1925b074e189a380c0b3012e0eb400d912e885b0b0c16082cd0a8a10b44a6894b1caa251c2b093131292163c571823b1eee3e644a18143128a1144949442d82e2151472d82cd045a1254046823b103a39042ae83ad1a4233840868cf284fb0b0c16082cd006a00cc01b936b04fa284c4308495110d09f616482c3059a09f421684a99c862262216d36b04fa223c0198035009a013c44988991caa1654446856115c509f69b5804b009a12a413e842d10ed12a6025804d11c210b634086db20f2095a13ec1bd04be1a5c0b885fd051a1d6c3ac8f4713da09f477f803700661c0408c8c32878f3f4c79042dd94062454159899a851b3d8c16c4193806a3e02056c0ad051a2c7a067c2ff096a3faa004ce4311361a4436588d5001222a425686811d821b8472a8a7b0db6243c51984c315363b54788884126aa38144fe83ef095100260049313095a28ac2288ce7132900260048451019e12b4760890d21de2642067c4ad019d00263488009095a033c2618ed510821ef47408e551325033e72a8a28801317dc34888d70ba215a46f29093222e130c41888290fa21ee41be861d064a02b40c983c70f6e1e7400482ed019e0b7416d842c91ab274425686811caa272c36d89cd0986114484989ce8c23059c11686108a2b12bc28a489b8dba2882442c10b22ee035446c47838d3e19f41fd84ec8d2b06f434a817126791a3e2b087f68b7b192c64b452b8f8210c2289c2cf1e5d12c63488f5f09920fbc744439385d6235a17ac3d109560bd41c782eb09620e4c3478ec3093e25344b5895d12ea144c9a7897c8a2712ac26687d5175e25e217ac3931d86127c25583d122ee306c44d85b10b7a170491d860b05f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36e06d84ee8033006498988f48033000c025804f15e60faa001c01900061b744744003879200cc01a83cb0006134c07f8c4e8aa3154443b44d387920f2c082800287970f2436e88f5006600d409a8c4f13623cbc00a83cb057e134c07a43cb806a00cc00c8135136200dc60486dd189e0394019803d0096013443b84d309aa081446588bd01560c2412b8349214222ba1e4c019007200cc1d9859707960f240258037006600d4026804f0c1e137c27087a519163044636806f058602ac37a83c1113622242e188628deb00dc01980351166222c43485c381a237822cbc3c9009600d4026804f113a326426f84e1118622dc64591011121154647081711131141601c8037006a37cc6f5842519c10f261e582c10a0a165c2a8859705820f249b588cf1932183c26f84e10dea23043d288b50d36229c56688de87930b041e480372081165e160850507924dac01b88dd208221ba1e4c2c111224dac026804f0c1e1bd434d859726d6224c1e4888e8aa3326430784df09c2136437a87a510ce2194434869b10c62b3443845058a0a247c2e143cb89b232621e4c5651bbd0c7e11780aa803300646eb80391baa0c7c019803d014200d4662861507921e046e98413082e37642a8842501ba0f2a1e4c0a107921ed479f8119236a342407e8bfa8f030dac1b68ddb02122fea1a5c4af2211006601c8033003212ec1d9430180de18e200cc019006600e43028d95262601bc47a4019806600e401a801919321814772834b1b2a0d141ae931311de232c8408687107e3aa418084d5117a44a40728135189d0c064658033006a42fc166842d24f500667728039142e1b8c00c8033009e0a442c083011c862cbc45787b7107e3aa43c084af08de2bc45ff47b79dea1ba434888b48f031e0445747a5807200cc8ad4659807200d433186588f370d247cf4781965e22f4469880b1196129400147599d5e138a0c9c46303250926301936b0066013412482c31f91123624690b8876f0afc166912d22d640dc1db475781e21e92390c687222a44fa38dc3fb22391c3e40586cd069206dc741408b8176022a380c451097a202c24d87d70fa61f0c3f391bf21391bc62ae83b88dc30d4c370414186a6189c0a046738cea19cc4d441fd811207f20a0cf29028229fa370c5ef09e11aae50a89b30566249a34bc0f701dd18b61ae8fbb0daa484481188270701189e04484b520c1188e4db8f110dc1182625f87d910861ffc23d45c58da60b0c0b581c5047e188c86781f68153037c0548e908b5334ec6318cc08a9f03ac42f8f1717ed150625280f72345145e2628ecc844f184c113441f8c5a34fa178cf1710bd0b8e1fd82e28297339c54d40c58aba20e203ec5a92251019625a814a80bf1a0c01082f91a3d011e329880e807b317c01e8c43008e03e428b8c57006a0b2c6084047807a310c01c8c6b006e312c01a8c23002e013489e8bcd004603dc0828c3118e6017c062804718d20c7416d837105da1e643ce86fd0e3a04ec03e90b7188d011e01a8c23007a310c07b8c31179a145c62b803918d600dc625913d0a9e104c63780dd059e02ac0f08064807b17146238541179a2b0c0118f730a5a013400b815d03ae00d461180d9007231ac01b8c4b227a00f46348539082e104c63c8c7318de0644212841e807b00e4635854f004644f416d82f10f361e74386871d007a011c61883710bd703fc63945c58b8a150601a8c2301fa15022e2c5c518d200dc625818b004a00d461180d9007231ac89e8ac3082e153c2098c7318de109427a854c8b8b00dc625818b004a00d461180d9007231ac89e831d0b8a2f3456181e3106a1c341b88f3f18e645c407f8c308b8b03f40948553806a313a2a7c31d064231a42098c6e8a2f145c02680172272311c0ae8ec1006e00d40a388988a8304346184517806e00d40a3887a89df063c13a871a81c70cac071870e815702ac69580d5195a00b42a08cf718a2046c6d28dad0596367406d810317e6008c1d18da90a8613bc28b871d0e22407c4cf8d6b1b5e087c09f8fe689df150467b80ab1a56040c5f9805d020a36ac2778da88a8302ac07b8d2a81c30384986451b83ea45ac81b872089df150c8d640ab825203548798cad022a36b41d18da90a2e02ac27785411b56440c28d812f17e61d041b792be8a83035409480ff17c1146e06a812901fa2f8228bc31f1b4d02ae05583a31b5113be06c80d5195912062e285bf090212d480544818da203040e487f5034e486a23ecc0d17ca13bc60344558bf215943df854a87eb12d47ac84a2878f059c0b88eaf152909f634b827c8773119c944427d8bfa05c47464147989609d4611406f80de089413e82c90586051c34d8e431efa19f47e983c718263d640a18e8f251612ec12f892714b225d4533933f0d3203441f78aaa828f3ddc240822500de097c16482c3059a183c36e8147077225745228a692636145c34c84551cfa1e1c7a3906307ea299418186f3220e12ec98c8a5e88ab039408580d522ee305c142899a87eb097c81c906302ce2994350855a8773051c36e8481044a01bc12f82c305820b3411680eb07ea0ee44aa8a4d14b641a43c4878b0eba1f6c42f889b08aa050c52c841320c911563078d491a961bbc1ce83d314b217e49668e8b2076295a1dcc0eb04be1a6406884cb07de0fe439987710f82) (ReplayFast.packedGroup 6 0xc09b43d380063072018c00300610f2e0018bd480eb000c03a43c980062dca1c2c00323f10e0600191a6862b000c86f4309800614f2172c0030b210a8e00191f0816f000c05b426180063fea122c003228108ae0018e4e839f000c2c641938006405a0a0c003211503d60018f908117000c122406780063d6202bc0031ef5013e0018f78809b000c70a404b80063c8201cc0031dd900de0018e168067000c1ff40218006008200cc00300ad005e0018e52802b334c64d84f919a1002608a8c388007000c004804b002a0f6c47440158032005c34880390bee1b944208f4700060ef400a8035045a00ca00ac0150096174c8699047115d00ce02580150066232c77c88a30032002400b86911132034412f827904fe4bc201ac5f70df100ce00b8019009e0134019889d10362242019c0150072002409a8033006a0afc01b848a809f019c00b8019009e0c22033c04b0012000c1a483d1115d013e0728009026a154a00ac04b003221dc2ff8039002e1a44372883f002a228c4f688430012000c1ed88e907a222bc2e9864d093e232a00acea90012000c1e8804b115e006400b8691007204d43658015006600d424988cb06920fbc89484af01ca1c9c441810b07420e6444c808b0ebe2e3c46d4017802e012c45e4037800600dc01982bf039e0e84115404d80060f6c004404b895a002201cc019099a006426784bb0326002600b80190072019c22a8141006600d400b803900321b8c27180f5009a0a64027804b19161adc31882cb059a002472186a9006e03ac45e8c2f16c633c46428cf519f609847da41418072002472188ca81eb03d4254800881eb005c0048e43117a0024721842311c2006401a801700721b8c27180d1006e32940b88cc30012390c07a82bf114503d60048e4310ed00e603380090846390c47080f506ba1b5425291a501ca03c401c88a2807b174497b40399c86006401a8039079622648de80d109ea334a01cc033007a00642618ef5108a1c1c41f89ed10821f0c3488e4300060ef401c8037006a113427f8129022630246668ce10856151c35e864f0f1a0a8c43b81b50b4206e47d0862506aa214207ac009002e390c45e4009802e13bc45e84ef0012234a033c4ef11a5002600484ef11dd002600c84c30d22000c025804f08a2002407a814107d612e4033414180321b8c00b8fbb094a24740728003259e0f4c1e49081107e27b44418fa921f606d4332885881eb006400183bd01e90026228801909861a4400183bd001203d627d90070fcd00260018499001212e495e8f6e8013002422880190986005c001874f0096013402790bf1dca230c5db82e521260e840a088be8013006400b80030936002485f83d300cf114400c84c3002e000c3a788e9176e0b9484983a10282236a004c4b90011005e0338fbb01ea13bc4698019119612fc59780f509de234c01c803500ce110c226801900060ef401b8015002e00cc8c483150cc6141480788770aa20e046528113189103d601a8067006604d44d8406781ea04d427788d300ce04a425d8003077a0e14422870709fa136c77290be870b234c00c8fcd11310e0627f8e3f2629019e07a813509de00640338b2f0a09019e1c080f5006600d460882cb09a63b1c07a8003009e0e84025813507320fac29280371d5e13bc1de8b2f00ce350443e438181ee03d62cb8553002a4ab407a86d7006600d41c08f2f054a105421943818b86000c02583a10732165c2a98015255a03d429286d7007200d40268b1b0cb2403c12b82d7054e13c41c083851fd5170e00183d30b2f13542a980e50032000c01b801500663dbc26d8eaf09de03d485f8dfb165e234c46588ef115e3d343cd45538066154a282c8991146031c47744ef800612e434086db1edd134e019803d006a33f408c8cb488ab130c25f88b08847182c01c803720050f2685f80f11145064e0c9849f11610926754912880cf434c470889910ee115447740198032019c09a8039002a00cc01a84d9269a2d5c16080f50c61019e36e88f480330064033936b0792000c1e9803900662d5c7bb84d309320ef4026804f2626092423a8595117a108c46788cd0a09108e027936b009a165445e8475007200dc21188c1118a11446f54423917a12f4277842284930f4c01c803316ae3ddc24c86d3077a1a6c33e8e8f09760e64211844d0d7e18940da88bd006600e45ab936b11a6232c36688e111b622bc2eb880b06921f6c3768248884722f446984fb0fd23aa4457880b1195019e00183c91eee134c033874f081a2db2033c3c909a600e40198b5700060f4c9898f7709320ef42e18067097622f446988cb006600f401a8597115211442118cd28b2f202c3e987e709de13ea033c00309a60f2401c803316ae0f4c2ee93130b2e4dac2e18e9901563ddc30786d323be1bd40fb8067172e2124427884d10961c0442946f580063a6400b804d02124a9c0ae45978b863ddc2cb45c38d363e222cbd36b007200dc4708deb09df234c45e845111dd0f261e484d3a6d61b4c001804b009a013c3078f7709de0fac25c88e111d222f40a1814109a6236a277c03900662d5c7bb8003077a0f4c95e8033007a00d445788d3117a232c85f880b097a33643e981131df50926124887689a7164c2af8504884713ec3f48ea9023245621e5c039006a316a1e4c4230005)) (q (ReplayFast.packedGroup 6 0x2c605883d3018507b612f81bd0bfa05c47b68f3b21c2200c08c820c818702c47b382cb1f3902c634d8ed109be30fc7218615044a062416c82fd0162390c61f818905b207b416e80eb0c761af418a80c3275a323a061cd4b0ece040492080c285fb0a5425141ed8c06062417e40b183da02c424c8c3f1c863e2c1d783091cb20f341c2800f1c3e1e1c3c587db07ea226c24d8a4c87eb1be41f78349146a274c702899683db3964721895d13c616743c38f47079a291434a87f9207102c634d8ed11c8602c40f684e1148907b605883af0d363b4425d80eb03da387c3c587db08fe0f341a4889a83db396472183cd12a902c67218e590d363b4425d83af07ea07b4327825f016210844a041ed8d363b4425d850d01633964721895d13c6034434d8ed10976390c0de859d0d2a02c43c381670c8a3d940f68a6487eb274c4a89033144d0f3634d84e11da10e162378dec85fb366496d82fd01760e121d7c1891d7d0ea60758f3a831306240378f66874b196c57243958d9e300a1acc6cf0e150cde164851285b7022416d42cd875e0b3210ac6830429033602a80cc84db19d4136431d8dae17b2014c05100510b56301912485a70b4c05e82d485fb093c29d42db896a1152166c0b30cbd051e0a38c56831309541298189043711c400c418984aa062418a86c68313094c12a80bd04360d3c12a80170592062405e847101de035c07f84a509c6057a10dc25507b2005a0c4c2551efa005c2c58ad4817b086c16680bd01ee420a05ec0bd000e062410ec6dd120e27241598982817b001c0c480bd059e0b3411f8ec1130636dc16d81ef17f6035408280f70439086e36e821b059a0bf407b8e2a85fb086c166902d000e062416787ab05b62404081921c85b736dc1348d78843703540038189026a02f416782cd13f6040c08280f7043608fc5fd8db7043b376c684805d198a2e440eb811b1822377404b86330746006c0f88dd7034235e41b7882f1b21086e64784c71822377468483a923460b7407589c8842b0bf425492a88313035407b80bd059e0b344d28c11042a460480e40dd9942078c5eb40cd8d060bf48d8873081631a6479640a9811207d463892810672019a053c08907e9026e1d2821c8093327c6be84251af5001e00383590092372406a8cbd0236046418e8dce8093001c02480b118be0e5468080d5023232f2024c09b072a34041de8049000e0414081841317f237141c78bff00ba029c19291af11363cfc003810317f2008c06a8cbd005a03343868dc303120b34165801901560d0c4c0409b800e04146e5832b01aa32f406e83951a020ef40168dcd1e3e02a45fc802306de029c8d5871d0e461f2c38887ad03120f3400c845b08c210942b78dc7066e3742024c00701ee035465e8d010f1a035465e8d010092371c08c879a8093035404d83031636012400381051fd5026e0248dc5000e10446e6821b086a371c07b81031a022fe402e837101360b6c8c8421b800e0d646e780d5023632f2024c41301aa01246e78007197a03dc08d8d00809302a45fc841d1b96035465e821b072a340408c8c5f0092370a1cac0f7000d086e003821b06b303dc680421b800e035465e811918be04143ce4049800e0d6401180d5197a0374016845b059a0b2c3dd83a30a86086c024435986561e92054c103000f1edc00380d5197a34dc07f87b4800f2fe46e680071b96042c69b84f50146008c1ca80d5197a03640168d0b1b860e8c11d8dc901560dbc19580a91b661ee46e2840b0f7e37440cd865506b11efe69b80a30046035465e80d9005a2e2c24690b9054a44dc3548d8d031a3caa3dcc0a3233d001e6e683951a6e035400384f71b920e8c685400797f2104c6e283950216008c06a8cbd1a6e03640168d0b1b860e8c11d8dc901560c9400380a9033636cc8588dd08f6f34dc06a8cbd01fa1ed60868d00872b34dc6e780d507291e961d18dc88f3b0e8c78f479b875a317a10dcdb3032a086c6b942db8e3a1e7416d478d8236373a1cac1151979086e6d9818f033a363410d8dd08137029c04d8dc9063b0e8c62f42db85b60c74176437f8bce1a0c17f8da11e520d4c25a83951dc602ec1a0801880c7018c1bf478181aa040c28746b78d6e1e0408e811b18311e06614811f18fd1d4e06a88388e6b1a742bb8f9a8e4f17d4886470997ae2f340898be4869f12bc02b434d869a0d3c37e46f989964cca37ac2eb1c611bb625f83c100691b6e1178928855b074c07682ac8d2f03541714691995643ea112ca1523e6294426f8a0914061b3450a830914221a6c79c822513923ddc75f8a0113fe0fbc40587d71c0a2632340c46d0031196636e894c8caf138438d462d895e38d22ebcb6d05fa012c8d042418c2609022e1c7090c4516868928341244d087605a821c8b2f4a64327904a85e70bcc28293768b233d1c39a458d877a42ea2c1c2f90041000e00186968aa7000c316455180062ea2032c00300c9017e001805e8903000c24043f580060fd229ec0031e35149600187528883000c220439180060e42282c0031fad13e60018eea89df000c75944d380062cb225cc00314dd12a6001858284cb000c13244a3800629521abc00306ad03be00180ee87c3000c1f044558006128a221c003245510ce00190ec8857000c32b4133800604ca211c003209d0ffe0018bf0826f) (ReplayFast.packedGroup 6 0x1aae36e86aa878f1b741e342dd8dba0b72489c6dd26450eee36e83ba92231b744ce490f8dba365a486c6dd1ac9242e36e8df8920f1b7470349058dba361a480c6dd1665073636e81cc91ff1b744da48f58dba323a007c6dd001d0a4636e829091e71b747fc43778dba0dda478c6dd22c123be36e8d6891db1b744fc48eb8dba269a474c6dd16f11bfe36e86fe91cf1b7498d48e58dba3e12471c6dd1e99238636e8f8a91bf1b747c148dd8dba3d2246dc6dd11d5236636e88ec90ff1b7443f48818dba220246bc6dd14e1235636e88f290e71b7443948c98dba2322463c6dd118d234e36e88e4919f1b7454648cd8dba23c243ac6dd10e9225e36e8896912b1b7444a48ad8dba22b2465c6dd13e1231636e89c891871b744f148c18dba277245fc6dd12b922f636e897091771b7449a48b98dba255245bc6dd151122d636e892a91671b7451f48b18dba296a457c6dd143122ae36e8a7891531b7452f48a78dba2802451c6dd1319228636e88a0913f1b7444f489d8dba29a244cc6dd1405224e36e8a4491231b74532488f8dba26ca446c6dd1341222e36e8a7691131b7453e48878dba2502441c6dd13f521f636e8a0890f71b7452648778dba2a52438c6dd13ed21be36e897890d31b7454f48678dba28b2432c6dd12c5218e36e897c90c31b7452b485d8dba297242dc6dd1435216636e8a9890af1b7452c48558dba2a12429c6dd12e9214636e8a40909f1b7454e484d8dba24ba425c6dd10ad212636e885490731b7450a48358dba29aa417c6dd14cd209e36e8a9090471b74473481d8dba260a40ac6dd1375204e36e899890231b744cd480f8dba2412401c6dd135d1ffe36e8a3c8ff31b744a847f58dba289a3dfc6dd13a51ee636e89968f6f1b744ff47b58dba28ea3d6c6dd11551e9636e89108f3b1b7447f479b8dba24523ccc6dd12251e3636e89188edb1b7448547678dba248a398c6dd124d17c636e85f08e4f1b7453147238dba25aa385c6dd14691bee36e89a88dc31b7452946c18dba28421b1c6dd15010d860528f5084cb0ac4132836106c60082202c6d5080a3d7234bc0d502bd150e36e854287a302345ab434b826a0f441a546958dba241a2ecc6dd0bb229f42628a5c8bb31b7426384cf1499077e0ef85d917de07745f345d983c607846b341df9ade367c0ef8bf48a87323c26082dc8a6b03b47e5434d8dba03444fd4309829e19dc3b642099cf60822176c60f0dc10b861698189052a285c2bb82d70c760c242a1416d90463aba09ec5ff036e053c2ec851f0d96096c34986e510862104423881f192e1f947a387510a6a413471882e11ce20fdc19482ed0f320d340b6813c8d03119c34b4667829e19dc159825d22c9088e2e982228a37146c69645318d1214c229dc6cd0a75197e2fb86c10c3514c62b28726862b0bac1de853121ea166a136c7bd0ed64cc4918826c815b21ac87590e323fe0a2c056413788de04dc5f183148cab03ac671407d84b619d4366868d01a20fbc39587711d5201f4333464d8d160fbc92e86f883cf1a2c0f34645826a0e9a0f3c67504ba079a319c089021617b605e82da8b871a0c010803305f2106c6d086808b6b4c8c54e459d995e34b408a8db48b2f019c9254593811647822aac58f0d4215522a1c0bf00310a962b482a48a77097c1f792c50df20fbc92b45298bf24c4217ec34905f9146e6298113195d144e35e8ff48017002c85644e78d0e205c40987bd1c3a1abc27392c289c3097467681b905664aea26fcd6d1afe1ab46c244ad8bde173218cc1350631128623483a6891b1b744f544098bb6388a1f4cfeb01dd09f60db827c87cf0f6c27143b7862a18ea18ec2f901020082152d0f11fc1088e1a4849b078212843044137826e1b1a110c5b11aad05868168eb680f708848ba822280a307140fd85b50a35007e03d84110eae01ec18e83e90dae10241db891b02160354203867d08ce11c4521801f09160a9427686b905b1007e81b916b223207d436b83e71faa4a7c1528051214e42f400f8160876f07240fa9119095a01ec73b92a722d60edc098938a876f0b4c03d831d081204c40e492a71902324c1d283b7055d102603d846f063901ee0e4911903ea10247d7848d039244640fa84091f5e0abc03d831d07d2035428a8f050945102616c831d03920dec07b82ae80f70c7420486c703ea44640e4807b095b3ebc246c2cb1c5d01ee18e84090d8e0c741f481c9254e446424680d5074e01ec077448d839244640fa8faf01fe0aba204d11903ea06ac1a081c9254e164c1f48c810dae42cc204813323ad10261d38409091a0b62204c4090e3603ba251c0ff01dd11566fa8018863b072418e866308aa0aba230c99b13c60a14534431d83924a9c88c81f522d639dc2aa858f063a035422a8e1319be046c68b44559a6a03dc16c431d83924a9c8b5911903ea0c7473b8554863b0c740e492a7223236e21f4d16b05820fa2210c5c313590fa637d9020852329f49c88a4084a7012c1a18253079209548d9829087cf40b428d88111d6d04de09b93ad07d20f9c00b440b9a72340c65f43f5a3c2042a1e6ccbf18c2044c69c43af97962f3c0898bdc82cb05942568a42870b2d3441f89ed0bbe1f6c2cb433387de3aaa184c3330b1618ea17ec6f90fb21f74785864c844b1814294420d98fa284a061c4c71ca1))) (q (q (ReplayFast.packedGroup 6 0x1b9e848813925da348236cc2c9017a035465a8d31266a043411d8cfc8cdf14f4640406d80da025a2a4c5fd0a91170e06a8b508a87233c426814f102914fe3dc881109362232282d30521022a6a203cd311aaa31046b0439194f60dae44e849b116501fe052807e867f131c47a41a386d6101a0bac8a70f320acc409414b9426200c1598766817f12ec3ab8a42805304d40a580bf067e005c23a8f7702960e4405f833f1cd20b2c00c8029002e11d40038175073e391c443814b072202fc19f8e6905960064014844d002e11d40038175073e391c82b81a90346472c50e886311f223dc67388fc8053001c0d48391005226fc3378f8d074623ac47a84c71bb905d605581a90a0a02fc6ef8dd51cbe35e42a381dd027605d463383a322ee414407d8ddd2396150a210c4e314862f7a0a5c14b00b9068e07c91771821052e0a585c3017a0b2c22681310d460a540d18f770c76281c54d8fb912ee24cc67389608347068c0d4863b1c8e45dc8e58a1d140e1cc20a5c1311f4e170c05e863b0596113435181a903460a5475789bf0cde001c29f8f8d043a23ac47a8ddf140e052c21046a389de0a5a308c8ff0f19170e0d8813112290dae57d837106d62f4a0fdc23f038a17a47c681fb02b215fe25780850102170a113c247012a089a001c4a50006460a20cc0f70945052633e841b09da042420c81488afb1b1c16c857f0afa04c400c44b3896618ca28ac2131cea436c1634491894a1242099ccd91c1e046c68840cd8bd212bc7db8b69019a0be4099802101da495223ccd2f191a3252222c3ff08d2135428a8f1d02650fd657f9130878f23ac063821c85e3240453d42338c164d82102c64b0c8e39e20dfc64b0c8e201a0ddc78b0e6e1f6c3c387c316be456427a83c682c30bc440c412386be08b436888b302c21264130812309362272091c1610932098444e81610932098453d934f11be0d7c09a85d30c46236c46c886f10e221a42fc82330dce1a4c2668843108220fc4228f471d521cdc09180e508f2436c08587510102021445b85e90b85048e1a4848316ba192c1fb8c97040606fc0dd81230dfa1cec102416186be08b4368819110de21c445985f9046208cc0b08a7b269e124c1fa8869113a0394349844482c31b4445985d311b2236c14c83c102c2227477b80f105ca0b0425d8869000e0d543428e45057203843c741618da222cc1e085d30532130435182c11c56039430887d90fa61ec43f38f1309fa01dc094816105a11a8e26083c111b221a400386851c8a088c15c812b22fe1e42308c34926d90fd609a84af110909ee88c8e76840b04bc06580df024e081413d43c781a21314090435f916a0646351819083bf0b2405541918db2075c0c880ab017a077c163835f047602cc04b81d301aa0abc15486630cda12bc1d68411088e1544271435f83ae1b6405581df058e02f41af8c4f21b6035c73a8f9710e20f1c437435f81fe06420efc35f05a506460eb8007032218440ef835f0e1e45dc1fa470f83ae188c387902d01aa1eac28d8269105b346464e811318890d7e30a92f52695077e3088191000e075c483917703be1c1416881a9205a05720c8c6110db20b1c2ea80ab05920354130887111b623644378869113a06dc3498eb9099a24a4421882d006a06443ae816702e247240bf8877011a0d7c61d913109ca1d62483c0d518991ca606a8c588e1f0acc45746d98db21bdc36c88b110e2035c5524705915e0acc31146d980de02ac351c22f10dd1a16263908c8cf301bc9a64611817a02aa0b0d1cb02c1065e16081968b7319e41544197a69a065a224c0d71821065e0cb85b90d421a8c33182c1041e222c8078e2f01ae1c1443241978892184434a81970b721a8434d86a30cc6194c387845113de0b042a8900f1c5e40b44f0893d03a61a1436c470f85823762308c6630c21065e351869b0582065a224ce870dde16e4350869b0d46198c80780d705a640c42248451229e3762224c877089221ba382c7c908911b6603289d08d0b176c3874611858240822f8d00d05a516e6350869b0d461a1433188b11182218416090210f32204c33a890704b616e442b900f25c640b416988b9036a1f242c285fd02e2358c6c581dd244116e635086a310c2230434d88b10d0a15942fa85d524923f74886861111711626098821509522da400c4443810a49f21dcc67b0771105638c927880bb04c402e434d869a2172203cccf1732332202ec13500b90cee68a8cdd023231da02ec33b00ba0b4c2388016867701740cbd14f05a5017620980bd0596040c08280f700ba00dc763908521b6290c2718197003e09642388019082a101c19d855d0356162439484430b9e17c41c783bd0e620d5442644439d42110c51c87a48677436c36b83a5217a0abc0c385b9036636840b14259817a0f4c1d286d880bb02f402e825901623daa12cc14301ee0414081841304b218cc355800684b3050c6498bff0ffd017607b810509220b1c10080f702060b2c05e8a4309c602ac0038dbf1a2a30340f0805d0e09065e2718a43020a040c209847523323fd412c833b14722f7c4ca8d411b7d047e0cb8d8280a701540298057068237da004c11f0011246609a93ac8603180c18049178826128a015c02b18c924561a180188dbb20e412f8fb88b6b1b742da44618dba1182339c6dd0ce5) (ReplayFast.packedGroup 6 0xff402d80e5092d016e12f80d10d32016c217830300c6214c0de806e80c70c0c0318731037201be1e8878480c703440b58b53011a059c09385912071016e26280d10f821f1c4f687390ef23bfc8ae8bf7024e40e442981b50e6202340b3823f22c5016626283ef144a03ac20740579f72215c9a6934f220e20e4413849f105e132c19981710586214a025c857207e1a6c41c8fb90dba22ac945882f01d606ec1618eff10a501161f78fc6808706b400080bd048e3ef40458057009e196c33183410d7d00fe0db880e807745dc085402f80020b4c0258189205100b608b8c90804b205448288a280473d048ab889a80371efc4288bd11135004615f85b4801b1c1445a400b88d213541d3400181aa00040d386d9059202f401781d7047e09340f781f100361ac40088113004a0b3400582370e122b8c87c819d004600b47318c09028e003463591b318de0cbc9cb400d8046321c0bb871d0019009656f823b1615002e00d8011022602f4017824d047e1ac400081f103de075c36c8e63059a08dc38490f9181200fc0218c6f18d6063c011802d0642109406d87110015004605e802f049a08fc358801b000207c40f781d70db2398c0d382c9165200945f282cd004608dc621805b00f21c743cb872f0076358401f8d55008a034c00880431a8e0c845b3830b031e15140cf8d20808b2ca47ec804387560c4201fc34300cd00ee016819d203e3d6c6a783c91aa9006e05e8c9b000200bc0f78bd70146008c57e81f1049a08fc0eb86d91cc61ac4166913d1846016c03c871d003604fc653818f007d006e000802f15fa006c01d802106b607aa01dc0bd0db2398c64d8001005e07bc5eb80a303ae07c457e824d047e1ac41668c2300b601e438e913d004600ea00dc0bd0db2398c64d8001005e07bc5eb80a303ae07c457e824d047e1ac41668c2300b601e438e8c4f227a008c00d8073007700ec01fc7110636019a01dc19d031e337c10b8ca6805f00040d3803f008a2bf402c86d9008a018c653818f005e02f464d803b17ae028c0118afd007e398c0008c231362313c021870d16ee3cfc27291b506ca01bc64d82e7002a368c27b8ccb081a3362037c9d70c5e18a41cc80730a5e0a9c0ea4043817a26c40228c9b00762f5c05186d91cc600040d380991e7e1cf4097806f05ce010c27b83c504aa023a037c0c100dd02660228c2300762f5c00091b500de02f44d88c230182095417391b7077e023e3f68cd880df069c0214063800200fc87c4045807e000487c86d9008a063c05e8c090db201140c7803f033a366c00081a7017a02cc12b82ef00dd01160008f75008a00b401f803b017a1b647318001034e018c7838257148e026406081130e12313c1738023011e04bc27b85ea811f398c39f8741203e3b74571853918d1018e01f80bd0db2000412a85dd00c609d487c806f96aa08946044063808a00fc037822d0d2a221c4418113022a41ac0db8208808b00fc01d80bd0db2398c00081a705922ca4012804500b302cc12b8f750bba0892022c0bd00021b64022818f21f23482022c0bd17ca008c11b80451a9e310c02d802d000201646b0806306560c946aa84131a89018e011870d1e7e46bc7a78d4480b302f46a78be5188608dc01186d905921574196901f0e261c747e091b508222b72022c02d0002069c36c82c9017a03048ec82571ac206741298d551f820cbc389403f817a00ec10c8213048e080436c8e630002069c01f8c2317ae329c0c7872500870c6c00c403f817a086410982bf0002001c164803f004a087201fc113028e087201dc0bd00750096813817e8003009405e8059059201bc36c803f011e010c022800117ca00ee07e8063189d009605e8059059201bc36c803f011e010c022800117ca02e401d831b000e3474134802501ae00640d78d61080e0c8c21d8d46800334740ca800704d2078c000877b05260a3c04ec299078d023e36c8007017a016468e8269007e203c36c80bd00b234740ca800704d2009401f806f0592078c0f281db17ca22040318c4301ba0a6415f82b711761e3c047809d0e21037640a881d0d2608b497282c711461aac10989050bee24a40bf8e490aba047436384391abd027606a8e6280b31b64003809d04d200fc05e80d501ba016411d80fd0e12078c40740dd81aa1b64003826900de02f410981a10a2a0b1c09c823b01fa0a6438481e3056a1d240a84059817a016410c80de80b302f406f806f058e0a6408886d9000e02740598063012e016438781e317b6043406a80dc8223028c0ab823b00c62b645ed83a3022230320abc0bd051a08da06fc0d5189d00063a28f3f04d2078c0008078813b15ac623823b0e7500fe36c82c9017a075c125824f0dfa0a6401f913d051e0e2406f809d02ae15ae06a81131941055e003802504d2065415a878f0efa1d1c388829302a2055c848831b0d5215ac09c852d0b324bb46cd4389800e311c13482b50f1e1d1c0a8909102724bb4625428f800e347413482b50f1e1d1c3738150807f1bf41648299049a08fc0eb86d9000e01bc05e823b012e018c28a805907121e2c01f87d304d20ad43c780d50efa1d1c147909102fe028c5f647d39a3a028c5f5478b8e1e347439dccef021a0354650470f84d20ad43c787910e8e1c7c848807917d90546134819502a11bf611f806f058d)) (q (ReplayFast.packedGroup 6 0x218a1d9d0d902810c3609a800a849f19f437841f9873a0362026c0f10daa129c026824e812f008418683b303f2025a1cbc1c5072d11a687f932b06f9117e1fe8002822f00cc2c1841a80a707140294011822e0042088c6150221112e30a8504888f474c008402f805e0042221c58900211106221801084b30964008430186020042170c2e1002110ee7328010887318542aa4137826e0042179c2f300210f9e1f3801088534ba400844258f2a0042112c225002102c60588010881f1cd40084215842a0042206c5a100210b5616a801088133354008405f80be0042203c4950021100e22080108487090c00843eb9b120042002c00500210f8e31280108117022c00843e19ab600421efc66b00210f7630a857087b719a400843d989f200421e9c61512150f4649280108797328c00843c98bae00421e3c4a900210f1630a90888777449400843b793ea004211ec23d00210eae9cd8010872f19940084389a4fa00421c1c3e100210e0679e801086b7489400843438c2a475a199c61519250cae30a8fec865318547ef43258c2a3c1a190c3d3002100c6018801086370f2c00843138c2a331a03ac07500210c462148010861735d400842ef8c2a112a176d37700210b6650b801082a7054c00842cda5ce0042164cfdb00210b067c38010856f4a6c00842b58c2a1bfa153d2eb00210a4e5e48010851f2d1c008428da566004212bcaeb00210956941801084a718547164251a44e0042127c563002109268e0801084773ce400842378c2a4532113c537002108667818010842f094400842139e620042104cf650021081675f801083e3171c00841ef974600420f5c573002107962c0801083b715ec00841d58af200420e7c577002106b63158010834f181c00841a18c0a00420cfc603002106763008010832f178c00841958bc200420c7c5dd002106262c5801082ff18541f5417787be00420b5c3d90021055e30a858e82ab0f6c00841518c7200420a3c637002104fe31a801081b318ec008407f895e139428e84630156343c20980d7185a03648c280fd000e30145ff807f1ce60e0a09ec675117504e606a8033023b04742098402825f119c08ec313088d045e156802f05ae0b4c09883d300520bcc0e783b725f22bdc71782e901b904464328011022e154408e812f0aba3ca4391855f022104be4438fcd10821ef4421881f0dae22ec998886f0f06098c24088bb0f3a34148268722823b22fc4398875002217dc20e87f9001e174c1a483c1044618243d887d106f243fc1a388bb014a066c19488870bee3f34349908d24f63914420812b021a3d1c395845e822f045c26684bb0eae22fa08bc05910c5044e43288bf1da61fe2088d07711790376131802081b70b2c02e86c281a703dc48b40cf89960cca060c5d30dd902e634180ce814712ac29140998ba614a2047c6d305d9022e01783e280fb06c448a407b869217fc375883f1d5211ec3258647081101e609a891907ba0f5c039c01700b501be078849080c71a7c33d82d30d862ff4000806280b70b6400082d2809709fc9604011809601bc03c885300e61b8c008805b153501e6039807b0dc641c2039c04b00e61bdc427407380f601cc4898a9a80e740fc427805b80f620e403c88ab00e6016c417804b01d61924901885f070a1ffc24c84670cfa3fac35582fb014d01ee025933900f222ac039805b105e012c42785df0fb63ee403d82bf1d8e40b407280ed1da600845ad87fe80f7213c03c88ab10a617fc06188410f7a016c41785df0fb61b5c039804b111e01f40728ed30ffe1204398807b027a098c42a87831e5241cc54d407d80f222ac02d882f111e096c42985ff018621047a388431002177c3ed804b21b601ec692882702e23db40f98ed70aba2a6c13f846724de3f2a03dc88f00f222ac039805b105e1cc409e88551a0a1ffc1a493070bb6081203cc04b09aa1914231804a80e7016c417804b099a01be7bb884e80c711ac211405b8096136c82c884f00b6244c54d8f430095016e94e804a80af097436786750c99012e0258fb880a701ec028404b90ae014c4278057115613140258059832e0b0481e404b80ae22ac41c804b00b22a6a029c07310ae133c37180d10d32234c411888f04b6014c41383bb1dea210441f8f470f8627b413c8eef20c60a0c140816f10a601bc1fe849f11563be441c805b00060394226915d23862f4421781c3025a0fc41f983051c31014e42b8073111e133c371869900a6214c3748063107e0fbc4f6882f093e22ac2a8805b10720394275405380e61a7442b888f0cfa133c36580d10d3218340aa807900a60fb4293807d246639742ad855d10aa42cc181808b0f3e1f0c826842f0e6211342dd823f072e4b6420d408b899e229203ec88f04b6133c0b38eef1e8e229203cc60d04b6034434c807902ce3bbc3b88777171e1f1442a8f33086101e634e86991cba156c42a8303171e14aa039c857099e2a6c447848f1e8e2104282406f911e215c41783ef00c6014c429406384b6133c36580d10d321ba44208f470f863814831843110aa3ccc413405390ae20bc40d8839099e1b8c06882bf1d8e223c80780d701ca01f43318cc300c62a6c3f684e30252014c11392d5070237da031c4cf1c7a470c39985a50491016e272849080b33ee412f829910ae114402c85b5105e) (ReplayFast.packedGroup 6 0xfe43b887c109b9010602c88af113a07cc1298041220e023c32b8a7b036a22c443881bb81d606ec8ae42538082227402c88af06be22d48838fa714f622c4075887103764cfa020c1f304a6411c02c88af113a22d40f9887704a63e9c1bf88b1116e0fbc020862284a707cc4378059115e21dc1e981ed10e107ce459889d04a621dc0f9887084a722cc44e8059115e183c1068a7b09ae136445880d7242a21c2106c5f50a4203ac2e98349078238843ec87b10fa2325c9978f13068e186c0de81c30ace1d820f9c6a100b222bc12f81f310de3e647d38a7b1162153c0678cb9116907ce0de81611f3229ea08cccb318aa046467c41af826a06ba0edccbb19fe046462e41d583b6075400c41af895e101a0ccc2cf05e50026004848a831b02c497a805a828345cc2ca402980520b4a036c2bf00d9026e15f8122805b1b4c04d8300801300240168c1881c708fc8f040e197be3bc408d8c2c819b1efc0f987b480a30724028838901fa100a029c25b0126123c2a68e8080a3014c0288493035e038444e887101c613342ae8693092622742fb805911be1b9442080cd116e23cc3a883ef202a22c2071c1af01c221c412d80530d26120445985d311b623640288493113a17dc0eb84cd0dca24a4421884102461f447a3820106fa0efc1e180e303320a0c8a440e38d263b5c13c818d01964522070c053035e19d4070886d01c2014c02881af01c615a42ae8493019a1c9a071c56d0ad21574343867509ca075c26692c310821dac7a387bd0d66038c12d907b1dae024c22d87cf0e96305413840e180a606bc33a80510926120414c81d708c20a2c14287bf01c215742b480e3819a1232070c4cd258621043de88430fa21a1c2e98897112a0df435783c301c61e4c15c800680a701640d7848110d2214433a85d301c221644418285249214c47ee8863045a059c15f805281c301640d7886900a2016424088510ba619d4249883511be072436b88830d1a0a140709331105620a4305901510ba0fbc88f8b8f0b46233c88685e90ebe08b42d6814081c301642ae8569019a233a028c1af00b212042a8805101c20a4441a885111120d2456685d307822174106825310b2220c99888310f621f441bc8e4b00ee08b40fa827b1d5d094e02c85ab102e1ef410fd3311105083602c8851111220d4566885d0aba159483b885881c312040d7855100a2072436b85f701c2219c3fa8d4d10821ef410f855d0aca0ad410687b4843f4cc43df40e1890206bc2a880510d0e17dc0708e9310821ef410f9331041d087e0e486d70aba15a42b288d7111608362f48683076503861e085d30902154402886870bee3a4c981865f108615743e88347045a038424d87270d060af488c90d9063903862fb8481035e154402886871d26210c3d885d30782197c00383750bee1a1c74988411e8e15bc2b6829903ae0ae43c788e50d0a04b472280e123de1cac44b405180b221a444e88b314f617dc1a4849b0ba60f047f1860911621ec43e88f1321fe0d1c03b855d045a048c88c916b04420144479821f20a906be2a8829903ae01640d7800705761e4438f888d0c46205434385f709021ee42e9853f102209541a48d4d018212fc7cf8643107e2a0c3d792b0835f016440a85f709021ee431181c90926204412a83490ce219cc1068fe3095e17a4066881307f6118c80a841b04a614e40d781f684ab016440a85f7110221fc40884810532075c40e84cd1ca2210c3e882fb09ca095437d886b23fe43ac8718d4305120a1c7744255899a17dc72888410f7a3d1c42187d10d0e0d242e982db0c9e0fbc04980cd0aba0954390828708d1033634190d901990bee40a8811099a17dc440887f000e14fc44688f1057643fc958908d0f1e15bc09680e0841b08342e980590902190c31f86750ce6204440a853f0692207416dc5f70bd21334728883f1d52120c07290db019a157416d8928841b120410686750f71083624087b9041a120414287be841b0834240831510d621b4511855d05f50c5610682550aba120415a82fb8d060bec15e90d90a6a160a17dc5e9041a12040e486d704c61fd43dc87bf050a09542b281410f690b6e116857f223109562fb84cd1aa5083602c848110a105fe0bf80a78bda029c81f800105b5029e850867d096a029c23882fb07d105fe31386fb0c4e188c33984b50902147c2b485d1041a09540a685330fe23874823913f131e24dc0bf8359160e0d1493342558c46189c33984b5011217bc106858d0c4615a42e8814d0a661e7c40b8e77160e00f42cd85f30bf208b421c928524b624c2106c569011207d49408c71045a0c520bfc5f904a902d616582a9016a26c42dc82bf093e490205ac32d00020b2c20c89b10b72001c1cf80b5205205fc94290b90419106615482951e0a26c47478f230831105e33a88a2867f105c25c432d82ee05ac00b82cb092e1974251832d000e06841dd839f02aa16e4106c2bf0586087c3e6800d11d6027419f820c89470b2c4d84497859626c4720816b02ee005c0aa839f23120b2c8a782a90596128a1b3c89320f6230a110d05b03ea4abc110432d835a026a0ffc8890323130441a404b809641ea0b4c7d10c3e0cb43ae820b0eaa06dc0f487fb260206440b480a107ea2c4469187e505120d9c0ff40698d3a15740344495a226083a23dc84d045e)))) (q (q (q (ReplayFast.packedGroup 6 0xac00885f70f72096c0308e5110823d1c02d827f052a41ec222889a80c300ac00d8867026a12ec24f84a10fea132444d402b80361efc3d686e311662444028803b0f4a1fe42ff8061227e0ddc117806b108621043ae87d11e8e1ef4980861f0f7215bc2b6825b0cea024c01540618dc6244401d87f90bfe006c43384930fea01443d288b3026a1efc349802f00b61ee413f84cd1d7621047a3848f019a4dec44d828d02ce1c2c149855d0135006e3df86e3003622cc488805100761fe42ff8eb910861d7440087d100c21ee43df8eb910821ef47a386930cea03349988e4d050a06742ae889b24a24dea030c3770f4a22cc27287f90a9608bc3fd87b50c3e02ac0b383bd000202f41928eaf08ea107a00dc4e50f7e1a4c008806d1d2a1fd43dc884104b63d1c33e801b00c200ec3fc80b70d7e1a7434f87b520c6226a05bc7f90dae1efc33e86931d2a210c40088410d9615747b687b50d3a15d4385875107da0fbc276889b00e7098c69240618f7e1ee43498e95107e27b412d87b721f61e943db867d13da3aa43fa84bf09ca1efc474881b070a41a41fc8113113612641f6823f0d3e3fac06a8b23247e0b8c19885e9104a0e741d6905b016e1152008c06110ce00443dc4061895e04da008c7bf0d26139403687f5097e018400882bf0ff23aec007884100b63d1c13f937b02ce05c410487b480c319f40f8802f0f6e018444d869f15aa119c16083fb1e8a1574385814925721e92036c06d005e1ee40398097831e079421d40738e1600bc43387bf00e603640e787b50bf6025a039c02f017e0c840c481ad042601ca05fc17702d6005c363805b016703ec02e409ba09a1fc470e8e50812f03642ae81cf0f6a030c421881f100241347b687a504861fe2036c06d012e10043da409780da1a7c04b867b0e16157c26d8cb71ea5025e036869f00361afc2ae872d0606136c88d406d8dc619f422f801b889a11c4233805d0035018632a87b68037219c44d9145108a1cdc41f89ed10823d1c26186e30f7222b43d685f70f7e096c03687b5012e1fd42a887b70922006c83d80d1207203941f883f305020a0c5908121024e05bc7248305025a018470c40978f7e219c8a288410f862d7a036c7bf11361ee4365806d0fea0fbc2588e0506061564385406d8d3a1efc433889b09861ee437185510f6e101487d87a500ce124416b80d1048a0b1c0be8b2080d71a4c36d40558bb63982027c1a107c100ee15f8008801f03dc007813505ca002400080ab009e00ec02880d5020a040c0998b970c22095c02780d50012003c01d8051000202ac0818b970d2a0b2c04d880f050a33f46df811b1969013e09a800901ee436c06a800f0076014400081631d4e057402a804f01c20dfc1a1404f801203dc86d803b00a23a9c0008096806f131c0c8400f81ee003c0828036801f002400082bf009e02ac09a90db00760144035806d020a025c0ae8055068608ac007822f0c21025e21d818f02c501b601d8051009e436c1bf816280d7436c753404f8012436c01d80510596000415f8059009e3f9c09a85510eb204140358d0502ae0812035c00700d618444078dbd04d23602035c1031439013e004800100b2013c03580d907ce129401b406b809e035c02e8009059600ec02880010156001c04d84df03ba1a54035826912062adc06886ad19bd01ae8658dc107460ed2027c009059604c402790db00020afc0c9806b0ca6198c352843d1e1e0abc0c38b4303660ce400c406b8012064c02782cb21b6000415f813120ee061c0d98019061e3f42027c0090596436c01d8001057e14247d18437009e06cc6548186809f0024165800108ca108a01dc00901ee436c165803b074a0abc0e48a730d8e017436b869f19ae058c000846b057e108c0d990770f9100ee08280f7007604c400482cb026a01647a1805d009e0dec036404f8bca035c19d403b81ee00ec719800901ee0b2c12c800901ee436c165805d06f60abc0e48ea7057e00ec07992dd0b8204d406b8037090e3f9c00080ab00d615f4027406b845e07346f0404f8aba01644318131020e129c5cb8313106e23ea01dc0090596016409a8f7d09c5002608e82d7008640b4027803b00b20ab407880210012138c07a869f01aa04ba004c009205a00bc01d80e305de02cc8f087ab085616dc01d806b201e03743368201205a013c354804300b203b429280d7017e330c6c78d77027605cc04b859c81db00ec078804300b203b4271404f8be2013a08ec0f70075013e01d80f705ad010e979813500860144125824d009e068c1a74043807603f401d804323c204d406a902d027220b439483af03c60cdc08e880e8087010c979411d905a3164134851a80770474257811d01aa304476381350075047602c8ec7055a0aac06e86630cda095496e80d50d6e09ec132811d09c509ee08282559d8e095434b82ad0562035428783ad067d095608591770f01091e33982a483330b4c017819905ad04e62c287ab05a1002606a8008808702f402d8ec7048e03fc15180432051025e00b82e9012d03b68168ec701da403c3318139004107fe47281fe84a71864055422b99ca03620d1c0012042196c331822b0d7d045621f8a39022a068a0fcc0d701fe041431841f38b9a313a0bfc17f101d06d60e781f905b1023e26580eb07de1a2c12f853b01a2) (ReplayFast.packedGroup 6 0x4de017820480e3011400a905900b204dc03882d50d520e6c16e88910f362044230868e80e3157409b801500b200bc82c8899118622440f688bf05863eac1c083a300e104de00a86a10de60b3403880d18d420054369839d073238a4780814507c501c600a805920b2109444c88c310224b443cd4045802a00bc02c8045011e0344008880b0fba3c2c09b80710d2a43ec40e4137802a00bc02c8045058604da068c0150409011625e84510d16005446280d1008a03d6102801080e300540cf821700e9010645d822f101d00560039059002a3ddc02086e300b2012c03888a910fa03d443d407180b219e425980711d790106371805900963ddc47080150272229c451889907de029c31380410d82114434584d104ce379209cc13911261b8c02c804b014e189c25a80410e4e07f4228868b072504e637180590096411c07580f5102622e412e8eff0f12207c05380410c4e12d4370923903f903d637180590096411c07a8041026f023c44381e7103903d6371805901b7029c02540af82560d82031c2950d46018c5ce40159eee005204ac1b9037a1e7200ac05902ea025400a800d08a2035c057401580b205d410e80d1207e000472c869b012a050c055867d08ba035c06d86bf052a02bc28b801519360e8c1a09217003213d462780bb160a2f5c24481811a523894653409580b20252057c05902ea050c96f821c812b0c6447a407f878203d2037c0d7012a033c037805d101a000403f84af016a146204ac0cf00de005c02e814308de19f423886b90d7a0a5406b89b11e4630f4210407f802e050c7fa874f084101be06b80170286138c283850300ba11b40678095026e303c0378001015e06c403f413788da02542c990b100fd0256858813880df104c09b4017893e017400b851300b5005e0a1849f0daa053433e83fd08e201bc0ae84d3019e1ae400b84ed012a184c8c9415d893e050c037815d058e0b4a0aec143093e053433e80d708e201bc02e86b9058e057461e8f2e82bb0a5402e8f2f1e46281a0a6c49f00ba453c02d41499842057a09dc13b05420524205836d179d05260868a4e826f0e3c09b413b9a722f741b68d3a82732b8c173833704a504de5ff80108267228c9018810825f1c9c90186c0824f096c4208f470dc611dc2578f430dbe1d643b3411d892a1e3208dc4131a91044e273837d09e613a484940f5896a0042079c1cb038e172c341853d05f20c2c89a843310b2157418186890a91038e164801081c321a442e888908a22054441848f247a3a02025c0e10022032c025885b26ae20d4071886910be08343eb88590f7a41dc2ae821f1029038e008804b10b6032c07193570d3e20d41068859062e035459140ed847e0882071c01101960f04272804b10b61134071812901da20d414885010fd23aa442f40ed8166038e07084670196139400883c1009621a4003805b11d64bd485882970666380c5b48569119d018e34f867b00c61afc2c3801681c3012c065885d09ca1764441885b0d32097c008881501c2113422f88350522217c29d850d0fae09ac3b940e18096205406584e50bb2217444180d110b61a6400883c1119a23542e980e10eea1dc43bb87d11d5227b438387c510be43ec27f842f106a04b4095849101ca457473e85a7068e186c0cd8323229103860258815019613942ec885d1106034442d869904be09e40708835052214ec135850c81c3012c42e888301a21a6442d825f04f209fc06584e507fa000c067c05d00b5032e025885b111202fc2d385a50bea216424f88351106405442e80eb0df23c5c8ae40bf8096222405f830d0096216c441825f111202fc24f883501d60044434868d102a0a14067827904ee032406580e301c2218c966901510b1038e40a867511060a1412f884d013a09bc99f40e18402059c4418869102a0a143468889026a12bc2e981d703f6233c12390a511a2442c1758831029a062c3b2920d0a1642e423c40cf902a03ac3b8877913da20cc73e933f214a038443140bf8096216c008885d110602fc07187710ef227b441980cf10d2205485290fb01c3233c0fd884c819f04d440a90fb109a016c14a80ed02ce033c07040ed84820ffc1a740e390b6220c12f907b04fe04d402d40bf817e216a070c49f1069037624f8164819b3fbc64b40bf90ba174c431849f05fa20d2048c8b9101622fa025d05906323ddc0a1804b1152230c44988e7017e035c066845108a6113c020869b0cfa396481f80db0b720e8c1ce869b118e232472c903f00021afc45f80ab18460f740488231045e0d8460040cd8286334a05fc8a900220f0446188e701ae3342025c3191eee012c26584c110f5012e18c8f770022012c43d88c1114e097c05f8f77009622e4453831910f600441618f15041a2182025c3190022174c02588c5041e202c56687d90fba21c4785903f0e2a0332025c01106323ddc1a4814301ba21f44058acd0fae01047a3869b1146096c02540dd8d320344047853b00821c5c37c40cd8586221a05fc1bd02c100463df80cd113602fc3fa801120b2214205fc01110a201643db80bf10ce06ec04781bd116639643fc40cd80223ddc42840bf8022214418c81ae816f055406c409b83420f22036d0a508e5018633e802b8d3e1a0200dc02f03420d6c10b840d0776005c19083aa80231efc00d8867026a)) (q (ReplayFast.packedGroup 6 0x166054801100ce005424d80c900b2023408e814107f619f4233869f16021d3435f830302f2224202cc067093238dc00e801b00b1019e24f8081026a0324054801101fa49040768095075e0dbc2d483d700ce0b5a040c13501921264085815f03f60a3c04084d5202a18b40a44081819204d424c810b015210a4037808082bf025433f414982ae23cc31040818102021409a805b275a0e9c1eb83a302920e842cb8e6925fa0252079c49f113102a604484810152472c823809505a502a62408089093203cc05e810b0c4e154c41d80a881e717bc0448499206e19bc17b8ac680cb19f40324005800a03ca070c00501c1037600280dc82bb00140ff4037800a00da0acc00508f50546002834c800700140014025800a00920a6c0050a85034e00280d2813b001404e4145800a05920a1c0050eb10506002890e8277001448640ef800a03ba09cc00513e504760028290823300144754117800a237a068c005119d02c600286a6812b0014163408d800a138a045c005110501ce002886880e30014431406b800a2172031c00510b5017e0028858809f0014426402d800a20d2015c0051029008e0948109082211f200ac005002a21f401d8865041e2224027802b0046133475d88431082207c4008f47005a29ec02892070f1a222c446904d033a096c142848f0aba3b5c928887a805b0014444801510fa00ec432820f0056133475d88411e8e20fc0078693009e00b446f8023111a016c12d8b8f04fe0fbc76b887b02e20864445404f802a21f4002803b005a008c444820f10ca07fc2fb8e511086210440091fd1116017c3c6804f00a1017e002820f004600ec43288890bee00b40ff8e51108620048fe888b0eba0024000800f045e1fec9808167011a3abc3ac80d70669013e002869d1112083c349803b0dae00ac01688df004622343a883ed07de19f4276807310f50076002801c805700b4454401d80de03ba00ac02d11520014444820f018e29ec00a80a7002219f4011852d003a03ac40d8a1f1e8221ec24c802a802b083c0638a7b111a19f414c802d004614b43c688f5107a1a7c00a402d841e013c02f81b9005a0a6444688f504ba008c33b8df10f0e39fa02fc78d005b017c00d802c80bf4d5c00bc005002d016600284a501de065c017855107be0714163914f05a1013e2a8887c8093085400c404584b60a14843402391ae0014022802314f6240401d805110ca1e341178009000202aa011c0051112083c34980450bee008c3c685d5009200ec74a8865108601ac11781b70eba1574103926b02ce34f44454049800a222443e88f50239008e002802304fe17a4446820f04b6222434980451d2a21047a3827720f6059c43d8eaf111605c44328f8d048205640314023904a17a4024887d0046411c0e2823f1f1a416c0088159010a02042d980051112083c34980451d2a20fc754867b115207fc0758f410436126408b4023800a21f4444820f0d26011474a883f13da223412d886520d2008c4544049801e016a00bc01708bd01160028045081200ec1784045800a22241078693008a22a40c788650bfe01241a285cb0b7e0f2453d890100a21e340ff81b70dd20d4c0188843107e00440728ea90bb616f4241404980920684002818f079214441784049800a063c0d083c914f6240436b84f103a6074402f4045813600b60028a7b0aa22402011c35d000a22248d2801d1ab10056454820f111a237446b887b002a1a4c28f867707de0a6c9a18878803b001425d8fbb03fd005643d84bb1f7623ba002c015035e001400e80b114f5007600a81af000a4164454801d00b221f4047820e803b001400a81af1eee21ea002c01520b20114002801d004600b40cb81950022012404a804f04be05847bb8892809f3ddc460404980b201147bb88a680530a1402440238052001400a8059005e011482c8f77040a035c00880470046224a023c49b1125008e260842d1182008c3ee8f0b117239f445340299eee04c40028015005e00a437981d501a20362014c015008a00a40cb805902ea001a014c015008a001402c802f033e416409f855d112622e445388c10752218200ec015005e0074045818f02ee0f1c21d401d802a00bc82c844701ae08ec3308653000a0164023801d1fee0fac02780291e5d013e89682d6803b0054223802f0796081411d80470022035c3308653000a01c48bb83a3009e036400e8227005204ea038c015088e1122014c0291e1d013e00a844701ae001496e8c0e800b005402c802f0162416436982cd05863e9c7d586530cc21a841c083a3000a035c04580d9137e06940c1804f22be34a419e8f0f181d0126346817126f5011609c8011002a067c024818f083a016482c86d3008a110c2e2818d044a035c0f94045802a02c402c804520b221c444e88af0a9e22d2024c0150092065c0588059008a00340034049802a06bc0229059016204e41c8841d005e067c0a8813f0682011c72082cd073a0e8c068918d0b2a05040d580d7008a005405886230756041407b804903b609a408c4047802a00bc0cf813f02a20d0405886a1231a011c37782d2808f0054017819f027e05441a080b1035e1a840a083cb005a08f40fc8046808b01c40228015033e416401781430aba04fc0c787268287114434586a911862044230848f0cea48f435a4139802a) (ReplayFast.packedGroup 6 0x139405180be8047004c03885f9001a13940118051214202fa011c013007e00b40388073009e022c970805f006a1dd40b68073004601aa01ac01300e6022c970805f0d1a1d743e887fb172a059c2ae816d0c1601ac0a8855707de0c0c21887c70ef2008e247802a8027003401a8023115e010c2258013107e21bc4f6804501d613ac3114043899a0112009c043006a008c45788db11b20034272844b107e3aa44f6862304ba00fc44e80eb103219540fd8b5d07f2070c0e088b107ee004c23187bb08b2405426a88f302ae3822022c49f1139010e01a8023115e17dc45a81b9007e22740758e4910e100fe24f800c8047003401a803f0046127c89f883f13da3aa442080c709ca00940a088dd112e225402b9069015a04ec0fd848c804700fc01180c70d2900fe0068035007e4b0c42087bd1e8e228c462848f26621c64453403f899a03ca011c00d006a00fc89f88411e8e17dc01180430d22229c24788c48087003401a803f114606e489f883f13da210c2ea85f7093e010402181328047003401a803f227e20fc4f688430baa17dc24f80410046228c09981b9008703345b880111d861bea011c00d0baa1a1c01a80230bee19d434884d510821ef442187d1026a1052020c8110d22226201fc4cd093e226495a8810806b008c01d826100a20d7c89f884310821f447a38035118622fc3cd92e1172a22442ae90771126123c408403580a200ec1af800d0086000414c8023007e0044266913f10821ef47a388430fa21d7434384e5008212743ef87e30fc21f2c3c987a7008a00d445d8887027a3a04247825b090a4cc2022c695101e0ae433a8044806b17541179301172a00d405092728083133489f883f1d5221043de8687026a22140728d1b08fe0fb4321859f1db20bd4020869500da203a020d13f10821ef442187d10eba1d5434385f7026a13940f4822f172a00d4693820b0ade0fd201fc4cd00a200ec1af913f10861a1c00680230bee04d42e98349007e01044028884807f190433a813d007e325a020c05100760d7c89f88410ed6003402184e500a6011c13f81df000e08bc02081dd110e019e12d827080a744fc42087bd1e8e210c3e8879d0d2a212c424880f01322d04740848f04b615bc2b68066808f174c028803b06be44fc42087bd10861f44343804712520e345ca8041050a221a023c05100760d7c89f88410f7a3d1c00684e50ade15b4023822f008208d443a887300a6221a033c0930a99011e028803b06be15bc2e9913f10821ef4343800d0086000409a84e5006a011c4438897112a388c1fa8b10808f014401d835f0aca44fc42087bd1e8e210c343800d008600042fb86cb026a13940b488bb117a123c80a88b8804712bc006c023020a0032011c06701be008c006801500ce0e8c03f804680cf03fc006404781aa426a006c02300ce136c0238353001a01440449169015218cc1d08bbf095900360338047001a00ec007800906fe016c13f81df0246056401d811110d638ea006c02300ce136c023801500fa020405c800d00c601cc01580d1009e00b407584e0801b0034364809d0c7a480c41f89ed010e227204ec8af0ce61c64089812e801b1b2416e800d02321dfc339883f13da021c38c81130d81021e14e847321f61bea040c4db002a113400382dd001a04643bf868710821ef404e8719082e1aba03ec02300ce136c20e804706ca12ec00a807d086a37bc003918705ba003408c8de70faa0e1417f86c080fb008c03384db008e005405c800705ba003408c83850efe19cc2fb87190d821db45a48842808f011c033c06f010203ba023c07d002a00441e08023008e37fc1d1810300cd01f600a80110782174c01184bb00fa04a409880bd0156021c20e80fb008e045c6ff8bbb181613f41ce83a306260cac05287eb1bde31cc7088de70336185c1b483070fca1ea410181d920e9021e03e8081804602341ae854080fb008c03e801d008f12ec26d804680fb005400883c11bfe008c1d1806781aa2c12023c011002a126c08e836b2586210c3e890ff1d4600de2ae90771121008e00a8023006e30340338e0f008e00441e083711c0237a419583c5026203544d84047808e019c01180f7002a352461582c507aa016c15180d5016a0b5a023c067006e008c023807d0e360dfc0ab83d31c2501f67078c0d002a00441e083711c0237a408d81310655011e01b80672336383c00a806f1c163524007807d00220dac228804680fb0054054800702ea11440064067820a03fc06a82a8806f3eec0ae4023802a008c26084c700ce01f40808037055238cc06b407d803a38dc01640678046041c07c919b02b9008e081801500ce00441e08e0101760ccc03b8d5f00463522033c0150206357c095812d00b6019c1d883871a91019e0448087178a005403e806718562f7c1c582110651019e043807d1c260d9411b83cf1bd200640d485c3023d0166054801100ce005424d80c900b204c405e80f7020640dc0fa91a50282230c47383fb08ce2c0435d919d12110166054801100ce005424d80c900b20204069808d02820e7459540d381a603f475840d3893202a40338011002a126c02c80810192042c1d180ed012a0ebc1b883cd26ae034a040cfbb0192020202cc0a90022019c00a849b0192126402c83e50826045407e919b010305044618f0511cd))) (q (q (ReplayFast.packedGroup 6 0x1fdc02f81190076414c0384009801601ac045802b04b603440278073050a1a34006816704ee1dd440f800920990036000802b011601cc142800d023200ec038825b166e017c0ce868d009e41542ae904d103e20c46a8400d8002022c039868d00560a1412d804f15961fdc3b4855d0ac21dbc02f829302ce09da005c14d01a20034005802d0aa20462006c0d1029a002c016802b009e19dc045825b0aa237c4031878723ed002e0458699005619dc12d851f08ee1b341f7911f0ca22e3c3b487790f82123c039867d04e600040458699083a00ac12d8119007601c40a284b70622017a004c55d0ac241dc02f4001801600240168551001600240168001009600e400b4009801600ac0068009009e036c005802b003a00240278677000201ac28f801f0902022c00a801104b61d0a004c00b000201ac1f786cd003a19dc28f800d029e0024031803b011601c470287ef223e1d6c02f87f10ff641340b3806880130074005800100d60fbc33b851f00120e540454009856606e412e8f0880030074005800d0cfa008c00080630056097405384b508ce013c08c8feb05d60c22000c0230016007400686d70076022c038800900021b440278159036e2cf4009805e8047008c00e800b006a012c00686d70f06098c233803b00e2022c33e869f0a5a018400480010d7e15747f380d50212336c84b81f50286013c0ac827d00bd00d600592ad253a012a00ec00b003a012c1bf80d0803b002c068800b007600340048001003a0564055401d904a446454780850031004e305817b0f05002e0058013078200d40084013807a0074009879b0baa002c31e88430fa2131c2fb861f045e22fc01d8040806b00f400e80130f3600dc005806f098e17dc25a8041001e00fa009c037006a004404485ef0152004c1de84b52175004e037800b09ca17dc3428129002500d60eb8037003a00f444988c9118e01bc005863d108a1cdc38388411e8e210c3e88035098e17dc00683c121fe0d1c021855d065e066c229867d10221b14461869d04b63bbc4738891013e418c092812d2291010e27284ff09f604a424c80ee807b00dc01e403f89ca03ba01bc03f253a00fc01a800b0c7a210c3e8801d001a00dc3cd8481008500de01f803b003a22fc461800b0c7a210c3e8875d172a49ac01b403f803a0114956803f0ba2175439386270f3500fe02292ad001618f442187d1003a17dc02383bd00a61874116803f00ae1e6c04485ef0ec64a1a02bc5f70016011495684c7003a010201fc5f7001618f44218053008e01149568365007e107400e90771122148439680570f3606e499782df23521e8c1a888c301ce392202bd047117e3ecc4614053808a4ab401a801d001a157483b88910abe0ee43934047801600d4263800d049e0d52022c00d006a002c31e88430fa2010e008824f21fd00fe00e9357113100d613f800b003a18f44208f47006a107401f881106ce096c461403f806a107401ec00b09ca005a01ac03d006a002c263801d0bee1e6c020803b001222fc000831e806b00f4005863d10861f442fb804500220d1c116803501f600fc02140358016131c2fb88130f321a441178034808b002c27292ad002d00f600e803d118623049568044807b002c31e88411e8e003413f801d0d2600f41ab9047204622fc408889326f6059c0b88eaf112100f6349800b0c7a21047a388430fa2003414a827f003a00441e090ff0aba0114408889326f61a7c83b8167112200f40b88727117e19ec12084ef0d7d0116005863d10861f442fb8011068e08b41e088450e0e131c021803f0252003c07d82cb09fa0164737403f81aa0b5c05a800b09ca00fa021c00b00220f0426384e51c0200fe26d801680730d2c006401d80720074005863d107e27b442187d1103e177c3d987db099a17dc365803f0d26010c450889f008a011c00885d306920f041118ecb1da643fc06083790d0a391419381bf01d2066c0ec80ae808f228c00684670cfa02e425a80a70d823fac37a876c808b228c1fd800d08ce19f424c849b1fd6004406a837f05d61d343608d131425010e00e800b0c7a20fc4f6803f00720fec00684670cfa210c40f85df0fb60e1442f933f093200440bf8feb015202e406a82eb08e61d346898766807f177c3ed88c5070a217c14f80110152087201cc00b0c7a20fc4f685df0e6e1f6c26685f7007203ac1c2885f007e004409480a902420734348933f103900e600e8039118900fe2728043070900e600e800b0c7a210436588a711460fbc74d8e0500220dfc360400b801a005409a800a803b0034007801d002a002e005801f801a01bc03c401d8012003c01d86d7001a139400f8349002212d400e84670f0604e401f8038803f18f442187d10012003c01d86d7001a19f400f869f08ce1e0c35f813904c6157487f8011096a019401fc0830215007e01f85df0f6618f442184e50012000400784770bee1b2c046801d16ca126425a8fe300221e642e983c106f201dc00f403f89ca003c01d85f7022200fc021c499003900fe1c28fe3006b229c01d88b880470c340064013896a03ba006c00d09ca004c011803b0196411c027806300e6022c015811921f630943c380d10d06179c1364023802601cc006807100460374045803500a2013c0b692e100bd00d600680130046037403885f9026a) (ReplayFast.packedGroup 5 0x3ac40da80e51006320c8ae400d8aa20094001c5510005002e00284c701863bd446540038002002c00a8005098e00bc001800d118a43ec7858667108e123477a828d119500360028015098e1a4c00688410dd100360008005002a131c017800d107e27b487d809700021f0c7a3879f04b61b04826855d002e2b544538eef02ce004c1048a128027157413f86c7089a001434982750a8e10bc009401784b641ec009cad5114d00360008f470ed6096c0028693002a131c0eb80c31dea17cc1e4800d04ee059c104814b14920d8a006c001002a001406185f30792131c77a876b04b609fc00693530002103c1b1400d8002075c0a5805b01660922005c003000200bc0eb80ab00160134078800f21b6001c02d81dd03c216146778d1d17d6043c8518c468017005400284c70012210441f8f4713da43ec45788c5091e4d5c4534003801a004c00080050d2a1a4c017800300161d9a009c0010036003600688b5000a1a5406385510ed9003600086d5032e01440068001002a0014263802f012a37740cc83da801b00041cb400b800206d47dd400380021a5412d8015000a131c36585211dea21047a381a1079223b441083ed0016073413c827f019e000a005c0051dea21047a3825b0dbd002600287f3000a420443840058002002404d80010032017c03980090026002c2a8802d01c600ec0388017000a013c04585db06920034015400b80c6002c03580730116023c070849f00590066000802f051a0022005c0010012063c341800b05fe12d46d083d907064932006c5210bfa00a43bc85ae80170004004800b056e017a005c0010012063c005855d001a3eda005c00b002f001402781b7037201c401d806280170004008801700260014027800901160c6c9ab8015005a00642fe800a80330004004831b002a001402785db0a42022c40487fd1eda002a00bc34926ae00b2009c6cf022e1544031400d80020014027800905fe00442ed82eb005e063c04581a106364d5c0a38015022e00b408e83bd06920dcc3d987a1001701c401d854f00c500160008009000a063c01781f70882056c0244005800200242e485c10392072c0e38683000a00cc00583c901623d74010400b800200140358009031e071c0e286831bfa189c008823303d60c2c03982a7005e10a41db839d073e00547dd870100590016000808b038a01c4004802b058201cc33a828500090026000800900160034098800f012a068403a400d80160024000802f05ae006c0288094801700040048197034e41147c68153081a02140d580188013002c035800920860024005806b01a22b54000808b0056096c027855d039e)) (q (ReplayFast.packedGroup 4 0x217c1f688a70d3e119c10c8ad5142615743a940098002001c33e800302ba001440888c30026226400b840900361c9c16e879b107a1c0c34e8890800f000c0ae800500122274408801d117e4204420883f0ed627b40038899003213aa003c001005e227405588110cea0144003846111861e6c0ee8066803b0024001803b0281006644e8005210221047a381410002039401780ab10222274007805121b6001c461805b0f3616140ee872b021a3472004c001002a000c0ae800d0022002400e805b000a177c3ed8ed301ca1ecc01780ab000e007c02890db13461614644802721720bb400c85b10061006600080d9027e0ef400c401f8002000c0ae8015001a0044004801d005e025416b401d800200142ef87db10be1c1c24d8129001e196427e807b077a1db40d082508013000400285df0fb63b4c42f8ecb0c8e190c3d9802f040200ec45188a1113e22bc0558007001208e442087bd003a0a14462401d800200bc0558201071a1acc2ae845703de109c00cc5cf1e25005e0008899000a230c3498095117e0b842ff86e91122210c42081711415004e000800511861a4c01d800f117e016c374827f10823d1c9bd816702e20824448400d800204da001d357000215440178003000a00540068813103a006c45184c3101e06e400080051f76) (ReplayFast.packedGroup 3 0x40018005005e02da002c0030002055448c81352162016a001c001005e03d400a8009000a00342ef87db000e000c0ae849b1da60394005846701aa023402e84110451002e00080050bbe1f6c76980e51d96193c42f8e9b093619f41e888e3001621047a38011001e221402d827f0002001474d85df0fb63b2c327867d07a2238c00588411e8e0614325864707da0d2436580d50026200c46588bd10c2006c02a81268027001400988c119d20242009c69f018a2b52008c005114e231436f8a12801b00040048007000a005401d85df0fb600340088ecb1d36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28786 : (runProg 6 (evenMask 217) (s28786,get4 s28786 0) p28786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h62 h64 h74 h78 h91 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s28786 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3789,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R Z5557 u62 62),Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2833 117),(R (R Z7841 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4307 u62 62) u90 90),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1396,(R Z5855 u62 62),Z1396,Z1396⟩,⟨Z2320,Z7182,Z2320,Z2320⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u78 Z687 78),(R (R Z5073 u90 90) u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1761 u66 66),Z6246,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2480 u64 64),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3321⟩,⟨⟨Z966,(R (R Z5319 u90 90) u91 91),Z966,Z966⟩,⟨Z1962,(R Z6550 u94 94),Z1962,Z1962⟩,⟨Z2703,(R (R Z7563 u64 64) u128 128),Z2703,Z2703⟩,Z3586⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3837,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1176,(R Z5678 u62 62),Z1176,Z1176⟩,⟨Z2194,Z6915,Z2194,Z2194⟩,(R Z2884 u64 64)⟩,⟨⟨(R u4 Z341 4),(R Z4415 u62 62),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1472,Z5954,Z1472,Z1472⟩,⟨(R u78 Z2378 78),(R (R Z7214 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z5183,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u4 Z1827 4),Z6334,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7422 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3378⟩,⟨⟨(R u68 Z1002 68),(R (R Z5401 u62 62) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2011 103),(R (R Z6650 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2725 53),(R Z7649 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3883,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1211,(R Z5707 u62 62),Z1211,Z1211⟩,⟨Z2236,Z6944,Z2236,Z2236⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z379 68),Z4632,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1583 96),Z6034,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2405 15),(R Z7259 u31 31),(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u65 Z843 65),(R (R Z5220 u62 62) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z6402,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2610,Z7462,Z2610,Z2610⟩,Z3472⟩,⟨⟨(R u53 Z1041 53),(R Z5424 u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2044,Z6702,Z2044,Z2044⟩,⟨(R u117 Z2745 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4200,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u57 Z1253 57),Z5822,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2268 u42 42),(R Z7001 u31 31),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z564 4),(R Z4704 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u1 Z1677 1),Z6170,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u103 Z2444 103),Z7296,(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5294,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u117 Z1914 117),Z6474,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,(R (R Z7488 u64 64) u128 128),Z2668,Z2668⟩,Z3546⟩,⟨⟨Z1090,(R Z5485 u91 91),Z1090,Z1090⟩,⟨Z2068,Z6787,Z2068,Z2068⟩,⟨(R u117 Z2782 117),Z7805,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1153 u31 31),(R Z5570 u62 62),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6878,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u117 Z2843 117),Z7846,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4324 u91 91),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1404,(R Z5860 u62 62),Z1404,Z1404⟩,⟨Z2325,(R (R Z7187 u64 64) u128 128),Z2325,Z2325⟩,(R u57 Z3001 57)⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z5108,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R Z1788 u39 39),Z6270,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2487,(R (R (R Z7369 u31 31) u64 64) u128 128),Z2487,Z2487⟩,Z3339⟩,⟨⟨Z970,(R Z5333 u90 90),Z970,Z970⟩,⟨Z1966,(R (R (R Z6566 u64 64) u94 94) u128 128),Z1966,Z1966⟩,⟨Z2707,(R (R Z7587 u64 64) u128 128),Z2707,Z2707⟩,Z3594⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z1180,Z5687,Z1180,Z1180⟩,⟨Z2210,(R Z6923 u31 31),Z2210,Z2210⟩,Z2895⟩,⟨⟨(R u4 Z351 4),Z4504,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1495 u94 94),Z5974,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2384 78),(R Z7229 u31 31),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3052⟩,⟨⟨Z758,Z5189,Z758,Z758⟩,⟨(R u4 Z1834 4),(R (R Z6348 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7431,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3385⟩,⟨⟨(R u68 Z1010 68),(R (R Z5406 u62 62) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2018 103),Z6662,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2731 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4144,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1217 96),Z5796,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2240,Z6968,Z2240,Z2240⟩,(R u57 Z2922 57)⟩,⟨⟨Z493,(R Z4643 u62 62),Z493,Z493⟩,⟨(R u96 Z1637 96),Z6050,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2413,Z7268,Z2413,Z2413⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z854 65),Z5231,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),Z6422,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2634,Z7474,Z2634,Z2634⟩,Z3493⟩,⟨⟨(R u117 Z1058 117),(R (R Z5429 u62 62) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2053 u39 39),(R (R Z6712 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2750 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4228,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1299,(R Z5835 u62 62),Z1299,Z1299⟩,⟨Z2274,(R (R Z7015 u64 64) u128 128),Z2274,Z2274⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z614 15),(R Z4716 u62 62),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1706,Z6186,Z1706,Z1706⟩,⟨Z2456,Z7304,Z2456,Z2456⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z922,Z5300,Z922,Z922⟩,⟨Z1931,Z6486,Z1931,Z1931⟩,⟨Z2677,Z7509,Z2677,Z2677⟩,Z3563⟩,⟨⟨Z1099,(R Z5496 u91 91),Z1099,Z1099⟩,⟨Z2076,Z6803,Z2076,Z2076⟩,⟨(R u117 Z2786 117),(R (R Z7816 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,(R Z5575 u62 62),Z1158,Z1158⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6901,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 Z2847 117),(R (R Z7851 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4356 u91 91),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R Z1419 u32 32),(R Z5864 u62 62),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2344,(R Z7193 u31 31),Z2344,Z2344⟩,(R u57 Z3011 57)⟩,⟨⟨(R u15 Z709 15),(R Z5136 u62 62),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u103 Z1797 103),Z6301,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2498,(R (R Z7394 u64 64) u128 128),Z2498,Z2498⟩,Z3353⟩,⟨⟨(R u4 Z980 4),(R Z5356 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,(R (R (R Z6600 u31 31) u64 64) u128 128),Z1973,Z1973⟩,⟨Z2714,(R (R (R Z7604 u31 31) u64 64) u128 128),Z2714,Z2714⟩,Z3602⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3862,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1189,Z5694,Z1189,Z1189⟩,⟨Z2215,(R (R Z6931 u64 64) u128 128),Z2215,Z2215⟩,Z2904⟩,⟨⟨(R u68 Z365 68),Z4592,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1499,(R Z5990 u94 94),Z1499,Z1499⟩,⟨Z2388,Z7243,Z2388,Z2388⟩,(R Z3074 u64 64)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5203 u90 90),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1848 68),(R Z6362 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2581,(R (R Z7443 u64 64) u128 128),Z2581,Z2581⟩,Z3427⟩,⟨⟨(R u68 Z1016 68),(R Z5411 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2024 103),Z6678,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2737 117),(R Z7695 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4176,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1224,Z5802,Z1224,Z1224⟩,⟨Z2248,(R (R Z6981 u64 64) u128 128),Z2248,Z2248⟩,(R u57 Z2929 57)⟩,⟨⟨(R u15 Z512 15),Z4660,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6074,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2428,(R (R Z7282 u64 64) u128 128),Z2428,Z2428⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z885,(R Z5256 u62 62),Z885,Z885⟩,⟨(R Z1893 u39 39),Z6442,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2659,Z7479,Z2659,Z2659⟩,Z3505⟩,⟨⟨(R u117 Z1067 117),(R Z5451 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2058 103),Z6756,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2754 53),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4244,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1312 u10 10),(R Z5841 u62 62),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨(R u106 Z2282 106),Z7032,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z2946⟩,⟨⟨(R u78 Z635 78),(R Z4729 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1736 u42 42),Z6210,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2463,Z7329,Z2463,Z2463⟩,Z3257⟩,⟨⟨Z935,(R Z5305 u62 62),Z935,Z935⟩,⟨Z1942,(R Z6498 u31 31),Z1942,Z1942⟩,⟨Z2689,(R Z7528 u94 94),Z2689,Z2689⟩,Z3574⟩,⟨⟨Z1115,(R (R Z5501 u62 62) u91 91),Z1115,Z1115⟩,⟨(R u57 Z2097 57),Z6826,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2805,(R (R Z7831 u64 64) u128 128),Z2805,Z2805⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1163,(R Z5584 u62 62),Z1163,Z1163⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6908 u31 31),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,Z2878⟩,⟨⟨Z334,(R (R Z4364 u62 62) u91 91),Z334,Z334⟩,⟨Z1447,(R Z5868 u62 62),Z1447,Z1447⟩,⟨Z2348,Z7200,Z2348,Z2348⟩,(R u57 Z3015 57)⟩,⟨⟨(R u15 Z716 15),(R Z5176 u62 62),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,Z6318,Z1815,Z1815⟩,⟨(R Z2504 u128 128),(R Z7402 u31 31),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3372⟩,⟨⟨(R u4 Z987 4),(R (R Z5388 u62 62) u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2005 103),Z6634,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2718,(R (R Z7631 u64 64) u128 128),Z2718,Z2718⟩,Z3632⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3875,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1206 u32 32),Z5699,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2222,(R Z6937 u31 31),Z2222,Z2222⟩,(R Z2909 u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z4613 u62 62),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6014,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u78 Z2394 78),(R Z7252 u94 94),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3088⟩,⟨⟨Z811,(R Z5208 u91 91),Z811,Z811⟩,⟨(R u68 Z1857 68),Z6386,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,(R Z7453 u31 31),Z2602,Z2602⟩,Z3467⟩,⟨⟨(R u53 Z1032 53),(R Z5416 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2028 103),Z6694,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2741 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩,⟨⟨⟨Z175,(R Z4184 u62 62),Z175,Z175⟩,⟨Z1235,(R Z5812 u62 62),Z1235,Z1235⟩,⟨(R Z2263 u42 42),(R (R Z6992 u31 31) u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z551 4),Z4684,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6090,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u103 Z2435 103),(R (R Z7289 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3205 u128 128)⟩,⟨⟨Z897,Z5288,Z897,Z897⟩,⟨(R u117 Z1907 117),(R Z6454 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,Z7484,Z2663,Z2663⟩,Z3538⟩,⟨⟨Z1079,(R Z5475 u91 91),Z1079,Z1079⟩,⟨(R u103 Z2062 103),(R Z6770 u31 31),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2760 53),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3738⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4252,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1364 u31 31),(R Z5848 u62 62),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2302,(R (R Z7036 u64 64) u128 128),Z2302,Z2302⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z680 78),Z5066,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u106 Z1746 106),Z6226,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2472,Z7349,Z2472,Z2472⟩,(R Z3261 u128 128)⟩,⟨⟨Z944,(R Z5310 u62 62),Z944,Z944⟩,⟨Z1948,(R (R Z6534 u31 31) u94 94),Z1948,Z1948⟩,⟨Z2698,(R (R (R Z7538 u31 31) u64 64) u128 128),Z2698,Z2698⟩,Z3579⟩,⟨⟨Z1125,(R Z5507 u91 91),Z1125,Z1125⟩,⟨(R Z2105 u42 42),(R (R (R Z6847 u64 64) u94 94) u128 128),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u53 Z2810 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3792,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1132,(R Z5564 u62 62),Z1132,Z1132⟩,⟨(R u121 Z2123 121),Z6871,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2834 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4308 u62 62) u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1397,Z5856,Z1397,Z1397⟩,⟨Z2321,Z7184,Z2321,Z2321⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5079 u90 90),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1765,(R Z6254 u94 94),Z1765,Z1765⟩,⟨Z2481,(R Z7362 u31 31),Z2481,Z2481⟩,Z3327⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5325 u62 62) u90 90) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R Z6554 u94 94),Z1963,Z1963⟩,⟨Z2704,(R (R Z7565 u64 64) u128 128),Z2704,Z2704⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3840,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1177,Z5681,Z1177,Z1177⟩,⟨Z2196,(R (R Z6916 u64 64) u128 128),Z2196,Z2196⟩,(R Z2885 u64 64)⟩,⟨⟨(R u4 Z345 4),(R Z4416 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1473 u31 31),Z5962,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u106 Z2379 106),(R Z7218 u31 31),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z5185 u62 62),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u4 Z1828 4),Z6338,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7423,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3380⟩,⟨⟨(R u68 Z1004 68),(R Z5402 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2012 103),(R (R Z6652 u64 64) u128 128),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2726 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3884,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1212,Z5789,Z1212,Z1212⟩,⟨Z2237,(R (R Z6945 u64 64) u128 128),Z2237,Z2237⟩,(R u57 Z2917 57)⟩,⟨⟨Z384,Z4636,Z384,Z384⟩,⟨(R u96 Z1588 96),Z6038,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2407,(R Z7262 u31 31),Z2407,Z2407⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z845 65),Z5226,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z6406,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2611,Z7464,Z2611,Z2611⟩,Z3486⟩,⟨⟨(R u53 Z1043 53),(R Z5425 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2046,(R (R Z6706 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u117 Z2747 117),(R (R (R (R Z7740 u31 31) u64 64) u94 94) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4208,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),(R Z5826 u62 62),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2269 106),(R Z7003 u31 31),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2450 u79 79),(R Z7298 u31 31),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3211⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z5296 u62 62),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u117 Z1917 117),Z6478,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2669,(R Z7492 u31 31),Z2669,Z2669⟩,Z3547⟩,⟨⟨Z1093,(R (R Z5486 u62 62) u91 91),Z1093,Z1093⟩,⟨Z2070,Z6789,Z2070,Z2070⟩,⟨(R u117 Z2783 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u31 31),Z5571,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R (R Z6880 u64 64) u128 128),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7847 u64 64) u128 128),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z277 u66 66),(R Z4344 u91 91),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1409,Z5861,Z1409,Z1409⟩,⟨Z2334,Z7190,Z2334,Z2334⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5113 u62 62),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1789,(R (R Z6292 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2489,(R (R Z7387 u64 64) u128 128),Z2489,Z2489⟩,Z3341⟩,⟨⟨(R u4 Z973 4),(R Z5336 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R (R (R Z6568 u64 64) u94 94) u128 128),Z1970,Z1970⟩,⟨Z2709,(R (R Z7588 u31 31) u94 94),Z2709,Z2709⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3859,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1181,Z5689,Z1181,Z1181⟩,⟨Z2212,Z6926,Z2212,Z2212⟩,Z2897⟩,⟨⟨(R u4 Z352 4),(R Z4505 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1496 u94 94),Z5978,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u106 Z2385 106),Z7235,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3068⟩,⟨⟨(R u15 Z765 15),(R Z5190 u62 62),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1836 4),Z6350,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3388⟩,⟨⟨(R u68 Z1012 68),(R Z5407 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2020 103),Z6666,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2732 53),(R (R Z7684 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4156,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1219 96),Z5799,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2241,(R (R Z6970 u64 64) u128 128),Z2241,Z2241⟩,(R u57 Z2926 57)⟩,⟨⟨(R u15 Z499 15),(R Z4644 u62 62),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1638 96),Z6054,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2414 15),(R (R Z7271 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z859,Z5232,Z859,Z859⟩,⟨(R u53 Z1881 53),Z6426,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2635,Z7475,Z2635,Z2635⟩,Z3495⟩,⟨⟨(R u117 Z1059 117),(R Z5447 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2055 u39 39),(R Z6722 u31 31),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2751 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4232,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1301,(R Z5837 u62 62),Z1301,Z1301⟩,⟨Z2276,(R (R Z7021 u64 64) u128 128),Z2276,Z2276⟩,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z615 15),(R Z4721 u62 62),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨Z2458,Z7305,Z2458,Z2458⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z924,(R Z5301 u62 62),Z924,Z924⟩,⟨Z1935,(R (R Z6490 u64 64) u128 128),Z1935,Z1935⟩,⟨Z2680,(R (R Z7511 u64 64) u128 128),Z2680,Z2680⟩,Z3566⟩,⟨⟨Z1103,(R (R Z5497 u62 62) u91 91),Z1103,Z1103⟩,⟨Z2082,(R (R Z6805 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u117 Z2787 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(R Z5579 u62 62),Z1160,Z1160⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6902,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7852 u64 64) u128 128),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4360 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1420 u32 32),Z5865,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2345,Z7196,Z2345,Z2345⟩,(R u57 Z3012 57)⟩,⟨⟨(R u15 Z710 15),(R Z5163 u62 62),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u103 Z1802 103),Z6302,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2501 u128 128),Z7395,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3355⟩,⟨⟨(R u4 Z982 4),(R Z5357 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6606,Z1974,Z1974⟩,⟨Z2715,(R (R Z7626 u64 64) u128 128),Z2715,Z2715⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3864,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1192,Z5695,Z1192,Z1192⟩,⟨Z2216,Z6933,Z2216,Z2216⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z366 68),Z4596,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1505,Z6002,Z1505,Z1505⟩,⟨(R u78 Z2389 78),Z7244,(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z799 78),(R Z5204 u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1851 68),Z6374,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2582,(R (R Z7444 u31 31) u94 94),Z2582,Z2582⟩,Z3462⟩,⟨⟨Z1018,(R (R Z5413 u62 62) u90 90),Z1018,Z1018⟩,⟨(R u103 Z2025 103),Z6682,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2738 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4180,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1226 96),(R Z5805 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2249,(R Z6983 u31 31),Z2249,Z2249⟩,(R u121 Z2930 121)⟩,⟨⟨Z517,(R Z4668 u62 62),Z517,Z517⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6078,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u103 Z2429 103),(R (R Z7286 u64 64) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z887,Z5280,Z887,Z887⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R Z6446 u64 64) u128 128),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2660,Z7480,Z2660,Z2660⟩,Z3506⟩,⟨⟨(R u117 Z1069 117),(R (R Z5452 u62 62) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2059 103),Z6758,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2756 53),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4245 u62 62),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1313 u10 10),Z5842,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2285,(R (R Z7033 u64 64) u128 128),Z2285,Z2285⟩,(R u57 Z2948 57)⟩,⟨⟨Z645,(R Z4731 u62 62),Z645,Z645⟩,⟨(R Z1738 u42 42),Z6214,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2465,(R (R Z7331 u64 64) u128 128),Z2465,Z2465⟩,(R Z3258 u128 128)⟩,⟨⟨Z938,Z5306,Z938,Z938⟩,⟨Z1945,Z6526,Z1945,Z1945⟩,⟨Z2693,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2693,Z2693⟩,Z3575⟩,⟨⟨Z1118,(R (R Z5504 u62 62) u91 91),Z1118,Z1118⟩,⟨(R u57 Z2099 57),(R (R Z6828 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2806,(R (R Z7832 u64 64) u128 128),Z2806,Z2806⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R Z5586 u62 62),Z1165,Z1165⟩,⟨(R u106 Z2183 106),Z6911,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4368 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1469 u31 31),(R Z5869 u62 62),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2350,(R (R Z7201 u64 64) u128 128),Z2350,Z2350⟩,(R u121 Z3026 121)⟩,⟨⟨(R u15 Z718 15),Z5177,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R Z2505 u128 128),Z7407,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3373⟩,⟨⟨(R u4 Z989 4),(R (R Z5395 u62 62) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2007 103),Z6638,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2721 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3880,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1207 u32 32),(R Z5700 u62 62),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z6940,Z2224,Z2224⟩,(R Z2910 u128 128)⟩,⟨⟨(R u68 Z373 68),(R Z4615 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1525 u14 14) u62 62),Z6018,(R (R Z1525 u14 14) u62 62),(R (R Z1525 u14 14) u62 62)⟩,⟨Z2401,(R Z7253 u94 94),Z2401,Z2401⟩,Z3093⟩,⟨⟨(R u1 Z814 1),(R Z5213 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),Z6390,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2605,(R Z7455 u31 31),Z2605,Z2605⟩,Z3469⟩,⟨⟨(R u53 Z1036 53),(R (R Z5417 u62 62) u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2029 103),(R (R Z6697 u64 64) u128 128),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2742 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4193 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),(R Z5814 u62 62),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2264 u42 42),(R Z6996 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z554 4),(R Z4688 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),Z6094,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2438 103),Z7290,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z903,Z5289,Z903,Z903⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6458 u31 31),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2665,(R (R Z7485 u64 64) u128 128),Z2665,Z2665⟩,Z3539⟩,⟨⟨Z1081,(R Z5478 u91 91),Z1081,Z1081⟩,⟨(R u103 Z2064 103),(R (R Z6778 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2763 53),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3739⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z4256 u90 90) u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1366 u31 31),(R Z5850 u62 62),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2316,Z7173,Z2316,Z2316⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z682 78),Z5068,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u106 Z1749 106),(R (R Z6230 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2475 u64 64),Z7350,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3263⟩,⟨⟨Z950,Z5311,Z950,Z950⟩,⟨Z1950,(R Z6538 u94 94),Z1950,Z1950⟩,⟨Z2699,Z7548,Z2699,Z2699⟩,Z3582⟩,⟨⟨(R Z1126 u94 94),(R (R Z5508 u62 62) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2817 53),Z7837,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1135,Z5566,Z1135,Z1135⟩,⟨(R u121 Z2126 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7843,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4309 u90 90),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1398,(R Z5858 u62 62),Z1398,Z1398⟩,⟨Z2322,Z7185,Z2322,Z2322⟩,Z2999⟩,⟨⟨(R u78 (R u74 Z691 74) 78),(R (R Z5086 u62 62) u90 90),(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1773,(R Z6258 u31 31),Z1773,Z1773⟩,⟨Z2484,(R Z7364 u31 31),Z2484,Z2484⟩,Z3331⟩,⟨⟨(R Z968 u91 91),(R Z5328 u90 90),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1964,(R Z6558 u94 94),Z1964,Z1964⟩,⟨Z2705,(R (R Z7566 u64 64) u128 128),Z2705,Z2705⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3841,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1178,Z5684,Z1178,Z1178⟩,⟨Z2198,Z6917,Z2198,Z2198⟩,Z2891⟩,⟨⟨(R u4 Z346 4),Z4492,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1485,Z5966,Z1485,Z1485⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7224,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z5186,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u4 Z1831 4),Z6342,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7425 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3382⟩,⟨⟨(R u68 Z1006 68),(R Z5403 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2013 103),Z6654,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2728 53),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3885,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1213 96),(R Z5794 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2238,(R Z6950 u31 31),Z2238,Z2238⟩,(R u57 Z2918 57)⟩,⟨⟨(R u1 Z398 1),Z4640,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1594,Z6042,Z1594,Z1594⟩,⟨(R u15 Z2408 15),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3102⟩,⟨⟨(R u65 Z849 65),Z5228,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6410 u94 94),Z1871,Z1871⟩,⟨Z2613,(R (R Z7467 u64 64) u128 128),Z2613,Z2613⟩,Z3489⟩,⟨⟨(R u117 Z1053 117),(R Z5427 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2047,(R (R Z6708 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u117 Z2748 117),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4220,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5830 u62 62),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u106 Z2270 106),(R Z7006 u31 31),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 Z2939 121)⟩,⟨⟨Z599,(R Z4713 u62 62),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6178,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,Z7301,Z2454,Z2454⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z916 u66 66) u90 90),Z5298,(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨Z1924,Z6481,Z1924,Z1924⟩,⟨Z2671,(R (R Z7500 u64 64) u128 128),Z2671,Z2671⟩,Z3548⟩,⟨⟨Z1094,(R (R Z5492 u62 62) u91 91),Z1094,Z1094⟩,⟨Z2072,(R (R Z6792 u64 64) u128 128),Z2072,Z2072⟩,⟨(R u117 Z2784 117),Z7812,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1155 u31 31),Z5573,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u106 Z2173 106),(R (R Z6882 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2845 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z281,(R Z4348 u91 91),Z281,Z281⟩,⟨Z1410,(R Z5862 u62 62),Z1410,Z1410⟩,⟨Z2336,Z7191,Z2336,Z2336⟩,(R u57 Z3003 57)⟩,⟨⟨(R u15 Z706 15),Z5131,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u103 Z1792 103),Z6294,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2491,(R (R Z7391 u64 64) u128 128),Z2491,Z2491⟩,Z3351⟩,⟨⟨(R u4 Z976 4),(R (R Z5338 u62 62) u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z6578 u31 31),Z1971,Z1971⟩,⟨Z2710,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2710,Z2710⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3860,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R Z5691 u62 62),Z1182,Z1182⟩,⟨Z2213,Z6928,Z2213,Z2213⟩,Z2898⟩,⟨⟨(R u4 Z353 4),(R Z4507 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1497 u94 94),Z5982,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u106 Z2386 106),(R (R Z7237 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3072⟩,⟨⟨(R u15 Z767 15),Z5191,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1837 4),Z6354,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,(R Z7435 u31 31),Z2560,Z2560⟩,Z3422⟩,⟨⟨(R u68 Z1013 68),(R Z5408 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2021 103),(R (R Z6670 u64 64) u128 128),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2735 53),(R (R Z7686 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4160,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1222 96),(R Z5800 u62 62),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2242,(R Z6973 u31 31),Z2242,Z2242⟩,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z500 15),Z4652,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1640 96),Z6058,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u15 Z2417 15),(R (R Z7277 u64 64) u128 128),(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z864,(R Z5233 u62 62),Z864,Z864⟩,⟨(R u53 Z1888 53),Z6430,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,Z7476,Z2646,Z2646⟩,Z3501⟩,⟨⟨(R u117 Z1062 117),(R Z5448 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2056,(R (R Z6730 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u117 Z2752 117),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4236,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,Z5838,Z1310,Z1310⟩,⟨(R u106 Z2279 106),(R (R Z7026 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z633 78),(R Z4723 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1734 u42 42),(R Z6194 u94 94),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,(R (R Z7306 u64 64) u128 128),Z2459,Z2459⟩,(R Z3237 u31 31)⟩,⟨⟨Z928,Z5303,Z928,Z928⟩,⟨Z1937,(R (R Z6492 u64 64) u128 128),Z1937,Z1937⟩,⟨Z2683,(R (R Z7521 u64 64) u128 128),Z2683,Z2683⟩,Z3568⟩,⟨⟨Z1105,(R Z5499 u91 91),Z1105,Z1105⟩,⟨Z2083,(R (R Z6817 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u117 Z2788 117),Z7828,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R Z5582 u62 62),Z1161,Z1161⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6905,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,Z2859⟩,⟨⟨(R u103 Z317 103),(R (R Z4361 u62 62) u91 91),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1438 96),(R Z5866 u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2346,Z7198,Z2346,Z2346⟩,(R u57 Z3013 57)⟩,⟨⟨(R u15 Z712 15),(R Z5170 u62 62),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1805,Z6306,Z1805,Z1805⟩,⟨Z2502,(R (R Z7396 u64 64) u128 128),Z2502,Z2502⟩,Z3357⟩,⟨⟨(R u4 Z984 4),(R Z5359 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,Z6622,Z1975,Z1975⟩,⟨Z2716,Z7628,Z2716,Z2716⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1198,(R Z5696 u62 62),Z1198,Z1198⟩,⟨Z2220,Z6934,Z2220,Z2220⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z367 68),Z4604,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6006,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z7247 u64 64) u128 128),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3076⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5206 u62 62) u90 90),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1853 68),Z6378,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2585,(R Z7449 u94 94),Z2585,Z2585⟩,Z3463⟩,⟨⟨Z1023,(R Z5414 u90 90),Z1023,Z1023⟩,⟨(R u103 Z2026 103),(R (R Z6686 u64 64) u128 128),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2739 117),(R Z7702 u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4181 u62 62),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1228 96),Z5807,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2259,Z6988,Z2259,Z2259⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),Z4676,(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91),(R (R (R (R Z540 u73 73) u76 76) u79 79) u91 91)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6082,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u103 Z2432 103),Z7287,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z888,(R Z5283 u62 62),Z888,Z888⟩,⟨(R u117 Z1903 117),(R (R Z6448 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,(R (R Z7482 u64 64) u128 128),Z2661,Z2661⟩,Z3531⟩,⟨⟨Z1070,(R Z5473 u91 91),Z1070,Z1070⟩,⟨(R u103 Z2060 103),Z6760,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2757 53),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3735⟩⟩,⟨⟨⟨Z225,(R Z4247 u62 62),Z225,Z225⟩,⟨Z1349,Z5843,Z1349,Z1349⟩,⟨(R Z2293 u76 76),Z7034,(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R Z4732 u62 62),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨(R u106 Z1743 106),Z6218,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2467,Z7340,Z2467,Z2467⟩,(R Z3259 u128 128)⟩,⟨⟨Z940,(R Z5308 u62 62),Z940,Z940⟩,⟨Z1946,(R (R Z6530 u64 64) u128 128),Z1946,Z1946⟩,⟨Z2694,(R Z7535 u31 31),Z2694,Z2694⟩,Z3577⟩,⟨⟨(R Z1123 u94 94),(R Z5505 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2100 57),(R (R Z6839 u31 31) u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2807 53),Z7833,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1169,Z5675,Z1169,Z1169⟩,⟨Z2189,Z6913,Z2189,Z2189⟩,(R Z2881 u64 64)⟩,⟨⟨(R u4 Z339 4),Z4408,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1470 u31 31),(R Z5871 u62 62),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u62 62),(R Z7206 u31 31),(R (R (R Z2374 u14 14) u42 42) u62 62),(R (R (R Z2374 u14 14) u42 42) u62 62)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z720 15),(R Z5181 u62 62),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1822 4),Z6326,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2506 u128 128),(R (R Z7410 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3375⟩,⟨⟨(R u4 Z990 4),(R Z5397 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2008 103),Z6642,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2722 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3881,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1208 u32 32),(R Z5703 u62 62),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2232,Z6942,Z2232,Z2232⟩,(R Z2911 u128 128)⟩,⟨⟨(R u68 Z377 68),(R Z4616 u62 62),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z6022,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2402,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2402,Z2402⟩,Z3098⟩,⟨⟨Z833,(R Z5215 u91 91),Z833,Z833⟩,⟨(R u68 Z1860 68),Z6394,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R Z7458 u31 31),Z2607,Z2607⟩,Z3470⟩,⟨⟨(R u53 Z1038 53),(R Z5422 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R (R Z6698 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u117 Z2743 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4195 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),(R Z5816 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2265 u42 42),(R Z6997 u94 94),(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z555 4),Z4696,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1668 1),(R (R Z6098 u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2439,(R (R Z7291 u64 64) u128 128),Z2439,Z2439⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5290 u62 62),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6466,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2666,Z7486,Z2666,Z2666⟩,Z3540⟩,⟨⟨Z1087,(R (R Z5479 u62 62) u91 91),Z1087,Z1087⟩,⟨(R u103 Z2065 103),(R Z6784 u31 31),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2780 117),(R (R (R Z7795 u31 31) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3741⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4300 u90 90),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1367 u31 31),(R Z5852 u62 62),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2318,Z7177,Z2318,Z2318⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5070,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u106 Z1752 106),(R (R Z6232 u64 64) u128 128),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2478 u64 64),(R (R Z7352 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3317⟩,⟨⟨Z956,(R Z5312 u62 62),Z956,Z956⟩,⟨Z1954,(R Z6542 u94 94),Z1954,Z1954⟩,⟨Z2700,Z7557,Z2700,Z2700⟩,Z3583⟩,⟨⟨(R Z1127 u94 94),Z5529,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6860,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2819 53),Z7838,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1151 u31 31),Z5568,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R (R Z6877 u64 64) u128 128),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u117 Z2836 117),(R (R Z7845 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4316 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1403,Z5859,Z1403,Z1403⟩,⟨Z2323,Z7186,Z2323,Z2323⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z693 78),(R (R Z5100 u62 62) u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1787 u39 39),Z6266,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2485,(R Z7367 u31 31),Z2485,Z2485⟩,Z3337⟩,⟨⟨(R Z969 u91 91),(R Z5332 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,(R Z6562 u94 94),Z1965,Z1965⟩,⟨Z2706,(R (R Z7577 u64 64) u128 128),Z2706,Z2706⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1179,(R Z5685 u62 62),Z1179,Z1179⟩,⟨Z2207,Z6921,Z2207,Z2207⟩,Z2892⟩,⟨⟨(R u4 Z347 4),Z4496,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1487,Z5970,Z1487,Z1487⟩,⟨(R u78 Z2383 78),(R (R Z7226 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3050 u91 91)⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z5188 u62 62),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u4 Z1833 4),(R (R Z6346 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7430,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3384⟩,⟨⟨(R u68 Z1008 68),(R Z5404 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2014 103),Z6658,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2729 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1216 96),Z5795,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2239,(R (R Z6958 u64 64) u128 128),Z2239,Z2239⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z405 1),(R Z4641 u62 62),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1605 u79 79) u91 91),Z6046,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u15 Z2411 15),Z7266,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1877 53),(R Z6414 u31 31),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2623,(R (R Z7473 u64 64) u128 128),Z2623,Z2623⟩,Z3491⟩,⟨⟨(R u117 Z1056 117),(R Z5428 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2052 u39 39),(R (R Z6710 u64 64) u128 128),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2749 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4224,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1293,(R Z5833 u62 62),Z1293,Z1293⟩,⟨(R u106 Z2271 106),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z613 15),(R Z4715 u62 62),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u65 Z1700 65),Z6182,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2455,Z7303,Z2455,Z2455⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z917,Z5299,Z917,Z917⟩,⟨Z1926,Z6482,Z1926,Z1926⟩,⟨Z2673,(R Z7503 u31 31),Z2673,Z2673⟩,Z3550⟩,⟨⟨Z1098,(R Z5494 u91 91),Z1098,Z1098⟩,⟨Z2073,(R Z6797 u31 31),Z2073,Z2073⟩,⟨(R u117 Z2785 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1156,Z5574,Z1156,Z1156⟩,⟨(R u106 Z2174 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7850 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u15 Z289 15),(R Z4352 u91 91),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1415 u32 32),Z5863,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2342,(R Z7192 u94 94),Z2342,Z2342⟩,(R u57 Z3010 57)⟩,⟨⟨(R u15 Z707 15),Z5135,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u103 Z1796 103),Z6298,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2495,Z7392,Z2495,Z2495⟩,Z3352⟩,⟨⟨(R u4 Z978 4),(R Z5339 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z6590 u31 31),Z1972,Z1972⟩,⟨Z2713,(R Z7602 u31 31),Z2713,Z2713⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3861,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1186,Z5693,Z1186,Z1186⟩,⟨Z2214,Z6929,Z2214,Z2214⟩,Z2901⟩,⟨⟨(R u68 Z361 68),(R Z4508 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1498 u94 94),Z5986,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z7239 u31 31),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5192 u62 62),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1838 4),Z6358,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,Z7440,Z2576,Z2576⟩,Z3425⟩,⟨⟨(R u68 Z1015 68),(R (R Z5410 u62 62) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2023 103),Z6674,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2736 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4164,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1223 96),Z5801,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2247,Z6979,Z2247,Z2247⟩,(R u57 Z2928 57)⟩,⟨⟨Z503,Z4656,Z503,Z503⟩,⟨(R u96 Z1649 96),(R Z6062 u94 94),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2420 15),Z7279,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z882,Z5234,Z882,Z882⟩,⟨(R u53 Z1891 53),Z6434,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2658,(R (R Z7478 u64 64) u128 128),Z2658,Z2658⟩,Z3503⟩,⟨⟨(R u117 Z1064 117),(R Z5450 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2057 103),(R Z6755 u31 31),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2753,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2753,Z2753⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4240,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u10 10),Z5839,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u106 Z2280 106),(R (R Z7030 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z634 78),(R Z4724 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1735,Z6206,Z1735,Z1735⟩,⟨Z2461,(R (R Z7319 u64 64) u128 128),Z2461,Z2461⟩,Z3256⟩,⟨⟨Z932,Z5304,Z932,Z932⟩,⟨Z1939,(R Z6494 u94 94),Z1939,Z1939⟩,⟨Z2684,(R (R Z7522 u31 31) u94 94),Z2684,Z2684⟩,Z3572⟩,⟨⟨Z1114,(R Z5500 u91 91),Z1114,Z1114⟩,⟨(R u57 Z2095 57),(R Z6820 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),(R (R Z7829 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1162,Z5583,Z1162,Z1162⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6906,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,Z2866⟩,⟨⟨(R Z328 u79 79),(R (R Z4363 u62 62) u91 91),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),Z5867,(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨Z2347,Z7199,Z2347,Z2347⟩,(R u57 Z3014 57)⟩,⟨⟨(R u15 Z714 15),Z5174,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u103 Z1808 103),(R Z6310 u94 94),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2503 u128 128),(R (R Z7397 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3359⟩,⟨⟨(R u4 Z986 4),(R (R Z5361 u62 62) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R (R Z6626 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2717,(R (R Z7629 u64 64) u128 128),Z2717,Z2717⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1203 u32 32),Z5698,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2221,Z6935,Z2221,Z2221⟩,Z2908⟩,⟨⟨(R u68 Z371 68),Z4608,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z6010,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z7248 u31 31) u94 94),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3087⟩,⟨⟨(R u96 Z804 96),(R Z5207 u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1854 68),Z6382,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2598,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2598,Z2598⟩,Z3465⟩,⟨⟨(R u53 Z1027 53),(R (R Z5415 u62 62) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2027 103),(R (R Z6688 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2740 117),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4183 u62 62),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1231,(R Z5809 u62 62),Z1231,Z1231⟩,⟨Z2261,(R (R Z6991 u64 64) u128 128),Z2261,Z2261⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z4680,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z6086,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2433,Z7288,Z2433,Z2433⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z890,Z5286,Z890,Z890⟩,⟨(R u117 Z1905 117),Z6450,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,Z7483,Z2662,Z2662⟩,Z3536⟩,⟨⟨Z1076,(R Z5474 u91 91),Z1076,Z1076⟩,⟨(R u103 Z2061 103),(R (R Z6763 u64 64) u128 128),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2759 53),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3737⟩⟩,⟨⟨⟨Z228,(R Z4248 u62 62),Z228,Z228⟩,⟨(R Z1363 u31 31),(R Z5845 u62 62),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2295,(R (R Z7035 u64 64) u128 128),Z2295,Z2295⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5057 u90 90),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1744,Z6222,Z1744,Z1744⟩,⟨Z2469,(R (R Z7342 u64 64) u128 128),Z2469,Z2469⟩,(R Z3260 u128 128)⟩,⟨⟨Z941,Z5309,Z941,Z941⟩,⟨Z1947,(R (R Z6532 u64 64) u128 128),Z1947,Z1947⟩,⟨Z2697,(R Z7536 u31 31),Z2697,Z2697⟩,Z3578⟩,⟨⟨(R Z1124 u94 94),(R (R Z5506 u62 62) u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2102 57),(R Z6845 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2808 53),Z7834,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1172,Z5676,Z1172,Z1172⟩,⟨Z2193,Z6914,Z2193,Z2193⟩,(R Z2883 u64 64)⟩,⟨⟨(R u4 Z340 4),(R Z4413 u62 62),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1471 u31 31),(R Z5872 u62 62),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2375 106),Z7211,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u15 Z723 15),Z5182,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1825 4),Z6330,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7419,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3376⟩,⟨⟨(R u68 Z999 68),(R Z5399 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2010 103),Z6646,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2724 53),(R (R Z7643 u31 31) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3882,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1210 96),(R Z5705 u62 62),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2233,Z6943,Z2233,Z2233⟩,(R u57 Z2914 57)⟩,⟨⟨(R u68 Z378 68),Z4628,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1581 96),(R (R Z6026 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2404,(R Z7257 u31 31),Z2404,Z2404⟩,(R Z3099 u128 128)⟩,⟨⟨(R u65 Z840 65),(R Z5219 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R (R Z6398 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R (R (R Z7460 u31 31) u64 64) u128 128),Z2608,Z2608⟩,Z3471⟩,⟨⟨(R u53 Z1039 53),(R Z5423 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2042,(R (R Z6700 u64 64) u128 128),Z2042,Z2042⟩,⟨(R u117 Z2744 117),(R (R Z7731 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4196 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1248 57),(R Z5821 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),(R (R (R Z7000 u64 64) u94 94) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z563 4),Z4700,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u1 Z1672 1),(R (R Z6100 u64 64) u128 128),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u103 Z2441 103),(R (R Z7292 u64 64) u128 128),(R u103 Z2441 103),(R u103 Z2441 103)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z913 u66 66),Z5291,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6470,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2667,(R (R Z7487 u64 64) u128 128),Z2667,Z2667⟩,Z3543⟩,⟨⟨Z1088,(R Z5482 u91 91),Z1088,Z1088⟩,⟨(R u103 Z2066 103),Z6785,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2781 117),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3745⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z4305 u62 62) u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1394,Z5853,Z1394,Z1394⟩,⟨Z2319,(R Z7179 u31 31),Z2319,Z2319⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R Z5071 u62 62),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨(R u106 Z1755 106),Z6234,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2479 u64 64),(R Z7358 u94 94),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3319⟩,⟨⟨(R Z964 u91 91),(R (R Z5318 u90 90) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1961,(R Z6546 u94 94),Z1961,Z1961⟩,⟨Z2701,(R (R Z7560 u64 64) u128 128),Z2701,Z2701⟩,Z3585⟩,⟨⟨(R Z1128 u94 94),(R Z5530 u62 62),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6862 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2821 53),(R (R Z7839 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28786 ok28786)
