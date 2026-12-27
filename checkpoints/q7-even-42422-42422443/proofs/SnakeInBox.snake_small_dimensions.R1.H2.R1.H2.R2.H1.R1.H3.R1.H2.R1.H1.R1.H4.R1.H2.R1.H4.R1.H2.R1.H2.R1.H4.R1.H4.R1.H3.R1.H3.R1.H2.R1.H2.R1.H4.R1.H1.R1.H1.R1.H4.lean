import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s36952 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293461) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 9371927861033094037534) (lf 1368103) (lf 1368103)) (node (lf 963883583378350274) (lf 1022421579353014298) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 66527500754985) (lf 7969786161343779700768) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476770955) (lf 3211601) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 9298140893534214635566) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232238784583) (lf 1022425978875985968) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 8191183127821809025072) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 2023609) (lf 136353133035596) (lf 2023609) (lf 2023609)) (node (lf 48934106587207) (lf 1044959922079203408) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 1153049060707205182) (lf 8389566517) (lf 8389566517))) (node (node (lf 120958896783500) (lf 12482723847) (lf 120958896783500) (lf 120958896783500)) (node (lf 8523341855) (lf 124803965157388) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 6936768483318561112078) (lf 1826911) (lf 1826911)) (lf 2072701))) (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 3825541159) (lf 12080021548) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 1022420480244023328) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 8117414157129253093408) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 3490139) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 112162266251316) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 1022439173552586808) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040730801) (lf 1153025970023153712) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214797333) (lf 927828393583034398) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 138552290541646) (lf 12416622761) (lf 12416622761)) (node (lf 16577650887) (lf 6051252709085342334988) (lf 16577650887) (lf 16577650887)) (lf 8523800679)) (node (node (lf 122606352326811) (lf 1144034161046044762) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358201) (lf 140752723214348) (lf 4228358201) (lf 4228358201)) (node (lf 122610245034143) (lf 1153030365788028942) (lf 122610245034143) (lf 122610245034143)) (lf 14093884496544902529118))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 15637815465) (lf 1035941170838618156) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1022418281489170468) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 6936768495413189017636) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786698) (lf 3506535) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12148170915) (lf 9298185932829023305780) (lf 12148170915) (lf 12148170915)) (node (lf 114912858316945) (lf 999902478013808700) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 1153025970560024632) (lf 974965) (lf 974965))) (node (node (lf 50031738707979) (lf 138547391594540) (lf 50031738707979) (lf 50031738707979)) (node (lf 94905178124557991190806554) (lf 138552827412566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117012018962432152) (lf 8191147079233580695564) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 13872496543863466164280)) (node (node (lf 8191210140627843104910) (lf 1117019160351539302) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 1022435872199081998) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 855787287454646292) (lf 1859779) (lf 1859779)) (lf 141304291885304))) (node (node (node (lf 1646725) (lf 3547567) (lf 1646725) (lf 1646725)) (node (lf 33538124849165) (lf 1144052852273938476) (lf 33538124849165) (lf 33538124849165)) (node (lf 59929625468941) (lf 846767996055027750) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315693645) (lf 1153029267752779812) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3473779) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 125356808634426) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 1022425980218163268) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 8117504244514963456060) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 918833288956182580) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860077) (lf 9372081016405773746266) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224362949183415074970) (lf 6493947546356924235790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141303956185273)) (node (node (lf 29140078338083) (lf 8412526032412612132894) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 124807723646996) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273252903) (lf 8191201130125690634266) (lf 57731273252903) (lf 57731273252903)) (lf 3178765)))) (node (node (node (node (lf 155659) (lf 3277083) (lf 155659) (lf 155659)) (node (lf 10847144907794660253702) (lf 138549069316126) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1035945575865442498) (lf 1022431474957811738) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751456828358694338600) (lf 6936804522011184791584) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 3424599) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 136351119769646) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 1044959919931719728) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958095) (lf 7231970450385677025328) (lf 1958095) (lf 1958095))) (node (node (lf 1243022085866012676) (lf 3408255) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1564839) (lf 9298185946023162839116) (lf 1564839) (lf 1564839)) (node (lf 12618104422856248672326) (lf 140752723837016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2040053) (lf 8560262135479863541828) (lf 2040053) (lf 2040053))) (node (node (lf 34636831121435) (lf 1144016568860000314) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216607263) (lf 1022408384273760268) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451407) (lf 1153018271159943182) (lf 69825364451407) (lf 69825364451407)) (lf 14020088513050138345532))) (node (node (node (lf 1597603) (lf 3326247) (lf 1597603) (lf 1597603)) (node (lf 7046766629) (lf 927843783054671916) (lf 7046766629) (lf 7046766629)) (node (lf 14027399365) (lf 1022424878290599968) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 7674701306558673305632) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723237347941498886) (lf 3277149) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288702993) (lf 8412643138097551884340) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125265038) (lf 855787289937690684) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17248919729) (lf 1153035865627951152) (lf 17248919729) (lf 17248919729))) (node (node (lf 5972959257) (lf 1134993976442454046) (lf 5972959257) (lf 5972959257)) (node (lf 16711622809) (lf 9298185947122674466894) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 7010483400919983849484) (lf 66526426882073) (lf 66526426882073)) (lf 16712130791)) (node (node (lf 105014166282383) (lf 16644087928) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325409) (lf 1022405085873045518) (lf 4228325409) (lf 4228325409)) (node (lf 140202699514015) (lf 1153042460416114702) (lf 140202699514015) (lf 140202699514015)) (lf 115457101795695841518534718))) (node (node (node (lf 598023) (lf 3309881) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 1035945568885194796) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 1022421580024102948) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 8560081973902582349860) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3342697) (lf 1140973581) (lf 1140973581)) (node (lf 1466515) (lf 9372080995515052818484) (lf 1466515) (lf 1466515)) (node (lf 14027432081) (lf 140750105632828) (lf 14027432081) (lf 14027432081)) (node (lf 1007735) (lf 1153042463234687032) (lf 1007735) (lf 1007735))) (node (node (lf 10671579275) (lf 918829990421299246) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276699) (lf 9298194958719975735382) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961290) (lf 8560117989505461846028) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141303956299993)) (node (node (lf 1297054836638023696) (lf 1144050653250650119) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8338874188302428700867) (lf 1044959917650018318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 6493974574551758274586) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326211))) (node (node (node (lf 1384601) (lf 3260741) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 9297996778346138517550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 1022435873809694758) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 6936768496512700645414) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3408249) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 139650460008506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832787653) (lf 1022439174357893188) (lf 14832787653) (lf 14832787653)) (node (lf 2056419) (lf 8191327249606954909756) (lf 2056419) (lf 2056419))) (node (node (lf 14832378011) (lf 1026919680013271092) (lf 14832378011) (lf 14832378011)) (node (lf 68723570810925) (lf 139653278580836) (lf 68723570810925) (lf 68723570810925)) (node (lf 191321265094732) (lf 6051252710184853962766) (lf 191321265094732) (lf 191321265094732)) (lf 9445854497302812360888)) (node (node (lf 88253503491431971867082756) (lf 102265185058846) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 124809334456340) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1153042461221421082) (lf 135805324288199) (lf 135805324288199)) (lf 3293453)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 11745419427) (lf 9298194927933650157598) (lf 11745419427) (lf 11745419427)) (node (lf 5973286983) (lf 1044959918455324698) (lf 5973286983) (lf 5973286983)) (node (lf 136904835916005) (lf 7969822190140798730272) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3227993) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 9371981913024715604014) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300559) (lf 846777891659677752) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 8117414165925346115632) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302681) (lf 3539327) (lf 1302681) (lf 1302681)) (node (lf 1515577) (lf 9298122896727891165262) (lf 1515577) (lf 1515577)) (node (lf 135804653084887) (lf 140753059471464) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 1153043563685855302) (lf 16980549813) (lf 16980549813))) (node (node (lf 52231030448159) (lf 1144026464464650316) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015911243935) (lf 1022420478901846028) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232641437727) (lf 1153022669206519822) (lf 52232641437727) (lf 52232641437727)) (lf 9445872513900345131196))) (node (node (node (lf 172037) (lf 3522861) (lf 172037) (lf 172037)) (node (lf 11342766245) (lf 1135009369000722476) (lf 11342766245) (lf 11342766245)) (node (lf 15638077641) (lf 1022438072430329888) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 1153025968949411872) (lf 892971) (lf 892971))) (node (node (lf 113810124972175) (lf 3375461) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318457376912) (lf 117659824472116) (lf 97318457376912) (lf 97318457376912)) (node (lf 44535523155985) (lf 1022424880169648188) (lf 44535523155985) (lf 44535523155985)) (node (lf 15638077617) (lf 1153043562209460272) (lf 15638077617) (lf 15638077617))) (node (node (lf 1777817) (lf 102263507337260) (lf 1777817) (lf 1777817)) (node (lf 1531963) (lf 9298276019115222040654) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 7231862344203410636812) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783959)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (node (lf 4094042145) (lf 1022418280012775438) (lf 4094042145) (lf 4094042145)) (node (lf 1144036915530023070) (lf 846764694902669332) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 9445881521099734106334))) (node (node (node (lf 598033) (lf 3473723) (lf 598033) (lf 598033)) (node (lf 11745452171) (lf 15435874348) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1022435873675477028) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 8191183121224739258404) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 3457387) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 113262180548666) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 1022431477373730878) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 7969849227131725791292) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 11678031918) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 126458467762266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 1153024868095590412) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 136905775325369)) (node (node (lf 1335331) (lf 1035914782559272990) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 124805307432980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 8191075029336124031002) (lf 134705812644005) (lf 134705812644005)) (lf 3547567))) (node (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 34637904994343) (lf 7896134300734210031662) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 1022418282294476848) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 1153022670817132582) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925860) (lf 9372080998813587701818) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443482309) (lf 1022431477910601798) (lf 16443482309) (lf 16443482309)) (node (lf 1859763) (lf 8560289152679581302844) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 1116991671687872519) (lf 12684894349) (lf 12684894349)) (node (lf 16980091061) (lf 138555109113976) (lf 16980091061) (lf 16980091061)) (node (lf 1810651) (lf 7010483402019495477262) (lf 1810651) (lf 1810651)) (lf 1024123)) (node (node (lf 125905424130211) (lf 8043708244528061857822) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821732469624815622) (lf 1022405086678351898) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 7010501426313609642016) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487970) (lf 1144009971319816236) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 1153022670414479392) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797121270329483268) (lf 3359067) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715651726) (lf 102266661453876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439695047) (lf 1022425979412856888) (lf 122609439695047) (lf 122609439695047)) (node (lf 17248936169) (lf 7674701315354766327856) (lf 17248936169) (lf 17248936169))) (node (node (lf 1761427) (lf 1089543) (lf 1761427) (lf 1761427)) (node (lf 66524279119913) (lf 9371927887421373104206) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577667287) (lf 6493893502061884063756) (lf 16577667287) (lf 16577667287)) (node (lf 2023543) (lf 1153042465382170712) (lf 2023543) (lf 2023543))) (node (node (lf 52231030431759) (lf 1026938371710943318) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325167) (lf 1022431474018287628) (lf 17114325167) (lf 17114325167)) (node (lf 122610245099727) (lf 1153024868229808142) (lf 122610245099727) (lf 122610245099727)) (lf 2089087))) (node (node (node (lf 1351813) (lf 3522863) (lf 1351813) (lf 1351813)) (node (lf 11879653541) (lf 1135019264605519916) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 140752723378208) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 8191345248612301635616) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 3539301) (lf 113811198697611) (lf 113811198697611)) (node (lf 3959840803) (lf 126455917625396) (lf 3959840803) (lf 3959840803)) (node (lf 1513254010252525584) (lf 1022431477239513148) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1071986469257216176) (lf 7674701319752812838968) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1269787) (lf 360455) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 9371927891819419615318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 6936768482219049484300) (lf 14564384921) (lf 14564384921)) (lf 2023639)) (node (node (lf 12819095695) (lf 1117018060839911524) (lf 12819095695) (lf 12819095695)) (node (lf 1441185969645944864) (lf 1022421578547707918) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 811075) (lf 140749299908628) (lf 811075) (lf 811075)) (lf 141304359002361))) (node (node (node (lf 79791760605869320014184452) (lf 3375425) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 1135032458745249836) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132727140421) (lf 140752723410980) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 1153024869706203172) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 119859250413626) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 1044959920871243838) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 1153025970828460092) (lf 2056437) (lf 2056437))) (node (node (lf 102815008776339) (lf 1116988373152940039) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 8486529214475047567450) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 8191291194421656813580) (lf 122610245001371) (lf 122610245001371)) (lf 136905641238745)) (node (node (lf 12013838499) (lf 8486285987109820284958) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 124806918242324) (lf 13758931139) (lf 13758931139)) (node (lf 8707908163813707907236) (lf 1153018271965249562) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227913))) (node (node (node (lf 1812062219) (lf 3342663) (lf 1812062219) (lf 1812062219)) (node (lf 91276186993368266130636814) (lf 8486466139891008454702) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 855780692867924016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 7010591507102250238000) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422773267) (lf 3391869) (lf 3422773267) (lf 3422773267)) (node (lf 1564857) (lf 119860458373196) (lf 1564857) (lf 1564857)) (node (lf 134154915823812) (lf 140752723689542) (lf 134154915823812) (lf 134154915823812)) (node (lf 8389599349) (lf 8191246185913173721150) (lf 8389599349) (lf 8389599349))) (node (node (lf 103364831690892) (lf 927843786745823290) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228341791) (lf 9372081021903331885156) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 6789140487533087719438) (lf 16980353229) (lf 16980353229)) (lf 2072827)) (node (node (lf 1026913085091496068) (lf 117658348077086) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151171) (lf 1022413882771505178) (lf 118211393151171) (lf 118211393151171)) (node (lf 1908841) (lf 6789194540624220913696) (lf 1908841) (lf 1908841)) (lf 3178773))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 90119) (lf 90119)) (node (lf 10846892702916925472774) (lf 125354929586206) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035941177416278210) (lf 1130507970409906202) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 66527500738633) (lf 8117360113933724549152) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624254603) (lf 3244369) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 9371927869829187059758) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 1022431476434206768) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 8560118009296671146032) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 12819259559) (lf 138552156323916) (lf 12819259559) (lf 12819259559)) (node (lf 52232775721031) (lf 140752723771472) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 7969930296323065118788) (lf 7852564533) (lf 7852564533))) (node (node (lf 120958896832652) (lf 1026922978548154426) (lf 120958896832652) (lf 120958896832652)) (node (lf 34638576082975) (lf 1022401787203895308) (lf 34638576082975) (lf 34638576082975)) (node (lf 52232909938767) (lf 7010555459613533536270) (lf 52232909938767) (lf 52232909938767)) (lf 14020088513050675347548))) (node (node (node (lf 1597579) (lf 3211559) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 1026919677798285356) (lf 7046766631) (lf 7046766631)) (node (lf 14027399367) (lf 1130506871300915232) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899593) (lf 8191201133424225517600) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863667727) (lf 3539291) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719401) (lf 8412634130898297126964) (lf 3288719401) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 1044959920468590648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17248919785) (lf 8117450194722365145136) (lf 17248919785) (lf 17248919785))) (node (node (lf 3825410069) (lf 10604290078) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 139651802185806) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 6493974566855176880140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8523800663)) (node (node (lf 10805829775) (lf 15301640197) (lf 10805829775) (lf 10805829775)) (node (lf 4228358193) (lf 140754333827084) (lf 4228358193) (lf 4228358193)) (node (lf 140202699612319) (lf 1153035863346249742) (lf 140202699612319) (lf 140202699612319)) (lf 14093884496544902529086))) (node (node (node (lf 139271) (lf 3424565) (lf 139271) (lf 139271)) (node (lf 15637881001) (lf 1135020364117164076) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 846766896543399972) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 7010555471708161441828) (lf 1941731) (lf 1941731))) (node (node (lf 927837191354318991) (lf 3211625) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12148170899) (lf 9371972909123995729972) (lf 12148170899) (lf 12148170899)) (node (lf 14027448521) (lf 1022439173821022268) (lf 14027448521) (lf 14027448521)) (node (lf 958563) (lf 8560172056890246201400) (lf 958563) (lf 958563))) (node (node (lf 10404224882845061103626) (lf 139646903238700) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559979) (lf 139652339056726) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 1153018271025725452) (lf 1794139) (lf 1794139)) (lf 13872496543863466033208)) (node (node (lf 1318945) (lf 1135033558861054054) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1022438071222370318) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 972880879511109652) (lf 1859747) (lf 1859747)) (lf 3195139))) (node (node (node (lf 1253521) (lf 3178821) (lf 1253521) (lf 1253521)) (node (lf 59926403915789) (lf 98967723868206) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1022424878693253158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 1153042461892509732) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3539315) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 126456320278586) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 1022431477776384068) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 8191291220809935880252) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 927840488210939956) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094074925) (lf 126459138850916) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956382669815962) (lf 6789095451536813932558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141303956054201)) (node (node (lf 29140078370853) (lf 8486313008707584557086) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576645) (lf 124807857881108) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798918) (lf 1153024869035114522) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195149)))) (node (node (node (node (lf 286731) (lf 3408159) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 139648580960286) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1022435873004388378) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 7010591498306157215776) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11476885643) (lf 3490135) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 138550143057966) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 140749300326448) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958063) (lf 7305757426680649449520) (lf 1958063) (lf 1958063))) (node (node (lf 1243022086067363844) (lf 3441023) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 2023615) (lf 8043744299713359953998) (lf 2023615) (lf 2023615)) (node (lf 122610110882003) (lf 140754334449752) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114357) (lf 8191345268403510935620) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165851) (lf 13691297868) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325103) (lf 1022413881831981068) (lf 12819325103) (lf 12819325103)) (node (lf 52232909873183) (lf 7010591488410552565774) (lf 52232909873183) (lf 52232909873183)) (lf 114852565098911132447113276))) (node (node (node (lf 873787397950750852) (lf 3375405) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3825606697) (lf 981886979388424236) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 1022425977802244128) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 7969849211738563002400) (lf 909421) (lf 909421))) (node (node (lf 81605370723245044590043142) (lf 3162463) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11215841098488869093392) (lf 8486430114392524308532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 1022421581634715708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906513073) (lf 1153040263674527792) (lf 15906513073) (lf 15906513073))) (node (node (lf 5973155865) (lf 95666437472300) (lf 5973155865) (lf 5973155865)) (node (lf 136901614280873) (lf 9371972923417646891086) (lf 136901614280873) (lf 136901614280873)) (node (lf 1549287205854838808) (lf 7674566187574735667212) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 16712130775)) (node (node (lf 122606352326799) (lf 16912449541) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228259873) (lf 1022407284896333838) (lf 4228259873) (lf 4228259873)) (node (lf 1144036915530088654) (lf 1153043559927758862) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 141304358953183))) (node (node (node (lf 204805) (lf 3359035) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 1144031961552699436) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1022424878559035428) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 1153018272636338212) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 3359083) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 7600977394952135344186) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 140752723607612) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974947) (lf 7231979464182001549372) (lf 974947) (lf 974947))) (node (node (lf 12550660251) (lf 927837189676056622) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029098) (lf 9371981935014948159574) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 1153022669072302092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956299961)) (node (node (lf 10805829785) (lf 1144052852743716988) (lf 10805829785) (lf 10805829785)) (node (lf 1613893) (lf 140752723230734) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 6789122479731647971354) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3416479))) (node (node (node (lf 1646745) (lf 3293509) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 9371783754641110941742) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 1022439172344627238) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941733) (lf 8560081975002093977638) (lf 1941733) (lf 1941733))) (node (node (lf 11879587985) (lf 3424633) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675520925874) (lf 8486529196882861523002) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832836805) (lf 1044959921273897028) (lf 14832836805) (lf 14832836805)) (node (lf 2056403) (lf 1153040264479834172) (lf 2056403) (lf 2056403))) (node (node (lf 12684845197) (lf 1026919677798285319) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 136354877866086) (lf 12685107381) (lf 12685107381)) (node (lf 191323345494092) (lf 6493974567954688507918) (lf 191323345494092) (lf 191323345494092)) (lf 9445854497302812229816)) (node (node (lf 88255274378863047984037892) (lf 9297996769550045495326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 124809468690452) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 6493992592248802672672) (lf 128108608413863) (lf 128108608413863)) (lf 3326221)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 11677319212) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 140752723329050) (lf 7047028807) (lf 7047028807)) (node (lf 128108608659625) (lf 8117396142730743578656) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 9887652990688889487364) (lf 3277145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 9372062977818008420398) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945543) (lf 1022420481854636088) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718415) (lf 8191201142220318539824) (lf 17114718415) (lf 17114718415))) (node (node (lf 1761433) (lf 8925839367) (lf 1761433) (lf 1761433)) (node (lf 3825639465) (lf 9371909873022863589454) (lf 3825639465) (lf 3825639465)) (node (lf 14967054551) (lf 140754334580840) (lf 14967054551) (lf 14967054551)) (node (lf 2007269) (lf 8560262142076933308496) (lf 2007269) (lf 2007269))) (node (node (lf 34636696870927) (lf 13825515598) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866543) (lf 1022421578413490188) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364418591) (lf 7010609502809062080526) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513900345000124))) (node (node (node (lf 303109) (lf 3359023) (lf 303109) (lf 303109)) (node (lf 11879653543) (lf 1144016568389681196) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 1022439171941974048) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 7305793446681575456800) (lf 909411) (lf 909411))) (node (node (lf 113811198713999) (lf 3391845) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 8486466143189543338036) (lf 1466419) (lf 1466419)) (node (lf 1513254010252525640) (lf 891816086956720188) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248690353) (lf 1153049059767681072) (lf 17248690353) (lf 17248690353))) (node (node (lf 12416458905) (lf 112159112134700) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 9372081009808703979598) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549304248486395928) (lf 8191093036038052151308) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 2089207)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (node (lf 3825606689) (lf 846754801915494414) (lf 3825606689) (lf 3825606689)) (node (lf 1144036915261587614) (lf 828752495148040212) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 9445881521099734106302))) (node (node (node (lf 335897) (lf 3506491) (lf 335897) (lf 335897)) (node (lf 12550758563) (lf 16643981356) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688581) (lf 1022438072698765348) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859755) (lf 8560118002699601379364) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 3506539) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 8412643141396086767674) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761491) (lf 1022435875420307518) (lf 1761491) (lf 1761491)) (node (lf 679987) (lf 8117423179721670639676) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 1026916381478387758) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610379350227) (lf 7969849200743446724620) (lf 122610379350227) (lf 122610379350227)) (lf 141303956283625)) (node (node (lf 2617548835) (lf 1134993975837818910) (lf 2617548835) (lf 2617548835)) (node (lf 11953940559313576148996) (lf 124805575901204) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 6789194537325686030362) (lf 128108474179749) (lf 128108474179749)) (lf 3383707))) (node (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 113261375242286) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 846773493613166640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 7010609516003201613862) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 12819308723) (lf 113263388508236) (lf 12819308723) (lf 12819308723)) (node (lf 1098999269854691524) (lf 1022435875957178438) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1728691) (lf 1153043563014766652) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 1135006071070359604) (lf 14832377997) (lf 14832377997)) (node (lf 138551150198964) (lf 139654620758136) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103053766861) (lf 7674566188674247294990) (lf 139103053766861) (lf 139103053766861)) (lf 1040507)) (node (node (lf 125906229436579) (lf 113260301500446) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848774) (lf 1130491477735243802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 8117306070738196004896) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 837768490630152236) (lf 1384489) (lf 1384489)) (node (lf 5973352521) (lf 1130500274231050272) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915945) (lf 7010609512704666730528) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13758472331) (lf 3391835) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715618958) (lf 8412553066105004310580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1022431476971077688) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040927441) (lf 7969849220534656024624) (lf 16040927441) (lf 16040927441))) (node (node (lf 1761439) (lf 783713205506916382) (lf 1761439) (lf 1761439)) (node (lf 8120639529) (lf 125358150811726) (lf 8120639529) (lf 8120639529)) (node (lf 14967038163) (lf 1152999579327774732) (lf 14967038163) (lf 14967038163)) (node (lf 8523817079) (lf 1153043565162250332) (lf 8523817079) (lf 8523817079))) (node (node (lf 86441664369572614550798350) (lf 14630469637) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325151) (lf 1022435872064864268) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612375) (lf 8191210130727875624974) (lf 140202699612375) (lf 140202699612375)) (lf 69826975227999))) (node (node (node (lf 1613957) (lf 3260721) (lf 1613957) (lf 1613957)) (node (lf 12416524453) (lf 1144026463994478636) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 140754333990944) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1153042461624074272) (lf 811051) (lf 811051))) (node (node (lf 113811198828687) (lf 3359079) (lf 113811198828687) (lf 113811198828687)) (node (lf 3959840787) (lf 136351522422836) (lf 3959840787) (lf 3959840787)) (node (lf 1513254010252492816) (lf 972880880249536572) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153052362329948336) (lf 7969849224932702535736) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50029859659795) (lf 125353251864620) (lf 50029859659795) (lf 50029859659795)) (node (lf 94905178124558541550665754) (lf 125358687682646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043033) (lf 7010555458514021908492) (lf 136903762043033) (lf 136903762043033)) (lf 2039929)) (node (node (lf 14966579343) (lf 1117018059967332359) (lf 14966579343) (lf 14966579343)) (node (lf 1441184869865881632) (lf 1022424877082640398) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811043) (lf 882806686598234132) (lf 811043) (lf 811043)) (lf 17249067261))) (node (node (node (lf 1187973) (lf 3408193) (lf 1187973) (lf 1187973)) (node (lf 33538393350181) (lf 1135033558256893996) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 140754334023716) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 7969849213937586257956) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 3359091) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 8412697184591615311930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 140750239850558) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 1153029269363392572) (lf 2007267) (lf 2007267))) (node (node (lf 120407194820755) (lf 1135002772535476270) (lf 120407194820755) (lf 120407194820755)) (node (lf 8389107771) (lf 9150621008329054142554) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 8191345237617185357836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905641238713)) (node (node (lf 11476983971) (lf 9297942726354516951070) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 103360737280020) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003056068993060733092) (lf 7010591495007622332442) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260681))) (node (node (node (lf 5033287691) (lf 3457357) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943850287122169894) (lf 9371909855430677545006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 1022421580829409328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 7674674293757002055728) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269907) (lf 3416479) (lf 1269907) (lf 1269907)) (node (lf 16577454265) (lf 9150566957436944203852) (lf 16577454265) (lf 16577454265)) (node (lf 134155184259268) (lf 140754334302278) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121131109) (lf 8191345265104976052286) (lf 8121131109) (lf 8121131109))) (node (node (lf 120957017735308) (lf 981886982274367546) (lf 120957017735308) (lf 120957017735308)) (node (lf 8523341883) (lf 124805308178464) (lf 8523341883) (lf 8523341883)) (node (lf 1810637) (lf 1153011674090078222) (lf 1810637) (lf 1810637)) (lf 2089211)) (node (node (lf 8412526037914533249156) (lf 8486466131094915432478) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 1022418280818081818) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 6936768493214165762080) (lf 66527500755045) (lf 66527500755045)) (lf 3195157))))) (node (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 126454441230366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575462789314) (lf 1022424877887946778) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500738601) (lf 8191147090228696973344) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403045515) (lf 3260753) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 125356003328046) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 1022435874480783408) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958119) (lf 1153022671488221232) (lf 1958119) (lf 1958119))) (node (node (lf 1243006692703223812) (lf 3359103) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564851) (lf 139651667968076) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151174) (lf 140754334384208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 8191291225207982391364) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302559) (lf 1116994971095728186) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 1022405085738827788) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451415) (lf 7674638246268285353998) (lf 69825364451415) (lf 69825364451415)) (lf 14020088513050675347516))) (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 1135006070465789996) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 16712016073) (lf 8560136014899087638560) (lf 16712016073) (lf 16712016073))) (node (node (lf 81604190059559036492267526) (lf 3195229) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719377) (lf 9298077846437966217268) (lf 3288719377) (lf 3288719377)) (node (lf 8781587041621250719886) (lf 140752723574840) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906709713) (lf 1153029268558086192) (lf 15906709713) (lf 15906709713))) (node (node (lf 5972893717) (lf 10603446279) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 8486529207877977800782) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 6789122472035066576908) (lf 1777753) (lf 1777753)) (lf 7986798679)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (node (lf 4228358177) (lf 124804099375118) (lf 4228358177) (lf 4228358177)) (node (lf 140202699579599) (lf 1153040261392826382) (lf 140202699579599) (lf 140202699579599)) (lf 14093884496544902398014))) (node (node (node (lf 204807) (lf 3473717) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 14362001452) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1022420480512458788) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 7231916400593078714404) (lf 1941707) (lf 1941707))) (node (node (lf 927837191354310794) (lf 3228009) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1532083) (lf 9371981916323250487348) (lf 1532083) (lf 1532083)) (node (lf 14027448465) (lf 1044938474623098940) (lf 14027448465) (lf 14027448465)) (node (lf 958547) (lf 1153030368606601272) (lf 958547) (lf 958547))) (node (node (lf 10404368998033136959498) (lf 810743599364210734) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105016045559963) (lf 9371972927815693402198) (lf 105016045559963) (lf 105016045559963)) (node (lf 52233044189211) (lf 7010591487311040937996) (lf 52233044189211) (lf 52233044189211)) (lf 13872496542763149099064)) (node (node (lf 2214846489) (lf 1135043454465704056) (lf 2214846489) (lf 2214846489)) (node (lf 13624729795) (lf 999877189246369806) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 140750105313300) (lf 1876069) (lf 1876069)) (lf 3260675))) (node (node (node (lf 1384593) (lf 3195205) (lf 1384593) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 9371756733043346669614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 1022425978204897318) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 1153049058962374692) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 136351925076026) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832836819) (lf 1022435875822960708) (lf 14832836819) (lf 14832836819)) (node (lf 2023635) (lf 1153035866433257532) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 981883683739484212) (lf 10805797005) (lf 10805797005)) (node (lf 8389107765) (lf 136354743648356) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 7010456380421731205134) (lf 1810525) (lf 1810525)) (lf 136904835801273)) (node (node (lf 55528894308389) (lf 9371756724247253647390) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369609413) (lf 124808529051668) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798886) (lf 8191210137324945391642) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244301)))) (node (node (node (node (lf 548875) (lf 3178785) (lf 548875) (lf 548875)) (node (lf 11745435815) (lf 8486529181489698734110) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 1022439171539320858) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757233557544) (lf 7231952427191074488352) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13624369291) (lf 3178841) (lf 13624369291) (lf 13624369291)) (node (lf 105015105904783) (lf 139649654702126) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 140752723509296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 7674692308155511570480) (lf 17114718439) (lf 17114718439))) (node (node (lf 1253523) (lf 3473791) (lf 1253523) (lf 1253523)) (node (lf 2023591) (lf 117661569302606) (lf 2023591) (lf 2023591)) (node (lf 14564384979) (lf 1044959923018727518) (lf 14564384979) (lf 14564384979)) (node (lf 16980549861) (lf 8560226107782356140102) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121423) (lf 1026932874152804428) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 1022418279878557708) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451359) (lf 7231952417295469838350) (lf 69825364451359) (lf 69825364451359)) (lf 141304224522429))) (node (node (node (lf 1089541) (lf 3440941) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 12482723884) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 1022431475360464928) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 8117423164328507850784) (lf 893027) (lf 893027))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702697) (lf 9150512901047276126260) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 1130507972691607612) (lf 1712209) (lf 1712209)) (node (lf 17248886993) (lf 8191345257408394657840) (lf 17248886993) (lf 17248886993))) (node (node (lf 1319065) (lf 98964972404780) (lf 1319065) (lf 1319065)) (node (lf 136901614280857) (lf 9150621001731984375886) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549304248486510616) (lf 1153009474932572172) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2040055)) (node (node (lf 122608365609119) (lf 16912523388) (lf 122608365609119) (lf 122608365609119)) (node (lf 4094107697) (lf 1022408384407977998) (lf 4094107697) (lf 4094107697)) (node (lf 1004422578034032798) (lf 1153049057485979662) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 141304358756543))) (node (node (node (lf 204817) (lf 3391803) (lf 204817) (lf 204817)) (node (lf 11745452195) (lf 14630469676) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 1022425978070679588) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 7010591500505180471332) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3391851) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 140754334220348) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7305766440476973973564) (lf 974931) (lf 974931))) (node (node (lf 14698143899) (lf 963865986695086126) (lf 14698143899) (lf 14698143899)) (node (lf 9224227824150620029082) (lf 9372081014206750490710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 7010609501709550452748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905775456473)) (node (node (lf 10805829777) (lf 837756396002181150) (lf 10805829777) (lf 10805829777)) (node (lf 55530505183301) (lf 140754333843470) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 6936696432321592819738) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3482023))) (node (node (node (lf 1646761) (lf 3342661) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 112161863598126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301325) (lf 1044959919260631078) (lf 121510062301325) (lf 121510062301325)) (node (lf 2072813) (lf 1153018272770555942) (lf 2072813) (lf 2072813))) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296319140) (lf 9298185936127558189114) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443482329) (lf 140752723673156) (lf 16443482329) (lf 16443482329)) (node (lf 2056371) (lf 8191345264005464424508) (lf 2056371) (lf 2056371))) (node (node (lf 14832328845) (lf 1035926879268028468) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021045) (lf 138553901154406) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 6789122473134578204686) (lf 14832853197) (lf 14832853197)) (lf 9187586568371679461560)) (node (node (lf 88255274414891845003001860) (lf 112160789856286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 127558583386132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 6789140497428692369440) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1116988373152940076) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 1022407286104293408) (lf 5436416069) (lf 5436416069)) (node (lf 16712016103) (lf 8191183119025716002848) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797105876965343236) (lf 3293529) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 9372080992216517935150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 1022421581366280248) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 8560136023695180660784) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302675) (lf 95666437472263) (lf 1302675) (lf 1302675)) (node (lf 3825639449) (lf 119860592590926) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 5903597691702104670220) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 8191345275000580702288) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 1026933973664432206) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551866527) (lf 1022424876948422668) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364353055) (lf 7674692289463813898254) (lf 69825364353055) (lf 69825364353055)) (lf 9445872513899808129212))) (node (node (node (lf 565253) (lf 3408175) (lf 565253) (lf 565253)) (node (lf 12416524455) (lf 13690830892) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 1130525562998865952) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 8560172043696106668064) (lf 909387) (lf 909387))) (node (node (lf 96217938911371) (lf 3424613) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 1022425979681292348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362330144976) (lf 7010609525898806263864) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14563942553) (lf 360453) (lf 14563942553) (lf 14563942553)) (node (lf 34638576115739) (lf 119861129461846) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384969) (lf 1153011673955860492) (lf 14564384969) (lf 14564384969)) (lf 16577781975)) (node (node (lf 105014032031887) (lf 17046683655) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441185969646010416) (lf 1022420479036063758) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 827491) (lf 846773490995822612) (lf 827491) (lf 827491)) (lf 9445881521099733975230))) (node (node (node (lf 598041) (lf 3522875) (lf 598041) (lf 598041)) (node (lf 12550758539) (lf 16912449580) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 1022439172210409508) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056395) (lf 7010609514903689986084) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 3539307) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794259) (lf 1022439173955239998) (lf 1794259) (lf 1794259)) (node (lf 111830139851395718072385586) (lf 8191210156016643063868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 1035923580733145134) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 122610379350171) (lf 1153025967607234572) (lf 122610379350171) (lf 122610379350171)) (lf 141303956283609)) (node (node (lf 11208532131) (lf 7527055295275178770462) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512800755716) (lf 124805710135316) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041039229124) (lf 6936768489915630878746) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178761))) (node (node (node (lf 1812045835) (lf 3260743) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994319) (lf 8486430111093989425198) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1022420481317765168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 1153024869840420902) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 1515699) (lf 9150512914241415659596) (lf 1515699) (lf 1515699)) (node (lf 120960776290500) (lf 1022439174492110918) (lf 120960776290500) (lf 120960776290500)) (node (lf 9224480056518695862450) (lf 1153049060572987452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607393) (lf 1144013270325116980) (lf 14832607393) (lf 14832607393)) (node (lf 1564735) (lf 139654889193596) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 8191075022739054264334) (lf 14832853197) (lf 14832853197)) (lf 1007707)) (node (node (lf 125906229469349) (lf 9371873817837565493278) (lf 125906229469349) (lf 125906229469349)) (node (lf 118211393167559) (lf 1022407285701640218) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076843046387410583718) (lf 1153011675298037792) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 918833285130780716) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1022418281220735008) (lf 7047094345) (lf 7047094345)) (node (lf 16712016101) (lf 7305757417884556427296) (lf 16712016101) (lf 16712016101))) (node (node (lf 13758505101) (lf 3440987) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 9297996781644673400884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 1022435875017654328) (lf 122609439662223) (lf 122609439662223)) (node (lf 17248936145) (lf 8117423173124600873008) (lf 17248936145) (lf 17248936145))) (node (node (lf 117658348617874) (lf 810734803271188510) (lf 117658348617874) (lf 117658348617874)) (node (lf 8120639513) (lf 126457662455886) (lf 8120639513) (lf 8120639513)) (node (lf 14430134471) (lf 738667307118788620) (lf 14430134471) (lf 14430134471)) (lf 8121147495)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (node (lf 140200551768223) (lf 1022439170599796748) (lf 140200551768223) (lf 140200551768223)) (node (lf 122610245099679) (lf 1153025967741452302) (lf 122610245099679) (lf 122610245099679)) (lf 69826975096895))) (node (node (node (lf 122887) (lf 3309873) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 13825065004) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1022408385884373028) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 1153043561135718432) (lf 614443) (lf 614443))) (node (node (lf 783713206245908618) (lf 3424615) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482931) (lf 138550545711156) (lf 1482931) (lf 1482931)) (node (lf 1513254010118275088) (lf 1022435875286089788) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1153052362061512880) (lf 8117423177522647384120) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 50031738740763) (lf 126452763508780) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550600218) (lf 126458199326806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885001) (lf 7231916387398939181068) (lf 16711885001) (lf 16711885001)) (lf 66527500640313)) (node (node (lf 14966841503) (lf 1135032459349426276) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1022425976594284558) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 1044936275599491092) (lf 1876195) (lf 1876195)) (lf 17249067257))) (node (node (node (lf 1253509) (lf 3473729) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 1135043453861691436) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 1022413883576811558) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 8191210142822503530532) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3391859) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 9150566947541339553850) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 140752723623998) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 8191246184813662093372) (lf 2007251) (lf 2007251))) (node (node (lf 102815008776331) (lf 1144009971790233646) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504365) (lf 9371981937213971415130) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 140747017977870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 136905641107641)) (node (node (lf 8338730055520019054755) (lf 6862999530218191224862) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 124807186710548) (lf 15369543875) (lf 15369543875)) (node (lf 9003074083391570215076) (lf 1153022670011826202) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293449))) (node (node (node (lf 9597722763) (lf 3457359) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 119858445107246) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 1130507971886301232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927727) (lf 7969822198936891752496) (lf 7449927727) (lf 7449927727))) (node (node (lf 1466515) (lf 3441021) (lf 1466515) (lf 1466515)) (node (lf 1515687) (lf 125358016593996) (lf 1515687) (lf 1515687)) (node (lf 134155184308420) (lf 1022435876628267088) (lf 134155184308420) (lf 134155184308420)) (node (lf 8121131061) (lf 1153042463637340222) (lf 8121131061) (lf 8121131061))) (node (node (lf 120958896832666) (lf 12482723845) (lf 120958896832666) (lf 120958896832666)) (node (lf 4228243487) (lf 138001326563388) (lf 4228243487) (lf 4228243487)) (node (lf 2072797) (lf 6936723447322287325198) (lf 2072797) (lf 2072797)) (lf 2056411)) (node (node (lf 1026919682161262724) (lf 9371909846634584522782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127008023044291) (lf 846761398985261082) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 7010555469509138186272) (lf 57731273498665) (lf 57731273498665)) (lf 3227925))))) (node (node (node (node (node (lf 548871) (lf 3244315) (lf 548871) (lf 548871)) (node (lf 10847144904496058220550) (lf 136350046027806) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575865450695) (lf 1022425977399590938) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13282128667113555558440) (lf 1153018272367902752) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3342673) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 126455514972206) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 1022439173015715888) (lf 52232104534031) (lf 52232104534031)) (node (lf 2089199) (lf 7010609521500759752752) (lf 2089199) (lf 2089199))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466535) (lf 9150611993433217990732) (lf 1466535) (lf 1466535)) (node (lf 12618104422856315822162) (lf 1044959922616074328) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712114405) (lf 8560226106682844512324) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022454287) (lf 1135009369605242938) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705567) (lf 1022407284762116108) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938719) (lf 8191147080333092323342) (lf 52232909938719) (lf 52232909938719)) (lf 14020088513050675216444))) (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 3825541157) (lf 1144013269854748716) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 1130507970812559392) (lf 15638012103) (lf 15638012103)) (node (lf 16712016041) (lf 1153024869437767712) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370651179753903570950) (lf 3244381) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288703017) (lf 113261777895476) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 140754334187576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919761) (lf 1153030368069730352) (lf 17248919761) (lf 17248919761))) (node (node (lf 3825475609) (lf 1026907585385365534) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 9150611994532729618510) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 6936696424625011425292) (lf 66526426882121) (lf 66526426882121)) (lf 17114800375)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (node (lf 4228325425) (lf 1022401787338113038) (lf 4228325425) (lf 4228325425)) (node (lf 140202699579551) (lf 8191345238716696985614) (lf 140202699579551) (lf 140202699579551)) (lf 14093884496544365527102))) (node (node (node (lf 335879) (lf 3522869) (lf 335879) (lf 335879)) (node (lf 3154485291) (lf 1026938369496236076) (lf 3154485291) (lf 3154485291)) (node (lf 14698537163) (lf 1130506871569350692) (lf 14698537163) (lf 14698537163)) (node (lf 1941675) (lf 8191147092427720228900) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 9372062981116543303732) (lf 1466531) (lf 1466531)) (node (lf 14027432137) (lf 1044959920737026108) (lf 14027432137) (lf 14027432137)) (node (lf 958515) (lf 8191345261806441168952) (lf 958515) (lf 958515))) (node (node (lf 10671579283) (lf 837765197128482862) (lf 10671579283) (lf 10671579283)) (node (lf 103916399583387) (lf 9150621006130030886998) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909840411) (lf 7231952416195958210572) (lf 52232909840411) (lf 52232909840411)) (lf 141303956300009)) (node (node (lf 2214846481) (lf 1144050653720461432) (lf 2214846481) (lf 2214846481)) (node (lf 14161600707) (lf 1022439170734014478) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 140750239547412) (lf 57731139018789) (lf 57731139018789)) (lf 3293443))) (node (node (node (lf 1646737) (lf 3227973) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 102266258800686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 112713566560397) (lf 1022431475763118118) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 6789194543922755797030) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3375481) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571364) (lf 138550948364346) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564352197) (lf 1022438074846249028) (lf 14564352197) (lf 14564352197)) (node (lf 2023603) (lf 8117540273311982485564) (lf 2023603) (lf 2023603))) (node (node (lf 12684894363) (lf 12080685108) (lf 12684894363) (lf 12684894363)) (node (lf 8389107757) (lf 138553766936676) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605901) (lf 8191048001141289992206) (lf 68725718605901) (lf 68725718605901)) (lf 9445854497302812360920)) (node (node (lf 55528894341157) (lf 8043618172535514284062) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 124809065988116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 1153025968546758682) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260685)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 15503532199) (lf 9150620975343705309214) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 1130525562596212762) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 7674674284960909033504) (lf 15638257893) (lf 15638257893))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 9371972905825460846638) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609573945547) (lf 140754334122032) (lf 122609573945547) (lf 122609573945547)) (node (lf 16040911055) (lf 7969840213335401267248) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429659283) (lf 3506559) (lf 14429659283) (lf 14429659283)) (node (lf 1107989974287270054) (lf 8412679181188222074958) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881991) (lf 140754334498910) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 1153035867104346182) (lf 2072821) (lf 2072821))) (node (node (lf 52229017165839) (lf 1035940071326973957) (lf 52229017165839) (lf 52229017165839)) (node (lf 17114325179) (lf 846753702403866636) (lf 17114325179) (lf 17114325179)) (node (lf 69825364418639) (lf 8560117990604973473806) (lf 69825364418639) (lf 69825364418639)) (lf 9445872513900345131228))) (node (node (node (lf 106501) (lf 3457325) (lf 106501) (lf 106501)) (node (lf 7046897705) (lf 1026922976333217836) (lf 7046897705) (lf 7046897705)) (node (lf 14564335817) (lf 1022435873407041568) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8191210140623480274976) (lf 893003) (lf 893003))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 9298086853637220974644) (lf 11879702673) (lf 11879702673)) (node (lf 44535523156041) (lf 882808887701962812) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248886961) (lf 1153042462697816112) (lf 17248886961) (lf 17248886961))) (node (node (lf 1515673) (lf 98959536521223) (lf 1515673) (lf 1515673)) (node (lf 1116994424494424216) (lf 9298194954321929224270) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900403601495359512) (lf 7010501415318493364236) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 17114783975)) (node (node (lf 10671579279) (lf 16912449543) (lf 10671579279) (lf 10671579279)) (node (lf 4094107681) (lf 1022413881966198798) (lf 4094107681) (lf 4094107681)) (node (lf 1144036915530088606) (lf 855768595756695572) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 140204310257855))) (node (node (node (lf 335889) (lf 3440955) (lf 335889) (lf 335889)) (node (lf 12550791339) (lf 15301640236) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 1022431475628900388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958059) (lf 8117396144929766834212) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3441003) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 8043708259921224646714) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1022424880303865918) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 7674701321951836094524) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 981880385204600878) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 125358956118106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 8191201122429109239820) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 136905775456441)) (node (node (lf 88521290481808) (lf 10603560990) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953832472922519257092) (lf 124804904730644) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 134705812644037) (lf 7010483408616565243930) (lf 134705812644037) (lf 134705812644037)) (lf 3514795))) (node (node (node (lf 900812294652559492) (lf 3162439) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 1433647) (lf 9298077843139431333934) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 140752723427366) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 8560118003799113007142) (lf 1941709) (lf 1941709))) (node (node (lf 14027202705) (lf 3473785) (lf 14027202705) (lf 14027202705)) (node (lf 1098981675319574692) (lf 9371972912422530613306) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443449541) (lf 140754334285892) (lf 16443449541) (lf 16443449541)) (node (lf 1859795) (lf 1153042463503122492) (lf 1859795) (lf 1859795))) (node (node (lf 14832607387) (lf 1116991672560844852) (lf 14832607387) (lf 14832607387)) (node (lf 16980091067) (lf 139653412798566) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 6936696425724523053070) (lf 16980353243) (lf 16980353243)) (lf 2056315)) (node (node (lf 99517145063587) (lf 7896134291938117009438) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 17181728788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 6936714450018637217824) (lf 135805189808295) (lf 135805189808295)) (lf 3211535)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 1135002771930857516) (lf 15503581351) (lf 15503581351)) (node (lf 5973286981) (lf 1022408385615937568) (lf 5973286981) (lf 5973286981)) (node (lf 15638257833) (lf 8560118000500578123808) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 7600896326860307644468) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945487) (lf 1022424879901212728) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040714415) (lf 1153024870511509552) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429708435) (lf 117656670355463) (lf 14429708435) (lf 14429708435)) (node (lf 8120639541) (lf 9298140911126400680014) (lf 8120639541) (lf 8120639541)) (node (lf 14564384967) (lf 6051171644292049518604) (lf 14564384967) (lf 14564384967)) (node (lf 2007221) (lf 1153043564356943952) (lf 2007221) (lf 2007221))) (node (node (lf 52231030431771) (lf 14362386518) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 1022425976460066828) (lf 12819226783) (lf 12819226783)) (node (lf 12913148743045081579550) (lf 8191201123528620867598) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 9335178535360133824700))) (node (node (node (lf 1155205) (lf 3457327) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 1117004865827602476) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1044959918857977888) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 8560181050895361425440) (lf 909355) (lf 909355))) (node (node (lf 113810124955787) (lf 3457381) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187603) (lf 125356405981236) (lf 3557187603) (lf 3557187603)) (node (lf 12396576851988690042896) (lf 936852083230507068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153052362330144944) (lf 1153024871048380472) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14564139161) (lf 1089580) (lf 14564139161) (lf 14564139161)) (node (lf 32439015923739) (lf 9298140915524447191126) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 6789194529629104635916) (lf 16711885015) (lf 16711885015)) (lf 2023655)) (node (node (lf 122606218076303) (lf 1035953267547095140) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010400) (lf 855762001170251790) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 843875) (lf 855780690384781332) (lf 843875) (lf 843875)) (lf 9408965512754617893054))) (node (node (node (lf 598057) (lf 3350935) (lf 598057) (lf 598057)) (node (lf 837765199679471754) (lf 17046683692) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688525) (lf 1044959919126413348) (lf 51132458688525) (lf 51132458688525)) (node (lf 2056363) (lf 8191201135623248773156) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 9371909862027747311674) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 1130525565012131902) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 8560145037491505184828) (lf 2023669) (lf 2023669))) (node (node (lf 14698373275) (lf 1116988374025961518) (lf 14698373275) (lf 14698373275)) (node (lf 4094124085) (lf 139652607492186) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 8191237151226128269324) (lf 122610245066907) (lf 122610245066907)) (lf 141303956283577)) (node (node (lf 11476967587) (lf 95668115193886) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 124806381305876) (lf 13490495683) (lf 13490495683)) (node (lf 9003074085041039229092) (lf 7010555466210603302938) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211529))) (node (node (node (lf 5033271307) (lf 3293511) (lf 5033271307) (lf 5033271307)) (node (lf 34637770711055) (lf 117659421818926) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1130506872374657072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 6936804530807277813808) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 3375485) (lf 5570207763) (lf 5570207763)) (node (lf 12819308711) (lf 117661435084876) (lf 12819308711) (lf 12819308711)) (node (lf 134155184308434) (lf 1044959921408114758) (lf 134155184308434) (lf 134155184308434)) (node (lf 2007157) (lf 1153029269497610302) (lf 2007157) (lf 2007157))) (node (node (lf 14832607373) (lf 918836587491065914) (lf 14832607373) (lf 14832607373)) (node (lf 4228341807) (lf 9371981942711529554020) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 1153009475066789902) (lf 16980353243) (lf 16980353243)) (lf 1007675)) (node (node (lf 810740302977712260) (lf 8043744273325080887326) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127007486189767) (lf 1022408385213284378) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 6936723457217891975200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 3288670247) (lf 927840484519739436) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 846764697520144416) (lf 7047159881) (lf 7047159881)) (node (lf 15638241481) (lf 7969840204539308245024) (lf 15638241481) (lf 15638241481))) (node (node (lf 918813498284261508) (lf 3473755) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450033) (lf 9371783757939645825076) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 999900278990553144) (lf 131406606491791) (lf 131406606491791)) (node (lf 17248936113) (lf 8191210149419573297200) (lf 17248936113) (lf 17248936113))) (node (node (lf 1253401) (lf 837756401035460638) (lf 1253401) (lf 1253401)) (node (lf 11511308765289616048152) (lf 136353267253326) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967038151) (lf 6493947545257412608012) (lf 14967038151) (lf 14967038151)) (lf 8121147479)) (node (node (lf 88521357615247) (lf 14630469639) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 1044959917515800588) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 1153029266276384782) (lf 140202699612367) (lf 140202699612367)) (lf 69826438225983))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 12416589993) (lf 1026933971449659436) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022413883442593828) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 6789194542823244169252) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927828394321764490) (lf 3457383) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (node (lf 14027448525) (lf 1022438074309378108) (lf 14027448525) (lf 14027448525)) (node (lf 1153051262549885104) (lf 8191210153817619808312) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 50031738707987) (lf 136348368306220) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178115550791936065562) (lf 136353804124246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711884953) (lf 7674638245168773726220) (lf 16711884953) (lf 16711884953)) (lf 13872496543863466164312)) (node (node (lf 122608365592719) (lf 1144039658604183652) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 1022431474152505358) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 140749836845076) (lf 1892579) (lf 1892579)) (lf 17249050873))) (node (node (node (lf 1384581) (lf 3522881) (lf 1384581) (lf 1384581)) (node (lf 33538393350157) (lf 1144050653250650156) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458639373) (lf 1022418281623388198) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389501029) (lf 1153025969217847332) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3424627) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 9371927876426256826426) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 140754334236734) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 1153030368875036732) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820747) (lf 837768495663366196) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570860085) (lf 9298276025712291807322) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029609626) (lf 5903651735997144842254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141303956185305)) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 124807320944660) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 7010609509406131847194) (lf 1892455) (lf 1892455)) (lf 3326217))) (node (node (node (lf 10403029131) (lf 3178833) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 9150566940944269787182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 1022424879364341808) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 8117396151526836600880) (lf 8523735119) (lf 8523735119))) (node (node (lf 1728659) (lf 3473789) (lf 1728659) (lf 1728659)) (node (lf 16577405095) (lf 126457528238156) (lf 16577405095) (lf 16577405095)) (node (lf 1761367) (lf 1022439175163199568) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 1153043563148984382) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853200012) (lf 12483338298) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8523341871) (lf 1022395190134030348) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1153012773601722382) (lf 16980353229) (lf 16980353229)) (lf 2056379)) (node (node (lf 1026919682362613892) (lf 119857371365406) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 1022420479841370138) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 7674638256163890004000) (lf 66527500755017) (lf 66527500755017)) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p36952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e283fc6b10766323a83dd07b20fd421e36c86e120da421629f876a96571b8436c906d0ed614fc36c86e120da1da4832877b0efe329c31286270caa192c83783b30752323c66f86b101c20abc6828bcd073e06f45958d0ea10714dc840c5ab1a1d2c3e2c28589161d41fe4d2806e9657129c2428b2aa0fb205c3eb507b8efa1dec26284c916362da457e8fcf169d1f6e3ed810511ae1ffa83cc5331f3f01647cf8892a0e741cc3ec5077883604a429984bd20eb2244839c8e5110541c66828655007600dc23b8cef1746116c4c6481991ca2062837c9bf00dd41963bf906506e541b63bf832506e541ae071806ea0d33cc41da5067826e01ba588c5891621419637486e10e1618743b482e30bad418e1248361067941863458298a0bf04ac283505d8ef215f47955053867a414c2a8505b89b60f1c2005059861e415e07d84fd825e047227ac4f50dba13f282ac2cd05963f127eac77b0d2a3f52829c85510c2228a828c77b0e5e1a343d94f498ef21c3c7a4504f81d6073a826c8ed11113c7626a8f1ca09704dc11f904981de01ba823c86110a922fe46c88be906f18fc41b8850a08b1a0c0519043854209f2820c3ff0be140fe482884b0f471dcc3d186cf067140f67b888f69eef1ddc1bc813d20760cec31e8f76a0770de479a45e78b6e179a81cc7210cf21e8281bc0e1017d40d632886ef0ac140ce1f585e2a0630f64015502f847e0cba79fc77f0c8e3cfa816c36720570a841dc5029887a11ca813c42d00dd409622084d50ada1582811c77f1e4e0d4479482cb059a3f22810c36f0efe15f43368f2a900b23cc402501f9f3e0162793c77f0cb2094c12a8f26909322b4424501d899e141a80dc5eb0c514066088806e8fa71f4c41550178cde1ad280ac8d10c7d404e34387b0a0231a2c14a500f8e621ec2806c7710e461e927e3c77f0de60b2c1668fc70ac523e63bf855d0de60d4a3e5c7cb11f13ee63ba84390cca3ee2805c7d311ee1e12804c24f0cb5401e7e2865aa00b02ec253500387ca11ca800c14b1fd53ffe36f86f309ed3ff610b85f29ff7241c44c4ff98ee61e9a7fbc3ff1e453fd633f87a69fe723e447d885a9fe309540ae8fc09fdf052c7e0c38d0efe3f027f6c70f09ed3ebe3bf82c51f5d3fae3bf82c5071a0d327f4c77f072a3c7a7f3c4d709b200aa7f2c77f072a1eda7f1c24105613f86224844500553f7e3b987831fbb20e47edc7730e4219e43d14fd98b7e1a3c1ff87350bed3f5e3dd87b29fab0e4c3d94fd387321eca7e8c5bf0b860862465c7d3119618fa450c63f11ee241c46547cf8f9e22827e7c6650ace3f362c487731ede1e0c47b87d3113224147b04f6f8b1210ec33f87730d821b143d08f6f0a913f2e47d889a9f9311347e3c44b00553f16221843f00553dbe7b7889a9f8722f44854fc1858a0d4a7dfc5c10b8600aa7dec4db0b3a158a7ddc7230b1e1e8243dc8d910f53ee648487cb113624143e988f70ace1e0c36285489f6f1dcc3d14fb5858a1dfc1c6824f1f593ece2de870d0ce2175a7d8c0a1094920e67d489048fa31f4441c47cd8ee61f3245ec8ed11792336466863e8bcf0fac2f347cd848e0dfc3e6483791b223423e6c7a9121a1f3441b82a104f53ebe1c6834a8f431dcc3d04fad82960d4a7d5c8991f53241c47b4fa791b220da7d2c83711b224327d1c0c50186007c7d0c06302393e7e46b87da9f3b0b2407f86f49f370f0420144678076020c233809e85e300e411881d503f50b9e17386df05e13e663fd8f9791ea203a7cac4db0ab93e4e15f834a9f231ce408e4f238e6e3c8a285c50b0a221bd27c7c1d503f138de38b82ea9c6b16f42e083e69c6738cc71b840d1c6938ce20984191c653e3624c83c508013e267c48f8b080e101424983c108e53e2e210842308e53e2624c8f209f0f00dc237809e9f0b08d40374f838882196a7c0c42700dd3dfe0b882ee902f23d440b4f7d8266073a437c8f310dd3dee3b88f790a9a0cec44c86c70fa623dc3c54f798ee2212c42987d30f9e23dc450854b0a9a1b14317878a83370e0c051819a9eef1b4c2a74f75886201ba316c62d0f1623dc3e9884b11b60ce431d86d48c5b18b431886d50672237c476884e9ee71a5c2554f71920e212a7b7c7cb12113c9679285629edb3b2c6a6845b1d9d3dae3b983850d02092c3d38f5106793d1e2da87030cc63d1a7b4c2bf05dd3d9e2de85d49ecb1ce437a4f638efa11042b04f618ee619fc21d87a10d9a152242fc7d110bd3d7e21587669ebb04f41a04f5b8f1218c419c4f598efa136c2cc84470ab53d5e3be84db0b32111c2b14f558b7a0f942ee4f538e02199c1b487849e9b1dfc162834a9e8b1dcc7a9484d8ee63d343e988f71e8a21343e589091ea71e943d386c10c561e127a2c33b0d8e3d127a8c9091e9f23ec4264f4d8ee6212c482833b0d9e1e927a5c2b506713d262be878e9e8f079c2e64f45867a18c43c24f438ee6226444d87d30f9623dc48487830c561e827a0c5f90e813cfe16283509e7b1dcc34082470f463cee31f8909119b23ec4664f398df219943c24f378dfa0c5c3a14f358eea04f419e4f3385421a041bf83b50f463cc642c8f2f920e2412796c66706ce1e22795c70f0f2d3ca62b086f306a13c9e2b08f2589c2138c0154f238b7e1a4410b85f69e430f142044f1f8e661eda78ec56f0ab5) (ReplayFast.packedGroup 6 0x20dc6fa89ad0e0200ec448805b00be0ac4857825912a624ec4db836506fe199c7ee42598cbe42c40f383690b6a016c02f82b10e021dc401b803900761e1472c8e611a6a392c47f8259054223640ba895511a2398c33c863f08be10d423d8948906f14c43968df5215200ec4488837137d42a602e805b202637b40d681ce906f0b3c4d6805b0072017c29885b50cbe42a41588373215e20da854c72d00b600e402f90a512ba0ac48544df5807622446fa89a4a157199c7ee89b69beb1cb44d68701059e016c02f85310cbe0ac485790ab06e637d432f85b5007220de41b83692167079c72c48378036005c12b8771128624c4495893d0d0e0d6c12582b506ee19f432d8339086a20da855c05b00be0ac432f8701214a42ac6fad0b106d2079c01c8df51c960a841d58fdd12a942c6380892b127a0d941bf8fdca15f1854856c6850d6d42ae02d805f056200e44ae90a992860a840f38e4aa14b0e3c6f6503f8e121da27d4c7851f5240fa780d0a51dad3bde78085c71ded21f646c887ca14f0dfc1bd8946a14b171c765491b8ee21c8433c8fdd0f0a0dfc1c088f71236241c08d8161120a25344a790a38b0a1e82850c0370032005c0c181790aaa058a805d00b1095427e481885f07693f763b88fdd0f0942763b284f8a0e7079c839509b856a0b6284cc9111fb5425e26a84faa12b00e4848c2bf06d60bba847c2d9116f22dc46c8844a0f725cc7cbc70b1f2d41ce38185b50cc60a8412383630b96099c416c8b511da20b2653c2a1194d41b632786ba9f2f00e415e8f969067241c4194f97864a0bb270bc21d18d935a683d80589a430a0c14483529a2f348401b80391a2e03446b44d21806e00e46904ded8d0e1eca690c0cb01923482689c6850be5341601c803b1bda385c2e38e0c99df3dc442c4ca7848e09ea62dc4d50ae213ea448c5bd112130ee162830e91231c1c30e85d49113016c02f82b08a6314c401b803b0caa224423b8037007622244c548918a62344c3588890974714dc2914891926e00dc01c8890945f236445b4891991e316c12e8ba291133414677845b17451fb601e88f30fda029a40ac03d06f20ddc05547d98ef61dfc144839e8edf19e42f146ed91ca1f6402c46e1910e072442b88148db312ec29dd07300b114c629886d90dc241b468986270c963e5c35d8a2f111242442fc876f0dda30ec29d87651a162244653507d80b241f40f44d0b8dfe197c2da82ed05d6077c1aa85cb0f0a33ee45a88ed11f922463bf837311212cde3f688f3101a0722448c3af199914ee68286d90dc2424461d80d90e76342c20d81290976220c47288910a6514c636c86e120da344c313864b1f2e1aec84886150e7611fc6828c3b01b214ec3b58d0b025214c4203908f01c22cda298cd051a16106c23f84ff0a6222444728883097a33ec84780e1210304bc0374cfb88a2100c7cd802319de116c5d180e7013d14ee6828cfb0a7601bc0708bcd211e12142878d0e99f7341423f877d0ef6101c67d84812101424e1428218a12341943b5907f826641fa46ec8fb11ba1b52847cd0519f6120c5e64f97945e222468985f920da3e5c36c86ff0cbe16d43b786eb09f213dc1e585650b9222d447688fd0f051f6e3ed8058a11b421c082908b911e1fee47a87faa113159c5825087882e14ca841c059012641ee80e87d69f2f1ac43b2907b01da329c7cb8c8ea0f71d943588627194e323c03781351f2f0ecc61d4c47988e2c8c2c18b42988f16142c48b0c96672d5c518cb150b1e2cd2444cd130c4e41b4370864b0db2222435d8b330ed628c462386e10db21dac3be877b098a420a518c6e10db21dac51884c5188f14fc0374a318dc21b643b5853714611f8e7cb87e2969b10142554b338c96222435d8d130c4e41b432b8b3306ea0ca403780e305321dec3bf8b4d15e20dfc5344b4d86f641ea59bc32900dd2cce17c8cde91bf23b446f86d4908323ec4204b1791ca2242588c80d158323cc3f64a9d912223944084a318efa1dec5188b611666160c5a64a3194622c4459b4a318b0a163c58b48899a2628bc44486270dc21b643b583250b8a1dfc1b981ff158228c454e81e706c6311a560c77f06e62b045128357199922263bd888916e941ee1bb8a94a0e3220480ec8f50fc522263be8b551a261ac430a862720da1dbc32a864b0efe2db429f806f01c222242c08589094e2c82444cae706f61c8433c85250f52242c47688890a6e40745a05065826a41fa689ca2f20da1b8432586d90d6e1ad43b49065047e03bc03780390076344c62d85c719dd2a6e1b0835f125928be83686e90dc2192c36c8a9b145e187435b86b50baa1da411f80ef007601ba836c6e10c961b6431286b5165710bc3b34aed81da01ba517cb2b0efe2bb4666836706b628ba576cb2b0efe2bb452c8ac186b2333254dcb2b0dc21dfc36c9065199a2a6c3b58ca7026a0ebc61d4a9b8c3a0cb454d8aed06ae2b0254dc32d0c3a0d941ad8a9aa0cb1b8436c8767026e1da2595c6e10db241b43b58b2b20ca04d461d506596561b64370906d0ed21894313906516ce30ec83d864b0d7641c483fc0eb00dd2cae36c86e120da1da4832864b194e2cac843907f0d7641c437086d90ed61da431386250c2a1df43bd8537169e2cec03785851a1e16ac37686550c961dfc36c80e1094a0dcc20282ed0052)) (q (ReplayFast.packedGroup 6 0x42e018810a87ab00d41ea4209807e0822084c03102110416018810487df01041f743f180820fc21f6c04107d90fce02083f28f4b1dcc3d248b391f622ca45dc907119d22be48388ba8f8b235c3e2486991ae21a240dc8d710351f9e46b87e69077235c41d47f391ae1fca442c8d7110921d646b887490e72394462486791ca219a412c8e510491ff647287fc90c32394439484790c2211a418c8611061222e457888a9193236480a48b591da23aa421c8ed108521b647688b490af215c43648c790ae232244bc857112d221e42b888690f3215c43c48ad915a231a41ec8ad1079209e4568826903b22b440e47c391ea1f0a452c8f51149219647a8864915723cc455482191e6208236ac8e30da9234e47086d4919f236c36a463f91aa18fa3efc8d30c7d1f76467863e80b31f7c02c47d78fba01623eac7d700b11f263ea8058802b1f2400a47c58f8a00523e3c7c700291f0e3e18014913716341c3813d06761b4c3b9833d0c7a1b3c31b87a9121223ec44d85509feb1dcc7fa43398eee0ce21a0c77706810cee3bb833a867f1ddc19f47838ee21e0a3c5c7710f151e263b887889e731dc479c47a98ee61ea22a6c7750a9915463ba85508a931dd42a4454b8eea152a2a7c7750a9d172e2da85ca8b9b16d42e650ab8b8242aa142c77b050937b63bd8dec9a2716fc6895099897e42627d4c66f1f51404e3bd9012a01f1dec8074f2b8ef23caa7ddc67f1f753ef63be8fbc9f2b1df47ca4f938efe3e4a7c7c2311f1d3e1e0748f868f6b1dec3da47b38ef61eca3d8c77b0f611ede3bd87b69e3f1dec78f41f9807207e22afc77d0abd15763be855c86a71dfc1a945638efa158a2adc77d0ab515863be85609e3b1df478e47938ef21e4a0eec5c303b90f262e083c88bef16fc2fb409f806e027a2ebc5bd0bad176e2de85da8beb16fc2fa45f38b7e17ca2f8c5bf0be107de01c81f683ff00e40ff41fb807207ea0fec03903f90f9e01d83e686971dfc1a5434d8efe0d321a7c77f069d0d463bf83509ea71dc47a945d98b7a17622eec5bd0bb91e5e3bc87968f2b1de43ca47918ef21e423c7c7790f1d2d863b88b60a04b1df481248918cd6224281ac77d206938d601d8e349a6b097c12d8d34a1af035c06d8e0ea1ab103c36c50d3817a021c868c0890cb5433e7598eab0e7a3a12866c4050b820f1c37a50cb8ca6095412986f509bf137426f802aa193194c864508d824a00d484650c98ca2023c7df50c7837a0c3a862ce271d6e0ecc74b50c3830605f403f809e8bcb19e42f2449181c61244860c089017d42fe72083ab1bdd42f6127838b053120de2df8217106d42ee383861d0ecd42e633181e704cd42de5aa858d14112d863ba877316c1410639586890b7e185482050858e1242127eac3291fa93d7e590858f168117563838f5f0ba942ce39587090a6e1daa5a6c02308922d32858c4d309f142ae212842b079142a6098812f0ed54266344843d094d402e38484d50de93f56193806e9f5b1cb431383270ed13ea634484bf0d753da6384853d0ecd3d2e34484c50d75215642a8861213124b63b8900a923b092c48dc3850d02212e3b88fa88fa71f4c42549058dba14343b548998b6a22c441f85cb05b217e418887688f4f1bfc32f87858ee21e12298c5bf106d0a163938dec84b3246c01d889104b23e5c4b44259935a1e9c48e87710cbe1bfc3c288f7120e3e5c48289ad0a6209643d3891d1236257c1b9837b1db21cb4142453184b2246c2988f97113124761b3835b1261226634589750e4e3f4a3d3d0b10e5a26b4298825912363da47a5824f125a1dc401d889112d21bfc32f878511ee241c4828899050a0b141a98fad1faa055c48e863512ca0e042c687a69fab0d4c7d6813902ae24744b283810b1a1e943668550850b0dd47ed896d0b7e0a127b4c7271fa933762b38c5292370b3c4d6836519ba246c1b98cca923709641c5825919ba1b8c7ea86510ca61bc42df89ad06ca1c0401d8891006e14c41a583531f5a05bc23d891b131a26fc49389b70cca3bde1c08fdc99bb26b416782590a6233741b983650d1600ec448872d1fa63bdc7b489bf13060dec76c4f6986ca00e47b48e591db2079c1bd89309ffb2114417c8d9105d3bde1b28701007622441ba82851dee0d9438080390cbe3da47ee8e5903ce24f27b4c0392166250a77bc9bf215624ea142c68b0c2a17cc14290ae9cc739646e282d51d6d337612c824f135a0d94380868b00762244298872d1fa60b141c58fad123626fc49d89270cce0e047ee89b70c2a3ff248dc91b13660e04491491b8cbe0d943808039007626cc7ee8e5f1dee079c30a893c84b3398c12c891b059e26b41b283730c921bbc36d805b0076017c66e82b1213a1ada48dc2590dc616fc4d68531123642a2496c35506ce3da449650a9807622447cb90a512d225144b689750cbe1bfc1bf90a8a16b017402d81ce99bb00e45ee8c4505aa324a48dc9ad06ca1c0412c86e30ca61bc42df803b112214c485290b519ba0dd41bf835312a6255432f891a99bb00e462c8bef05aa329417c8cdca16b26fc4ae805b0072017c158894303ce0a8461f425984b2398a858c36b1ed300e43858f68a1533f741b3892c9e9700e44ba870b2121398e7cb89669cc33cc41db4df5900a050a3c3c7710f0d23461258f4a906f18543948d1284b3) (q (ReplayFast.packedGroup 6 0x20f63eb883d055549661e788570fd5495e0348540a4ab1ccc1cd87b4a4a7018c2a05251a48e0412927c4d50ae249360a6855ca4971b5c37284f68f631ccc3d8524988d213da923c8571005491609a8540a487049490c52418e661ed291fcf71247b21641db523b85f23a1291cc4130dd948de15e91eea46b1cdc34882170be548ce3888796863f1cf418f523183a60134027882710922074103922f863e17ec0f6522d8a821c2439486f4a457139c27786f4a453008c04f51e981ba47a2913c1010de948960ec81faa44717440fd522180aa014402b81e9103a20043f4921f820e0024049521d86020bd437a521b860e1bd290cc0f30209485e1f3871309ed4856249851f0801484e3fd8104a4231fe44108206a41301cc904520fa03a1fba906c0630995482e03980a8a413029c3f7901d0129481e0a288050fc1481603e80dd017d1e8e7978f710f45480e42d88591e9e3cbc3d152018eee47fc4648851121a1e8a8ffc6cb0da247f67db91fb9ea20ce28fcc4470b42158a8fbc23903f547d638b91f385d60bbc8f8c23b03f147be396830ea3db03ac7be51eb83a607b410385c50bbe18a2813c03b204d47a603e809ea3cf161489f51e5945a0d9c57351e38b0a2d3a8f0ccfb0b91477e3678338a3bb0bec17b8d12a3b703340658dfea3b301e405344b981b2033c6b544b38966014425c51d78e6e17da8eac6810496212a8e9c41b1a011f6607082890fb2434a8e8c7d7115a18328e7c23f056109f6125827c9e5b108479651cd8e423f6c87e91cb916a242a8e4c1d303d1471e5f682d718ad471614480e10561291e32f8667148d286e1b3835b06ca286a8e1c57b09ed47061f48508a37f199c3c451bd8efe0b147b251ad858a46b27ebcfd7053146ee34782150bed46e634087a8a36f210c16d51b5849e45f28d9c6f90f0d0d36162838f069946c63f387fea35f0ad41ab833aa35b0e2c1278352a3571c6c3d251a9a1960d2a8d3c2c5071645da8d2c6650f11468e07d811ca3430df41239162a2ef093c8bb90f8a33f0dac875c32521d54676125903aa3371ccc1c787b2a3330b1437a51978e2e1bd28c8c8a30f9e411c4879190a32b1a3c39a83ff0be1464e0f387030b9546461c38ff90f4a18dc3678340a3170e248c5518f8d9e1ea28c6c35f11a1462e3408ff8a1d70af487551898e221e4246dc7330d2a236a8c3c71d11bd46161088fc491d70e0c12588eaa3071c5437a518183ce0b628bfc69507261eda8bec36b1f2545ee1b59166a2f30afc8658f92a2ef05bc1a951759fc2196a8b9c7d10c7d45c68658350a2df1cd437a51358d1e44d28b6c7151ecd45a6380866722d145ae1a9816f069543be33290eea2d30da43c55167857e0d32799c6831e65459638b84f8a2c7028c341827ca2c322ec47b515f8dda1fc2245c43b01461a0c245515d80ce073a8adc71709ed456627b84f50e260f9a8abc63d0aa1455626984f6a2a73eac2a6515187b213ca8a7c2bf05d545362ca83811fe9408e0ab9022a2970d64124833ca2931a5c32d5147916a213a8a2c4fb026a10ac2a05143888215d42b05141857e1bd229dc53b096d44fe38d86f91e8544f632f86ff0f0544ee04380c4a273094c89bc2551fcd44d61ff84a0a1cb110487251338e023d0a898c72f0d1a1ec2897c66706ce1e127a1cf430a9218bc31a878310721e82896c3810f4944ae31587a0a2533cbc2a486350f41449e51785c8a24b149439f512389aa13ca890c8390f09447e0ec81f6a23b038c14c511b856a0d7c88951198782100288bc56d09aa44561f284faa0630b0481884faa2271e14888d03d0675443e26984f2a21b3f2c2a4510b879e215c02c51098ce21c343c751078df61722882d0d3094922be45788e68c4715ec23945d58c4617521f0c67307c23d9a881c08501794406384853d0ed543fe3e588e8a1fb1bec2fd874091830dac1a8488b899e23044458508a1f71f5c4138202a1f3093c1a550f7a1de153287ac2b5067543ce04280c4a01719cc80550f190ca0f3a877cfab0f1543b622384d50ae2156a875c70b05d5400e3399002a1d3021405f50e7888215b42ad50e58ada438e26a855aa1c319943c150158ce64052852c6750e1e429286fc6f921bb19942b3907f1f561e0a86dc0e301854366349900ea1ab15fc33a8794a14b15fc3c7507f899e159c83bc4390a91418e11c81fea0a710ec2a450338872153280ac71320170f947b34fd781be01ba7e9c4db0ab53d8612583409ebb1a4c3d84f5b81c2030a799c2471191128e32684a29e5b0f0420248998e062262794c04121a9342e3b88d0a9e4b1ddc829462d8ee218b2690c7711eb5241e3be8f24920b1dcc79945d58b7a175247dc0d920ed23d639290328f9b1a043e648f38efe3ca2476c5891ec123ae3bb8f5c8bcb16dc2f248e58dca2412471c77d201523863bd90a491b71dec7e948d98efe3482468c77711a11dbe2db876e91af08fc83f48d58eee418a467c7711e5923163bd8fd6867b1ddc19e45c98b6a17222f1c5b70bc507ae01981ea83db00cc0f641e9806607a21e8c03507a10f3e01a83ce87a700d41e94097805e025a049c02f012502560178094813300bc04c41078062041a052c03d014902a601e80a8814f00f405340ad807a02b2055c03d0155081601f8204840f00fc1034203807e080a105c03f0415) (ReplayFast.packedGroup 6 0x4c5e98b8c4119260b5c5ec532981962efa993cbd1024a30ba992c5e115550b4e1698123020d4c8e08a90c8a6430ebc6515315875e2f62988d31119d610546804e17a62a385c62b51c985ae472298fc12902422f9a98ec0dd00fa02f298dc0d1263301d404951f78b7a170c8fb5317a62e2f741688bd2a62f0b4c16a8c44a62b08a41118c3ca62700d40198c4aa623107420c8ce2a0fb074c83e530da61a1f52987c0d101b22e6290fc7fb243d4c363fd810aa61700fc5d6c03d17594c2603e80c0a60f4c1c644821f18d94c1e116822318b94bbe21292eea60b2324428833ea6070194031832ea60301ac036832e8fc71f8c0e452ff8b7a16fc121862900d60cba6c8c5bd0b86364297ecf71107d4bee5fd8bf505aa2f3a97cc5c7185134266888d090e7a329297bc4330c5102c605884a6a5eb0c5c55152f38b7a170c11e81faa14b125c9024e35a14a38d2976d2ed182d4bc645687d6a5df16fc2e0850f08094bb62f08c2aa5d303a435d528386220ed290dc469220310a41f3501b98ae2fb416a8ca29f3f328c1d98c889b5b31042e38c969b4b03a42654b2b8dc61b6c2188b2a82bf163c4f9415b82be056c7df4d9f8b2a2c326c8c23b03f535fe38185c705b128c63cc8c47146135ee60e8c1505aa2f426aecc39194a0ecc6464bcd846608624ddc7bb202525c6386879692b305540a8802a8bdf1a4c2d48f1e8bdb161456a4521884e406a18fcf9f0a550126020803f1b4235fc4dd85eb0bda17bc4b880490ece4a0c3b4404997962f3401f8d7f008236844dd85ef12e217ac024831f0a423694183820f24564b9c2ed4521807e35fc17e8d9113760c246ce905112b10c7e024803f1afe0bf46c880411b4226ec2f58dad05e235ec18f85211b490c7e01f8d7f00920bc46bd8bcb179a01046d089bb0bde17ac6d68307063d25c60208da1007e35fc4dd85eb1b5a17bc0248bcd17961b7c38982fd05e236446bd89711b4a0c7e915831f1b3d26ee024803f1afe01046d08bcd17960c3418382fd1b2226ec28b851d2166369438982f11aba35ec4b88dac9377364401f8d7f008236847968d9f13761c2438982f11af635746d6831f8b8e0c7c4b54d5d846e35724ddc0411b423cb46c8803f1afe2f34866806d084a109c8808da525ce36b46cf8d7b0bb626ea6aec4270c5125c638485218e7a25c418fc2d51ab9012601f8d7f008236845e68bcb0e2e0124183851c80931c5c01f8d7f008236845e68bcb0a4201240978131243636446d285eb0e7a36b2024c52100920c7c38b803f1afe01046d08bcd061a0c1c17e90cd1b2217ac6d6873d0a823692290c049063e1c5c01f8d7f008236845e68309061a0c1c6ce90cd042e41442904049863e1c5c167803f1afe01046d08005008a2f3439d8d5d020e200c44b92e900823684022804909fe145c2978da4863f01046d084271b5a10946d282cf007e35fc0028045008e3574083880110920bf418f8d90a03708dc80d49bb8e7a171c4dd52eb90d2224a974c30d060e0bf43b485eb2199272622384a692b300fc6bf80411b4217ac10b8dad0e7a14864e4837f12b1147628e85210de9486e0358405078e0c3490d4f919f22486a973c1d503ed4b9613b8e68a5c70b2c129834aa5c3177411e8f669a9f353c72b825d1d254b7e3a587570de94b7633792db8992039423c52d981be440a96bc1611f8e058496a83529f8f1bcc7e352d58cb2094c12a8906a5a704e4968c4cf0aa14b3e1c78f1ea4c3090c0999260a5274a4c47352cd8882156a95cc23b03fd42be29890af259a08cc95c52cd8d0a185435a52cb89f211c427b51898cda0db48c4519789a6465a877d07f0ace43ba35fd1210f411af635f86410d7923d62db88f4a59304b408e45538de6154c2ab8f2706a54b1e7d5854ea58b1e0c7d59052a5871ccc8cc52c19d3e0e9474952bf8b361eda714cdff1c520e9c70752bda1fe1d0a7e3c563089a3f1a851c72321454aee39691998efe46627aac7131ea94a86331831703ce4a82457c8af0bc54ae607782b0a56f3edc31b8338a1370c5c84d500f8d0e403a469c8c911a5472e8e58fb691bb0c5c15a88dd11d21d0295ac23d03fd4ace21683e6a5630dec12491fca55f04f48d74cef99de0ed2956c77b0e664aae15e86f4a553092419c52a787ca2242952c7370de944de3799275226e0d42951c44108960f9a950c5cb11661d02805c57b07ca402c27a84fb08664a7e2698540916722cc4745127a24e23ba94ec135253703b40e752999e5e3eda94bc4d50ae2456a94ac6e50ed94a4e79787a0a5231c041af8784a51f055c812528d82ae4a2e26d9142a2f31dfc8bc52898c4e0964037528781fa03fc3a6c7590e9a1bd2942c27704054a0e3b2875105fa17ca940c0fd0de949fe43c87f6a4fb033c04a87e510c2120c1f6527b8d220a5293cc1310a2e047223ec6410c9a11da23ac47d0c8a11d293bc0d90dc212d293ac2cb04a60d42939c40d077e041492383cea4e31784102526f8042027a936c0d91022220c0e484b5030a11fc902526b81a200bc090810b0ffe1f9c80f8003012949a62f0820507e621e4414526784de02f2932c02f01aa1f2228ac5e90a2a1012931c6470cb211e234dc6a50d36196a930c761065d497e3b284330c5217743b2866b0c51497638a85dc89530efc1e744a3894612a292dc68d0f6d)))) (q (q (ReplayFast.packedGroup 6 0x1c5401380c726f24cd47468e890b9e4ef626483e6a4fb1d642778e890866500c38a80f1003204c403780c724fa1f6c2068e8b2503145c2a0527d81f6375403a8019086604c403780550242048c6fd8e7727f24fd406f93e91d1a360427f85171d160efc93e45e99b6a31d463b85e9024a048c7478e77250e50147ce45e99a7200642f480c701a203546fd8e8d086204b403745e981e236d4a018715003e0064012802718ea31dc3ed840b277a10447458fe7250231d463b86e70bd2147420253bd9b6a34e49ef940301e21c543ed840b1d1e502c74493bd09d63a349fc8182a817102c0138c7518ee103474585151f390f36228840b0b8a0f341f38e88a7bf03c408287ff0fce025403a93dea7e310cc9f8540988b234e4a03c1731d21501628c93e8a807009c020803f1d1639a408c84270bd61012a00c0410fb5488e06c81210e2a03c400f87db2672010401e818503163a2c6c092231d254ffe01e87daa7fb145c916d22d08094fee40781c8a7f304d407693a0a7ef031c3ed53f580c64dbc0768d3908b63a329f9c0d51d194fc609a936ea54b009410c82c9254914be2979213111d4fbe2e98628a5d74bac29553ed826e4eb29f5c42708094fa609b93e788661502911c49d017d1c5610d8c7518ee1c5473b82fd060239a4111821d1d2a488c72047158e2a31d463b8221044e08bc7348e411d2a0c349f353578e2e4d5a9f3d3571f394f963ae8f9c8e2b1c5407e8e368e2b4f9474a8715043631d463b82fd0e6e39a4911821d1c811c5638a8e9527cb088c11793c28e2b0b3c6da805700a6013c10d80f1003e31d463b93e51f3a1c54385862900ce109c218842d1d163a3474481070ffe221443484a908b2116c7488d3902e637ec99c84bb030a4f8423f80bf1b014f9607e93e38dae0c04175522381fe00947ce82e524454f860c393df81f637528c1c2bd23054f760d581cea7b711ac26553d98ffa04129ebc0d508b602529eac52b111e40743fd8db5269e04146ea800902ca34e406a845d01294f4e03a8094a7a31cc42d29368a747220c4408861203a4e8c9e7c40f07d94f362a289fea797090c03753c98ae24f1e26a8560a78b04d406f81cea77b117422d8e9109d63a22939c135039d1ebe9de8dd50f5e04d46da92731a7203940b98e91039e03cc0c281a7034606947498d811d0e151403c8145100e20243fe87f3020a0134091937d278739dc9cdc2fd1cd149ce9de8dd51b6a03cc3d78c7518ee02440c084eb09da15ec2728e8924e606140d381a31d26360406493c31d1a10bc9ca847f23b21fc43fe939b020a1bd409182f51ced4f0e064845b090a4822939c13518ea31dc08e8f9d27360c0421784251cee3a34745812308b649ca9dec7af026a4ee60ce91a2a76b01cc06480a6a76318749d3c66b0d6d1ebe6fd93a727623a4c9dc8dfb274e4ec4749818509da15c42d787af270637523d7d3b11d26061463a8c7703123a1c3d7813127673e7408e53a798ea4e9c276857d09ca04c49d98e970ec615043e092ad26014ece73b8dfb07523a1c63a8c77277d4e9e9de8e871bf63a449dc8e93274e31d463b8db5030605f49e181c9267220340048ac102624ed46c0937d26fe39a4746830d060e10bc074922b27663a229e1c0cb276a36029e0c1371f094ef66fd93bd019636049da817ca77b37ec9d393bca77f0c1418586f4a77b37ec6da817d267203c409881b102390a163de8284a7771d943af90c4a7734e0c0be53b7884a10029dac1af26e10bee17d82f30de94ece01a880f0ff640744068ac11022041404180f1000a00246ea93991a7204740d8803700de06bc743821b1b024df43768e69083208dc74a53b1830a062c9d853a5a03a21949d253b1a6e237529d7c4d50ab94eb6121832ea7571ff408553a9885e15029d3c1211b694e9622f83cf2747003404a5239808248e29d0c01900dd4e7e00b806e85cb0b9417086f4a73b103c24084b4a70706cc9c1521fa03a487a9cdc72d0e7249129ccc45f01294e5e0318067253d4e5621780ed09954e4e1e183e6a7231cac3948404a71f01041df910aa71b090c314538b95fa2d3c2b38b66a7130f047968401270f1a3c2f95385844e00cc09380d91e51020e090921881030204041865aa707144c9b853818ba60f9a9bfc485031e029a9bec27701494b9e11892e6a6f7120c05347db80621f6a9bcc031024a106c3ed5377877e17841f75375836a440a9b9c70f0f254dc609891a2a6df00dc072806ea6db0f3c9b5c86510e14da634987b6a6cf0d5c1bb88d0a6cb1be43c253638b4a45fa9b0c37b04921e8a86cc5a521b10a2e141828b0cb54d7e0799272a6bb1fe4082535b8366468a9acc0e908ca020c04f426d81e60b54083426584ca18c41364a9d83922a7429553578ba20bc29aac1310a2604729a9c1d3104e20740f482a104054d4601f84130bc21f5c4138206a69f03cc9a6c12526970414845852aa693146c07f811ca68f101c2048067004603029a2c49d0801457609a915d24894d0e10e81d303d94d0624e90e8a67f134c29b870909f14cf643a901f00020fb299dc66f08f54ce60e48f9902094cde210849d22313dd60778f74a66b00d420b901ea66701e40524caba65e0ea46555331a66231d41d98c92a6630ebc1d88c70a65f0ebc1d28c94a65b02147df532b864a3642990d321198d) (ReplayFast.packedGroup 6 0x43c2978e690462390411a8e7701f6375413687ff203e06846fd81a72785004e1f983ed002648ba845c877104e0822297d08b1cee421c6da80fb1baa043c909823d1c8209b40879213047a39040e9852f1b02019400f87af017a09bc38a87f91042080a909c52f1b02043c032801f0f5e02fc23f8e950bc2484c1f9526981e20412845c52f1b02007c08780650f5e02f413780bf08fe1c5411d82431c823a540e992688f5f045c0d18dfb210e36d407d8dd50f5e3a3c295908b010514be29793d5019637ec0d38e93091249fa9eac18501f6375403c8041210e36d401887150dda1fc48ec937d09123a1c0de8e928a5f49fc23f80fb1baa01048438db50062043c38a93c31bf64f8406586ed00b21f943f888570a5d4f0e087937b80d201940e7527f8082421c6da803101f63754087871524260fcc1f685e1077e3a54744823d0486390473b927f203e1ffc136527f821e019400f80cf01923a3469c925988d6027a909d0871b6a03c49098870a10f36d407d8dd5021e01a4032806d0e2a007c63a8c7700aa013409281231d1e39dc11a9259210e08ec1218e691d163e747208e950bc2074c3ae854109fe045c2898e9326f636040ca80790912029c93f83f2a6f702fc05e847f04de49a2913c401270e1012081c103244d4d7622e915f80e6457a7aac6731ea91d5613b8754a2bf032404a47e383a6080a2e7c035082a407a297c07900ca01b428a8e8d0996114404a8d3908d63a241df840d079d14b63f180948a2b01e49bd44a9881610742078e951d1631d463b841508363a2474784ef0a2a1bd2087c71501e200646da84a91d2a14b48af8e8f083e043c297812d0b9e3a34076806f084650047454e9183264dea2e7c52f025a043c2548e9522be3a3c20f852d1b6a1c5407880190fb60414020803d0006001c3ff8e8b1b021f9c43480df00de108474493d728120f3a297c10f09523a548af8e8f083e14b46da871501e237ec2978e89211a1f6c39e803f278514be07d8dd5083e1c5407887db2672010401e818b1d163604749851f266d068606c80cb01a23a346c090a51a71043e0878e8b018e12a474a915f1d1e107c2968db501e200640d0806f025e04b473b8dfb0e7a036406580d10a5e3a346c08d390a06429474941a1821e3a2c06384a91d2a457c747852d1b6a00c438a806b1d223a342e780d90a0637ec74981a1039d3a46035810f1d16031c2548e9522be3a3c20f852d1b6a03c400f84291d120efc9ae886f1d220fb423f8115017e360406581cf1bf53a4600f8db50a5a457c74784a91d2a107c07d8dd5021e3a2c1df8e911a72031c2818e93214a360406593a19bf64e6e0d381cea14b06ec8524e91818e034406492191bf636043fc81a3017e21bc23f849707da140c74945cf9d2a3a3c20f8e8d01b203546fd8d3902e64f54748410f818e007c2e7810f022e4e8421183f51d1a02fc9cd45cf8a5a36d40788105018e12a474a915f1d1e107c29680191006225c2e78e89084201bc0978e7724471cf429945cf818e03ec6ea84a91d2a457c747841f1b6a009c2e78dfb2446032c7468d812777108c24a84008b9f1ffc44280c7025a4e842118e8d01aa033c69c8d810b9e068c902847f096506ae24e81ab24094e6e0678d80a6df407c40981c8a2bf457c745842500324dbc098806ea6df31dc63a8063084a009c9b6c0ff01fa4ff28afc52d09523a546da871501e20104209915f1d1a10bc09893f727414cd624b80e3017d457e2548e95082601048af8dfb0a5a36d438a80f101b21f6a3aac5e104111d2674b87550e923e720d0c185034206ac6ea8d81019e01e4241923924fb1fc4053522d884a04d4287922ca2bf04d40138c7518ee03fc07e915f1d1610949fe515f89523a5493e8e8d083a04d42968db50e2a03c400c804122be3a2421593f700dd457e02080fb1baa1074018871522be34e403a80d51ad24f5a8afc0fb1baa173c9af452d9b6a047c02a8121024a048c6fd8e8f1cee03ec6ea852d1a7201d48af8e8924b23a2c1df85e91d1a49f621793f8a4b331d463b84250a2e421c9f28540a2bf03f463a8c77085648ac843c7510a3215022f4c45b24b24f5a296cdb5024639dc0928e8f024237ec02a811f09523a5400f80e526de1094215842f1d163a2474683bf0a5a173c9b693772735173e22c94068a5b11fc24084831d2636040dd80be895336d42e784a9024204946fd93f11d1d12a62e794031b6a00c438a80190a5a12a4747843327e237ec098806f0a82031c06e80e91b023a349f080fb0a2e37547458079081e457c9bd44a98a5a173c6da871501e204143fc87ff104221a484384510bd23a2420b84a907aa0f3c74585c50026109c29086291cd2177c10350878b9e36d4a019087003e027a843c71501e2031c07493791d1917a607894030e2a11ac7469379018e03649fa90268a5b173c2968e8f27e24eea296c0f11b6a041440188970e76173c01385e91d1210b4299852d0822106c27f8e8b1d1a4fac235861107cd17a66da80f1020a200c44b873b210d173e6da94031a7217a493e8e8f024a4fcc07881050ffe1c5401393df27d250143ed9379266a10447468e891d16173c20084bf07cd50169d080d127eb04b46fd53f38e2a03c4205843127e61f6a9f4cd391b6a17a493e8e8f27be043c9d053df81e2049408287ff2806)) (q (ReplayFast.packedGroup 6 0x274a534c37906fa29a2a33c6450d713e0e3378f82a8cb01a403182b0a8c7039c04f54618cd2232296ac24f069d3f1e96a8fc706a1517e1a9864f0cb21edc3728562a8bb3ad473c83b11c15516e39485f290370e2c40d5459886a196a1fec3fd005549ee3268562915f22bc3a051058c9e194c32c91049cfb04c408e4e11842e49ea700ce11074e0ea47004e119cfa0eac70848f991f219642af5457852a40dc14e4e8f9d1e0e94700545588ea11e401d8fc4821f117408754538c5e153a970c5dd25c207daa28c2110055513e1c085932019401634b9004a89b093c1c88352a8970e042c687a4a8930e042c68ff8a21b428c2678585221a2422a23c2170e6e48d418785f906221d02a22c24f1f2545ce34182a1048e45caa21c24d042207727c6d2351e46109c82d8f8d0ac151063d388f71ee23cbc37f865f22260cf436786371f6d50fe32f86ff0b953f2637982c31f92158a271c4e112b215742af84e3287b113401544e189c2112c2ad51538872159c8a9913ca2e710ec8b99162a60b092c33e9304918b19b446286d70f214c163bb9304a8770d5c0f3928925fa426aa1cc3630542091c85c5437a336193ca10541591ee18dca0a54358b1a04f47fc87a50c6e18d43668f24a8673c8c91a9431884e1002a17cf531072462a87bc4390ace43daa16c831120550ae8908fb6a5534a4481e918ca5130ad41ae92a8a3d708748f551a98c4a4a228b8c77f22e13cee3bf91a88cab1dcc79d408d8caa0232929c41724a54d4e1139352953b04a454e410f81aa043a916d2ef24594e3e206938ea6a3088c9a8533d80824cf299cc12126714a8638192a0a0171c4c805488b8b16222a865c77f2195506e1ab941aa6c30d649b0475584461d52748c0cf1d214a967e892a48e931c6c3a453a581a24e9292fc5ed15b147fe121925e8c6718cc8ff51178e26445a1e7c41f079d4f9609193e4a7ab10a49ea426d824609b228ac0cf0a294dfe067937ea6ef10649bb51838b7a460a9c4c4212711472610e91c899570c44655542982420412904c0c9241149c61119270a1fb1c7487e53ef847a4fbaa01c4972805509e09a93a8a70310b49c053638e624d8a9a0c1b7268148de192923691eb19ec47a5215884648528ddc7372375482e064920aa84b08e40fc51db819e476a25cc0db0971179639085e48edf1c843b750938466424a462c6871189238639988e0a8130374a044049807a0122984c0dd261117be1cd85eea4b71cbc92d5119884244627cdc4211f353e3e01c8f8ea8471a5c05d829c9e7716dc79d8fda811b040c0468162a8430e3c7a6539185864e42a0fcfc520aa053c1a8509b8dfa426aa0ec41f2699506e1bb8cef26cd122e2c5848aa833411c4818786a0271c9c8095417839a072c03754159ee20ce21f0c61f07c1504e22085750abd47f6315863123f9504628f8f22a0cf08fc8335229a4520f9aa07c23903ed503620d80db0f91176e38985daa817219446153ef885a4fba454c8851151502603e92050d2e02f2a03c1af280a1a5c8815405835e43a2a01c1bb21b545b60fb916d03f107ae0e981eaa7fb1c1c2eb429184a20a4486853f981c6125c0db90e8a7ef1a2435c93f58c8a129a911c6970949219e09586ec879f04ac9114007806a219c3768007079d4fce0709102a7d3193c32c84aaa7cb0b5408547ed83924ce440680090fd94f863f388a8a7bf061c99953d5807603a403753c38ffa48627bac2411ee94e8e046808b0cb54e86389852ea4b303a492c5391858200aa9b6c081013d4d2e01481f8a5d7038c26552818d1210f493fc66f0cb5118e33284390ace118a576c12d15d9494e97583cea0271ef480951418efe4502917c695073a1eca909c365062e1e9c87f90fca423054c0a78fbea10f19bc21e909916330a2c500c0e121a527f6211840293eb2c644fe89f50b06280258ccb191626162c59c4b198b22161c58c429b80ce494a149c29b0c9e0a4a364c6cb0d9218fa7e9c38d22f53a363c987050e222aea4b8c67112e1212647f8a2f0b99206e16290f88f5f037c874474d89b6166c2ad47498df21afa38ac6850be112a62ce8fd2879b168c3da41a18a3e0472087d39d09024e8a009cc7518ee043c0368069002613fc0d08e8f0e9215020d0c1a108220f3474541a18026421c6da810f00d2019438a80f109523a2c02085031d261f6c0d093a08953004c01384a9021e01b427f8405041e043c0368027002613fc2028737244d12a6013810f00da004c27f84050bbe421c6da871501e208dc11e82431cd2390473b81d305aa4844083401389523a3c0098e8b079a421c6da80f1269514be33585d68953004c745810f00d201b40138c7518ee4db21e6c0fd021e01a4036802718ea31dc1e68e95083e10647478e890a2e15049c8922a879b009c07f80fd09523a3402890871b6a03ec6ea810f00ca03c400f8237047a090c7348e411cee0b542978e8f020e1ffc3f3881b26860f349e984171a724964744452f81fa03fc087806900da31d463b874d2501004e07e80ff021e01a40368c7518ee004c208840d08263a3c7448e950e9a13bc2a085191f39004e6da810f0a5e39a411a8e770462390416a82371d2a421c07d8dd50e2a09b43fc87ff100221bc40d884924263a4c009810f00ca007c23f84891b021ebc05f52139b6a00c438a8041210e) (q (ReplayFast.packedGroup 6 0x194c0ac54878b42521a8c9c663232523163dd88c491e715dc1b7815706a21b7cadd88f2a0631b7c81845cb8bf6172c87e508f8cc6464c0f3908eab8b183c80a48b38cc617ec8c988b321f9570e09087daab8310bc26554c78e5e531aadfc4bf0941530633894c08bb3183c2ec55bd8fa60ce27b9c0bb1ee556ee3228796ab73092c19c511186b644443c355b78e1e56c2adac6451e5556ce2bb859c99f7107c18f45cb9166172a3c1ccfb0f0556c62be952aab5f0d5c16c55ad87820f9aad5c689094956a633f9460a9cf1a14a7351258e2640541f285f9224a13ca8bac68922e9569e2b893aeab4b0f9c27d47938eee1a0412588c88e231c443c9463b916a18ea2e5c6fb0cc2172aad1c29b08cd50d62b8859c9137226c7a89434ab43411c48888530f9e133c2c287a92b3f18d42a8559d8ade4ebaacdc67f0b1e1ea25dbc0a3176d566604d844308f1565e32b8298ab2b028c2ca8d9aab2747f4a155591888e156aac7c24b2b1945be2df916eab1b0ce481e878aaadb1a14ab6558ba552277aac4c66f2b09561e5168f5315310ff61fe85f6a2c316d48b0913cab0b00ec01b847aa36f46dc47e55838d5a11ca8b7c4db22dd56060a6855eaadb19acab6557f849655aa2b9c77704925182254c4410ae612a2a30c43728c155f62d192d6905b20b485c557b87123edaabcc581038155de3dd88e0aaeb136c8de523386e248caab9c0a1053923ae7b888b0868304f43bb88eb0682213c31c8550aae31c441b887908e9b4afc326874caadf063c6c9556d8c1e1adaab5c683086e232aa4bc43b292d55a639995678f661ed434985acaacb3d640b48f569ecf19ac7b3556384220c3aab0c6f328f6112c2b1543d89c250f42ad555f9e5e3dc495b555d82aa11342b1555b8422515aaacc67f0b2a1e82a3ec5b728f9555e2fd919292370d841248667123555562c289f8a8330d7ca0c5553856a458494855518e665502aa7c17d030601fc0b1554d87064aa2982c5b72609552e06f80beaa93166ca38547b858e51ea2cec14d0b3921361bd884c8baf1c342eb455f888e157aaa3c66d0f761e3a2afc5a10abd16762ce8f94aa2b0c5c38d9514aa8b19a4a994ebb9c023aeaaa1c55b02de158aaa0c6870f6d52467d39490aa7f136c2cd8562aa7b19642b0553b8d025402a9cc1571ead54de01c82eeaa6b3d448a555338cfe10dc90055318b4651c2a97cf7125114afe39892beaa5b0dfca8f51a185424682a95c66d0f2d54a605d8292a32304f42c691910a95542e2c98b34a9ef542c54c836515cd4796a7b91e4aa4f1a24a92c4bf0d71544e3b99512aa470dbc800552181764262a8fc6811f6d54767ed8b3caa370e5ca2355198e6e344aa8bc59313fd367e0ab91ac82bf367c2c9815e9b3f367c4fc550d8d025432a8ac363120918ee427863aaa2718cc36a88df208e18ee48592b68c6718ec31954ffa9fe2ba4a88c37f14cd540ea8195110b2a163458a551196ae162c591550f86d6206aa86c67f14e55066a0c88d0aa170d6c1ab8abcaa1336640c78e26aa0f541455e836314a954161b283671441540e50589ff0b1227ca804c68b20115406333836728553f4e0a58fd2a9ff0dec1bb8a8ca9fb08cc15854fb8b6e10eca3e54f9a10e3ea2a7bc35b29eb0d6452a54f38ef61a5480454f18b46536aa77d4710b3e50caa76c59f1eb90f36399839b079953ae0ab8f26a9d31ccc1cd8deca8bf168c1ca816128bd4abe1bc92aea9cf183c35c4fe58e62169c7f254e5829a504aa71c3790679538633784bf13d5537e25f843d08ed537621d813d06f2162c79254db87363c7aa6cc39b29af169c78f54d58d264b3aa69c39d29a316a49b454cf8542506aa66c1c302f5532e1b7881aa9930af419182eaa98f1a342f854c586ee0d5c18b923f26cd52e639886952971530e38686710bb952e62d394b8a98300ec01c85dca97f0e54a5754bd81be434aa5dc69529730e743db54778cce44bc150824728ee23faa5bc5b70cf610ec46454b5a3d205e2a59c60f2469461e2db918682bb1bac377928082b33f040ae81591f7d432e39c90caa96304bc81754af829645eaa56c0d7295708b49b754a99ee2528aa53c6510de91c2e395870b057e432c4604fc985823f22a52d3910de93e36a198f8d09c1528e31d86d106715286396870b064a1db273fce031cfd527e01b817aa4ef106c93b5071a0e2025294ac6dd2529230615f88c0a93b05847e0434f87220d3aa4dc7290be1526636f86e70ed9525e34188c8a92b17e491a54938146362aa48c37d22c5380e7018e9ca0e341c425a548f9e5a1282a46cb37014d14b603a80d10a5938b61d383b31c59522e07981069f333e640e454898e3a1d02451c5b711451f1e41387c6a8870b1ca215487888e4012a42c211246d380e1d48e02a9070ddc125833ca03307040579018a90316dc33d88c8a8ff136c37a547d8cf6232a1edc02907b64b82a3dc2c90055426e124835704ce3ff484d45f58e6e17d25aed23516b918f631e833ca8f30d5c84d5477905e09a2677c35919de4a2231cc63911bd228e39288de913b1a3439785f286831ddc44e88a311be411c31d8340a8eb04f479254738dda49b2445c3eb111623d2a38c69507323c7a534c18f1b0527ae21e847893b729a44f5837713b551be0138162a8db040c0b1546b813a11d2a34c9eb06b2) (ReplayFast.packedGroup 6 0x152c1c7957722f62dc455d87012c89152e5b98a53230a0f0c8108b7087871a04816964510b21b0494c43498692055c5a9434987860dbc5b8836b15761c041aa8a530cce04e41a48b730a96052c50388c521ee2c041a389a9029e054c7df8775230a1dfc3439281163e25c48798a89176e45ca4b8c9a91f7e1dfc94083db28a2515a462d6550e6258a21edc43f2c290f0e2a589a9029e054c7df834916e64b8c01588c516e20f6ca2283c32cb50f6e529854b06922dcc4628b710cce46141ed8ca90296281c0a7877515120a848b98e87163e51949e8811c878719ac971900921f20f0c36f92e08a970d241c78b7287b7294c1b1836715762dc43dd918886930d242c6814b140d0d2609c918514a625c45b883490aca152cb2b434992e2597c5298b71029e054c1ed83492cb22aecb3183672cc1598e38b89a90dfe2d9417781f300563f9cb2e566194a62dc43339185224159665298b710cce46141b49658acbf294c5b88667230a0d541b58abb2cb31c04890d1211fe90f6e529897116e2199c0a9814f027226a4971802b2cb21b7c15f8abb2cb60da438083db21ee2c02b2cc9a9029e054c971802b2cb23f9c389965d87ba13eab2cc97116e2052cb2c8a06acb72d94971918514a62aec0fe836903ce3952b2cd0f915124b8c529942f23ea2aea4b8d1852cb620ac529836f027259744b88b652cbe2aeca1c9658acbf0dbc38b952aacbb46142b987cf121e3fd2b2dcf2f1feb3fd47fc87a520722c7c340872316d62a247fb8b3e8a973fec797854d0a9618d436687a8ab3f3cbc7fd84cf0b0a567c851565791ee233aa79c25d17094616b2b8a89235a04e4b2d8355049e0dd4529877f13520dac1b781570296053c0a98abb16e22d4c5038fbf0cce1c041c08b730d2a51c42c090f716024a043379457230a53ca2f3c67b0bcd596eb2b965990362a22b2bca532cae2aec1be8a0713520dfc5b9957d16a617bc58f843b0eea1ccc0ac82c506ea59645b8814b06a644e47a9919911fe1c4c7998b64acb30df4a918a06acaf0dd41be94af140d3d0e2c287231e8559562c0858b26d22c7ab0bc581201e58a2a3fc07f00551b26340837f0f5115ce2b2854d087215e458044a98efa51fa1fec3fd0e462cfc3908b6b1fee2c7c33f8691246a16fc3cc82490d9e1f04307837b0ef219b4b298b650cb6411c33184350d910ff63908b6b0e462cfc38c89a90c9e12a45448217049a094408c83fc895319643908b6b0e462cfc36786cb0d820e14340965310a2411c4888ff90b02585c58f85950b1215cc48d8a0716a62c042548b70aca70924b28c3590671564e36986cd0d8a0d6ca0ac37b23fb47f4ac994150f09593e47b8784ac9b0e0c46d8a88ac97085c1cb80bb290e0a4c0888f7489831c5c01c82ec81631304058564982962302adfc43d2b7d591e1be9172a4f749ec3db4f618bf623d246ac4cf027a1542405c36111aa40f43d3419b827a10ec0cd880b1f963d3c2a886d31ec159168978ff32059590e1aa881a9e6716d4799557f8eee55fab20c1d704ad58fe239817708ed58f675285c71c951ebe070828729f9067e0cf87aeac770d6c19e56398bf61dbab1bc35b06f650aaabdc6812af558d613580d304cd44a67fd91289e67198c79943f987f21282a9ec1572a7a230277dd01729c23ea40738fe29b4f3bec0c68da6a25b1c6c896563386f6477ab18c6812c5f0dfc7fc562d87060cf2466c247119946ee1ff9135237604647f051df9ff21e9431b91deac57092ca4b56298b0e2cfab13c06700d6073ab12c14d22853dae2c08f6aa3d7209c40e91ea9e033c0472a518f8ee619fc21b88c910a224348c78338a8830deca20562390721e9ab10d4ed16a5222e392888aac3f161c83f561d8cbe4b128eac38506b64752a78d4f10b46053493d561b86b6520c81e9364ac33111c2b15617a32a1ab489a4df59bea1fe2b0ac66f2011584ea32904eac2301ac08e45d58e0e1752978c61d0d79175634387270ba9182e978860aac1f06346d4560d8d261282b05c4a12c13109420256078422581612682948b3f111c2cf855aa7630f74a3d50bb8e1e13ea825c7bf2bd11756335861d276242ec2ea86b520961da2a36d3a328d939861c08e612355580e07d9601810a058aaffc5951fe957f61ef84f4a79710c49e555fb862e1bf43a055f9888e3dcaafbc66d0f763d2278ec4470b423c72afac72d0ed957ce26a95eeabe3053481255ef829a47e2aa8c39b2aa157b638d87a0abd717e48c946238cd610f41f284bf0c4557a63368f48abcf04d40378425085e128a1fac3f5094541f610e907cabcb01cc05255e3807e407aaf0c0e114021a2406155df8e0a1e3aaeec42b007603848335127a1fa17ec8934ec187563b02aedc66f2bb31f0435b54eb887a12fc23948f391e615dca75434f849e052c1a750558cde513437890552011575e38b82eeabab161c86e55d386d6453e38b914ea02f12fc3449016a293093c8a45053899e160c8294463882e106c23155d187ca13d2ae7c1df0bf23eca6b4cd692635573627a84d707cd572e21c88c8ab930dc4adb55c78afa25c2addc6310f09226e1c3889aaaaf198caab54fb8eea53ea804c77f201155f61ca957ca9df5524a7743db8ce60f6a7c1c77d1f053a4603c8e90a9cf19aca73559b8e46566a8b7c77d22dd537e33794de82b3))))) (q (q (q (ReplayFast.packedGroup 6 0x158a388c3fd16a615dc3888abb0cda48ca388ca890e222c041fe8b530aee0f341a48ae514a64a2482389110f762dcc4b88ff50b025394503471195121c443348a5295130ff45a9834915ca0de41bd8377140e2dcca988a888e23294c1fe8b530aee0f341a48ae504924a241ae904712222edc1fe8b5306922b94a998ff5256d0f361fe8b5306922b941e68a0716d61c445b885772212294c5b28663163e1c0c94481e710a228bc2e683cb0e1e425a58fc3fd16a61c445b8857715760dc4746471187fa2d4c2b88daf07fa2d4c8908b1f1bce2a241e68a070e2204e45b5916f10a23e9c822516f86922b94125963aa08b0f34503834915ca092c5b5904514a51ea639087a8a243167c37296209bcf236c6d747119bce2aec38b87109bcf0d2457283fd16a6379c2208b010cca0f345038b6b1b5e236c9548a889bcf0ff49e38b5296d70d2457283872c9a2dca59fd0350efa15742b08447089611342d9947b0e661bd2462d5a302f51c46529866706922b941b08249079a281c1fe8b53118a135438848c587fa2d4c1a48ae51352136c7ac8f952286158458f85810b362c04225844d16e64e441c3916f231e16dc5b5471187fa2d4c81a855d0ac2111c95685b2879b0ff45a988c515760f345b8857706e21c421e6cdaf07fa0f345a948c587fa2d4c46283cd16e523161fe8b53029a0d24572879906f636bc5b885772b66157c59f8a53163e10fe9448f512b350ff61fe8b73118a2cfc21f858d0236281a21fc34915ca0ff45b9837b087e2dc4387857d2a56294c1b88abb2512411c4888970918b294c1a48ae507fa2dcc1bd8585087e2dc44b889091e9e4a24ae48aba8a970ddc75043fd887e2dc42a58a0707fa15ce38795468a9710fc5b887bb29d10ff621f8b710f760ff43e7834915ca04f4b0b8572887f26a46d7854b1602379c2b2843f0dee1c0437f8abb16ca19cc1f28f5509f607cc26c8fe71f8a026c23d443f9bce15944628a071b5e152c580834915ca0d6c1fe87cf0e660e6c2f79541163e16042d3843b167e133c2a894511512236c33791210f0a23f447b945316d650cc91a83d9087e560aa29c4cf0eee228c19b94faa8a336bc4628a070bde2c7c1a48ae506b60ddc89091838eee1e1447f88f7295258aa450c5b50cbe22843d34de7918a281c6d78de7167e24b62d39450918b0d24572835b07fa1f3c09e88c51eee411c48187870f121b14a2948c594a615941a48ae506f204f46d7854b16020d6c12486672296202c428904716ca20bc4818f550f0a077c362826b29ba0244a708b1e8a9b24b419f454b86922b941ad85670cca10e41fe87cf06922b942a58a07027a15342a788c50d8a1b4c1ba91128a9755c42b3866506922b941fe87cf0d8e1c0437f8abb16ca294c1249183167e414c58f854b0672411c4818788a3071dec39884d3230555c62b3866506922b941ad878b11ee3dc4ab886d3099e2cfc2d387312972550454483752b7155c62b3843907fa1f3c2a485811bce2cfca28c731073655026f3c3fd0f9e414c6f353b1849658b295bca072b022c7a94cc5bf0b7a18a27fac34915ca0e1c7fa85950b262c7c7ac8b3ea3f71354956518986e254aa6d7cdaf2243199c5294daf86922b941ad8b7306922b941bd8daea05b28bc8c94daf96e640b433f8b1f0cf22dac3408a89135252cc91a8ff716ca2cfc37f91210b0a164c6d7502d96e60d24572902d10954616124836106f6212e42591850d8e47ea8c2cfb70d82212a8b9ca0706f24a24529502d8492294a6f3c5ef163d336e15a92b698f3198437f87df8ace1e2a1fec90f1202294c6f38cdb0fbe2a2455d83fd1ea631e26f3ca5310a60d245728359120240b4544936706ee379cadc502d90a60d24572890111b62dcc1bd92892ca6379e55d86c7225e2dc433695709b5f281cb258b528fbf214c1a48ae506b2243c48082490eee336c54483fd16e61dec39987bb16e244bc33387a70d861b1c5b28339230652cc2a584d516d62c7c5a9867b08761f7a1fec34915ca0dec1fe8ff51fb63edc5b5867f1e4648d458f86ad07fe2cfc2c2859316a6521c5034cdb86922b941ac890f10a624041bb95b90d8e1b3c897952d18f32dc45dbc7bb16e525c61a48ae506f63fd21e2c5f70be60f14a1848c18e2616f4399877b0c8e09447f392ad0dea4ec4970454b86922b941bc85ef140d151e11e81f885970b2c129835286930d248d6854b071a25c42a3836f16e1151e54488c116e61a043b9897114a6091c2a58349230a26a43c086670f82379c66d836b2cbe2aec2c08f5325ae23fc5a98547119123062a594bf0a9626a4abe8b530eea0e5454488c114a60a84123918515762edc18893030bde473c58f8c79076a2174a4b86672aee2dc25dbc54b072a2a2452982a1048e461416285ef0e662c7c1878683040209ec41a87cb1ea6548c5b849718a960d247f548c194a60d541b1836715762dc438b95b08a97152c1a482c511820dbc1a8864720b923065298349235a2a2412382c5140e46144d48b7106ce25c455d871706d62304865834d167e2dcc3e08681289e378c48681871f4e410a4b8ca5306ce199c1a491ad15120a841238a07230a1c047a988ff120620bc7d3885f04ce0ed418882d512e22dcc3409121031e410a4b8c2c5071e1ccc187820104f2061c6d7454b869246b4544918514a6) (ReplayFast.packedGroup 6 0x173456386e30db62a7c3b486b31f3d2b1e61b8a9f8d62182e3568d5c8b9b16fc2e68ac70c162a7c6d68b6e846300e421786e30de203b409a806f04624bb6a98830e9b5b1b6c2fc86e30eda36b421786e30de216f42e181f91f1e0194034830f2cae54c49764dad8dc617e436d876d085e1da435985bd0b7e3e3cb2b8b6f1b5a0ecc64085e118b936b662f85e119312a7e2e686db0de20bb437186db0bf2173456387690c161acc3b68a9f2ca603b409a957c953f1b8c2fc85cd0db62b1c3b681310c162dd4abb86ff0ca636b40e180ed039e598c98b8faf14ca289c54f83772c8936b637186db0bf2173456387690c161accb3280912aee1db43789667266259841b98fd1061e0d146d65667983230546bd825d144d598637186db0bf2173456387690c161acc02f80912aee1db49988373242236b60bd84eb2cc236b2b32d6530dc617e42e686db158e1db4098860b16ea55dc37f865301da073cb3193171f5e29945138a1b28ed598e32981671f820dcab29c6e30db617e42e68ac70ed2182c35995770eda594c2758dad25f259861d98c3f0b8e31fab29c6e30bf2173436d8ac70ed2182c35996532ae1597e23583e6acb31bbc36d84faaca71b8c36d85f90b9a2b1c3b6860b085e1bbc1b984fb0b7a170401d83e708d648440bd460b96ea55dc37f8ac70dc61b6c2fc85cd0eda1cec32486510de216f432185c10d7204c4b2996572a7e182c01d83e709d60bb423c809101ce01bc1569658acb70d9ca3b565994ae541ca3b8a8c8c17192432185f90d7216fc2e1860b0466086415789b300dd182e6d685f926221b8c378830f2caa182ab2bc5bf0b82145c202565581d654c2b29c6e30bf2173436d8ac70a7a1db2305c22f26264be4093964d007e594c6278c4d01b2178430556538b8e074c6718ce101b24d42b26cc3d0b8e318a924d21106a52b1e2fc85cd249254fc3e08ac6ac970bb41b9563b8bf60d22924c5f90c861924aec45cd8bf2192432185cd0d6e1f042fc86430c92173435c963b00764922b1dc5f90c8619242e686b70ec64ef636d86ef09f149262de85c108524ef47ea45cd8b9a58ec2fc86430c921ad407786ef0b7a170436d953f18b2171c676803b08520f9c8339248ac7717e432186490b9a1ad42de85bf16ee58ec67c85e105fa31bab1dc5bd01de08fc211812f20dd17363e086ef0c861b6c2e6803b04b258b63b184f8a11b427c3d345cd864a4cac2fc873b16ea2cac3b183112aee1bfc2e6912f0f4e0d9451345cd957e1bfc32f836514ae23f442188ff145e079c62885cd05b20b7c15b908cac5744bca169438ac5348441a84b2b8c92190c35a8b2b01de3f5297cd2f9182958860bb84f6ac2f0d4c1b955ed86ba3112adecb7903ce2982844d08916ad560e2e185c12b051e0e3c185c8ab630ad41af82d88f2f190c36d817102e61e5aad1c1e718ad56860b98472ab373164646825d1741563662c8ca505aa2fbaac2c2371fa1560e4ac9034aafb54cc0e755778b7a2da2563c6f10db60bb42de85bf1a2231646528bef05aa2b1aab9c6e30de20a24143830eaae34cc46108c1d075a3062a9fc5bd0b865092a99c6490ca60e5c0d18298aa6306940e7552b84920ad41d983a92b7a42e2a7dc5bd0b86151a7fec2b50e0609240f390b91ffa0b62a78c6ef0db652a621584f69ad330a45ca8c0501a204846b454a782420344376901f0fca1ffc049932d801250a27ebc0fb2659325632486531fae3f4263dcc9518f60ecc61251bd8b7a46f2a52c43125312b1e5638ac30bf62b12a48c6470c9e1ada8bcc7172a6e45e2a46c68b217946f626987132379517e07591cea0d710bc83554538cce4d929fac64127e947ee26991fa9fdb134c7f651b7a36e1e2a8f3c35b0f113d96a3d8f649e2f133c8f34f0f8c4a189c0374da39b4612247874f119e2e3c442418daaa59b136c96654518cfe57b27b9d0050e223dca9f0c6152935233633388cca6d702549f08568a56f009c200527b820e003c0f648cf848e199c1bf86810ee6159c21c88cf11fe23dc4648f2f0d96547a821c2472085498e0b091f8a4671ce416386f4a3f313548fc51fb8e1246f28b9c16128be1b9c379927aa2df0a2c86951218e5a238a84bc0732919411622e848524113fd61d883ab1db13f2632c86472b093a3607380ef24c5379ea9f864d257d36be1009572976f04bc9ad4b7392123d3c44fc37b25111f4e9b387d3287118f631e8f7a8c6f15ec0c1427f879613d213cc27f0c6e09e20cdc3790b16066c21d824b027a53742a883b12922227a5b8c39703812dae1b0824916cb0e145a9c68110952c0639195a08cab19e412486690ca92b962b390e0951306c41874a53a6d60fc2503c70121b9202e0c38d9a8b3f13542b8859e8baf183c2eb4711884610122f3c2b50e0256321fec6c70f090f3639285e686930ff45a983cd0aea1c445b8834915ca281c7b1813914a6445c5b28a891015281e1fe84d516a50f361fe8b5309aa1c445b8834915ca2c0433283cd15764a4447b8f711b5e0ff45a994f122e50f361e689a907fa2d4c0a881551f7e1c5c3888b7123f636ba1e6c3fd16a613541fe8b53079a112c5b543cd87fa2d4c1e6871116e236bc50387ab13522c7c5b5c5710ac12c7e38b877d0ca21134a524a078e222dc46d7873313520ff45a98fc90e2e13544b8c77d294e)) (q (ReplayFast.packedGroup 6 0x4bb6100812d01d60c4437186f125d94c4e06a8f7519c543ee01f8c4b2626074c87d4b7988162de4209932facae338297cc40b13424c42974c1711961486e32886432b4247a2909c121020d474e0a48fbe94b31c0c3808a58a38f032c06b8bae99574cbc6558c92a1ff118c18f50f18de216f42e186db284a0ba284eccdd19e12fe65fc8c2aa11311fc7cd4faf9f5e107c20e8cfc9f5f474c6834dad8b7a170490d4cdd9a0217846334bf9982e178461b48498cbe1bfc424913c96f3106420f8ce495e333842e38c4c9593344467685c718b12a4697c8c36944f194c378962891d720c413545cda32623ac94442318462412c2e682310b7a16fcae4834916de295c5b48a27157d298621989a0944f1c7495049e5848652924d0c241253117362df9577069217ec5b74431972a1174671423188621f0411885cd1a2108c62188231048616fc2de862908662a4c53092fe886310c411886490c8626843b08faf01ce4ba24d0c9a104620c945648329064e4cac21885cd0c921bbc32186db238e331c4f286b90d6e4f54b1649a1886208c44d08a911526289c57886ef0db610acb104af1846226845488a93086200dc32486ef0b7a170436d83e72596576c0739066952716f42df824315252a464d0843104621bbc2de85c10db60c9c192832927aa2a444f28a27085a1d94561d2cb07cd2a4632486430d721d8435d49e581ce05ac4f283729343268451384310dde1b6c0bb84fa944f08c42e686490de216f432185c30db6331c1b28367144e0c9417794252bb127968d691ce934308c412186ef0b7a16fc36d89a104621bbc36d909c9343484c31444318b8616f411884311342279419081f915212a565c88cb108b632e2548c2311342173454887c10b7e1b6c54a91ff1a212a562de85bf08564e346884a91886208c44d089e5064217342de85bf15221f046888a93885a18a2548c43113422794530c6ef22c9279611885cd1b224bfc1b989e515e126862e6823108624cac19289a093cb286c66349a193ca0dcc5308a1b134129962b2818293cb0dcc57883671343331c3b08cca886308c432986f10862016c9088ac2932342245ba443193222fe411883110b9a16f42df8b79239e268421882a113ca2a3a218c5bd0b7e170c6448b8b048656142a38629084e10b4219802f01a2317461f840b0862320463f8c85007e087464183bf02521f5422d90f093cb198c54a8a9115260d9c6d649a18462473c2e685bd26560c9419489a112ba2a3c5328f0f2b45268611885cd0c860a847d78c88932346b44f2838b235a08c432886530b7a469c8be8157242256246c88975139626fc4d0899103ce33726d6d36521fe43f25fcc2310b9a2fe48d6881b1b5a059c11885cd0dde16f432185bf0db630dc1218faf0c5210b4909c43309f13ebe1948761235136b632485bd0c8616fc03382af291a037c0718c370d761d849c64c7b970a306412e8c1497f32de411886530de22fe47d78351029e054c63d8dad239e2e14610825f183136b60a7815318f63df41184c7b8b86170402d802a97f308c432986f117f2059c5614bf984620dac2e68c3725fe1d8461c4b798462194c37889e515870be41a949e592864842168cbf917f60ecc5f842318b7a173411882d11b5a55c437886db05da2794048816b1586295a562c71d24252b0e1aa8373235a2b0c5628b7920e62a52562cf530e0223fca3b8a2f23262a3a561cac31592299437f947693cb08c437886db05a236b4176957106aa16f42df837314ae54cca798c19187e2f5c1d482d518f62b0c5628ac9071a0d141c587a713ca4fac53288ff030e19f4adecfa7208553ce1d994f3182955f611b8218a7d72fd45fc825d170536b616885cd1b5a4c2c61b86af18714c2eabe83af19461abc6524dad84621bc436d8dad2c9547161198fd09b5b36b444482d10462173432486510ca61bc42df85c30b820dacade83531f82424cb2a82b1238a031c07380ef2616432407881192ca605ec9f584a50ae216c44fa8ca118aa2fac6198cff19ea049c113840f0fb559561209653a0362afaadec6e30de20d14908830f00b653f26d6c6ef0db646b48d39211007613ea168c2310b7e170c1688dad04660864ade965302ce46b2b29c6f10db6592aadec2d11b5a0c2411885cd0ca61bc436d82e91e9a2bc450d957d998e1abc6654af18b7a29845788ac89b5b1bc416886e3061e3256096965485a356f4168957d2ca50b462e682312b7a0b442df85c30f82594c64a86271b590b461688c88992b56f4b299661025a073c033806500b63252b30d5bd0612594e37186490ca61bc4187812d034a54c402d80df052e58a41cf55bd846256f432986f10db6594c0b382ed2c2d594e37886db05da0dccb31838b26f63f42aded5bd0dc6192437786f10c861b6c187812d034a594c0e780ed02ea1ae43af84f6aca71f04adec6490c861aec07695bd2bdb04b4a98557d8c86192435b86bb08621b8c2de85bf0db655f411b81350ed618a2adec6e30de20c3c096957d8c9216f432185bf0d761adc21880ed046e46a4314553398e2310412e8b8c95e32bc4ade95ec85a31b6c37882e91946315c66382d104b6289a118c2310c9216f432185c32a7e151caec4dadaa660862118c2310c92190ca7d8a9faa7e1ae2118cac704622a7a563c6e30db61db4356876a953f) (q (ReplayFast.packedGroup 6 0x54ca143cb7919c6082464b81230062333c67087ff050e30a45dd803d0faa407440b82eb18960b541368107180a03c400781e918c62e548af82610862568c6584c638b86170401b947e85d72de467182870062333c1048c97024630a45dd803d0faa407467087ff0de2170c2e086db007247c416782eb020e03c4079802b180a01fc5ca95d922bd30a667087ff0412325c09185bd0b8630a462580391fae30140798107059e07f2614cce10ffe30a463f8b7919c60a1c6678209192e048c01882d504da041c6028005001e3f5c3ea8037102e2e5412e81e89853082464b953f189609b460281af2ae64fca143c209192e031c06d80cf01aa036463f8bbb172a30a4976807d0346318c14380bc99c32de4a798ce099cb08cc1438fd099c32de46718ccf0412325c09180310dc61b6c80f804119c2339c212842719ca33ac3b68ce98e7a0d22673c03116f2338c6678209192e048c80f804119c200142df85c1080a595c27f934d19c9333e205841b081e4cbc6724b798412325c37886db16f20bb4a9f8c7f07660e9c6148ccf01da57b25bcc209192e339c5bc8c2899cf339c60280f30412325c0918ced020e1fe440286490ca216fc2e185c101da43ec9768c63046608640969573039e2eec0c281a70236536c03c814519d23dcc62350fba3e2312c6738c0501e6082464b812319da041c3ff87e718fe47245ca825d21f5472663f8209192e05c48e451f18b7a170c0fe51c9875a32c287dc07501a6024a676c209192e16f42e182d503fa312a673cce7265630a2673c209192e2de61d992e8925f00c412e8093243e24bc00592210fa9082667686ef0db613e487d8c29024200c48e48c7f01ae339c3568ceb045a4fac5bc805910f204bc104901d23e21fec37786db085e1d8cb2b854119c213ec2bd84ff020a132c008939588fe0fb29bac22d247147c607480e3172a2eec8f88073012543ee87d932b8dde1b6c9cf521385124dd28e4d21319cd43ee6738209203a30148e48b952aee31fc99586b121f633aa995c209180a03cc3fd8108a1f7082480e8c0523922e54abb8c7f21f630a40998ce70ca64cac026812527a63394228939505fa0be4a2f9423209d55de06991f126314cae87d8c29059e3644625932b026630148e48b9527d6082480e8031205e1cecabb80c9177604cc0d1904eaaef08a498c81e723a14cae6738c0523922e54104901d00a24c648f892e998fe484e3598ceca3933014909932b18fe472497480f304121fec08382cf05ae364462551c98266339c07480370412205c0928ce5085e3e145768c630476312c0b88cb104b64722995cce7006e03cc10487fb047e4cac083812519ca10bc576532b8b8616f4a128c4b05ae4ba2909cc2921f730141048d698ff6020a673c03105fa318c01f94f321f631fc10f8ce7185204841d58ccf242609bc1398bbb1ad2037403e81b9017935a6abb8ce705fa318c87d8c7f043e00fc9958031172a47c46b45577a1f631fc17e8c63006200fc10494f3043e339c61481210756333c9098273177609bc3fd85c30b824dd4042805b005603c4a145213a6561bb43f8883d076247c46588b950ca2190cb1f816b23d230149ef8bba99cf43ec63f820929e6407437786db19ce2e540b984fa99cf02448f8931901323014218816919cd47c62de85c304ba47c287dc209102e0bf46319213172a43ec614953f2aee312a87dd0fb17760bf463194f3007e4cac01881212a7e312c10e86ed102207240c682f9199d484e87d8bbb047e0bf463194f3007e4cac01885bd0b8650940738c4b043a484c0b582b1180a09bc03c8171185204840c386ed0fe20292909c5c30b7a509462590fb05fa08243fd86490ca632c416b921300fe30140798107024230a4a2f82f90539484e328864328c611cc0b68173180a30a40799212a4371944321817708e647a287dc2fd18c653ccad0932b243630a409090faabb310c4ad1c16f19cd43ee625821d01c208fc158826f21f5568611f95898b7a170c0fc521b8412205c17e8c631896486c5ca9577aaee32c413091c8aaef2e5410494f3203a059c0ba8c0519ce10c49e954f399c6033c06a80d917762e5490d8c28a657102c995420985fa08229cfc16909f54e36121876529494cae2de85bf19c6106c9888ce50eca4e32538c1a3039d082663188230b7a170c17c820914e233ac111932b273e080a995cccf0dc619243db837f04614c4e0d79102a4cf03640e44a7199d2333c371864919da318c32886ef0ca616f42df87610d5a4e343578ce3084e10cc63f829519c212842918ce504e2140c2408a7084130be466788230dde1bc437485bd0b7e17049898053024204946148ce5245a069c9aa8ce1003e0824675876508664e32104c7550bc22eec10480df24cd4c4e17c8ccf104600c42de85c329e655dc9898ceb26564e7e0e991f1a3e2312a995d285040e080c5dd85e104de06ec061849d19c14c4ea7982f9199e04bc01f882304864cac62581d3250a080c5dd826f04e206ec05e8c7f002e01f49cf8b9508164c4c3ea532b848616f42e18039265601bca52840b19c61f5406d942518fd53cea799577843a087ca99cc4b2a7e31faa79c0c700ce0be4667803f104616f42df87d516f233ac9c6932b0eca312c67281d308364a1467180e31775523601f82230fa94fae01f82fd18c5) (ReplayFast.packedGroup 6 0x4d46148dad109206740e7486788fe540a424c1350b7a17041f384510b7e11fc7cd80a1007619443778561219217f4424915f0fc22b044028867022e073a433c0c900e611fc2fe80a1219203c409a8541202608c40e78185034a57944338c0d19aa0e140a1486788fe28c2424cb9709122e722fec1a7196103d62df847f1f3630ac2418489185a30cc6148dad0dde1b6c27b938302f502b610486ef0b7a170436d80ad01ea30ac21083e72cae470a07ac2090b7a170407a842918520f9c22885fd172e48240c2879781da04b40e745fd885236b429dc6ef0db6595c27b44ad828e474a07ac0a10412192432886ef0b7a16fc2e086db01ea10b41f3853b1f3612b4253453b841203d405086510c9212942de86530de2170c36d8aaf19ce2f8c2a3816502e21e5c6268f7f196a0d4454b40f581ea028432486510dde194c37885bd0b7e318c2528cf717c621240b988a508a205940b887970ac2301c65a83510bfa14ec5978ae306c229022fecb29147e0d84569453b80621074067803d0bfa12dc29d887f024a2b0467991d9030a06546588cf49093028463186510c92129407a80cf007a00ec2de85c117d20f9c452806d085605a40ba90c9144e03c42be8a1e895b4bbc8e140f58142192432885bf189633c2056c20901ea12b442480ad0ca20fa432480a1094a194c2df886719a2220417e909d18ce0a7413b8a749103334432883e90c9202842528c9b11020e9c641488199362f94680803b0dc61bc42de85bf0db654fc62782ed05aa2aac5548cdd0bf608cc556876d08564192433c6510c92028425282f90ca216f432185c110ce10ac275813507ce11e4072953090cf326c68086e30b7a16fc36d8cfd0eda1cf4596963b164d02b637785bd0b821b6c2148dad01da0f9c22880ad2412061459240ad98522e7c0568b8b10ce04b40ce929a90cf10a4614803b170601e411680cd082603b401e80a115da04b486480f117021f6c0918b8d1f0a08ec5c48b8704e6074c05492710feb209c3fa40ad985210a401d8867015a235c5c68123170102b661480ed015a09bc8e28b8904ee2202433c19d10cd02b661480a100762e0c5988079015a1fc43fe90c901e204145c04b3181da064c440d5ed1725219e6d680ed166121261f48849019203344338c290d622e2a424c5bd0b8210b41f3845107d221243f287f122be219c6d680ed18521ac45c5888101560614598c6ef0db62c960e78a29826a13da440c26f04e656145c4486781422202424c5bd0b8210b41f3845107d20284324865110920614904886718521ab45d048498ffa16f41f480a10dde170c36d8849001201cc03c88811b5a30a45c1816709ee2e049c681090a8e4c5a424c0a107d221242de85c1085a0f9c22886e30b7e02a43f7901d012a220407686ad1efa073c03490850c512206324865110cf12945cc86530de216f42e186db02ca1e5c0b8854706a20bbc65c8be5152e313a424c5bd0b8210b41f3826f2b0a212463382731906090455786510c8611e407282b0909309bcac28c290d6221240178b8904e62e2a424c86701da09bcac2803d18ba220462f822b109249cc634488181da3df2433c0ed007a09cc35888671efa31c2433c221109249cc64248498822219a256c5bd0b8230b42148c2907ce2e14228802f00e6032404a87e50fc22b04054826f095a561460b82730d623062256c03d186e104c5e884ad183a048c11786ec895b0bf460b827705f2309207aca290412220461884ad0ca20fa432480a1094a2abc61b84eb185e1b8c2de85bf0db603d45928bf905fa30743b6873d164d03d610484ad0ca20fa432480a1094a22045148c3117a215f42758aaf186e30bc5bd80cf007a1b8c2df86db01ea2cbc5fc85fb16620bf43b640f5824a00c420786ff227a212447e822926f2016400880f701ea21e41f788a3279d2abe2de85c1085a290e2bd83e694532204104865107d2192405084ad094a033c01e803b0ca61bc42de85c30b822abc67384eb02d205d4047835117d20f9c2be806d085a00ac0788a1f8de216f42e181f923ea28a45218c4518a2287c9bc931718a70bf470b4a43952e32f4663822926f128a65c08bdd17a6098450f8a4306be28a25f4c57b19cd2abe32986f10b7a170c36d816502e61e5c0b88351197e2fa48f985bd0b8607f454b8c52910319441f48649014212b4252840f0412194c37885bd0b8615944408ce319ce05943cb817106a22ffc5e791f503fa2fd454bc2d7143f2a5c5578361143d229637785bd0b821b6c4524ce78ca216f432185c108f253c41f34ce397e22eec0678b8500e611748384cb18a2616b2440c5650dde16f42e086db11021144452d4a907cd22061f4840f019e12d443f8ac10a2a3a4406784b51102229444187fd0ca2192405084ad094a32c42b28ce18dde333e36d84f6996304e42b286510b7a190c2e0842b07ce11e42b4813b027a333c0b88c2517a2041417c8cb0999f194c378835115a132c60918c1c992f197c37f8fdc98ff0284631c6490ca216fc625cf9b1e5a147c2534c298b7a1704214965e980b33fc2418cf48f071bfc32f878297c304b49dc4bbb81f6318a5cac6ef0b7a170436d842d15852de6242848919e11c46907809288631094b2b420984122f82175cb5115fe159c5b642878b7e17043884209850e082464b822b044e)))) (q (q (ReplayFast.packedGroup 6 0x25c094820919c236b42de85bf0b82340406c887f1f361084796847f07ce13fc2288a9690ff025c094820919c236b443f8b9f1a0203647d78cf7008200bc3768811039206143ea87fb03520c7c5f684ff285204bc078811c90ff33dc0208097041233846d68d0101b204a47d78bed00622ab20d4c20919c236b47d780970b7a170443f8a9f03522aac6808b9f01b211c45f683e70062108467b8041155b1f543fd8bbb01063042555c20919c22a7c0d4809710fe36b47d785bd0b822aac64d8b8d17b20364238803107ce108464c80410faa1fec0418bbb17f52aae6708209153e06a437186db0eda025c43f8dad1f5e2aac6748cfd17ce2e6c06c816d0fb603cc6054aab841216f42e086ef0db6470c1f384210dc61db40208ce919e52aa607987da953f16f42e1821b153e08bc11481f918812a7e651822b044e3224a9f8c568353025c068802f0dc61b6c3b6887f041233846d68faf0b7e170c0d48ca306922fb41d48f9f062e336408590930ffe578c63641a9841233846d68aab193a025c068802f0dc61b6c3b6887f1f5e00ec3248651148632640209239102207240c28349063e2f6427f8503153e32840d48fd70aaa2aa2555c6e30db61db45558ce917cd2aae04b86e30db61db443f820919c236b47d78a4319d22aac6794a438b7a17042108a42955708bc04b80d1005e16f42e180410faa1fec08593e5059e07f46284aa9894a16b254fc0f32801002e005820285ef090c81342358c92194c2df85c3046a08647c282f701de447254bc41b096a41d42954a75830e1452518c3b3171928a606b80d11715288e17c8cd8943f010401f8c6493431bec893487f825221260938c9c8f07086c7e88e168a77061c59b93de895b036499440f58b7e170c3ea8e171956424c99840ad806200cc5e9409999060ecc64d4097812e02b407a8ce101be02621a8c07d010a06020d4cc0b18221cf45fd40f5812e082427580ad134201ac06f8a70815b025c056820900761b8c32486510ca61bc40d484eb1b5a2efc0b4817302ea03d44d08c63174e023c5da835100ce01ac5de84a51f7e073c0d281a7022e2ee45e387b70666311c42441a9895a1e0c0d484210a7512b637786db145106a60d481cf007612b443f8171264521fe5d38bbd1786192432886530de22ed41a8818118522efc25281a5034e2ee45e383330a8a21262408ace8f0700ecac141a98b7a17040338848813304d45384097835202b410486ef0db62ea450f86af051e025c6d6809909ed0a3e3b08a92812f08240d480ad17522f4460e8123185a00c42de85c1143e10b41f384510bf21bbc36d8c1901b608ac51892990ebe1efc6178b9509ee106c5c2887f0aca1e0c60a92f3059e0a3c60b803f0faa40743fd80970012041a147cc1d1832561414783a718491e0e37885bd0db6077c16a82ed144a1e0c5114a31983a30646168bd1024617042de842d07ce00ec32886430b8608dc11e8c17182a35ec5188c2f09d611e403e802b01e2041c9a98800946300fc60c80db17a200c4292841b172a21fc83e4a1f946230a46d68a1e947f0dec5714a31986e30b420e8bd1147e2e1406a8a411462048c0928c1d2bba30ba518ca31182a339460b803f186e08a4019803b0faa1fec7eb921917e1290632486430d7128fe5e886490c8628fc0918125183a30bcaee86b8947f17042e1803b00fa00ac0788bd1185a30dc5188c150dde1bc436d8a3f01b630646728c1703a629041378fd711b229d408387f9104249c461584212cae4b2c8f44a7597a2305416782d71af6308411f812f065e1efc1b94a418b82170c01d807d0056037498480bd0c9219442df81bb022e523a51fcc37146230541148c2d083a28fc2e085c3007601f401580f10fb62f4251fc6ef0b7a170436d804118561084b2b8ac2946330dc3248643153e00ec37784291b5a038c518823b1b2201bc09b915a946316fc2fe8c2b082630a45c2802f0b7a170c60e953f03fa3e3c60c82cf182e034c5e8812302161feca4641a9815a06a461c4a1f807622067eb817a813330a421486b110fe2e1460c80d30b7a17041f38451271a2f4460e812301321f943fe810b059e4bcc6bd487f8b7a170c2a38c7a90930f9c328864325b506a61048881109206a22fec4951f3506a62fe842b09d62294328864308f206a407286490ca249145e5807d034602fcb2b8513094106a632184eb114a194423c80e5026a19242df8537143e06a22fec87f0bf9287e79684a527ba128243fd38d08561ac461480ed026a1bc42de85bf0db6287c31493ef04360bb4538887e943f10ac0768e35026a190c8d448818412220421689a09103220449749a18dde16f42e086db23860f9a497c6430c921ad2440c2090dde36b4667487f974a2dfc5d88baf1756048c9f282d501a646c44974849826a03b45388bca8353190c27588a50ca211e437186db0ed22f2c09a80e5085600ec7c286490ca65774902930903520a522fec42b0bfa190c27588a50ca211e4072813500763c3a2fec6490c86268435d40f58ae240d2056c209015a03d410488490b7e11fc7cd8b79180a1bbc2de85c10db617f427b857b07ce019c035939a8bfb16fc23f8f9b16f2301432885bd0c86170421584eb07ce11e40b286ef08fe19442b085fc909308243778dad0db6212427b44ad895a073a424c42901da) (ReplayFast.packedGroup 6 0x3e6c50f80990ffa1bb425e840f19364f9462744bd851e31349f28c98813317f404b80ad0412000427588a508a2220c04c84bd081e32041d98c988133025c05680988bfb02b404b80d901ae320a238c097015a082400084eb114a114423f8471110612cc04c44718c86082400084eb114a194423c8097051e048401d86490ffa17f423884a48bfb1ff43218209000213ac452865108f2025c14781210076192497784a708e301f49348fbe851f02b41048001012e16fc5eb828f1e5a14dc2388a930bf911c610480010b7e0a3c2758f9b015a229432486432a490a3e104809717c611c40568bd70c8619241d98bd917de0a3c35c4471812e02b40008bd708e22fb49c685fd87662f62238c209000202b45eb842b0076192432985bf0bfa2f6409b823508e22f5407185e1052e2e941398a868bfb02b45eb83b3012d11c610480011852025c27581c3007611c44408ba488e30824000842b026e00ec7c28bd5170213ac0568bd7114a11448af82730fca209403792710476074c5e940ad8412000427588a5085600ec3288643015a11e407786b108e22fb43fb8be30bfa08bc1118bd927822f522fec09708e2082400085fd17b2049c0568b8101a200bc32184eb114a194423c86b117da03bc22892390fca0ea48af93d317be2e949098bce8bfb02b410480010856190c27588a50ca211e4077803b20cd11c610480010c8613ac4528651015a11e435880970de216fc36d847101a2032c5cf8b7f0bfa3394aee8b97171254fc1768b8d0bc22e1c16a8ab888e3025c0908209000210ac32184eb114a194405684790d6203bc01d84710fca1ff408582cf23ee2004833901a9003082400084710fca1ff43fb80970242042c16791f709d6229401886430ca202b423c86b319f2316411492388fef0824000864309d6229432880ad08f212d62df880088e3190c104800109d6229432880ad08f216fc25a84710fee2e5c400c4bf1f351fde25a8471012e0824000842b09d62294228803b0352025403896571f7e03ec60344b58412000432184eb114a194405684790d62114404b803b173e06a48af8c111fae2f22238c041012e048401886430412000427588a50ca202b423c80ef08a210ac01d841308e21f543ed87fb0012042c04a82cf23ee2e1c83393e5171911c63218209000213ac4528651015a11e4077842b007608bc114822308e22e349e08b8888e30824000864309d6229432880ad08f21ac4228915f2a7e385c6728baa8353034404180f5a3624f4a056c0f502d6039c2e185bd284a082461480010856025c01d80ad01b212b45f28c4f18123394aee808318ce326c40082d5026201bc12092311a0102b607a816b041230a400084eb114a114404b81a917ca2f3c0568ba5030e11c43fb8ac1110e20340e48055096a31fc2418be288e3025c0c382090b7e29d48ec908917c502b62e185bd284a082400081a917a630a45f280ad09d62294228842b012e3394aee8bd517b200fc10e81272cae2f8c20794728353039c1048001012e00ec0d4807d2bba3efc0789339030a55cc05e41a981ea05ac07385c30b7a50941048c29000210ac04b803b20ce06a417785c30b7a5094104800101ce00ec215906701ea05ac97d8c2918121bc436d82ed0c9219442df81312cae01bc252824104662fdc6038c1109064c92177c0f3030e4ce20d4c09702420824000842b17622e9c5df8bab044e595c5de8041081e2aa207ac0e704120004215803b20ce082404b8c2901ea036417740f5841206a404b81210b8616f4a12931702161fec3fe8c290b7e32ac84982ef01ea17e498542ef99360ebc65c40f5812e4c841048001015a13ac4528451083a523407a926d175906a6104800101ce10ac04b803b17ba419c98a400199c208245578001043606a42de85c303f2314a02cc0e1242500060008097041233846d68faf263e2f9c67e80d90352290c16b8aa9181600c46838cf32472204401d81c91fae0be45e0818d19a500060d4820919c236b47d78a4305ae025c09485bd0b82000422883e700d6016417789a30dda0c7c40884ff10fe2f8c2818beb26b62f3c0e4818908e121fe16b8129134641e439d87d50ff6042c167930085df33841048dad1f5e290c000845100b206a416b809702da05dc1778bdd074a11c617c8bde85df04a45548bff074a0be46004059841236b404b84ad23d24c3a000c20919c236b452180970b7e000406c80d7095a4c3c641847119ca427457f400199c208246d68faf035221fc521800105ae025c09482ef131e268c02c88871b5a12f45f2498f812e04a410485bf08e22ab45f18811162e1bb429583eb131d2ab623f82091b5a025c5f28be309062e949028aab830a0722177cce1041236b47d781a914860b5c04b812900620164443831f097a0bba54fd32d0129268e018802f17010b5e17e8a1e8003025c09482091b5a00ec2de8a9f05ae0bbc25a8883110e1ff458b853300022f8c018808300b2301c01e8fd717790006430923900020fbc2fd89a285df13fc04b8129041236b467880410a0633fc097935b18122aa45f242d7841236b404b86f10b7a170c36d80d901ae4c3c6418471284a05dc5f28c4f05de32e416b8aa0953f04a4295888d10de2a7c06c80d7095a33c464183f319ca337254fc52b11262a5c99e8cf0948708245218ce090ff)) (q (ReplayFast.packedGroup 6 0x15e45114a2980ba00ec0308a2389ea4a7c27d4a0d807200ec38985dd8cd617724f0c4d500761c3c50649a98ae2265602e803b00c213d47ac854087270e4c4d9488184be391a1c9c3931352265444094d31245220602e803b00c21b5c44049a9932a26a451886e5072627842c094bb124527864f089ad0df200ec02e899500c228c4269854109ea15945118039132e267451490df1eaa262a518ca31132a0e4c02e803b00c213e42a094b9124528c651189e1135a26541c9805d0076018436b86f70e26248ca5c94bb0a82160427a85651453265c4ce8993134a133cb0e4a23932a00ec511857109e9288e02e80612a9215024f0c03b0e1e278426a8a0d8ade13ea4f0c70f0076278450684d30afa13ea506c5ad28e127864ca805d00760184a5c85410afa13d24cac995073a0a124cac3931245263e01d8c5a91031b94398854109f10e4e0c2805d00b6073c440818510e20e4c02e805b00be01844c7828906aa265410485710af60d244ce897f135a262c09e86f91347199487b49958afa22024c7c881030a0e4ca38857d030a0dcc8504881910251c2443c6f309f522060c2803b09ea42d4438839300ba01842a081850032005c2cd8163293d0e4e00c803b072613d4440935522fd220601d86d70dca13ea1c9c393058a45da438c7bd11b5200605d93e928451e7e4c184ad130d1c4615e84c0897b197c333893a846301cc06487112bc90826037823100de08244008871097a1dcc05d8697072e007401c803b0b02220410b84051ee6128c9f48435087a0a644c5829f0d621acc2ed887f0cc224dc443896703ce1e7c1b188a504923fbc92f48a58b6a232c41590b88f3f1e7c72f4887857a0bf4260488181760e5c00e858128460a4c32c8f73200a1ac491a487fa3c6266225ec0bb072e00742c094872bf2101491a8217097921c608d82089003082408d880100de21564c9882d8b1e265a400c23100dd1f163e2899c8fef1efcaef47c58b12264a305d06f0b1e26522fed19306ba20b225ec6b1052508260378209124512d639c8717057a12a2104c20900de1604a3890ed136616544c944ad8e1a53021eac37105110b4642a9288841301bc104899c85131c5c15e9536841301bc10482318b0251c44d942098b1a248a08bc4212b59025e0c9933280e30e041bc8a6a809f124c104401581a2013c04b930f0d622e7c0658b7f19ca2e2408b8b970bc201c47eb801480e300042de85bf007226dc2e38b86802b03440278b83012e032c5bf8ce517124c3c3588b9f022e2e5c2f080c7000216f42df953f170e171c00a89b7051e3efc5c98189022a283200ac04f01a2025c0658b7f19ca2e245c381d300024c3c3588b9f0b8e2e040798117172e17841df804300a200d42de85bf00e208c45c98189002a1f145068879101206ec9bb83f1028a160c5ce423180021ac45cf8b870b8e2e0437885bd0db60a240dc940305f22e745c682ed03160b544f0404f812e036406380010796013c256921b00fa32e414783a519a1050600083cb2779013e04b80cb009e1acc5e54117892a0822027cbbb00fa025c67285c30b7a509406386e30de216fc027903701820a2446c81410412429408b94bb187a313462482310bc228fa104c5bf0b8227f208bc0010282171c03e80c7009e030404b9037006e3efc67286e30dde1bc42de85bf0db6429408b897129760a1c118820917d62f545f18b0f0bc22d62104c0010b8e00dc03e8fbf01e2013402880c7013e114492883d50001050604b86b10281013e04b86b1009e05063598d10809f170c04b85bd284a1ac403e80371f7e03c423f8497092a050406382090316013a104cce500021b8c32486530de216fc5fb8bf5180e4ddc0e9828f0bc221dc3db835318022b8c4138231070a49c2027c5c3012e16f4a12807d08fe1254672804f018e00041e58209017a09bc168964d15e24ddc2f0908a85a316f4501428f83720a2405e420980fa00dc08a8fbe82831bc436d86e30dde25c404b8ce50086031c00080350ca616f42df8c6b18aa303467a8d0d03a608241df85c70bc24ddc5068b5910e206e43e1835302822baa104c185031202f41448cd4815b0efc1f6409781ae03648e38a29012e320a04cc0010796596204bc00107961bbc36d84fb08da47a2000c097051e048401880ad0412000427588a508a202646148a29097a12d4168880f102211c45c59375172d0b4604b8209000213ac04c8c29015a28a414788a508a20b442388b8b0bfa0eac17c8b9285a3025c14781210412000404c8c29015a28a425a84bd0bf200c4215803b0b7a16fc1688137046a4c1c16b87d5082633e43b183490c0617fc5b144b58132082400084eb096a2292168c097051e0484104800109d6026461480ad145207240c288a508a2070c2fe860b035214dc9b882d08c17082404c8c290bfa000404b80ad097a28a41478121006213ac45285bf069212fc7cd860b18e23264116804108261f52305c28f015a082400084eb114a114404b822f07660c5c640841324d517f6056809714622e2a25ec097013202b40e184bd0c1612f404b80ad1f3d12f604b8001013202b49c68c890756288a238d01d0ff62a7a04cc6430c9202b435c8001041202643b28a92813317f404b828f024200c40568209000210ac32485bd0c8616fc35d875f27de18a410d823708e2) (q (ReplayFast.packedGroup 6 0x19b412382a104f6244442f882f0e760d0c1048889006e00ec1dc826904ce070c065836d1d120a2422a89610afe060a1b6c0390076017c030836d1d4a58f422a8eb3012a47ac3f4436d886a00dc01d878d08f60db422b845507250db61b8896084c70d0c2bc879f04c60f544b742638af21f141a1837f126e1a04150836d2a5a24347d3879f208608244448037007200ec42587bf06aa392c6dc8ea51a86322c4828263019201cc0918f3d08aa02549d587e486db0d0c2bc836d0f3f41ec4e2436d8e420d0c104866d06da1efc8578f9712d90db633684ad0ef20d0c3e2837f126e091c3408209002e006c4dc89c112de198c2df868505120db41aa898504ae51649004343926e082444487c505420dfc12386810af21dcc01c83632a2a1e7c39088010ef212b433688331372270433187d303ce16fc34288a5130a390472184350686196a419c66d095a082444480390f7e42bc72581e7136d20064e289c3100214c4a1c8201105620cc653479f8f8a24dca8a836306fe15e4a96890d121220bc7a7943911a21e7c43f8801138921fe25689b910db0dbc425c66d0e0a1efc3c847c58412254231fc35b0c170e14490445386d219942da81e70c163d1c229916911fe20bc49d88c888a7114c22f88eb0c7d182e1b48665116222e443688cb106223f4135845722d115e6506884b13261f14104803b0c162514495895313160da47a988ff145e464c2fc887f129e3f3c2bc894b129a4cfc8ca89572aae255243fc209125625147a988fd116a082401d898f0ae21c2427a89570e23149479b460b926e212c4c987110f8a199401d891512660da47a988f71e5e182c38d872313724cfc4cc460b8d021e6402e805b00be018435f957b124e046c4cc860b10fd24561b382470d021f143b987a7114223fc21c8437145e51dc22a80011e8e25944b182c50ae244844ca47118f8a199448a891b12621c444c1491b95362472388c5b50d0219943b982470e22246c47f895f145e20bc464836903ce3d1c49dc45504d524563b98209128a24ac4a9894713163d4c2da82b511fa564c46f484b8f8a08240168717141a1fdc42589151256254c4a3898b0dfe0d843d388ff11fa240c7cb82bd10f622d442f89570982429c188898f211a0edc3a1894f05520a9c23181290af20c7a425c7c5141a1fdc3328681133a24ec4c1824706c2212a4cec7c50fee199437f899d23aa24c24cec99d0dfe246c12386810e2e1dcc4508439131e25ea4cec3550511264e37f87011265262e104803b0e361c8c4ab933f129925fe34293e08f8b1f1449b492184962d4a3e2c7c50e2e00e4848897f0cce0d841248b651241212e1c2884a9243082401b803b1292429ca6f884b0cfe252a42ac36110951f164b3820912a21c0450687c52c5626323e2c681006e00eca6f8f5311ee3cbc3e2933f10aa58ba3e2c98b1ea623dc7978667006e00eca6f834912423eeca2889970b021f1451192cc92431c6c7a988f71e5e0da4333820912961a04abd874912422152499ca0d12d1176633585d892530e148c645d9807200ec2ec492386ca50aa416c66f12651fde38b90948f4341a47fc476f8cda1fda227c24f071638421c9c037007200ec7228d3d1d4609843c68e888413113c01d87a1267e1dbc41689231282113c7cb897300be017402d806104120e4c3cc803916e6079c4c391ad0716052c0ab89290b5e0e0472e49238ede2004227482d80be017402d80610412113c1c99039106e270a3b7c82d12461dba416c923089e3e5c41687a706aa206c50d482d80be017402d806104120e4c47b8f2f207220b449e492380be017402d806104120e4c41689232072269a491c03b089e3e5c48487cb1ea6248c44889689247199c2278f970dfe1e9cb218710905b20dc22747a1905a113c01d933f132e113c4f085b51f2e0e4c4b3899d0e061e8433c8837134d1e86267844f1f2e259c1c9872300be017402d806104121dcc3d0890b11be0ad4a65897e905b12b44d24801807622444de476f889e00ec448893a8c17498c3054441806e00ec220857526751c467a9878506c2257a2bcc58521dd113e2bc844f131517961888710889f113c4ce8a31069226a44c9876f134e52541c989e1135a1c6c2f2476f872627844d6871b0bf617962f294512ab220b4a1a89228bcb1bec01d890b121222d43e5873f227a14942b284f4889f28c433083490df60e4c38d85b50af21dcc00b801d0a8610e452185250bca1f1422789930cfe51447e7890d121626b4345866d119222d43bc82450e7e196c2fd85bf134d179602e806114620d2452185410a4a1bec1c9871b14d61cfc47788e7117e3cbc2f28ff7134d17961c990391fb61dbc2f285810b1a0dd41f482011002248a535c5f90bf646544d34a438df60e4c02e805b0076017c03084f50aca290c4c98a6b21c23c5c47b89971e5e3fdc4d38209207129ae1c9803b09ea159421c871b135a1c3c27c84cd0de6134c4cb8585221a44a42a4867911ce1f3c4d3890f0f4a0dd4a234a43807613d42b284390cfe3f3c88689ad132e1c3c85849218236248251fc24f235a0b147fb82170e6e508c82c4a31941a26922bcc3930d160d2401b803b29be15e401c8f55135a12f44c989370cfe288c5148fc90db61c5c7c189670f8a0da43a44a238aca15b47e6899c8af3017401d80610e1e) (ReplayFast.packedGroup 6 0xf6e2e083da92370e548b949198192579248bc7172991245638b914092271c5c95642e98e2e0ba21c1c20d05250d061c1834091d71dc48b048b98c8e4412458c7752c8d2296344908691331c5c6854889856a56ba43fc7732b510e261c4959490eb1c04a0c483d8eea525a419ce2d1c050236328808c905b00d49c74019802e10cc1209064800f4dfc58883ba8007116c00387e5012a000c0068018900351a41ad836713991fde3fb8e311c7a06646bb47f78fee3bfc0c68daa8fef06440c78d9c8fd3389c1d48eb68f8f1f2c7a782b5252218c419c47c58e4650522d3c39b049a08442d3829c8f7f005c38481591fe2052c95d82cb1fcd1ee6329835289fb0c3c07f84fc8f67005c32992488f3f134c29b81e88f1f16cc87247458252049c3a14727885a0f94314465d85165782320c017202e3ea412084bf0d1210f484c84a129f203842138f810db61b8c85492988c0b405c7d48241097e19bc21e94e108e6039c1e5800120120ac22fec49f0936196a2f8c1bd02390bb638b82ec8bcb032c3fd880f0775176e98181ce8bb304a40e445cd825e4d2490e45c99eb6127c50045a7837651c22c7c0171f3a401a25ec2bd097915e630b90ac8a77124406180bf0996021c345927e8983005c9e544bd8e72465a256c03f0f8e0812177c0cb05dd11ee065853a88af1fcc43a80a7001a0fb2220c3bf081a0f4a1eac415006a036409387d48777063c0e44393805e03243e442dd892a02fa15dc31702150966ab485ae8433134c3958ba28413163c2ca89f683d31c2427b41e586ba092415a81e70e06198c47f88fd11ee28bc41788431ee23d1c13396352b620b7419f84190456048c55441078e060d7412485fd211e0e9c2e64093812638c41d38e1881270ecc760407b82d2059c07d819d17c24b6404280df103602fc7ac816280bf094405c808e80bb214c82387cf1206153c317878880b70e2c345824f052900ee7fd8f711eed00e600b806f20ce09043b44037802e03bc7ba90670ed100b6335861d27f9007600b9080803300d422d84152215005e3e28017003a016c498401780b6005c00c8f97127d006600c805b122600b200cc019002e00e401d865d24ba12f2016c0190df20ddc1ad824b00b6005c1678037005a00e49b2961b11fa23dc481805d116a3dc442f82a505460ce415986cf05720aec2608311076e1d043a1841f0252407c3eb87d50ffe207480e810703d24c6c68e405b848e00641b3866707aa00743b88a0d00b60df41bb891f130617bc2da87a712f223fc47b956b292e25dc220897a80bb005c47b89031ee2217c19c83b505660c44260405b802e0a8400c83670cce016c3c28903057a217c94184c080b7005c00c86f91f2e0d2200ec7f7002d006e380835f2b1d006600c89ac802f259c02e805f04b20cbc00b807b138e00744df85d908f6006a00ec07b062e08244ae83931285006e01c803b0bb5005e01c803b003a176c12c805f00ba0cbc22b801700b6006c104821912ae26e432f8061130a0ddc95440618e660e3c61d405b8412255c1b285d913721e9c47f882f287224fa00ec2590412017c02e832f08ae005c4ab85f9141a26e4839893e802f0d94380805f00c20c5c51885c50cbe1e9c47f88fd120628bc42188b510be00742fc86290e82464ca1f85c90e8a1b3c38f81e5082e0b6c09284ad0d5e1ab404983b707760dd492d80170b4e265a00bc20900ba016c0168017017a073c6b690d7007a09d441e4093824a00b40498037005a34dc06b8919063d024e06894a70006001404991b1285112b63d3890310be00dc0168d4b226241441ba83b7294e010448b851f1d89007618b8a3106ca1e9c47e88b521fa210c47f8a2f0e02082402e805b006e00b400b80390076007405e81cf1a0a12b47298d491d8636f46c791930e8a079401e8417294d12b618b8037005a00ec3028603095a3d1c6dd8d471b1a0484068803d00e6420a256c6030c0a0c5c01c85c71afe36cc6bc8d17056e04849ff401d862e082400e8955072624f223dc05f00c2283431444578032115c50689bc88af096400c89c5062e08244ad805f00ba0cbc1c98940803b1cbc343801d00c217c4a6c85ef0801115615a936725fa56ba1c9c20900720a840f388891c7d096600c807b041200ec44882591396256c4de828512821f4c1c7898684b300ec448801904120e4c1ea87bd050a0964337882d131a25243e9838f12ed0f5603d89b287271994384803b112201ec104872d072625744a987bd050a0d944708375128e24ac15a928903ce3dc444c43938032017402d83930f7a404ca7488e106e6073c85043938076224403d805d00b6017c030906f00f6250c144c7012c550066336801905121c3c3c843439d2e350c1308e4a85131eec14440198afa0d0c1b782890e4e1ee4382801907361ecc320857d0f1d006602e805b039e006400b89e102c615f4a4f436d8e0646021a1c70f14510a2603d84ad137e250c1a1828903ce0f544ba434380f6250c25689bf041225741b8836f12ea1f4c4c4428980f608244ae89430542222401c8e4106c60a244ba427b8cda1a1c35b42638cc6229203dc9370f8a15e41a182630e3601ec4b9828906aa1794482407b868612b403d83d512d101ee336807b06aa417203dc7c506fe1a0449b82630e3654b44868fa7208616d43318f3d00f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256a4d6c36b12b9256e2b2834916822d5458189a70872256c3e7890f221a40e43408b6d106e2a2a2f6c60f1ecd0e462b8857d072215ec26686f309a62d044d385650bda24247e5895a934f16145aa495b96aa41dc58145ed8e3615947dd8b2116aa161485189ad0f4a1a045b68375151645dc5739191125228221c8c57109a617b459a871b0de615ec2b88565134e54b453e895b22ee0dd41c895170f49269e37c89090f96438457c495b9f761be438d857b0ae2159458a8ad915f219941bd87a51fbe164c5a889ff1253085c4dd45ed8df21c6c2b8857d16c2134c37984cd0af6159489f8f170bda16344fc8af71562438404388fd11ee04e47978f7112522b54a26952d14ed24a645a86f90e3624a415a835f19b629dc8c38375134d17b637c85650af63c5c269871b099a2bdc87088fd116a10e4332913f0b1a27e4379895b2ba638dc2f683550c16291453b837b0caa0e5c4d3d4471679256e37c85650af63c5c269871b099a2bdc87088f71e5e23f445a8665227e0c443a085f90b1a27e437c871b1fa654b42f68a7706f60d6c7ee9235167922261bd8fb71ea246ba3e3c53706911dce39c87371e591c2e06493188e0b04a4929461781aa4f4a243c35f0f8d09e626d8599111107869e894d1023901de391872100ee046c0f0952316910786390872300ee046c1c681e113820b1438c86c1149244bc47f88f712063e9c797885f090e46b453c86812c8a0a847fc81c304f255e2243c14b00ed07861b38a4880ef0b1439187210e3227ec4d38705142201dc1b28355137e1c5c4ad40778e421c1450889a7235a2764340872313f6270438d86170d961b043b9870b13a226fc333912f048e5914150965b11fe23dc46580d100ee20bc7d38f2f04ce329c8218ff903c607841038487104a49f2382c721134e1c8c4fd871b0c2e0b1438c870506de256a4d3c7230e4227ec38d8617134e47ea4e0c7230e42270408d837f1f6a29e24e0c71b0e461c8430b837f13b246b440d87230e4227ec0b7879e937f278c08d8ab2937b032459b891893771a3c8eb83fb01760e5c14e8251049a0454015489d870a46e23d4c23905d1108e211849525d51a6e369833a8a0b1494282468d8cf21ea230bca0f02362d1a02ec61700ba160439989bb16d9185e2c0861720260d2230bc68d0c2e01742c094710d0e4b3c5438ae3027a586c3338a508d1b1604aa8461780ba2812181c3770d3501762c08303113a01742c3868d259e536c4f4805d099e496c898868d29b651c44eb87bd06921c7c30b85650ace27b44c5d099263a538230bc6f904960d6c1ba88750f0e18b44ef88ff11fa0acc41788b50c2e0bb40ef89cf0542199c133493b81a24ce2450c0912cb5021e21c8ae50ace4b1a02ed1310d1a4b3ca6d85bf28e2021c4fc8a7715aa04f402e87bd0ace0d2457b961b0c46291a44ec3030b0222742c388a09267134c44448a18b7e1ccc04389bb168122762c0868d29b62282181c89d0b021a34a6d830311431ccc4dd8a08913b160418187330b1626ec59043038b021a3496794710606162c5688a73027a0d6c9d8805d208e159c48187a715e6571458d43038b021a34a6d830313f2160c4f943038b0251c434694db259e16fc399877b09a60c0c37a871313d2275c4f98a0304960d6c21d868311410c0e92d868d259e536ca388303113a27a44eb89f304960d6c21d86830c1e2284501469b86b6460a30bc3111e82477202ec35b2906411c02e89030d8a1e1a1ffc20f0c2e5462043c68f1fb20ffc8ca821511121bac26f8449226a12ac043869a911346547ec8237042a0ffc39b868f1316148c08c8131129626a425547038e06079c49d893311120eaca97883e937324743fa820284f302841da8279062208040dc830e936f1dd4ae549b38c3a1ad24d6c679214523d61ad837b1f6e24247a787cb0f0e1b1c690423591ea3f0c7dd4017802e08d24d4c01720d5269e00b9210934b005c513499d802e2caa460c0171181266600b8f0e932f005c58f4995802e505a4c9c0171ec9263e00b8b3e931b005c811498b802e46ea2eac0170ba9262600b9054930f005caf348f3802e23ca4c2c01722e9260e00b92d692f7005c7e34979802e51ea4bbc017287925d600b956092e7005c865470b802e1c2a0acc01702b125be00b901889c7005c271496d802e2bb24b4c017283d259e00b939092cb005c8334959802e25624b1c0171ee9056e00b815a92c3005c9914553802e154a4afc0172271257600b913692b7005c8b84957802e3cea26fc01709bd255600b903092a7005c8614951802e3f524a7c01720c9235e00b88d6929b005c793494b802e3f824a4c0171f89251e00b8fe6920f005c4834945802e3e124a1c0171f0100ae00b802a80df005c037494182ce43aa46ccd5104ba396232ec24f0efe515c14e8295010a022435488d90de2197249fc017085e41222edc1330bb511c6068847088a71dc4229401b856a006a49ec2bf22f124ee1ac952a8bcf0d7c2f348cd8ee22332450c771114123ae2bf90ba91731bfc47546578cae22e249bc77f229124ce1ae8ffc92631c04ad843c58c9a0f12495c5c3246502c621e80b08b4f1a542d3492781e60b4a16ec0e305b902b620680ac80bf112402f492186ce514a147c0e1051d247e1c58a3e8fc708743f1427b8f7609ea48ec0cb27bd) (ReplayFast.packedGroup 6 0x2f3a5f2c425080d11d6915847487cf10ac1f34bdf97be0e9c1d98e2e97bf3a7c1d48e0496ef16d42db8b7697af075c0fe4bd385321964126825107912f3e389965d00552f2ea63850f24b52f269808540879300ac4a383c896f738a45bd83b307563ae25e3d2cf06e52aa60908aa8977700845dd4bc38ce24b825d5c1f7244a2eaa5bfcbc301ae2dfa5e1cb7f01b6034c6954bc1806200cc0178d1c977f008ca374a91952231ec5274b8b80022e2c63a8c89139630fa5dcc9ed177227fa443c6df110d2eee01281629773159c50440c1a8e21ccc5dc80dd00fa03049024bb98bde4c725dac4d309f52ec62518445080912e606b84b894eb036453a4b5396a612e25d7c0f326712d4e06d8b52975b4e8c0154bab8b861bd25d4c227045e39225d3c3931582482a5d2c23300dd29c606f812d14e12e8e9da91d91a3d2e6e34994d128d92e5e018930c836b02140da8162972b323c64686f4972710541e94b89971239b25c6c2bd2bad2e2620e948c970f381c74b83af1d092dfe5bf80d101b234fa5bfcd2301aa37fa5bccb791ad6032469141ef83de0bb25bdce7b07523a6225cd1db0972361259fcb3f1c6d2de606880cb1a312dce1d48dd28c233a1470383a91d410bbe7038db905de3762201c42d0782045c308840296d71e9c37f91e096cb0a7c86283b1075a38625acc6f9010d0a5e12890d1052d2d4e0668d7296930af41764b4783a2080a210c42100dd2cfe11d95d6836f06dcb004b37899e2aba4e3c25d138d2cce06680d31a2908c613a8230966304847cc810a880344642008b2f878e13ea060d4bb01812cb692c84f487ab1fec1ea4b2b857a38da594c733057a0c3a593c66f29d527464e88abe964b109428b8b1f82621502587c45926bd17a620a83bf0bd12bc63d687c095db190c328847695d72bac576822d043e39ba576caeb1cce088c7414aeb844208bc1158e6a95cb39c410f8e84959f06949644ac3a48e11024b9c2c512e52ace7919433223200a49704aaf887251d2556c1230fb52a7e6c484831d4d2a6e78884850902368246cc2270456392a001c41500050d0e1a18d3511b12a4e34985a507f129e61ec802a94eb032c6ca43fd86c2092433383fd067129ae09e8ffb1ee2455c79a45d58f7a1752524c7170b7e1cdc95544c1826603b42604855849221521aec35d04920ad47a988f71ee20ce447e884311fe20bc1b683a72171291e3338b6a9487075c0fb4a3f845e00c40919238894b194432484a49463007c08a80bc945302140458298944f048c16a927a9447174c9a59380943703a421493da896f107425b47eb90f21faa508c5d31f1d283e7ce92c883c346b4162824f07321ccc34a830f052a0a7407d812f01c20784a024a0d8ee2554a3e2c2b506ae1c043e24a07a0be0edc094850693c327845264a0194ee161453e49fb81c201ba4fbc9cd14162d0c2c38b5693c7174c95a41d983b207f24f0c5851489274655a8585156127364e6950b13fd27362c695549103353c440825b04c23502440c8811a6522de1b688b71e8d272e13089c78b8e293a4e2c035006600bc69849c3988e2cca146c28d0922196a4e0c5f90e3657ea4dfc5f92bf526ee188832306421d0c03785252bf926b691b8f8f0bc5265e225844d005507e616081f893071a54967495b9f1e0bb248fd23f235d237e1b792749197168c92748c98896265a45ecf370e82107c116831e8f7f1bd427983cb000116862d089828f370e3c142473f935a456a368cf37228e46ba2f1c2bd064a0bb2083c2b5020d140638f88bd116a461c2f185010e7d1a4647b91e68c5b1a44127838b042e46b448f9457010a0a721c8c23d04860bb219ac57d07220cd45ba433786220bb219ac5650afa15ec36e84cd09b2135c26984e90ae22d841c8879b0f7e256c4dd862d0de62c145748b690cca10e41ad85b50dfe232487788ff11fa23dc2c08587188e20bc46f8ffb1ee2282c4e0854f157e0cd419b88cb0da22dbc4948a8d14ae0a8484682670622077c17646d18bbe26fa316cb0515d2199421c835b119223f447b8ffb007641fc5058581188e295c124889106921be431686d1119617b45b789bf8f3a19f4546462d86b618b44518377137d270638082b526ce228c4dfca8d12522dba4ddc57107222d5a4adc7bf072215ec2be85710aca2dd45828b570cca257c7f78a0b2c3e1f3c48088c906ce295a464c78916e922e620b83d28f371e6c3dfc4d307222d0a3cecf73072e19644a5821128451e6e38f8349072215f45ba87250f361b041c884d30af615c42b28b0516ae2dbc86e90e10b0e311c47b8a0b1ee224a4546839109ca1b9436e93670c2a2ba43b691dd0f7d1e6e1c884e509a62afc5a1871f0e4a0d244dd8b6e872326fc4ad83910ae215f427484d3099a15ec1a48b610f3622444e0479b8aca16d432f86ff227a23fc47b8ffb1ee2270c57b8b35156210e47e780870a922c3409c858d13f222e4390879d0f362cf44648929048a29dc7e0918d15a922e62b2913d11ee3cbc45c952d056a29dc8d38ad49387159489e88f71e5e1bfc39188b92a5a3d0c53e8ab5234e0ad456c49c1956e2cec5a78afd23c6281a4dfc95b0722139427484d30de615941a489bf29420c942fc95d31132224430a8ae116c619e447a49bf8e421c8c59e89bb8c2a52824adc57d0af615c426984cd0722)) (q (ReplayFast.packedGroup 6 0x18161f58edc83b3270c30288150f81016e1ae8cf5121e31ac3e0805b166a22545ab405b86ba33d4635890f06ba33d43bf87c100b622545228667233e1c24953881515622cec2d58b0d0e02079c33f8e570d7e4ae40ec92b50e324a543df405b96c2295c43a92a7102a2afc5b485ab16463d4c0f3843b11fe395c799906325ce016c54648958e76114467985339c463ba409488fb1dc61acc3568e931de20eac116841f201a14cc48488950f9622b43d3860c921f33d41ae8b4116aa25a4581843916ea161439184cf14aa243c0bf873f12ba47a455e8ccf0f820d247758e271bc63664294951508f5333e38492ba921f04e40a5855114121f3c487944a91471c24451496999ea0d745ba8b4116aa16145b089690f8231ae30285ab1de525a65a084cf0b0a29546358b2108763eec4868909105e3f2c2a8813902fe49d404889692c2a2a2c1508f33199e099267bc6ff0d7d33d61ae8cf52a0d31ae3378b410e461a2421e84bf164e24dc6358a8a99eb574c39f814b20ad33ce2d588158e122052635c37f0d921a043e6890d04023e9c29890431e5a3ec259fc5af18ba3faa451c95d257520563bf928112be13da1aec35d21d6205243ac99122b613d40c186f307be027471b8b3f065a01ba1aec35d10ea2b545748ae715322b646798723099e44ca43accf9102a2d846358cf510ea2d0c55f84cf056a1c043c388fd11ee228c7b88b6f26ce20dc546487586f63b4c67b89d113ee21d41cb8a0099ef3b4c77681bd0b5d0d7640a8cf906ba2b545748ae71532315467987230e024a9c570865f0d7e19e43408ae3106e299a1aec35d18d72d045aa8b750e46161467b435d99ea159c1ae8cff138615146328b2719360f94635435d957e26449538b6906ba295a67fccff15622bdc9538b3b06ba291267fc37b0e46338a67ed59f11ed33d667a8ab499f3205487594f6902b1f048f28eeb0f8233e44e1847f1c4e20540be4cf99de616bc0d9817c99ef0dec6714cf5966a1f145ab4815902a33ce92f8ae8902b27dc09488151906366240ac0cb07762034560881503623b62678d5352355339e34e8ce6994332848d74ced8c8a193435d42c180020f2c62c8c6f2b1a2b249a141ef858207ba600c2d504ba2872419c8331802384a583d2f5160d18ee38d837b056a18ec79b453b81c614ea675c9df1412280c5628a0498ab31545664ce9826e40ba673c6a70cb52eb65dd8bbf01f62eb22a6c6670a99338e3d289091e9e1f2c6718ce7090e0ff45104ce7957a4a2452a4ce3ab0e2b9a66ec433085e1ae22a6c2490a99336e64591e919b31a242554c0d886610bc35e4beb800210642068cf6973b00045ce8c3317d6303467f81a988b606a266bc31719de4a2412e8ca1909e210ca3c4c87990e0ecc6504cd58cf258da669c6871fc9195621c865499a30ab4157806e990332046fe4ccf83be00b45b344a18d12519c2504cbf8cde549a633cf71189f0ddcadc447d8cde132404e847d0d750cae195806e91db3dbc3c388f71ff63cbc4764c099ea222725ccc65f149d079647f81e5205912b670b8001006a30246788c671732313c84e8075077e074c2564cbd862e277a65cc135209d30d626d9542984f1b7c1874c03832a35c2575c229045e2bac1788e3e92eb55744ba4bf3980630d45f98197184d32d67ac8bb89963136c7b14ca389a631b21ddc0cb0775000e06a8002800f036400344fd8de613f2460c24d1181303e0908c0e981704b46054c9d8eea52da5b5c65f16d50e4e01e83928413162410443c386fe0f0a64dc35b2881320e0d79602894b12946414ba984562ea264cc76527d92a4e2228a928baf19b42eb4a23847a288a0f5c21d03d5322e34495be8f671bc43d9491b8b46246a01bc42f006d25be1cb896e92ab1bcc4aa4c898e0246da607c0d1212d25a632c89689807303c0c581911805303e66b8189181d32166d38e3894d329a474f407186fa01c2534ca691bf918460d8809381261842641c6510c92129a640cd2904ba37c207ac0d501e931fe32c81dd129531ee2d785b3088e4f1a638c9e114ad31b6389911498c7318c78a8d5b08b63c2a5efcbdf1d023afc1d58e1498d72cec8f18b6898d317042df86510c92582a632cb0515f2161457b4c6398c6355c22c8d5898c7117422f8f0498bf4b9c88f830e98bb052c0ab85ae98b708e40ff4997932e4f1a62bd19912be3f0262acad90ace2b9a0ffc1f903fd314e072927295372a6c6d18f1098a305ac5b24c4d81a20252625cd891d620664750428d851a434a624c16f16c92de606980d51d5111a6234818296672ccc5bc4c418242049c6df4c3f8196034468d4c3d951629f42b38a6c9877092c5574b87887a488a5a9cb531d652cce06b8b3288ef13ac23b4b539cda178475344b989722d4a1a0c4cf06812d965b28b868073039c01c4c31893645ba616d63d1d652726070803888eb11d427684e509d62bb437a4475813211d2046c9c9011a129a615c43d200530a60d89370982f01fc04f408f8886023a238c47127f529e61d38dfa83f307e471b42e7929229e41e441f983f20b9a4b3c9671c6d302e0d3904e980f0b041764c0589c22efa600ce7f10660eac75e4bfb80da495a5fcce33183a2ab45e84bf7848227ea5e4c1371791129697784a497eb135427090e52b492fa6a6d811c97cf244c9814bcf928e) (q (ReplayFast.packedGroup 6 0x2c7a247c48f19cd370e2368da49b7b4a947c846858d761af434286289b0b08f47b381fc9afb35f46c247438e36472c3a14403a67e100c10c4d2d844e08bc7324d07849e418261fcc3f1a0e34b26ddc64720d9354e6a98e9b04ba396a6dbcdb71cf20b547214db38ec633a26d7c5eb2af936b630f90149b57116c54b4d7d84e235f26d3ce731d0e09cc6c94da18256048c6e14d959b42365478984191e05368620d8da09b473b4475a873d1dad368620a841d1e11365620b841f1e0d36466c88db1024a387a6c8c1290242370a6bec2751af9363e20d831e9b1b4cfc7cd82189b0b4b946c0426b83ce198c1354d158b5634524b8c5ab12e135fe38d8317056a0decaaf923c9aaf3cc46ab4d7b86fe355c798951e9af302444f54d33899a0fac3928d329aef2534a4e49b38cd626ca355c6ab1b9535ce98089449ae30dfca8f8fa5194d35b62db867d136d1016014840496b304e45ac4d678cce356e150824704cd123633d83cd87d621f445f848d1b5e0f326acc3eb1a6623f26abc37f2055353e8df91b3234a28da68bc709128e4aea565c43b08722b2a347c3972909186e25184271a2d18661ff842087ef1a3c1fb86192935083e394861b041d352e8e08f229a931c6ca8f4c4f90a2313a203cf8b080d351e7b88377294655fa699d04d0a11237637e88dc8ce719cc6994d41899a13da69fc1df1eaa2d3a373c6e70ed533f667e8f529a7b1f3c48091a49a6f1c044d14d3589ae4542699c3e50e264b8267fc38d02b233fa3cec9290f3934c63d387850cce293a695c77d09aa2922506c7011419348638086ff156d315e0ac8c569a3f093c1584d1da7ce1ad268dcd1708e530263918ad491a30e1460488d09a331e9c5b44ba78f4e2b8200dc37700351fa63f48ed882b71bbc371815a92e3270c77947b999fe1bc43dc415b8de2056c4b84477a5ba19bc23b44ab807a2e9a143c649050e12aa107c20f270d345e322864d0d6934564e18eec9a1b1c5c71b86e70ed11d4e2b78752975333048304aeb97522bac72982251d052cbeb048f2d165d342e110822b1cd9341e61f80c91aed341611580cd155933fe38492bb19f30b1467c4aeb845a2baa576c00107962bb267cc95f06a5154e2a9856099eb08ec0fb4b73847a07fa30fc6210c3e01ba0ebc1d7284929e653c8d6c963301d403c8d1a8d571aac1d58b728d57375c1d98dda8d43124435586a116312ec64a2922697332ec45cc93f699e7191432686b897631a2425393f70c2a2ec2671c07d263a0844015408f84a2023a670c4bf0d124e9c8804cd98e5a23ea140c1db0502095a667cebb1c0238ac1d98e9a85bb0b7401193ba9017333c0c4880a999f37940c68d66981f063c607474f8eb61d3c37a4cc18c8e193c35c4c6ba8c60084a074a799b96064c70541d983b2386c53c8e0898cb1d2c3ab812f276530c67fa8e97074a3a8224fc49f01c21aa46184c5d81ce4db2487d393121d2e6621384a282bf057c5a18a0b0b222c8a5b0cb1123b12cfe4f48a0b1412273c52389d694eb4b9c521942292d3045ca738f2c89e71b94279490f822e33623a9d5b5278d12de22d84b68e8f1d4c3a386f483d313540f448fb8e2e4aaa456c6671731228e38d92930e81225637d8740902b4acc88086b880b7338402d866d1e551b867c790c68d1b135427b4605829a1582109c3631465016e02d898d0425155e33c84098cce4612109c21300b605340bf814d081257c49e387c10c8a1934226935928c61aea204c8150dc1084e02d821315aa2ba44f487230b26155a109c21300b610244e78a0b1412199c8c2867f13e6111c87144098426479402d88950d1a295c270840902724eba204cb4306f2452c4288fa721da2c8c2c891a1151a50cc204860516dd1a3634690ed114522561bc821323ca016c5a08b7514aa164c124889519821a2c271824d1f062c0c334918f21da2c82109c05b0b02084c56a8ae913d21c8c2abc381252e338a109c58123ca016c1098557139e282c4fc837b201a24241fecf4f0f960ff22abcc7b23ca0de402d8213115a295c09c85572296411c481892103d20d22456c581109a1a3609c817c8427160452a889516ea0dec5048a550b66160463d8139115a452c8238911225a1a341a48b6d042614c2456c37b027225648a59047122244b4346834916da0fec4bf489584922dd41bd8b410e4628241cf8a8b112a386c340889d030e56f448648a382be213244acb4115ce2dd45048a8b0e463024a71432b865a0caa43ac9990ecd131e26484c700dd20569ac93c68f7f01ac90646e18e12448c9e384670c8a193403380e72546187435c45338d3a14ca35fc4d506bb31ec2ae434fa43a57d20ecc1d907460e846fc41d9a8ba0eb46fe405b86ba016c0ec8cf51dce0d3c2d5868908fe16bc0c28eef1c4204a43bf8c5d02fe14cc8f48ee114ea1afa1a7c34f1dd91afe20d86e1097514ce35380e926d90766228805b06ba076467a8ee71c423bb409485af0b56061423f84bf24ee3b821a7d00113ed016e67a835d121e016c4c8853313ee31940a5834f0ace199439f8c3d166a2ad41bf86810e461c04a15453399ea0d742998b3f1de514ce02d890f19ea0d743e0873b0a662cd44c88a4d1146052c0a781531772513c48487cb0f4e3d4c5a78ab5005a07cc5e745339322159c57b8b3f0a65016e1ae81d900b5) (ReplayFast.packedGroup 6 0x5496787c0802b000401a8c391a2231bc1608015177a106440b948c82830564a9f804f0352005c0b782f905fa385c0a083712961050637186490f6e005c00087c1187234446378015083200fc60a40b782b2013c32880e7016e11b40a095c10862336a05bc57d02b216f42e1942502ee06a40b6801700020f2c97c8287134a1bc4aeb94f7262e1bc4aeb85bd184231145ee8bff016e324c00a822712d62aa2143c15902ee0b5a0acc5bd050e0564171821d0dd10b8e0ac957102b20a1c10e864302b2192414386b90de2575c02780170ca24c046e18cdb086205020acc15905c605dc60c816f0c86192414386b9002e16f42e18f8f2b1207f4983806d00ca0b3c0a0857b17f6132c27f847f08622fac50f8391177a0caa1c8c001006a2fac50f87c9172e21bc0568be282b305643c680170f820b8c02786490de20bb45e3432b97e22f645e842e3809e05643c680170dc61f0417c9540850f005c2de85bf050e08f4314843302810a1e14395710de2575c00b92fe850f05642df804f00020f2c37886db0f1a53ec0a091ff05da005c3248bc70f810566324864302b20a1c35b86db002e1b8c37786f113ca2e5466583ad19490a1e1718177050e3572171c159002e1bc44f294a5072208f40bb815bab1a566c51041598c92190c35d404f85c60564027817502e61acca9f86b10949013e17181590d66056c171864302b21ac40278beb1756005c324832b0a263472195d53f1a1221240008035079630e46528d111592005469691d082b70564171832b028105660ac8c0b05c505662be83d502b6269400b82e302b224bc578899c85d3005c00083cb0de216f417494f7016e2a545838c9282b31bc435781591c6e47da0acc6f105d205621eac2e302b60b5ea9f80170de2575c674814082b715f4171815b2a7e05bc0d486f105da0b5c49741a9802e29840a0415b82de05dc171953f002e00041e592f90c92194c17e83d5059e0be40ad8e1702824bbc5d585130ae20a6c0d491cf04de0a740dd93550b5a03c423f84ad0b8e220c37080d5096d1b865c28b831702005455445c7800221843fe810917c64ddc5ea415b85fa54fc00b8a610d5e38240ad43d5802e52c2195c0ef085e25920d4c00117da30dc0d48d00843b1bc42de85c3043a07f2171c0171bca050216bc0170ca61bc4578961683532e7c0d48c10850f0b8c16b421d985e38da0adc0011a062e8410e8002802f026400b815b0dc61b6c1958135050e1acc01b4287850e005c1ea85c30de238dc2de817303fa269419585c70ebe2e2c4e3884b29ed171e14383d50de238dc4d286430db61e440ac432b850e2b1c0ad4287802e056c07683d50c861b6c0a0842f0ec60cac3c886e082b702641ea89a5002e050409a86e30c921bc436d85c7050e38dca9f9317209e06940d3815b0f6e15f4a7b8cc30a6e27422e3c6490c86171c3af86b88b8f005c0b985c70b86190c2de86f11c6e07f42e086db0f2253da2e3c7630eca30bc25245c18de238dc5768001079631d45ee8c4517222a546008c9287ab02640ba8016816f000462285c7198d005e05b87690d66005c42581410ed21d7c00083cb26220f5405b8017267e14f429f89a50b7e1704b048bab2a7e4c5c37882ed19a253dc6108bdd0f0600545de8b96933b32ac6128c1d074230823b4c0b70db60f5400b86430f2243c4370c9a502b1158e4d294f6894b00042de8ccb1a222e844e58c5887ab02dc0a082878eca1d8c4ce4159a9ee332a05bc141016e005c3b19570816f005c6468c38802f026437186db002e0f5405b86b10d661da205bc4a50f7a19440ac814107aa14dc00b85632b1201942bd95c1050e194437795430b86170437089f7016e02ec518802a8dc3321c6194563894a1e340a083d50ca21bbc0ac954302ee05bc3af8537002e00041e586530de216f41768a9106e60d4c64389c313ee06e41434159894a1e340a08537002e1ef42b885af0dc61bc42de86e10de20bb40ac8372894b005c6ae43d5802e1b8c36d83d50ed21ef400b8a410dc61b6c1ea8769028214dc3c686510dde05bc0bb8bef094a158c63489c3173912962b885ab0b5e06fc2524bef8de254fc17686532c2d29061ea8a4097b300041e580f315522fe25dec121024e2f621eac1410ebe2ef40b783d4977b1924321953f0d750f5600b81410ebe2ef42df85c10a6e58245d580011872340c62c8bef1826329411383d504d92ef600b81410ebe357200bc16f002d0b5e00083cb0b7a380200bc1410eca0b8c09b87630dc616fc2e086db177a10bc00b85372c120b5c5f58177006e339260acc151871339670b8001079616f460c8a91182b2fbc5548c12977b05043b28763125d2eae5de8ce5143d1ba65c589c7076200042de8c1485c71b8c37786e90b7a1b6c11d82e31755271e00085bd172231144e38cc6991b32341d88cca9833005460c80d31709380e2d683950b5530be00083cb0c86170c11d916c843b316410e8c6e9093380c4248c2e977b010401e8bbc9c134c7c9934c15982a30845c289cb186d380e095812918393806564959b149d379632486431bc937fe32486430d6e279435d4df989aa45143464df194160dec4f44d1d82624ea468e495b857a256c5944c07ac82301c12b4de58a26372a685c94709ed2b966858ae4996316c465885b29ba719ac9704dcb99ba)))) (q (q (ReplayFast.packedGroup 6 0x7de0878eab00463aa4136818503f604740978db900923624065818d1d420c2457281f684db105c2088ea51d4e0f0490a41f79d0a00c455480b7a03e1ffc05b9078804706140fd811d025e043c7558aa90386106c0fb8023061601246c48187031a3764750830915ca09b2185c0d9025e36e401880631552070c05f847f093a0c2c184809286173a9c5728f2883ef06140fd811d00c607dc7508189031a37646c48085280e440cb03802a83ef043c755841b01b206140fd811d025e3a146dc803100c601a455481c3061239b4572803f0fae407c41387ff03ee36240c38dd904db314406c8db900621bb43f281c31a864d746248eae83ef36e4554830b004202146ec826d2916392c16781f6861702f4015826f168d07ee0878eab030a2aa400f80fb1bb2061c0c48d891d422b245568497093a3aa4753841b00820be41858e851b7203fc0788025191e171c44187130fb6086c0fd88d8955b03ec6ec81871b1236e4078801f021e3aac0c280bf018a038c754841b15da13fc9a6410f830a2acc563810f1d423a149c193550a26376400f80f10612061c6dc8e6d15ca362401f8ac9155a0314576c8db0b652ab624b849d1d523a9c2078aac9593031c06c80bf092e3aa2087cab31d422b1c09881851d62063c0c58d891bb203ec8d192790a1a043c902931d02da3d641c59600821f3a9c27f8eb1031e36240c58dd9010a06140e18d4316ca0d140b1816f2a863abc248810f1d512b1e55982f91d412ace0c481911bb24e0c7584aa9824236e2551cb6505f230c254acc8f01d211ac2148a918f9219ac9144a758486250a177c1c3048204e4177461b8986186a535ce0d1a4a116c7074a6180d6413a520c35302ce3d322aed05b0ab9002e5608821001602921e2c3c527910d062c383408e8b42a4425431d8e8a0c741db4a3786d20db2201c66712d650b4133434f89a61cec3e38709146e100c1a74a378e761f1c325872b0e123634201876d05fa516a513c687259d287ea0985751961283e39584a88d373dc409e83790d3629aa361cf711e5e0d6c2c4963286070d6c12583030d861b1c41e8c4e82c305846bb49f58afa1e7a4f8c3e50af6443a4f7c37b02b5279e8928ab693cb1c4c4eac60f1a264b9c29749cb89b623247de49a586de571a21fd021159a572455089a515ee412c391870f0afa10fc0adc15b0a4a272a21fc723146e227c21f904715ea24443d285810b0a43b457d49cb856a0d5c37e8d412a25271e53a92e7047254a24d2c37b06fe0e04566836f2002532c4ea499d857a1da2044d13b011203124c9c72b0e12134c2e04985899e161c5354975a0a206f4898420384e6080c3fa891892d7199c3c24965a92a2b8a4b0c41b081e10547558ea71d4a1dcc3244955827a06a225bd3b71dbd129e34484a6841327d425b89f5041216142c689ee91a719ec46943f992960fe4015493782424dba044c0890b8524be4948ab2896f082425b491581c643a2247c13d1ef50006000848e922700046de490f800252f2483c0011a2d23ee0008c5c8e9f00043a746a180021a8224fc001093d23e60008c6491c7000466c474780021d1a452c00119cd220e00088fa90ab000496f4533800214ca426c0011759212e00093b2851b0004146484980022f9a405c00117350a5e00082968fb3000450747c980024db22e6c0010b99172600085c8897b000425e45fd800217f23d9c001126d163e000858e8f230004b0a453b800214ea3c1c001243912d600084b48ed30004890475f8002264a254c00109511bd6000946c8de300044c246ef80024022374c0012ae91b9e00093a28dc700047c1429180020a42370c00125011b6e00088a48d77000448a408180020202145c0010515040e000810285cb000417242fb80020bea28ec0010a391ad600091968d2300047c8465d8002466232dc0011225194e00092ba8ca300049434649800248aa321c0010fb118ee00090d28bbb000447145c780023e72285c0010a15170e000865a8b83000437a45bf800247ea2dec71703e61772252c35b0949158e00092c28aa7191c32786b48053008c014844b120d151e38e831b0c021d0227ed46111fd12de585859313e112b638086ff1545129601d869088630dec4f34407a46a2b8a1a7c001069d0f561ea8407032e06440cc8d5e880f0f544058dd1032635d21eac3d5080e300c6e744078316063c6b243d5901638ba1c8c001277d0cae36f86e685db00043ad85cc85d336140fb42e386ae35fa16bc6811ae10b0e79084068583154c47c42bb99c21af2143d099121d08763798974813315ec04c41a986b621320adc3570c75056637284fc82831a2c32e40b782420aea04cc2c312a9013e3338854802f089c513401583ca1e9a000c0990afa005c00080b7009e05d40b489a5028254fc1438014828347b40d18960809f06a400bc57d009e1bc42de80b7002e08745c595d70ac6271a00bc04f016e000437885bd0b86151caeb80170d5a49842b185c0802f013c37880b70b8616f42a395d7002e37fc0ad40b782e60002027c175000315f405b800102b206a44d2804f028254fc143c6b315da0ba20a0c15900020b5a027c1a9002b54fc252400182b206a400083cb0de216f4a9f814105da00543c68ac92b1a2ada00ac04f02b254fc378814105da06a400b86490b7e170c1b987b32126) (ReplayFast.packedGroup 6 0x5dc27a4033812a381c0198131021d024e04980951c0e04845554093812a381c0368d89035e37646b4880e80db01b46ec81b11b7206f404941bf819605bc0b58eaf1a8601cc9cc8c0f1d4a11fc24482d31d4d06f64068ac100da376404a8e07030a30c40b58d43037e2462049c0951c0e04840368dd903660eec758406d80da01e404a8e07030a36e409080f301261fe42f288051d62050c0de854a837f02543a78ea0812702540fb8e0680db0254703891d0fe21ff40fb4069884e36bc2f58404806700cc1858dd8806701a4019809300da145c592857b0e1210041078b2e806700cc1888eab037e07ec40741bf812a381c0c281bf0bb107ee3fd92431b7101a60198185012a381c09380691a8603440e4880f0ff607de0418db880d307dc01980951c0e049c0498311043601b40c281fb1b4a3aa406c9267102601a402485cf1d4a045c88c8f9b2166143c30990cf069107ee703847f092612747548d8909722d8493341f78066025470381270272024c03681851d620ccc757854503f6096423f879503ed09664cd899f15f2086c0368da5162a3aa425884af26dd07ee2af855c8127024c054c0951c0d024e0548d4301a200bc1858033024e376412c8ea7043601940368185012636241d08ea9099611fc8ec87f124720bbc75940938066070c18880928153070c0198311015200cc093830b1bb23a9c0c280cb07423aa415d81fb1d490e869338b110a2907ee0198127043606140fd433383860c440bb8b64861700cc18880950c21096675380330622025412c86111bb1096604a8e070066049c2288311043606fc04a8e07030a14b40e48d43101a204c560888503f63a9415d8ea90a2a4e746c481bb1d6107ee0208035081a4dba0dfc0951c0e032c054cd89012706e40494069837e024a019c1851d0a025470380a903f63aa406c824304b208ec725803300ca01b403489451cda00fc10d830a83f73a1412180a904b20254703823b00ca01b4034894504360aec7528c2d03f636946e1845108de15e419989fd05860ef427f87050a2e3aaa199ceb31d4e2d4c1df860728160f420fdce8501520aec04a8e07030a07ea185caa926dd07ee23f823b048630b475282591c9600cc032806d00d22514736803f1d66086c7d48c1703f647a46ec8d8923b21fc443088730dda4ddc30681291d4e1cec5928eaa8577286c3448a9484b33acc20e841908263aa47528ea714360f0415d40a99d0a0be404a8e071a86034411d8e4b006601940368069128a39b40e9803f04863acc10d81851d4202a46c481711d560c2c55482588617107420c84131d523a94753849505a70f0428b93b684b30344736803f26dd05c6094841f26dd02a60688e6d00e64df43f88825250902566dc8031025a323c53880491b1202540d295ed2536031c07282f91d52350c7428123015237640b48eaf06120c149ae8ae50fca258437640a9825a29c404a81a52bda019c94d8ea9015236e4647937b05f23a140918d8901ca350c03980c7006203cc0b881951d624d2412c920b04de0c2c3f2935d0c2e4f5c3858eaf08a23a940ba8e9706860b4c51184f10ff63acc4898b88861736e404a82f91d0a048c9e142599b7202540d295ed01ca350c096929b1d5229c46c487f10fde1ff480e869126ba3a5c0ba8eae82e304b45388095034a57b4033929b1d5202a46dc80e51a86031c6c491d924121fc422e87fd1d5e1a4418540a99b1211fc2428a9f1d62068428f92b6812b29c46c48ea11b72028404a819d034e3ac492080a91d2e0e8474282fd05263faca7f40a99bb201e40798185039a05c40ba8d431d5e032482285451d52051440388090ffa1fcc3f392431746457c755847f08a2570204ac0a11d4236e409681cf2536031c0728ea91a8601cc0548dd901e6064c1998e9702ea3abc22e9045012a48247588543153e147c12c433383260ccc1d081431d0a202417e87f326fa39b2054c07301423a8409680fb02d2059c7578e9726ba0e843f08e8515820bf4736827726fa02a462581a1153d1e560658b6107751d3e13b8e6d05fa024a348c927247507ee06880cb03f5146e0dc8c30861705d474b41fb9a8607de8f48d88812b2de403a845d240e02520c7cdb901f6070c0c78fff03f636240fb830b1a864c74902816b21f243b4aa7430b8046063c7578eab03f6362409480d108e2114422e8ea9122a43b4af48bb883f713d47558eb10252008c06583bb267220340048ac1000e029c754847f091210a450d8ea71a8644641e0847109a611448ac418f9d5604a40118db9035e36240659339031e002475481b3000e3ac20c7c14b031e36e40b58e970292008c59882cf1f0e1e54a7b418f9d5e3aac09480231a8603440e4880d101e2b0480e81b31d6206bc6c48073276a457c9cc847f091211447528ea7022e55b47cd410f81b2032c75489a91b11008e0c2810f00463ac40c7818b032236246ec8ea103ef03ec17c81c316ca0d140b781b5180a438c87684f509aa43948608067242d008e0878eab004613fc28f8ea71b7200c40fd841100822aa40fb831e83f7036406880cb1d52350c8528d8883ef0614011851b03f6323c0fb8e8515ca08bc46c8eb326ae044c34841f78046146c0c28c8f025e173417e82f50e2e39b41118eb30e9e4eb2011c1fb030a323c08e806b00463aa40fb84970a75)) (q (ReplayFast.packedGroup 6 0x10164af917c88031a1c2e143d18af6456a0dec1bd18f50efe38d91fc874357c43c7436f829633fa1b4c567091d0cce1238d6c86331ef41a4430b888e156c0b4961885df055cad342d3a496455427a85230e26045a15dd5091de50a366458f2d0af62c9a144c3b51fe63ce2136c3170df21c7c1ad848710b623a418e83b5076e57ec79b80d7083e52aa0c7c5fb031e43f212cc6870dc508d622393c8841f4d5c2e041fbac3e159c69e41f790a224348ef41bd8afa06f20dfc08100bd06f62898fec837305f40c080e5039d056e6fe8d83030e375a087c71b13dd02a638d815a8127135432d405d80ba412c02e857d0e1e024caa38a0a81270174387857d0692024c4f4837b0e3656dc1b8815b13bd0176049805d167e01745058a09012627a405489ed0cca043c50186ff1be20d6c64b8785140a23f441b9235116a0d242fc871b2bf647f444a89df0566063e1888898821f2824054805d1416043c1a4818f106e28120c7c679012627a420489ce821f27b4332809313d21be438d94b319aa281206ec5710d1902a602e8a0b0af602a450187131eaa40541f286232b8a08f42fc89f3140a08d44fc910f0a72131ca358dac81530174504809313d2282c1ad8c9b06f6325c09c87a7140a409447b89ff1e5e3dc4361963313e63fdc4fb405d9412024c4f489250ef60d6c0548a0300ba03741cc8285139e0d243d388fd03ca22d44ef865b097a256c0ac8311042e43f450240dd8af602a450186ff0cbe024c4f4835b13ae0ddc06e89df0cb613544ff810f230627ca087c9d729c222844e740dd812627a43e989ce80bb28240548a030cbe024c4f4835b13da03744eb83770496562c37f865f0ef6196c25e84d513f227fc63c90ef11fe35b402e40dd93da28240548a03012627a41ad892528e216043d388f71ff603744e781e513be196c26684d520ee27fa06eca0906b6280c3d387330ef624945dc84d51106277c0f289ce8153024c4f487130baa0d2437c80dd13be32f408780a92521043e47e88f7108622d47b8947926ce077c4eb852f296617e4a448a0481bb17541a486f9012627a41ad877b0cb612f426a89f9139e27fc124866712d623fc06e89ed21ba160402e94711ada275a06ec57b07ca402c09884f48153199c4e7408f8136023a049c093139d0256389802b07ba374a049c2c5012a277c049815713fe04e43bf80a9132627e4436879b141233f450540a98692408404a8cbd13be024c0ab89ff02a6053c09c8a09124223f445a80a913ae469c1c5862d140a33ac38e8713237a2f3c79b82110a4a056427b40a99242240c42f88ff105e1bf41b1824705425454a1c8403076a282c50181df06ea1a1c78f8f550b02268c4f6409586d60afcaeb95c903be282440d90eb13ae0d2437c89cf06ce0372049c77f0152024c1b591672ba6257417d4093812628241b78f3f20b9024e04a89cf13be1c04049810f140644bc47f83690cce02a44ff82a1048e100c0ef8f5513da35b44678a0514161cbc4ea410fa35a0a244eb40dd8542091c20140a98e2e1c24389870f13be0d245018a09139e248447f882f287202568d689d6812715c426a88f3131a2534a9e8561275e28241aa89df0c8a19344e7870101261b7c384871306a60d245788a031a620dd465e908d11fe0a7c51795eb0d6d024e374898e80db1b5c27940338b8a2b0c08240238152070c04a809314ca3abc0368eab1b7200cc75480951a860344554802309d63a9422d84708127024c6ec8db900663aa404a8d4301a22aa4011816f1d5e11742384033812637640e180dd189201b475580931bb200cc9b8850d01ba323c276878281bb36e404a8d4301a200cc55480230392203c80e80931bb23abc0368eab085e070c647818327064dc475881bf1b1211c4af4853b08a232d204ac0931bb201b47558033012a48140b680dd1eb24dc206ec0931bb200cc04a8db902d64c7403f802301ba3aa406c933901e2206c0b140dd812637640198c8f012a05b4757816b01ba50240118c3126e60a342378bb8812b01b475580331b12043c23f818f012a3ac424488671d4e44c48078be4831f043c23f80931bb205ac74b806d1d56008c019815702a2063c2178da521aa20020c7c06d1d5600cc7549279153d043e6dc8d8901962aa401187ec814f203456080a700124ce204ac0931bb201b49c18eaa812700cc55481b901b203440658ea91a86362490282bb092a3a946dc91e91d4e11449af406d812601b4618409385f201b40e18b6480db36e40498349012a350c068802f00da00cc5548023124a4ce42388b3101e637640b78eaf08ba3aa41368a9d26de13fc18c90571d0902560368095004605ac08740958066063a049c06d00660254049818f8196362403e8ac88127008c049810f821e376204acd43012602546ec40938a4a00cc647816f24961e7c384874480db00cc04984ff0a4a070c0368d43012a376482b8c49031d01b67588aa90046024c27f85031d4e06f40e4880f0ff636e4292806d02da063a0dec03301b2032c75482dd1b11024e2928023006627e404981c3037a37640b78aa2837b36e407981b900a24d320dcc023021f2ebc6dc40959b7203cc011893a81273ac401180331d5e063c7ca93cd1bb101b60418dd8806736e40368d8903723a8404a8e07012603640688ea91a860aec01983a51d2e) (q (ReplayFast.packedGroup 6 0x49943eb8b8f018e03640678421183e2ecc65981a3240a11fc1f7407f885203bc00e4057809a014c11d85bb0b6e005c630820710422f6c018804b195e0be4654803f003232ec022940d196e10a44b683ab183d014e2dd85b7002e31841038823102e012c657804d025e006465d85b5188607ac029841b083e32dc6628963048631cc9ea825d171d014e2dd85b7002e318410385b5009a20a4463882717b600c40258caf025e00fc02287d7018e0bdc3038cc480972f6c00c8cbb082e013417c8ca9002e318402285bb0b6e012c4358857104e200c103820b043e09bc13b8c7317660384989872e809b005c6308019197616ec2db8c910442081c411886500a6013465740539922005c63082210b7616dc1038823102e2f6c02b8c431656006465d8829118e014c4f18cc480af16ec2da82d503d901362dc85b51171005e1848ca905fa32441868307003232ec595804d1186005c6578053198a08dc21683a7075231cc60f812d01d601ba029c5b70b6a1cf4117841f0c11005e00c82fd16562f6c6488cbb0b7216d420b83d310d6215c40e8803002e4b9c621404d97b6324465d8b7d0b7216d43fd881710ca005c62181d505e21c4c2e08947009a22e4657404d89a62f6c65d84e924862ff45f0807f0305012e2dc85b507a500665be8019183e013427784e70f060e440258c90809b006460f8bdb0b7616dc2da8caf033a013417e83f118c2081410388230ff62194a14844101e249e4659404d995e015c00c8c1f17b616ec2db85b51922083c02986d70dbe0134630830f040e208c3fd8865010611045fe8cb30a2e30a2029ccaf00ae006460f8b7d00a5083e5be8221045e089c6308cc518860c1c186820e80af006460f8131008a16e42da80ff0a1a39f40c283f11922106410d805704560f4c6398865127e203c9338cb68833143407f8e7d07e2139426b86e50de61b7400c8c1f17b600c409880450b7216d420c83d310ca215c401808328522ff400281af0faa032c5d944198b76105420c840d196e33146598963165e4eec63985eb17663184544827313722ff21f8c19d030a006460f8bdb0b7616e42db85b505f20bf46548c61040a081c41188250ff621943f8808328520f4c5fe800900a206bc9be8bb2840b087c6398db3199106765ed80450b7616e42db85b5059e2cac17e8c6102161fe43ff882110d2081c02b83d280332f6c098804516fa00648758b2b057a12f4a1382fd060214e45f08cb718c219240d18bfd007e1c146578bb301e6105406787da80332df41f88cc5003231cc0ce8857040a32bc27784e70f060e4464883a7195106761f88cc517b62df42da8803103e1e3c5fe8be10a1a067465784ef13c61e0c62180171921067607d819d24f232cc5f084ff0b7216dc102840d14a50fc63a78bdb0f0232bc102886310ae200c3c7886f17fa0fc45f0478f808a48623c0cb7d0b7616dc27784e70f063244117820718c20c1c18685c08e9f2f6c0228b7d0b6a208c41487fb102e219443c8205195e13bc27387831922005c62189e3198a0fc45f0872fa4322ff21f8c5b90b6e13fc28b8cb308260fc2382c21f044631cc00c8cc4840b04c42dc85b507a62e4c220840b083232dc6598cc501da145c4cc924480a70e44025404d8612012e1d48ca8808b011460f812117b501160228cbb024a2f6a022c04d00a616ec2db8045030a06740d281a317fa32a45d980790e5e318410387f526f90116025804500a616ec2dc85b7040a2ecc38280f101f62ff45ed807902461f0c648882305fa081c630470580aa014c2dd85b90b6e4b2493c84ff19660fc443b8827040e1d3a102c05500a616e42db80df040a4b2493c84ff19660fc443b88270e0a1d3e630872f85fa32440918bda840b0154029811f0b7616e42db8027003e046451880bf04de2f6c23f812319220bf41808c61040a20a443c83ef1966109453a8bb08e0b16ec2db82068dd3009c9a246e394f206240c68d628d870e041be8379151a46b457445798af2248235bc1df1acd1a461c7895f1e991a368a68fa52341185e52492351e46046c49483c72861184e28c872d275118461bd824906b25512221c14b1311099e1d3826687b71e441ed824f235a1a2c1c58443029e556c015460d8b0e23522b1c38f19f2158a2f2c4d9059a17022ecc43d0f65118e2c6805c86330c6446d87bb15cd0c66a3885d915aa1e0446d877b08a216042d2859b15a22b6462a831915aa199437c90e1258a23f436688b508c63cdc25e8a9888c71be487088ff10f6199496284d10da62b543c08463269a12f454c94f7062e32222ecc8710692176456c85e521be160c2f78ad08207553c081817c8bcb1be4aea805c8bb3176457385710ae5176626a865b0b3e17942ec8ad08bcb232c02e45d98bb2552456a45d9886e21c433287710f021a542c8834915321c7c1cc94f71e7223fc47e88b52bf617e491a8ae3079b19eca4082450799173e38b856f2311162637c92bd225d15e641c912c80e30e7c0388e308ac3160449989f68abb10fc582455b86f20eda2a5c58915e514ee3df929a8a730af438b93e31095148e981851584860072281c84d02f113ce39c888289db0dac4c644cb886a4b4a25cc3610492100a258cdbb09825242257c6c70d820d6495844958e021994491448f8836107c786447191c2289c3d687ab0d76) (ReplayFast.packedGroup 6 0x61408287f9100a010c6a880c91b8a03cc03c80250fe2201c04b8377028500967758dc5024a4f6200fc01f0236314c00f811b005200cc6f18d5100ea007c28b8edf09fe000c7798481004a3b6c05687eb27ad009601284eb1ddd00ce01281691ddd00966a885650302007c08d802500b900a694e8ee4804b371400f85171dbe14640018ef3199a01ec6cc848903323b6417c83050612325475b8e7500462b940918273095610343248eda803f04b40018be1003e047456781a31db237146cc92551bc63bcc079802501ca00a44c38bfb23f243ac396832713a240fc11e8e62805349546f1897100524edc76f80e500f2061477994e5008657044048ee50fe63a42012cde301e6366403c9255030a3bcc6a880c9039a00946238971028a539401488092b824edc3f98a9b276900960798d9908fe261c8ec8bfb0fe20c9c3fe810502463ada00fcbe11bc604b40018ef3199a007c07f8dc5008e045429c802501be28c4aa588db061627da012cd51004e36640ca8025276a11fc24484b6804b35446cc80c9004a1fc43f78033203a3adc98c91ed19ea0d0a023c11518a5010e0a2854502e63bba019c7fd01e2048c0824003999a000c0d3812d269202dc75b803326aa371401380f101fa048c9168edf0082010c772840f0092011c6298d5080933adc110822f044e39d477a80e71cb1011e06a87da8087144c9d486130ca240fa019c003034e00cc0218d5101aa011a021c0330092010c76f4049800604b40d381ab0342366401380cf0409010e0218edb0006069c05b8eb7019a05cc6f18dc51dd63bbc0958b0f008f1e5c77240438006069c05b8eb7019a00cc0b98de31b8a03cc77580431d2e490c4018897025a011c77280cf079e366477a842d17ed011e0d387968087371402180511a0a036c6cc8ee506a2125caa540339dd6011c6a880cd1bc6371407980b71d6e04ac0248edf008210443ed822b044e006474b8e591db600cc62d4049819a378c079800301ca02dc75b812b025a06ac07a80490fb6086c11789431de9011e05b8eb71dd604ac0668de3000604b40d380471dbe147c07a81a1004e03c46e292151dca015c22d8edb033e00643ed4047816e3adc775812b082200bc0208047203e1ffc0668de324323712023c0cd1bc601d405b8eb7000604b4115822f00323a5c77a804712c63b92066c0b71d6e000c0d38be1270613fc28f8da11dbe05946a8807b02d2366406487971dde3bac772845d033a2a5a05bc2fd1cea0be476c80b71b3206dc6f1819300f209dc00181a7019a02943f8882503a2012466685cd037635446e280f303aa3bd400587f924861d547758edf0eba2c92066c0cd23da3a5a0eacdc50982090c9f88ee51dd6033c9bc41d18006069c66685cd0e2e04b41118ef505da4eb20ddc27703261c5c48c87f1104a1f8c72c92b919ea17440e88ef504464a120dbc0b71b32012400181a7199a173438b812d17c24e0c0b2851f05fa3bac6e28d511dbe39d40928411036e086c111832f0eb63bd20dbc0c907261f6c410800f250902de5388002808f17a476d4011884a1d943a882fd0f060f1c91340038022389c0db8edf00062edc17c8de31db2011c1058d99016e03160908dc4816f11ec13b810a808f389c0088003176e378c06282f91db206dc76f82071dd604a40e4880d1582011c6cc807926fa042a023c49d037648140bc4003836e3b7c0088e27040e3adc09381d51dd603d4107849d03764cdc16e92051db63b946a880b7008e000a107c1b71dbe075477580f51c4e081c02480b683ab389c75b8127036e3b7c008820702624e0c6f181d503922034560820b1b3211ec8ec826f08fe2f949db802724f217c47f5897529fe3b62105c42503764d14013935483ab4e0c6f184250022389c0c2818726aa1ba46cc41b79c4e07549c18de3036e3adc1058185030e06249aa8d991db2007c14783b30045082e0ea93831bc637140798e27040e4ce20dbc1d52706378c6e280f31c4e081c0db41d59dd6104471380410022081c6e280b7176e378c07981b7a67203160c480bd85f23b6205bcdc500a63baa00cceb7044e0062029ce2700623adc09480b71d6e088473a83090fd100660ea8e5880230044289851f1dbe389c1038eb71b8a3bac2088e27025213fc00c40119b8a144c775851f1dbe1044713812909fe081c029811b05f23b6454e852b031a4d344468d99002221bc9ca920480a7144c775851f1dbe104471384ff040e014c0c28a9c80a7389c2898eeb199a17340c186df1aa204a40bc82f901f602f476c82fd1b32014c73a40bd8aaa06dc042834b103602f406286470b923d2a103c0d901a2032c7728d51214a366207ac41b01ea081690a8ee483d70be41d98eb683ab3adc110822f1cea284477a419f8082012499b8ede833b11fc241819f1b31042e17e8e7481eb104420b8edf07823b6a073d357199a039c75b82ff0b8d039e188801f004e259c973405781ea4862026c7732711012e26982d2808b106c9a74019806214ac9a6888f112600143fd901f0626042a00bc045002e3184026812f05f232a40258caf0032086c111821f198a31cc81380eb01c2039c60f8bb3171e014e0c68277137900665ed8031009632bc026812f002e318401f8019197601142dd85b90b6e081c4148821104e21e4029823b00ae31cc03f8cb70836))))) (q (q (q (ReplayFast.packedGroup 6 0x2f42e3858f04a200aa0e8c71f099e18e430641bf8e3e1bf415a834082031bcc163810112ed06f68b281bb866a13d20dbc739095106c618c8a6683571994aa6419f827a0d6c2c3898511ee4d94318819e834b35f46d3419f8c5e3c920cec35b06f2261426794dd11ee56ea0cac31106aa0ebc0ec418194f21b8c6ed81871b1505ce0ec945d074a0eac73b4165831a06246b0414394d2050c0cc81911ad5050e6c3818d1c0904b698e8283240a1b848f44127826e1d949f34125aaa21f02091c7612759042e25a853882071a2c06140ff8c96565a021c697008501461ad805081fb0d4c0b5834a81db1a6435185c280df07d400c806e81c7033c0718dbb01fd038e47082bf2bae033c38b80fd1f265114a32864f0aa6075c4d985d312e64f9c02d833522c9033e15f80e3019e3e4c17c8e3681c703940718b650006008c1d883a305f238c2071cfd301da3df48a740538efe124407186ef00a503d61d18e1e81cb040c07280f482071ccc15f87170efe1a442e040ef8efe12f2067c2bf01de033c68f40ff9f2603f617c914e81eb56dc3e040e7865a453a072c325229d036e2d58e030509036632c825504a60f22067c23f0f51033625f8b86819315ec33783e5202a31b42de86ad2b32251a062c56f037a4eba061c251052e0a4414c40bd858e558a05bcead1dda0eb476340419b2a045c02040ad8cde10ac2198d1a81571dec20040a781c22e9204bc66319ed01fe39184cf225223dc3c4862b0c5e443203dc5af1e3501d61b994f7000501962fb94310be50166033806501da03ac34240578f6a16a4ab340558e2e0bec595405381861a2431d40518cca10e41b440498ac2540a023c21f040501161ad96328063132401840198e260062021c6e7037d0106208848e80731dfc2f240378e4a356201ac77711b900ce3bd880a8063039423b402982361e72012c1f90c3a343200fc53d0a7e01ba00cc3e30c3e3d9a008c4d302b1003636b8c26800f14dc3bd89930f7a0a14179832a800b1f04aa0873117d1000e0068dc5003e389c0038eeb025200a40018ef3000a366415d80a7077500160018ef3003e389c6e2800d0032378c00281af002243b4021401983162eba008cc83035e50dc4fb400d800e007c71380d901a2032c7728d511b3247a42358032800f00140038b1f0032007c713840b0856109421784331db63b7c7728ef5006a010406c800d018a4dba003c53d0032001400f8e27199a001c17e876512a21d7473a8ef5018e004401f82231dbe37142098031126d001e396801f1c4e3adc09383b31d2e1c24098801f1c4e000c7798037139200e47728d991aa201cc003400d845e088c0064019800a007c71380031de606140c593711bc500360858eb6800b001476d800d1dca000c779801f1c4e0094775812901b200a427f8a9708b23bbc00c841702da2a740c58de2801b0094775801f1c4e04a427f80031de6001476d84170a562c5c408800d1dbe011421183bb1b31011600c8025000a00ce23684f48033007c71380251dd604a427f80051db6105c295888d1582223c0068edf0052354406893a51dde36ac77280190af6108a00cc029003e000c6cc82bb2769001600f8e27004a3bac27f8029000a114400c8ee508d611a200cc12901b22a5a002c01f1c4e0094775812909fe0064772841b0a56223c58b87fb1022106c00f8e2701b204a40018ef31b8a50a49338005032202f40294019801a3b7c2118003003e0aec08d805c801b007c71380251dd604a400184ff00520fa4208852b111a223c437901d015a0fb476d800d00663b94022801904320d22022ce2708a211ac6268d50803300cc77284ff004a3bac2088029003e389c094852b111a21bc1f683bd015a3b6c1f9889300324cf406880cb1aa247a46cc40198436180400c807f1dea008c9c082251cb100ce27f8029004a3bac208801f1c4e04a42958893110a036425d4025803e389c062801f1c4e000c77980251dca036402385350a2e3b7c09884ff008a00cc0118049032207ac76c40498262145c29a80251dca13fc76f8047003e389c06c80450066146c02e40458052007c71380031de6366415d845710260eea019c01f1c4e3b7c01489fb047e08e475b93851cb1009600f8e27008a009406880cb006635446cc84bf23d1011600f80c51c4d009628b8edf09fe00940c281310052007c713804503923bbc40684eb10de02b476d40478a2e3b7c28c813109fe007c0018ccd00a20154207840d1dca3b6c275864909de3bbc02282c5058e138c0814025803e389c0018ef300ba0094a844045830a00a400f8e2700063bcc0e4880d10262b0445585970a8a378c0d881af1db2366422b80ab082609d477a89631d2d010e00f80031de601740af950911b63e8a014c02908fe000c08d9255249e25c2019cccd01ae03440658e971aa236648f4930908ca11bc145402988fe007c00180291dca00cc15d805c8067007c71380031de624546f1818b00b900a600f8e2700063bcc2428d9900ba00960c8818b1db2378c17c805916c9007e00f8eeb1b8a04940148ee50836009427f852b111e40740198de302ca01ec0b48d511b324d7477740339dd6371427f80451dc900a63cb811b004b00945f08de300063bcc02e819514e23662012cbe11bc6007c0018ef3034606946cc8ed91b8a03cc775812500f2) (ReplayFast.packedGroup 6 0x5342e78abf015204fc1a441f9816a2a620fac131028901962bb806483c72afc2c98ab08393215471b40658b3e1dbc03240c58ede02d6054834880cb3c742e788f30692031487680650272160455f8a99144202d467841b7869201945538abf15322a843088a2082931f043989540828f1ccc6f694e90ef61c5c0fc413f8ae21da416482c7132d043e690942a820f05349e440f79252046c2d540a9abee01960fa81850dfa019438d831701520ad41ab82e306f6557ca89883f10b20b6c1da80f701ae4ce2054c0a9204228b2054c0652a2a1c6c0fa952314ce02a403692a0815307d405480652a465454533809b062e1bf408388a30cf219fc5718929246a183c569410780ca1c6c18b81f52a46545453385f9246a2b8c054809b2072242c45a8f37108624342ff85b7072e0d8c16786fd15b22b847d990150d16077c4e38acd05b20b7c5688acb10fe0adc122848d2699026e08d925e80db17e42fd840680cb026c03680650e1a19c418b80a903ea1bf416789a516ae2ba452b87750492533c5468203072e2dbc38e95fb0bf23ecc80a8107138e2c142678b23087219a40db410780ca3ecc0ef831703ea1bf422a81070236292a083c2490eee019405481f5059e3ecc80a81df25ce51e441f8f7125120dd4a8c811b167229ec57b8b4b138e10e4334947d1625031e937817a813701944d2806511d22104574947903be3ecc7a793670ce202a40fa82cf01362a0c7a49443072e1abc34c8115041d026e03288e9108201b4574809b020e0f940fa806d1082026c032947903be3ecc216873b0aca442431089950d5a1a6435783170dfa0d5c16d8f4f059e1de452b92890492078c19f8139027e05ec54891e926060dd406381c116f6043c66789b526f1043e289829a820f0194474884100da2ba4a3c81df1f660d5c7a79367013607d439d82cf021e3ecc3388a191e92510c1cb86af0d32041c0a3820e821f4a241248375067e04e4083c42d0ce21de42be8f4907ca1abc34c8621132a20cc0bd93031521026e032870d062e07d437e82cf29862f0c0ef809b28f2084c16c409b8296237a036c2b520422ba2032d021013640845748a57021e2da42da873b2b6e0d54032857d01520b3c0e4831703ea01b4381810703ce198c1b688b7029209242fc8845105e09ac10d822182362bda10dc9b708be19dc2f992e71be6393c0e681cb1ae5043e39d80a903921c3c2be806516d22dbc2da83170e3a17ec87e88b3006a23bc51d84cf145e1984525910707962ed2032c57f062e56dc810835500ca043c52b873b0152072403687370e722ddc0a48b4480db1c6418b836d116e211c1e588f10e2201b2087c2b50e6e28cc57788b315c50196810806501370ad457440658e7656dc1aa9021015207240fa806514662bbc2da814902362b5a032ca5701361cecadb83550152072418b81f504360f2c1ec88b7021e2d14345814916ee085c494806484370c5ca67809b0e7656dc1aa870f0afe02a416781c903ea2c9c2d589c304362f2427a421b862e0b3c64f8149168a29ec0f38397017a0ba472841498eea0c5c37e871f099e1b54423836d16d1026e387877909a6170426986751e9256dc1aa870f0afe0c5c0fa877912560b244a488eb07960f643af81492b32026c4528251021e2864a6694c4821f533c45b8a8e815307d437e870f0afa4084ad98f1d029a57c426a86050aba567421a86590c9a11342258581062e043c05494ff04361ddc15a837b14ae2d0ca19866904922dbc2db947d0cf622cc3ee883f0a022da4ae7947884370dd45748ad528a22434246943315c502a618b81f52b6e0d5481081850dfa02a44c08ae912fa28b456a871b0cfe51440f5874312220aa415385290a4e217c9b783b6815315f438787790eee02a452b89790cd2092494485c110a21cdca408b6e821f2c8c0878ad083eb07d4065c4d50ade1c3cafb80c509ee4e0c26a856f0e1e13dc0a880cb1cf907d681095b72bd21e34afb870f04362d5c56c81f50151086eafb95b706aa017410d822115d20ad41bc813d0676328442781df116a3ecc2eb85f916de1c74afd422184360c5cadb835500ba1bf438d846311360e04a258e6103d626044be890b1212071c0e28843116a3f2cafd8f370bf208b420f831f202a3ecc80f8acd03be1ffc21c82df01064b4210dc3172b6e0d5402e821b0e36226c1c0944b15c247344858ae3116a225451685f92a2a48d4533421babee01745b48ae906f250ec52b421986ae156a107c70f0ef219c45e183dd018600aa102c357027a07b61bc891e839307248108add15b607b4afb8ade83db0c5c38d8a2b2a2a22cc950896514cd07265268b4f0fa6041c0e48a7f0bf248d4b1d8b5a839329345a781070bf21c0c3e981e70cc6426c2fd82e3053e09ec5ae8a82836f16dc38e88d2830f0deca8841458e5a212a081c6a121b6040c99a40f9838a0c541db40cb820206da05ac37b040901e61ac871b1f6e24247a783390572452c07c889f121a3e9c901936111ce12bc18e882b0c660a8413e89051af601e418d80cb030e0724406880f1582201440b91d9028a184441e852d0cc607b4132408f829202d4047420b86f60b42103c2bd0c2e292479182170a3a0562102c38113b9080e08d892e83f31cb417c874511ca0e420fac381086107ae83487a483af36041d28d8283ab)) (q (ReplayFast.packedGroup 6 0x175452740078e62134c02e833f0d7628840038349062e1c0427f807b00aa0d6c51a86650ace469447e88b50512284c9b18983147a160496286cd0da613443a08f37283a3222144c07b0e62134c35d8a21127224d427f8289147a1694a6a42898ace01548d2890310be0c5c1be83b7038a0a2415282a311fa22d447f887d0cca1c042c592c509161b346c78f3686b71cc4269805d067e1aec510800706920c5c343877b0cde4b3c8de838f0b4a293c1ed8ac5142629441be83ff06b6044c197435b947a284c0449492867f017403d877b145a04f419f800706910cfe1bc8285097a2882142c6f900aa0ad4650911303be19944568f551469085e25e807480f7293403d80e2835b04e409f41478272159488840ef9bce05a43a640e381c6055c2b8838f0259038e07780e3142628b41ba84d50cb6288403a92a90f5a19948728a3481df038c509805d145a0a1407784d5146a196c332954d1441038eaa4887100ba03bc51a839901c503be1a486f909aa01549479117228628b4456813906f2444c15a865b1441038e522805d0b3e28f42c883490ae21a5402a87710cca3ce421b88ff079a2944828925b29de48d410b8f231f1a009c35782931f424d0203dc8cb149901663de814680ab01641b38a3506ce0cfc099835b2a0a038c1c9835500aa45ec8be94af25c646d409c8153029e193c526807b0b0231c4a8180cf07f101ee7dc90330f9e240487086f914be58c450a405582660b0402a81ad01de01ea0d6c0ef18e104ce2b38a4c80f701ec78d814b035a05f202ac77f066a0152071c2dd01c60d6c3998393067e0d9c1aa86bb099a0d245268b5912b9038e02c8367146901661ad82dd08e20d6c16e839306aa0b04ae9866f01c604cc80081cf201601621c9c39305b90ebe5508567156901ee4fb807a875b130c1fa43a986aa40021c9d19f06b50cfe1ad8355067d042e3be891702150d6e1b3835b14590e1638486528343147c0d08027244d0dce3b1939710920b021b8cd572c6101fe2c2807e86af0d6c340835711ea23dc360878686d31dec38b95410b9a2ca2133cf5311fe23f447b882f10863dc4133928886cb121c484835f23be40f47a243599ea62aea1abc24b070a1a043d142e5928e0b920c9d02502aa02620b2ce3b2c1e3bf20adc15b02ca37240ad8165032635aa1a8c7570b990d0e6dd8fe30aa50ac633388b081d703ac15882410aa629021a0c36b01c50cfe2b8898c867744bc1b382a1213d0cce38d88fd121644ac9b2432d8e261d7a18fc76d01ba1d9a18dd12307ba256218cc7070c3a57d2133c2490cce0d9413389308473093c7f7862c845f054c483422b845e08ac11c907303150c56160800286270c5c1a4430f83f209da166c2cd04f50c364c682f6836f1cb40db430b8e121c4c29040c38d1619ac06143078d3e1aa447d42ff86d625ea17dc149145a0d9c13b414986b607e2032c065029104960328124800b019400242eb80ca0baa17bc06529ed0bce0328c5485e3019461e42ed80ca2642174c065134d0b8e0328a5885bb0194a8342d580ca276a169c06527150b4603290b6859b01947af42c180ca1f0215dc06516cd0ae60328a80855f019452e429780ca2d52148c065135d0a3e03289aa851701945af428380ca2af213ec06516d909ee0328b7484ef0194573427380ca2d02135c065160509960328b2084b70194545424380ca0dca11fc065144908e60328a6e845f0194552422b80ca28e2113c065142d086e03289d28427019452a419780ca296a0c5c065161104b64a682cb05820d4c225844d059a00aa06ec7570ec6037203ec17900ca062c5f983d5030a4c7496a812d29ee502403e931d122e14e408c84f309ba137c6719604825b0f540c28bf30259062e109818b0322065c6e6418b9c36062c6ef42139daa37840c48e22841f130c25341f980ca53d20fbcfa70402329a0f5c69f0d521b9a0eac67f2c465122098c717128e13ea00fcb27018a007a056c72d210a26640db401f91b6075400f8075037a04c458f93a90159007e0f5870909ea3eb400f41eb855e11f20eac8db164e01d425a811b0b62540c68784bc80eb019403a40c588860f6a05ac0b5018a34ec12d8d2e818b098412f8e42816b3954743825d1a9902a63d289090f9646948df8a3480cb019482583492b9202a45104065ab92075403295f7168627d405a8abe80cb0754ae4857d00ca1dbc81081f880cb15f41ac806500ba031408d8ab080cb15f403280c511362ad2082c359049240ea079c0f31bea04120eac57d0ede07520ecc24b166d07562be8349015257242b98a21157e40840fc824906f60754531868100f1075605480652b922ad4510857d0ae62afc1bd871f09fe27443d289091e9e452c12496510d8e242c82684cf0cda41741aa891110be281c0fb88bf105e28bc44d8d4b157219540ea85250a0d0756ae480a90afa15cc55f843f00ca27443d2890b116a151c345866d20ba0d54510870f1a6a075415481d9156e198cb1c85fb105a441a0ecc57d2ba1075602e83970f4a244442f890b116a02a4510877903d60ee4188852d03aa09a4372866313cd03d674783ab01e90656334833282e707640b9819507520ecc74341b183622b320dbd03f1ed22542065c14d027d0196479820f0f32032c032814d2be21d4c1b8813f036d083e06588cb0196) (q (ReplayFast.packedGroup 6 0x5d4981834914c60c5c01f40eb858206440c9814b1bd20b141c68fef023636ec1a1803301d64c0c14d8da91c763b2478c812b08f5064eb248341039a0d0a0c8ca8d0296096c509834912423fbc08d88f70cb229dc79793c91f76280453984bf02fd0636380816282ff096c53e8a7721be29b20bcc07b042505c61418ab51542454c55b405186f20142010c24d0041058e02a8ef682c301547ee40e581ca439209bc71313e104ce1d78282825f015419941298e2e081a020c5250081049630d820e8247015464b410b82ae0bfa073c36b01cd0406080821c803301ac00c410380aa4d9207dcf79067a18c431e40218042556a07ac05503a903ce390849481cb15b426d877d0e2e456c0c9850a81074d9c1bc831728f2020c10c83b5044a1ffc0e3883b055503862b8816081af15c49e384d50e2e4a5c27d8df91189034e0ab815881a347e41e240bf81a202fc6cb818d1da9034670d8d6f0332388a05fc1912add029616285dc810b09dc1bd827a80fb235c258906080e715eca5a40658e660e54aa0404780aa46ca01fcddd1c3236fc58c8c4101e500ce1a180e11b7500be15082f0802704cc109400f96fe4fe4599400ba5c608bc3dc4003800a001c0b9812f000601541d180231a46306c0bc800b001e0cbc11d8deb05ee09840a5881b04360df4113400f82e604bc38b800f1f2625cc8008538801f05cc17e80fb001e0b54085816304a24042007c1b30249002e0b9832502e6001c00183a3004605e40028c1b05ee4b8c3ab814b02a623e426f8652800705e400380051bf605cc0098d27005e00146d8800302e6001c6fd80131a4e034c611812f054209741538def04760cbc167871706020bf43c18df7006635bc00580470ff2003c084403381f606bc042811d09be042c49e8bba805f08c46b781af00f6086a001c173000e00146fd80130006349c3b087631c4a03d420f8033005e35bc0d78178805f08b4069802f007a09d448c87f11b221bb2019c005000e37ec00181730ec23894611875701ba1d2c00988f905fa0bd46fb851d12ae05e41388e1d0bea320c2f0829313b1004e0018c23030a004c3a580dd0eae0d4447c8e2300fa0bd40cc8957190635ba009c1850006004c03e806520ad004e0018d27184604bc2e682fd0dae1c5c6fb812326020cbc71281a10e2a08ec70e8def0bc2097403d8196800b001c0b983a50756000c0198005030a06240c8818d01ae375496081d70eae02145db9303017e16941604005800e0eac1d28033000605cc09781231d2a0bf47348223007e34e4068802f000a1d8c0b880f4800b001c1d283ab1a7200cc0b982fd000604bc0918e951cd2088c197823b217e074c039930301a200bc0098db502424d447458179280e4d04002407387560e9473480d103ae069403992850fea0292019c00702e61c5c01980d7874a0eac63b8185032217349604033800e0b3c1d283ab1a7203445988db4800f097c07283b1000600cc0b980d71da21d8c64c813717920dcc98082c11dae25145e580650a1e007434394d71ce63b3405a80070bc2065a06bc1730066097c07283b107263534017800301ae04a4081873b0ec23b5c116841f02fe02d48e885c5257105fe017841f0252084c49c807b030a52b2081c25f01ca0ec46a6802f0006035c019817326024c0c160801d016a395411281030692084c510817f00f604e40a582851459040e39995410b0204a42b283490af615c45268939146a084c37c91b311fe21ec87790fe803b08ec00e40e59d0e0b74019c173043e3a1c63e802300661d84160805504260bec05a92e322ce054c39982e48067087c743803319823e4c17d403380660c940b94033843e008c07282e10d3a1a9c38b810305823c7c3d592970c6e05e401987bf26b5040e63e87170d3a1a9c160806529ae1cc42d292bf0206017437a815a85c31a743538173026e337431b82c106e61504ae085a500c9087e5c6817304be0ec4001821f05c20e4c1dd8360843f087c1b343bb8476102c00e83bb0d5a0dcc76b841f1da10eee6568ecf083a105420d8ed71d963b44511830108e90d861d88360872700fc1b3c2fd1ce50d8606b82cf1b8204845cb425f9c3637f4694825f06b70154109433f8cce015425c8d5b0d8e319c41542db8cca01546a3964e854b0d842a642a38af6328a144c1570259020e15a831721ea0edc04182da826704cc51a41598ae21afa086d1ad0716054c0ac82111a15038eafd8f37062e17e420f83b7076a4e840e3822d03be1f6c16f40a9920624447a2407b800e017403d8a5700aa02a4086831506d628b425a80e2821b134c39585370d764a5c51680e391362932054ca570702015451080a9145a01d444d8365058229342c087090ae2283c080813e81531c041c080550b7e46f41a488ad149e1c6c18b8ef7211a50ac528829f0d02113c509407b800e295c02a805d148a513c48487cb0f4e293c2c98723070201ec51a80a90cca3ce42b281330f0a0d243808891005a28841ee81f312b231ec271407b948a405488b95c50bf229345288623111628f2003c07b00aa01740038a4503f628d42bd8289145a11c4510866f0d0e038c3bd92cf0f3616b41a484bf0dc230ac2ec902913d60c5cacc8253115a293c1e583d9013a2684015865714a2043430c428980f601542678379130a067c47b83490f4e) (ReplayFast.packedGroup 6 0x1a41a990590ef6000434986b90cd63e3c679942102ce03ec23f8c17001e047c02f84d9220656ac08b89c522fa0b1482c8f8f0115047e07d8c17001e1ccc16285a520b21a4c35c866b1f1e11fc35d814f1782022a08ec17905060aec135827d03ce172a045d35526b6415c08f8aeb199e2dec02082910db101a63d680fb0b4a1ccc02586930ef6191c4af80270f92018435c84c3163e1e5c001808b02f501863568060804f019c031829b023a009c8ac4061849e195c21380690a2a018207dc5a50d261dec21e8471097e1b8433787910af62c9ca7083df263a56ac7c483ff01f61ae4034852300c103ee7468d1e818b0084349919b04ee0164010873300964364349919b11b6015c1ba8f5d0b02017414b8273099e096c125830f155e09ac049c57b1df5012e02594ec80430314049802100b21dec1a480fb0df2066c25e85ad28e22c5402e877b097a16b402a837914fa0b6c57c81d5019201ec0eb8d30833703ec02c8349018a017401083790ef6066c32d84bd099a067c586419b80b20d2407d805500ba00842c5869b11ee248403d40fb818a024c010877b00ba0a5c132865b097a13342d6819b28e2096a062c09300ba00841bc8777066201641a482f7018a0a5c141826505220a3c09e92af056a0c5c37e858b0876328442788531ee222d43e7885903a2154436681ed076a1b44afd831d038e089467d40c5804201641a4809300ba0de409580c5056a0c5c0ce8219027a03ea10ccb1514fa4aa416d84550cbe34fc57c419d80ba01641a4802106f2024c09580c5090e216c19882f7062e0edc0e281c7076a23a40ce813d1336267ca3885ad09fe50445a8871d1179067602c805d0042024c09580c5056a03ee152807a818b0cc417b8379156a2a9c09e858b033a03ec34d8ab1026623dc3d382a3156d024e010833100b2012c049807480430094111805906920154343877b00ba00845688ad90b1608641cc8a670146031425e85ad15aa07ec566866f01122f14158807a818b299c1ba86f915320c5c062421980421ccc1a4877b2a8216b425e8a99043209bca0881b115c60a8c5628ae084330d24010877b0e6655042d684bd15320c5c02e86f914ce0df4062c33b00f5008639983490d0e1dec02e88e1071e4b3c162807b0b5a1ad449084ff237a23fc5178fa7004203140a08a6323422a9a0a0c92111fa210c47f8a2f0df2015418b81e7146e464c10c82df056e180c9a640c59636468454240218b5a46f42c08141235a206c01080c5234e083409c814f02a6059c015811302e20cbc28984f507960f5c7a38cd105a620ca111c05d00b21a1c3bd8265052e09dc1a48733259e0b142d686b502f246f414182bb062e16d433188b3116209f4a08825a83ff0de494441e9835a446a02cc79b00b21ef403a4199899e067a025c025058100c6150833e804b1ccc012877b09aa1c4c2e08031119615c438984d5131e0b241638155179d00c62b8877b09aa009438985c10b360402012c0930062166c2d180250ae2012c0ab815102aa066412c82430306027482b81e9073202f44ac935507b213d20f4c257058e076c82c87ad26aa2cb41a141dd9a8a0ecc69d4199804a15c4018804b0b46166c0cc895300c6468a0ccc093004a00c402581570485012e2b8859b09aa1a1c81293c90c8a1134225804b102a13ec27a87091b95012ea31817a804b00c42d1859b0d0e13542b881990f7a07a438493c519724a7427d804b02ce00920ccc5710062168c2cd868722ba13d45f0804ba04a4f24322844b2546298440a40318126135480990e50b3e15c446595a70332438c270804b0bb614ec0b380312c4e4562018d37b0ae232e40ff803080971a1c04987b72b4e05442b884e109c6438c17788cb0b3e439426a804b07ce221c32c830903ba39f429a821d18d6369495a8cf280974564025961083730b0477f417d8dba1bcc37284d3219904d6353805281df16044fb959102bd00269b5856900124f64453408b89ea10a492585af0b5a559c000834701162eec5df8947242d02de16087f6801b52c400640339f6a00ca018cced0896196416088cb016e04d48ae80ef037200c44ac40b780ba112c2238659030605f4902855912b202fc018c309060a0772012c6bd0eb2185431392f1024e33b4606927327e200c40b48b2f2b5600945b980b7202616b40ab8074816f16cc0af8bf51102004c05b40cf86d6033a10fc531069101260248b50843b090c0c1415989aa4a5cad393c902b21444464421b88c6268a10cc317108622d416c86cf1e6d081e0ab877d0aea287c4a686e083d70ad4380805506f60efa0a3cf57028e3d6202fc21100be251c0f58a2880bf08444a3825100be02e437083070531075e124805505420cfc0ef890310be23dc7b88339076a0acc19b41d58d0e1ec20e9c1ad1111029639680a4836719bc2ec80c4835f15ec4c541a58efe1b8436d864112be32fc3a382c08343290c973901083330d542b8830c832f19943ef41919f460e22095c6f90e022aea032c36f006500fe49083588067052c12d803312360e546698065297e0b2c2c0803e81d709147f7403f8692298c53b8a1302fe0c5c38f89210b1215ec33988ff0a4a2a14517827f1e8d00ce0a582c1032200cc0758fc11b760d0c4a68e8d05e100ce16081910326052c0c283311fde40041a1803302ee)))) (q (q (ReplayFast.packedGroup 6 0x287435b802c8103013c135805500e61e1c2b2812c80e709ac02a896b00261e1a030c38100b9017e1bf806480af1c8c110404f959a0dec02b8af700be013c03083250a6e0c62034c70709b61df449585370ae20c6c09f404f809e2b3413580550152411cb1989090f961e9c57e405f80be0186566826b009e0d94550405f857a1c5c135804f00ae2bdc3cc805f097a0d2416091ab19be046c48487cb02320be49aa8e3722aa0d542b291b280bf12f41608d0e809f015c57b8acd0b02013c57f893315e6152c2ca8af9286a0172027c26b0cf2013a02bc05700be16042c28af321da2be202fcacd04d61c8c3d2890907fa28d202bcacd04d619fc027c04f1469013633c872103a5012e17b9001000100fe38b81f30a5d00ee01d876a807b19bc23c403b81da1db2013c2d104f5008602a807e801f25fc30a872907d2141418f400d862a0cac3579498800f0de488d400180b20084000803b0e66012c00693690b02015402e800700f603ec013812b007e23fc5178349001e05fc1be833b062e2ad455881fb1541003e01387330096015c9b480fb0b021a4c3bd805d235a206c02181e10272053c0078211012a252c85e8171093a0f241e58f4716762bf40fd8b4e804f101432d40078e66012c3bd800d26d2015c03d858100aa1a4c02e83490df2248447b8f71004e00f41bc92890d36001c55a403d84de06c421e84bf0c4615ec337847315c20f2c0368b6a804f015401e8a67004e596c25f857b0cde35e201ec8f71ee201541bc92890d3600f201dc059004200ec0004027804e2b6201dc399071e0034399804b00f60dd402e803b01261eb40d7403b80aa00ec1788349124223dc02682f31ee24672026c2470542199c02a88ff105e09a41a48ad919ae00f201dc0550076353c56c86670492179c01ecab503ae29f201dc667094a0154013cacd03f62b52006c03b0b4a1ccc02593d1071e4364349877b097a00340308243007a0464026805f0a0614cc0409463004d017e35393f4809b06d4039403d89a61dec1c8403b8b4a4f441cc81ae8003008434980590ef61ccc062803b0f5a01a400080078cb6017c1b4400180020cc402e837900761eb4034808b0ef600f4359853304861e5c003403d8ef61a4c01d87ad00d2010c000833100ba0de404585a5007a1964460824d04860bdc0fe808d0d5e127ca318281244601347b68f01031502363d68659198202341498521244502368f48a71000d00f6021805d06f20cc401e8299052a126c05992e701da027c12182f7000e02d48ae85db1b460aba01ec043066209bc02e837908fe0a7c35786a9093e518c12182f70b860a746a68ecf1b263b5c222849904224b9c06a803d241610740158ecd1caa1fc43f780f11b8208a43fe8a3f203a570c08481ed19de1c2a021c0b9008609443548298811711fc3bd8451097e1b842bd8251049a251c32d824305ee3b4c76784b3115215aa034c03b0f5a169402e80010e66012c349877b00d212fc370866f0116196c1b484d903b6251c04094df09d25152034c03b0b4a0004399804b00ba022c01d858100ba0004399804b0cb613341bc829704b609ac09e808c80770174000837906621ccc0259471035e01a42b2803b0116196c266829704e6096c135830f0b0e30ea045c349052e09cc12d81bf050500eea3883790eee0cc4399804b0ef612f44998349052e0a4412d826b05060bdc13e813d26ce10e415a808b0dfa00ec982871d109e461c0e2883f10b2239c33084d101c60aea046c24b087207e4792408b8626081414594c5057101a6000833100ba0de4030806901161c4c1988061011a130c1438b1f09e90236a3881af0946045c59284f48117000402e83790662018403494710e66012c0d793690d261dec3ec808b094e023422483911096251c03180c6811706bc349877b0d4e1bd4299817a80d351c4399804b035e1a4c3bd80c100d2457448786450cd61a9cb06811709e901a60d7805d03060d5414b827304b609ac2c381d880c31ccc9b4877b09a60e44006877b28e206bc03084bd0a660872030c77b097a51c40d7873326d21a4c03086a90c86129c2249463043901863bd84bd004e030410e40278e261b7c49984a3094e4fdc1d6830b0c52046411e8c7e801b044c49984d30ef64dec94d904f039e2a4c03380df094e4fdc224832d0c5100063498001259e09da000c27706921eb407d82c50b4a1ccc349877b000245ac8bb864712be1aec32e871309e200340b7817502ee009c03483112606018435c84930e2a0472034cbd700ba01a424b8cc10bf208ac14183170d5629ac0c481dd1b6e393412e817880d3056c0c083b3074e0c5c640823e804f017424f9465205e060418b8282801b1ccc162916b12be1974278825504a645dc1a6816920b205b40a7800301b200ac1fd8bcc80031eb407d82c50b4a1ccc000800d20b2003c119834b1a3e257c013400d8ac646b467c8717001a009ca7e400f8d520b143999059068e1dec0a786f1042251948d140018f5a03ec16285a50e66012c349877b00d250841a9905900020b141a981670d4603b411b85fd088a0a64045865d0e26053c3788215001d022e02e86dd06d61734419813300260bc418b837d054239e2007c81525ee13d2000c77b00d2000407d85a50d261ae4335800f00ce0a6cae68026801f1ccc3d682c50b4a) (ReplayFast.packedGroup 6 0x22d47fd84c71376073404e817b099600f200ec0170cb61334a5f868729b61604a74805709fe016c01a86f90ee2015438f802515b22b44017843b009e03246988a2d15c223fc47e80371e6641345718d4b0081005e34394db0b02015c0088733006a1be439d801700724374027801d0d0e536c2c080350df21cec02b80170072437402780550e3e34c402988fd008200cc45a8a9915c201b4afd405380aa22b469888ff00a62b840488a4e80a720bc02d85b500a60244a1c8a9880a728f451680eb107900e602a802515b22ad4019814b1fde29342b1824505421c4c20181e7169d005e01a818500aa015c01280171336267c55a826d06ee29f401c8b4f0f4e0794526403980b6009458a868729b6160402b84ff00221ccc01a80550cd61c4c01d88c100a62d44055804f086a3ce424688fe802f1a1ca6d858100ae004439980350df21cec86e804f002e0076389867307c23d540f88c5f2606007200bc039006a015c267833100aa1c7c55b8243115a005c506403980ae133c34394db0b02016c01a80550e3e16d432f87a7141a23fc47e8aa7117e41341818f6114c6352c55c40358e66015c01282970eea084c2f78265087600d41508039297e09dc17d8377018e0aec799885d00224a0c4ad40c789fe1c5c06c824704ca1a0c01282970b0610ec3ba803b04fa53a432d80c91a66013c33487dc8073084c01a82a1048e17bc1328683004a0a5c21d8775050600e418b826305761c4ca0d80d504ed00d61098057004a0a5c26787750e3e1cec019827705f6031c14182430dfa0c5c15a8017117600d441f85f928f20db40ef93a10575031e12d922f0bde084c02b84ff0e2e036406380cf057619a4064804e81b316d42db82bb007609f2067c71704261cec01982770492096c012829700ae17bc132858308761dd427f80c7057600ec13e867b0fba34cc32d40c7873a17bc13280570e3e1dec2e286fb12b6185c188827d07d619ec2fd88ae80af015c52280c7156209cc00094bf15aa17bc5868011004a2cd43bd82490cce248418188ff14ee32740948b3c818f015c06380cf15aa29140a08b3b0e26000406ac14b0ac5033e02b8025166a031c37e82cf06be0c5c00085ef161a033c53b8a450492199c4b5814111fe2cec64e866b0e26080c59e40cf86be009459a845506ee460c16d81df0cbe013c7aa8b3a818f015c13940918af6016434380331fd2052cb2d8091034e05ea062d1a51f5641da04cc08f013102b61bb8055004a1e140eb8a4c80c700943338a4c80b717bc00040538b4e19bc2bd82c3011e0454173404b8af63d541f281f3026100ee30785ed22321c5201cc355009500be56a90df15b100461cd800080170044384800b01b6030432990130efe1b944af833500b60d1438482f9109600ec27a817b00c6119a008c3850016030406d901304121c243bf86e519f20cd40869057109651945ef400b81821e6c00581bb0709002e3848653005e0304005879b0b5e1c2467c895f02ba0cd40a9917d1a16135c00892e7042a00b479692b309421ebc251402f8e121dfc0178063028900be060800b0f3616bc01786890e121dfc1c580ad2bea1abc351863b173100be005879b13ee16bc38482c50716194c4a881a5239e0cd4312804f018a2e62005c79b098a002c35986b1036d002e02984bf098a0304005830505f2574c384877f0e5a0e4418c8309015a57d401c809512be31fc076400b93ee16bc02e83d50286341c017800b02de3212029c4c5026a014c35281b6818b47a4250896918c500be017801281831dfc1b7870903e902e6456810e816b2afc1418ab100422ad2059c4470b3230d204fd0ed04c9026e44d8276800f04e455f8ae90e02001a04ad2b9256a1db202fc05f030d01060328a66805703743ab883700821c043338f5311ee3cbc7b8889f012a2b8c015816300b9025641b8fb50366194c8d6805d009e133409c8163010e2d42020c83704fa1ef441b831101ba1d8c04a9047113e217c1b183270ec20b3c39d868b0cf209dc1278fb503660b141c5805d05a203f41c087a1076e0a7c15482a7038a42f40d08d53051e0a4409a802d008241e204ac91104fa40e40138fb50057082c04d9038801b1a2c8f78293053a1bcc00682c9055a1964128894f215600aa045c1bd29420c945118b4880af24b4000404f84d6015c0278b0480e71c040f4405780b20d2437c8057225e28d202bc059069200044968af70e3e009457c84cf0df217bc579843b0ee223fc47e88f7117e22d47fd905300ae2bf42da8f6111762bfc159951b05e23ccc51a4057804a2be400085ef15e610ec4968af70d0e536c2c088f71ff64b4409c88ff0e660e6c3898c57159a015c53694b31182123457f4057800217bc579802515f20c0c3338a34809f015c135807b00ba01cc1c0804f14da1a340458af30b26163457b953915f101ce039805700ba013c135950f106e01ec3338aa1031a2bfa039c04f00ae01743cc82c1235a0e2ca8791a70472055c03988f71e5e0e047ed82eb1df90236095896b00f5022e02a80a90fa220c4333868123160a84123942f1ab6329c821890904d2457c3e587e50f4e20649a14057809e0e3402b4081819e064a039c26b025601ca02bc081009e3ed403280572a590206135804f029645ec02a8fb500ca2434484882f0f96020438084ad0256)) (q (ReplayFast.packedGroup 6 0x2b8433585c3003a2a643118495009d00762b89297179e00fc0938c068037000400a8013003601742d9801d0046042c1cf8191147a291c5684023800201742d98015002600841cf819115a22c343e28aa680430004069401d8002006c02e837d0b66057c2ef801316862c8c05183eb003a034c1cf401d9df24d1c6cd401b80020054009818501c253fc00d801d136a26c45748b43157e09b40658348803b03840a6867d0b6e1c847db890d204a4f2402784350cca12543c98a988037053406580d6802b000412d827b0026005413b801b069215c410984ed2a2a0a0a00dc013002a029413b40158002096c125833104f60dfc34080130ae20bec1098079069204fc3b481391ed60402009c001002a0d2400994ff003609ec13b825b0d02092c03c82128037000400994ff002a0d2416086f900362a34574800100ea295c0eb912e8037000400a83490df2004ca7f871b0036299ca9d8a2c8037005400980550036226c02e801d0cca22b402781112015007600080150692004ca7f80552b26006c38d86f905820584a1587850c1618d4a8688f7150e024c7fd82f10a9216044998a0080372b6453e8a471499004e00080150692007402a831506d6004c010801b16ae352453e40218002015437c8021151a295c55f837d048e0a84897805d080623f408d81df03ce22d45a18b690e3e26fc9d0402180be018200ec001002a0d24160827b04b6084ca8a82a10506008c04096130681006e0008331002a0d2437c8055062a0dac009801b151a295c55f83170675006e8d58d490082118a009c00100aa1be44858909116a1f2c023912f1a62004c52b8a211382405200ac0150e76046c00540158e76002c00e801b06b61cec005801100be00740208681003600941098a45149a1c8c010801500264a9c05c4025a4be2b5456c8277201a0094010401d80021cec005801106620524a7f801d006229dc53e8a01004240341788909254e1f2c3d38a84806318fc332804f254e22b200ec29704e60ba412d8723099e2274340824b11a22434485890905063e9c8268f4f06720acc396832504261f348218201014214c4863827d032a142402783eb2132099200ac01100fe159400a401b80220104340805f003a006c14b8b3515b2199c391942b120a1c0401b401d87520bea00dc0410542091c008801b003a09cc174827705061c8c06086c9121a20bc85c82bb005a187438395f51fde094c67a401d8022010402f801b0d02233c02792a701720dbc604401b80220104340801b003a09dc3bf814b057e0dac040895d039100764678021009e2b542bd8014803700442b2801524be2b5413b82f30e464a9c04b8ae0802b03040a5873e802300045ab8b43099e09ec02a8a57002216046238015009e0bb421c801b01760e5c8df88f71ff6153c09c81c10396073408a8999005206dc22284a7041e1acc1c18994803700045ab8015009e10e4176827b14ae2d0c2678055003a2dbc29883f7003651940538233132a46fc47b8ffb0a9e04e418481c0803b0004546827b00aa065442888ff032e0dbc3638ae929fe56e200dc001002a0bb4184800104f6295c54682a10cce006c1b78ae88037000413d837700363a7463e8abf066a238a00ac6892a420a3405885310c2a53f465f4011800209ec52b8055136a0dbc5748011254e2da400e89ad002a2afa00ec00116d209ec1cb8a8d0fa62afc2f181df006100460008b571686133c13d8055009e0bb4062400b80020d2402e801113ee16bc00e80c1001609ec5ab8b4314ae01540198abf0e0243bc02787090af64a9c5b485b5058a194c08681a5151a0ac459140338efe0d241b580e70a71002e00080110692007400581c313ee01740198035166a293402a8381289e02a4484885f0f960edc7a980378622574c55a403580020d240088033003a002c0e189f700ba00d4522805507020f0c33380a914ee217c1db83b906220a7cae98ab10e02058c2278b3c806b0d24008803300ba00d416e81790042513c2b38909009e1f2c9538d2112d500d6019801d00160304010856512821cfa019c001003a002c06089f70002084c0e18709233e0b743298335021a0dc412d401d80ba0074019829704e609dc1c0813d160204140bc4033800200744fb805d00662cd456c944f070224241fe81788067255456a944f00420154012c90905e61f2c9538ba6803b00044fb805d04f62d5c5a18ae900aa0de40288985009e23dc9538d188023000402e83490e12134c3e385bf003a0bdc0088ae904f62d5c55f92af0e02411c48181972386013a00ec4d3002f0f44000808a802301742df82f7002e004404d8296802f0bdc55a889b15310046000805d0b7e1c040088017254e013c17986650ace0e1c1b281630091005e02e85bf002e0e0444d8ae101ea0072008c70100ba16fc008804f026e005c1c0889b11da2b8400ecad102464104571401780022b645a7837b024601241b2401180020174332878b11ee3cbc7b8801115b2058c024804480230004332878b11ee3cbc7fd805d0b1a086c83b81390d9a1b0c3d24001800201641a440018002015c34380250ef600d437c805b29b6160400b865b099a00740088063162a040c056803714fa185c5a84011802e1a1ca6d858129d2015c00880350df2015438f90dd009e15ec0648d3112b623f447b83210646) (q (ReplayFast.packedGroup 6 0x23402782ed028234dc47e8903018a2da409c813b108622d442f86cd0d8603e4071401d80ba00146cf80010692003c13d8055058200740278f391206217c47b8f7111fa210c37c8ae9096a2afc0ff8082803b4a3c0728074800f000427f80150582343c003804f042e006e000857b001e09ec02a831506920b04002836b003e01ec55f83e502822da2003c001002a0174007827b05820014228800716ae0bb40288f1b234e2ba2003c001001e09ec33282ef2b4e12d4003401580020174007827b0b0200540af95030ae20bbc96695a7009e12d43328006802b00042c0805d001e09ec02a831506920b0487689f716ae13fc4998013009e0bb433284a515d20dac03d8abf028246f45b440138af6405c7d48b2704821c9a007c3490e36004c0078581002a1be400d805d08c60e0400e90ed12662d4433c950100f50076000805d0b2a1604a8182ef15a207ac25a8aa68037046c0094015801e004c08d80010b0201740138595013d003e0098349000a003c08d805d225a2434517801504260d24316950f237a09f4141955705750056009800f0236017400a829704ee0c3c44d400f80260d240028055001e3ed400d804f0cca3ce43a488f70cfe19e47978f71008a2b8c7fb8ad0801f0d24007805c802b004c1a4943500ba003c1a48013286a0174896891110be24247a7890b108615c43be8005002a0e2c1444015869209dc25e828305ee07fc37e8082802700041a48013002a007402e8381225a24247e58f4f004215c426a80d306ba09dc09c914b04250086000827305820a5c2d78d0f0372008421d843904ca1904027402180ba0014306838b04ed00760008013002a0d240028fb504ee02141cb91ab0372243400e82970b5603dc05d827d04261954027866f0af63e24066401d800a0e5c139868b0ae20534ac081071f1a099421a8659091a09f200ac00104e6160417490ed0599004e0008349000a015418a8013009e3ce447b8f2f002a008c7da8021003a05d40b78581138602ec5b8402380ba27348964021800200541a48013009e0b040028fb5003a160492f89c303d602ec4e88125163e456c26c84d70051007602a8f3911ee3dc47978045005d00561a480550026013c79c88f71ee23cbc002857109aa005400e8fb5249a1604a28804515a10076000805d01de44b200ac0012bde0174077800e8027000402a83150af6004c1d0902502d65382009c001002a0014009801b0b0254844e1401b8002001404783490df2015438d82c1025e22d403a8099009634c445688f70e923cbc7b88679008a546c571401380260d2200ac001069200147da8207002701744e6800f8af201ea004c99512dd0016009800f01c2000400980150012003c002801b29fe00740a680210d0647e459140218002004c00a8009001e001400d94ff003a295c39b8ae90002199c0a683fd255220d455f8ca713960804068401d8ee21a040108a47048e57c402780230d821b2c391912f09fa0072011c6812a020b5c37c8201043d00860a68055145a182c1ab8665115a1594027855f0b3a1cdcb1286dd0075006e0008b6f00362b8c5238a508037061400d8a5100022dbc1bf868100aa540448287010622574c55c401b800201dc5b7400f800200240028015002601740078b6f00362b8c0ab807b0d1a08d458e401b80022dbc02a860b0cca197c027911716c5003e39b800f00422792007c00100260054004800f00362ba403d8b690fa62afc010cd2b0025006e000800f02ae081c695807b009e2afc123802113ca2da42298683046a2c8a007c05d06fa0154340801b00f61a34007801d1a5600844f280b91a421c6c897834911fe07dc29840218e6a008200ecad104f22b52007d44f0b261c8c48585792a0241341a486f70d8a003a00dca4700f500260008005002a004c543800929fe299c00d805d14260004546840907fa54344848279289e29da00dc001002600540048a67151a0534509840923f25432004c001000a2a1c00a8a8d0026019403d805d070234ac5318f5311ee3cbca2795ff14ee09e45394005800200540098005151a006c02e83811fb624243e5800914ce055c03d8f5302b2298a004c001000a00540048a8c803700040028a8d002a0104004c55714250016009801b286a006c33e85b7002a0154009805d06fa001400484b5251a01ec02782470542008c8b18437119a20d2004c0010026005402a801b00ba0df4002867d0efa0e7c004928b009e4f240ac86450c9a008c04480a30039008e0008b2301e62a9a00ec13f00020b046ce400980020e7c009801500aa01741be8005027243cc0118581003a028c0048d92803b000459181a915a10026000816702d6004c00a805500ba0e7c1be800521e6007409c85430f3e0b041a481651b8e367461f80711aaa0484051800908c2586c56840238002017400e84db21ce008c0b3879f016d008e000834f062900760b7855502d202fa002c00100ba54e4ab28f590b3202cc7ab839f1c3602fc0b693f30009006e0008013003600741ba94ff06fa168402e401d8036004caf980010026034c000801b0cfa0054009801d15d2000402a805d0496111c3be84d5279204e4a7190471206008c55f88e314ae24841a440238002015468c86230356013a00ec001088e1a243be8721024615c426a93c901de04e40aa81510352) (ReplayFast.packedGroup 5 0x380030e76002c4ce800100120a0c00280070e76000c0058d9f04ee09ec41b804d04f900260038005106e1cec001800b00ba002425a8d9f001a1bfc007838102462b8c55c82b506ca051c2ca8b1c801f0004007800d80020014003873b0006002c00484b51b3e01ec0068abf15d22da401681df04cd003600180070e76002c0048069000601ec33380070e76002c00484b5000a20dc02e8d2102c62d8a004c001000e1cec001800b000a00240068d9f157e2ba40088b69005a077c133807a80230004004800f801a2afc00280070e76000c0058d9f15d2197c02e837900e50036003873b000626740054009800e1cec001800b133a00040028003000e1cec005800d12121f2c004805d1b3e078c54c81ad03510036001805d0702001c0028837289e5472004cf5300f5000e00080051f6a001c00186250a7a528417b800d252a1c241cb81110e5a019c43a8019066a1bac08d800901961a2c04a82432886251c021808f1a2a013c00781328007001c0028397001a04443758cd100061a3c4d680c3128d000e1cb811119a21bac41b817d09b21c247da868b000601d412184e70ec605cc0d18bd2801b000400280070e5a0e5c7da801105f6004c29f8cd1002a01d4121876302e602f44ca820d0346003200ac72d072e220c4d685e301fe02bc03740138e12005c001c3971f6a01d412180032bea189c357899502e5000e1cb83270ec20ca44a8899519a202bc00180e91751004600080051f6a001c312853d29420bdc38495f500ce1cb403588750032046c00480cb09f20f7c027800f05060ebc05a400f800e001401582e30426291452689e121dd002600380cb02360042003c0070236000400380050692003c1cb827b00aa1dc43458b430e3e004c02786651e7223fc004857109aa0534ac08107249a3e3459184350b020f345b7400980020d240078b430e3e004c0278007000a3ed41cb827b00aa0c5437c82c10d162d5c26790df010e16044e18139017624a409281c1169a01d458f800902ea01f438b81ef1a15004e0008007000a0d240078fb504f61be4160808f00ea295c15e804b12422da447e88b5031e546c5b740078002003c13d8349000a00540038b430026034c5ab90df0366013a009c001001e001c5a1805d04f6015418a834915d20de40cc8b570ae213541ae813902d6004c0278f3911ee3dc48a5807a802700042b894e10741001e000801500ba003c13d82c1000a001c00e8b570b62006c57480511fee004c027401b8002003c00e8b5709fe005402e827b00aa0c541a486f9136a0dac00d807b157e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36952 : (runProg 6 (evenMask 217) (s36952,get4 s36952 0) p36952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h75 h78 h86 h91 h96 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have good : Claims4 f s36952 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3418,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5035,Z917,Z917⟩,⟨(R Z1813 u67 67),Z6258,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2675,Z7429,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z207 65),Z3690,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,Z5290,Z1156,Z1156⟩,⟨Z1982,Z6466,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7640,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 (R u75 Z1377 75) 91),(R (R Z5690 u48 48) u112 112),(R u91 (R u75 Z1377 75) 91),(R u91 (R u75 Z1377 75) 91)⟩,⟨Z2191,Z6666,Z2191,Z2191⟩,⟨(R u57 Z2953 57),(R Z7796 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R (R Z4395 u48 48) u112 112),(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u32 Z1563 32),(R Z5958 u74 74),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2401,Z6972,Z2401,Z2401⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5081 u48 48) u86 86) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z6310,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2705 120),Z7449,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z281,Z3739,Z281,Z281⟩,⟨(R u32 Z1184 32),(R (R Z5356 u48 48) u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2024,Z6522,Z2024,Z2024⟩,⟨(R u120 Z2895 120),(R Z7659 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4078,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1422 91),(R (R Z5736 u48 48) u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u75 Z2235 75),Z6779,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u57 Z3010 57)⟩,⟨⟨Z735,Z4646,Z735,Z735⟩,⟨(R u32 Z1607 32),(R Z6026 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2442,(R Z7021 u64 64),Z2442,Z2442⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3564,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5143 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),Z6358,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z7502,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z330 u67 67),Z3791,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2060,Z6557,Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z7704 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z619,(R Z4182 u86 86),Z619,Z619⟩,⟨Z1473,(R (R Z5800 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2293 u112 112),Z6826,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R Z3074 u64 64)⟩,⟨⟨Z755,Z4698,Z755,Z755⟩,⟨(R u65 Z1689 65),Z6082,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7128 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1093,(R Z5192 u86 86),Z1093,Z1093⟩,⟨Z1944,Z6409,Z1944,Z1944⟩,⟨(R u53 Z2759 53),(R Z7545 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3839,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R (R Z5566 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z6602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),Z7755,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z641,Z4266,Z641,Z641⟩,⟨Z1509,Z5837,Z1509,Z1509⟩,⟨Z2346,Z6920,Z2346,Z2346⟩,Z3096⟩,⟨⟨Z869,Z4946,Z869,Z869⟩,⟨Z1750,(R Z6138 u74 74),Z1750,Z1750⟩,⟨Z2623,Z7359,Z2623,Z2623⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3446,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),(R (R Z5040 u48 48) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1817 u67 67),Z6270,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2690,Z7434,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z214 65),Z3719,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1163,(R (R Z5295 u48 48) u112 112),Z1163,Z1163⟩,⟨Z1995,Z6486,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7644,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3882,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 (R u75 Z1384 75) 91),Z5696,(R u91 (R u75 Z1384 75) 91),(R u91 (R u75 Z1384 75) 91)⟩,⟨(R Z2215 u11 11),(R Z6686 u64 64),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7810,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z708,Z4418,Z708,Z708⟩,⟨Z1573,Z5978,Z1573,Z1573⟩,⟨Z2415,(R Z6981 u64 64),Z2415,Z2415⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z5104 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1857 68),Z6318,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,Z7455,Z2716,Z2716⟩⟩,⟨⟨Z304,Z3746,Z304,Z304⟩,⟨(R u32 Z1196 32),Z5367,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2028,Z6533,Z2028,Z2028⟩,⟨(R u120 Z2900 120),(R Z7677 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4114,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1430 91),Z5741,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2252,Z6784,Z2252,Z2252⟩,(R u121 Z3027 121)⟩,⟨⟨Z739,(R (R Z4662 u48 48) u112 112),Z739,Z739⟩,⟨(R u32 Z1612 32),Z6042,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2447,(R Z7033 u64 64),Z2447,Z2447⟩,Z3237⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3586,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z5160 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z6366,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z7510,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3800,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5417,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u120 Z2072 120),(R Z6565 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2919 57),(R Z7729 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4206,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1485,Z5809,Z1485,Z1485⟩,⟨Z2316,Z6837,Z2316,Z2316⟩,Z3084⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4727,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1706,Z6094,Z1706,Z1706⟩,⟨Z2581,Z7295,Z2581,Z2581⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3637,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,Z5233,Z1100,Z1100⟩,⟨Z1961,Z6430,Z1961,Z1961⟩,⟨(R u53 Z2763 53),Z7568,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3859,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z5571 u48 48) u112 112),Z1336,Z1336⟩,⟨(R u106 Z2167 106),Z6618,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2939 121),Z7760,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4290,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1518,(R (R Z5842 u48 48) u112 112),Z1518,Z1518⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6932,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,Z3100⟩,⟨⟨Z885,(R (R Z4972 u48 48) u112 112),Z885,Z885⟩,⟨Z1765,(R Z6154 u74 74),Z1765,Z1765⟩,⟨Z2647,(R Z7394 u64 64),Z2647,Z2647⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z954 91),Z5049,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1827 4),Z6286,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2694,Z7439,Z2694,Z2694⟩⟩,⟨⟨Z228,Z3727,Z228,Z228⟩,⟨Z1174,Z5306,Z1174,Z1174⟩,⟨Z2007,Z6493,Z2007,Z2007⟩,⟨(R u117 Z2845 117),Z7648,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u91 (R u75 Z525 75) 91),Z3886,(R u91 (R u75 Z525 75) 91),(R u91 (R u75 Z525 75) 91)⟩,⟨Z1394,Z5723,Z1394,Z1394⟩,⟨Z2221,(R Z6710 u64 64),Z2221,Z2221⟩,⟨(R u121 Z2979 121),(R Z7831 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,Z4510,Z715,Z715⟩,⟨Z1593,Z5990,Z1593,Z1593⟩,⟨Z2419,(R Z6991 u64 64),Z2419,Z2419⟩,Z3206⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3534,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5113 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1863 68),Z6334,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R Z7460 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z316,Z3775,Z316,Z316⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5383 u48 48) u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2034,Z6538,Z2034,Z2034⟩,⟨(R u120 Z2904 120),(R Z7686 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u75 (R u68 Z581 68) 75),(R Z4134 u86 86),(R u75 (R u68 Z581 68) 75),(R u75 (R u68 Z581 68) 75)⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨(R Z2267 u48 48),Z6798,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u75 Z743 75),(R (R Z4669 u48 48) u112 112),(R u75 Z743 75),(R u75 Z743 75)⟩,⟨(R u32 Z1620 32),Z6058,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R Z2451 u112 112),(R Z7072 u74 74),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3258⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z6382,Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z7519,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,(R (R Z5535 u48 48) u112 112),Z1299,Z1299⟩,⟨(R u57 Z2102 57),Z6578,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),Z7736,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4226 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1498,(R (R Z5818 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2321,(R Z6847 u64 64),Z2321,Z2321⟩,Z3088⟩,⟨⟨Z811,(R Z4916 u86 86),Z811,Z811⟩,⟨Z1735,(R Z6110 u74 74),Z1735,Z1735⟩,⟨Z2601,Z7304,Z2601,Z2601⟩,Z3339⟩⟩,⟨⟨⟨Z175,Z3644,Z175,Z175⟩,⟨Z1134,Z5259,Z1134,Z1134⟩,⟨Z1968,Z6450,Z1968,Z1968⟩,⟨(R u117 Z2784 117),(R Z7587 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,⟨(R Z1340 u74 74),Z5586,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2179 106),Z6630,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2943 121),Z7766,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4303,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1545 78),(R (R Z5850 u48 48) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6937,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z894,Z5004,Z894,Z894⟩,⟨Z1789,Z6234,Z1789,Z1789⟩,⟨Z2660,Z7402,Z2660,Z2660⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u67 67),(R Z5072 u86 86),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,(R Z7443 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R Z254 u14 14),Z3733,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1179,(R (R Z5333 u48 48) u112 112),Z1179,Z1179⟩,⟨Z2014,Z6506,Z2014,Z2014⟩,⟨(R u120 Z2890 120),Z7654,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u91 (R u75 Z535 75) 91),(R (R Z3947 u48 48) u112 112),(R u91 (R u75 Z535 75) 91),(R u91 (R u75 Z535 75) 91)⟩,⟨Z1409,Z5731,Z1409,Z1409⟩,⟨(R u75 Z2225 75),Z6719,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2999,(R Z7845 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z725,Z4598,Z725,Z725⟩,⟨(R u91 Z1597 91),Z6006,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2438,(R Z7000 u64 64),Z2438,Z2438⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3543,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5136 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z6346 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z7483,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,Z3783,Z323,Z323⟩,⟨(R u57 Z1253 57),(R (R Z5398 u48 48) u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6546,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u120 Z2908 120),Z7699,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z599,(R (R (R Z4163 u48 48) u86 86) u112 112),Z599,Z599⟩,⟨Z1469,Z5795,Z1469,Z1469⟩,⟨(R u106 Z2272 106),Z6819,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u75 Z748 75),Z4682,(R u75 Z748 75),(R u75 Z748 75)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6066,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7117 u64 64) u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3291⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3614,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1079,(R Z5181 u86 86),Z1079,Z1079⟩,⟨Z1935,(R Z6398 u64 64),Z1935,Z1935⟩,⟨(R u117 Z2751 117),(R Z7530 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1310,(R (R Z5559 u48 48) u112 112),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6594,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7740 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z637,Z4243,Z637,Z637⟩,⟨(R u32 Z1502 32),Z5823,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2336,Z6871,Z2336,Z2336⟩,Z3092⟩,⟨⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1743 106),(R Z6126 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2609,(R Z7342 u64 64),Z2609,Z2609⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3651,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1150,Z5280,Z1150,Z1150⟩,⟨Z1974,Z6457,Z1974,Z1974⟩,⟨(R u53 Z2817 53),Z7634,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3874,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 (R u75 Z1373 75) 91),(R (R Z5680 u48 48) u112 112),(R u91 (R u75 Z1373 75) 91),(R u91 (R u75 Z1373 75) 91)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6650 u64 64),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2947 57),Z7779,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4378,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u32 Z1556 32),Z5862,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u106 Z2391 106),Z6948,(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z913 u86 86),(R (R Z5022 u48 48) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1802,Z6246,Z1802,Z1802⟩,⟨Z2666,Z7423,Z2666,Z2666⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z938 u27 27),(R (R Z5036 u48 48) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1814 u67 67),Z6260,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2680,Z7430,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z208 65),Z3691,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1158,Z5291,Z1158,Z1158⟩,⟨Z1984,Z6470,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z7641,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1378 91),(R (R Z5691 u48 48) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2194,(R Z6670 u64 64),Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z7803,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4398,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨Z1567,Z5966,Z1567,Z1567⟩,⟨Z2412,Z6973,Z2412,Z2412⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z980 4),(R Z5082 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1851 68),Z6312,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2706,Z7450,Z2706,Z2706⟩⟩,⟨⟨Z301,Z3741,Z301,Z301⟩,⟨(R u32 Z1187 32),Z5357,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2025,Z6526,Z2025,Z2025⟩,⟨(R u120 Z2896 120),Z7663,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4094 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1423 91),(R (R Z5737 u48 48) u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2236,Z6781,Z2236,Z2236⟩,(R u57 Z3011 57)⟩,⟨⟨(R u75 Z736 75),(R (R Z4649 u48 48) u112 112),(R u75 Z736 75),(R u75 Z736 75)⟩,⟨(R u32 Z1608 32),(R Z6028 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2443,(R Z7026 u64 64),Z2443,Z2443⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3566,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R Z5146 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z6361,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z7503,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z332 u67 67),Z3794,(R Z332 u67 67),(R Z332 u67 67)⟩,⟨(R u121 Z1271 121),Z5407,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2062 120),Z6558,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2916 57),Z7710,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4186 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1475,(R (R Z5801 u48 48) u112 112),Z1475,Z1475⟩,⟨Z2295,(R Z6828 u64 64),Z2295,Z2295⟩,(R Z3075 u64 64)⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨(R u65 Z1692 65),Z6086,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7132 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1095,(R (R Z5201 u48 48) u112 112),Z1095,Z1095⟩,⟨Z1945,Z6418,Z1945,Z1945⟩,⟨(R u53 Z2760 53),(R Z7563 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3841,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R (R Z5567 u48 48) u112 112),Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z6606,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),Z7756,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z651,Z4270,Z651,Z651⟩,⟨(R u32 Z1511 32),(R (R Z5838 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2347,Z6921,Z2347,Z2347⟩,Z3097⟩,⟨⟨Z875,Z4947,Z875,Z875⟩,⟨(R u106 Z1752 106),(R Z6142 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2634,(R Z7361 u64 64),Z2634,Z2634⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3462,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z943 u27 27),(R (R Z5041 u48 48) u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,⟨(R Z2691 u56 56),Z7435,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z218 65),Z3722,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,(R (R Z5296 u48 48) u112 112),Z1165,Z1165⟩,⟨Z2001,(R Z6489 u64 64),Z2001,Z2001⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7645,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3883,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 (R u75 Z1386 75) 91),Z5717,(R u91 (R u75 Z1386 75) 91),(R u91 (R u75 Z1386 75) 91)⟩,⟨Z2216,(R Z6688 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2976 121),Z7812,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z709,(R (R Z4486 u48 48) u112 112),Z709,Z709⟩,⟨(R u91 Z1590 91),Z5982,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2416,Z6983,Z2416,Z2416⟩,Z3183⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3527,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u4 Z987 4),(R Z5107 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z6322,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z7456,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z306,Z3750,Z306,Z306⟩,⟨(R Z1205 u56 56),Z5368,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2029,Z6534,Z2029,Z2029⟩,⟨(R u120 Z2901 120),(R Z7681 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4122 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1435,Z5742,Z1435,Z1435⟩,⟨(R (R Z2264 u42 42) u48 48),Z6787,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 Z3028 121)⟩,⟨⟨Z740,(R (R Z4665 u48 48) u112 112),Z740,Z740⟩,⟨(R u32 Z1614 32),Z6046,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2448 u112 112),(R Z7035 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3243⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3589,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),(R Z5164 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),Z6370,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),(R Z7511 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z5521,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),(R Z6566 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2920 57),Z7733,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4210,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1495,Z5810,Z1495,Z1495⟩,⟨Z2318,(R Z6838 u64 64),Z2318,Z2318⟩,Z3085⟩,⟨⟨(R u78 Z785 78),Z4730,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩,⟨Z2582,Z7296,Z2582,Z2582⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3639,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,Z5234,Z1101,Z1101⟩,⟨Z1963,Z6438,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7576,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3860,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1337 u74 74),Z5572,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2173 106),Z6622,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2940 121),(R Z7762 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4291,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),(R (R Z5844 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6934,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3101⟩,⟨⟨Z887,Z4977,Z887,Z887⟩,⟨Z1782,(R Z6158 u74 74),Z1782,Z1782⟩,⟨Z2649,Z7399,Z2649,Z2649⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R (R (R Z5066 u48 48) u86 86) u112 112),Z956,Z956⟩,⟨(R u4 Z1828 4),(R Z6290 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2696,Z7440,Z2696,Z2696⟩⟩,⟨⟨(R Z249 u14 14),Z3729,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1176,Z5311,Z1176,Z1176⟩,⟨Z2008,Z6494,Z2008,Z2008⟩,⟨(R u117 Z2846 117),Z7649,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R Z3903 u86 86),(R u91 (R u75 Z529 75) 91),(R u91 (R u75 Z529 75) 91)⟩,⟨(R u32 Z1405 32),Z5724,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u75 Z2222 75),(R Z6712 u64 64),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7835,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z719,(R (R Z4526 u48 48) u112 112),Z719,Z719⟩,⟨Z1594,Z5994,Z1594,Z1594⟩,⟨Z2420,Z6992,Z2420,Z2420⟩,Z3207⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3536,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5114 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z6338,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),Z7461,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z317,Z3776,Z317,Z317⟩,⟨Z1235,Z5385,Z1235,Z1235⟩,⟨(R (R Z2051 u48 48) u56 56),Z6541,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u120 Z2905 120),(R Z7687 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4142 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,Z5752,Z1450,Z1450⟩,⟨(R (R Z2268 u42 42) u48 48),Z6803,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u75 Z744 75),(R (R Z4670 u48 48) u112 112),(R u75 Z744 75),(R u75 Z744 75)⟩,⟨(R u32 Z1623 32),Z6061,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2452 u112 112),(R Z7084 u74 74),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3259⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3595,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5175 u48 48) u86 86) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1929,Z6386,Z1929,Z1929⟩,⟨(R u117 Z2748 117),Z7520,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5536,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6582,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2928 57),Z7737,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4230,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,(R (R Z5820 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2322,Z6851,Z2322,Z2322⟩,Z3089⟩,⟨⟨(R u1 Z814 1),(R Z4919 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1736 u42 42),(R Z6114 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,Z7332,Z2602,Z2602⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3645,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,(R (R Z5261 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1971,Z6453,Z1971,Z1971⟩,⟨(R u117 Z2785 117),Z7588,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1368 91),(R (R Z5656 u48 48) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2183 106),Z6634,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2944 121),(R Z7767 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4306,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5851 u48 48) u112 112),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2382,Z6940,Z2382,Z2382⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z899,(R (R Z5005 u48 48) u112 112),Z899,Z899⟩,⟨Z1790,Z6236,Z1790,Z1790⟩,⟨Z2661,Z7407,Z2661,Z2661⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z5074 u86 86),Z970,Z970⟩,⟨(R u4 Z1836 4),Z6304,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2701,Z7444,Z2701,Z2701⟩⟩,⟨⟨(R u78 Z263 78),Z3735,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1180,Z5334,Z1180,Z1180⟩,⟨Z2018,Z6510,Z2018,Z2018⟩,⟨(R u120 Z2891 120),Z7655,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u91 (R u75 Z538 75) 91),Z4054,(R u91 (R u75 Z538 75) 91),(R u91 (R u75 Z538 75) 91)⟩,⟨(R u32 Z1412 32),(R (R Z5732 u48 48) u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u75 Z2228 75),(R Z6730 u64 64),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u57 Z3000 57),(R Z7850 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z729,(R (R Z4621 u48 48) u112 112),Z729,Z729⟩,⟨(R u91 Z1598 91),Z6010,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2439,Z7006,Z2439,Z2439⟩,Z3228⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3548,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5137 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),(R Z6348 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),(R Z7485 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z327,Z3784,Z327,Z327⟩,⟨(R u57 Z1254 57),(R (R Z5400 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6549,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 Z2909 120),Z7700,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z612,(R Z4166 u86 86),Z612,Z612⟩,⟨Z1470,(R (R Z5796 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2278,Z6820,Z2278,Z2278⟩,Z3052⟩,⟨⟨(R u75 Z749 75),Z4683,(R u75 Z749 75),(R u75 Z749 75)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6070,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7120 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3615,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1087,(R Z5185 u86 86),Z1087,Z1087⟩,⟨Z1937,(R Z6400 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z7534,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3833,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1311,Z5560,Z1311,Z1311⟩,⟨(R u121 Z2121 121),(R Z6597 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7747 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z638,Z4246,Z638,Z638⟩,⟨(R u32 Z1504 32),Z5829,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2342,Z6878,Z2342,Z2342⟩,Z3093⟩,⟨⟨(R u65 Z849 65),Z4935,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z6129 u74 74),Z1744,Z1744⟩,⟨Z2610,Z7344,Z2610,Z2610⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3675,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1151,Z5284,Z1151,Z1151⟩,⟨Z1975,Z6458,Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z7637,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z3875,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u91 Z1374 91),Z5684,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6652 u64 64),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2948 57),Z7791,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4390,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u32 Z1557 32),Z5895,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6958 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z914,Z5024,Z914,Z914⟩,⟨Z1803,Z6250,Z1803,Z1803⟩,⟨Z2668,Z7424,Z2668,Z2668⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R (R Z5037 u48 48) u112 112),Z940,Z940⟩,⟨(R Z1815 u67 67),Z6262,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2681,Z7431,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z212 65),Z3692,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,(R (R Z5292 u48 48) u112 112),Z1160,Z1160⟩,⟨Z1986,Z6474,Z1986,Z1986⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7642 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3880,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 (R u75 Z1379 75) 91),(R (R Z5692 u48 48) u112 112),(R u91 (R u75 Z1379 75) 91),(R u91 (R u75 Z1379 75) 91)⟩,⟨Z2210,(R Z6672 u64 64),Z2210,Z2210⟩,⟨(R u121 Z2973 121),Z7805,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z705,Z4410,Z705,Z705⟩,⟨Z1568,Z5970,Z1568,Z1568⟩,⟨Z2413,Z6976,Z2413,Z2413⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z5086 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2709 120),Z7451,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z302,Z3743,Z302,Z302⟩,⟨(R u32 Z1190 32),Z5361,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2026,(R Z6530 u64 64),Z2026,Z2026⟩,⟨(R u120 Z2897 120),(R Z7666 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4095 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1424 91),Z5738,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,(R u57 Z3013 57)⟩,⟨⟨(R u75 Z737 75),(R (R Z4650 u48 48) u112 112),(R u75 Z737 75),(R u75 Z737 75)⟩,⟨(R u32 Z1609 32),(R Z6030 u74 74),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2444,(R Z7030 u64 64),Z2444,Z2444⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3568,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z6362,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z7504,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u67 67),Z3795,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5411,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2066 120),Z6561,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2917 57),(R Z7717 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4190,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1476,Z5806,Z1476,Z1476⟩,⟨Z2299,Z6830,Z2299,Z2299⟩,(R Z3078 u64 64)⟩,⟨⟨(R u32 Z764 32),Z4722,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u65 Z1698 65),Z6089,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R (R Z7136 u64 64) u74 74),Z2560,Z2560⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1097,Z5207,Z1097,Z1097⟩,⟨Z1954,Z6422,Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7566 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3854,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,(R (R Z5569 u48 48) u112 112),Z1329,Z1329⟩,⟨(R u106 Z2163 106),Z6610,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2937 121),(R Z7758 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4282,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1513 32),(R (R Z5840 u48 48) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2348,Z6923,Z2348,Z2348⟩,Z3098⟩,⟨⟨Z879,Z4951,Z879,Z879⟩,⟨(R u106 Z1755 106),(R Z6146 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2635,Z7367,Z2635,Z2635⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z948 91),Z5042,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),Z6282,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u56 56),Z7436,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z219 65),Z3725,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1169,(R (R Z5297 u48 48) u112 112),Z1169,Z1169⟩,⟨Z2003,(R Z6490 u64 64),Z2003,Z2003⟩,⟨(R u117 Z2843 117),Z7646,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u91 (R u75 Z522 75) 91),Z3884,(R u91 (R u75 Z522 75) 91),(R u91 (R u75 Z522 75) 91)⟩,⟨(R u91 (R u75 Z1387 75) 91),(R (R Z5718 u48 48) u112 112),(R u91 (R u75 Z1387 75) 91),(R u91 (R u75 Z1387 75) 91)⟩,⟨(R u75 Z2219 75),Z6702,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z2977 121),Z7821,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z713,Z4490,Z713,Z713⟩,⟨(R u91 Z1591 91),Z5986,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2417,Z6984,Z2417,Z2417⟩,Z3200⟩⟩,⟨⟨⟨Z35,Z3530,Z35,Z35⟩,⟨(R u4 Z989 4),(R (R (R Z5108 u48 48) u86 86) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z6326,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z7457,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z307,Z3756,Z307,Z307⟩,⟨(R u120 Z1215 120),Z5370,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2030,Z6536,Z2030,Z2030⟩,⟨(R u120 Z2902 120),Z7682,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u75 (R u68 Z577 68) 75),(R Z4126 u86 86),(R u75 (R u68 Z577 68) 75),(R u75 (R u68 Z577 68) 75)⟩,⟨Z1436,Z5744,Z1436,Z1436⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6792 u64 64),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z741,(R (R Z4666 u48 48) u112 112),Z741,Z741⟩,⟨(R u32 Z1617 32),Z6050,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2449 u112 112),(R Z7036 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3247⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6374,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),Z7513,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z5525 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z6568 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2921 57),Z7734,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4218,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1496,Z5816,Z1496,Z1496⟩,⟨Z2319,Z6839,Z2319,Z2319⟩,Z3086⟩,⟨⟨(R u78 Z786 78),(R Z4907 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1724,(R Z6100 u64 64),Z1724,Z1724⟩,⟨Z2585,Z7297,Z2585,Z2585⟩,Z3335⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3641,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1102,(R (R Z5251 u48 48) u112 112),Z1102,Z1102⟩,⟨Z1965,Z6442,Z1965,Z1965⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7577 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1338 u74 74),Z5575,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2174 106),(R Z6626 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2941 121),Z7763,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4294,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1533,(R (R Z5845 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u106 Z2379 106),Z6935,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3102⟩,⟨⟨Z888,(R (R Z4995 u48 48) u112 112),Z888,Z888⟩,⟨Z1787,(R Z6162 u74 74),Z1787,Z1787⟩,⟨Z2658,Z7400,Z2658,Z2658⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z5070 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1831 4),Z6294,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2697 120),Z7441,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z250 u14 14),Z3730,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1177,Z5312,Z1177,Z1177⟩,⟨Z2010,Z6498,Z2010,Z2010⟩,⟨(R u117 Z2847 117),Z7650,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u91 (R u75 Z531 75) 91),Z3907,(R u91 (R u75 Z531 75) 91),(R u91 (R u75 Z531 75) 91)⟩,⟨(R u32 Z1406 32),(R (R Z5725 u48 48) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2223,Z6716,Z2223,Z2223⟩,⟨(R u121 Z2981 121),Z7837,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z720,Z4530,Z720,Z720⟩,⟨Z1595,Z5998,Z1595,Z1595⟩,⟨Z2421,Z6995,Z2421,Z2421⟩,Z3208⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3538,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z6340,Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z7466,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z321,Z3778,Z321,Z321⟩,⟨(R u57 Z1242 57),(R (R Z5390 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2052 u48 48),Z6542,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 Z2906 120),Z7688,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4161 u48 48) u86 86) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1459,(R (R Z5789 u48 48) u112 112),Z1459,Z1459⟩,⟨(R u106 Z2270 106),(R Z6805 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z745,(R (R Z4671 u48 48) u112 112),Z745,Z745⟩,⟨(R (R u32 Z1628 32) u64 64),Z6062,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7108 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3260⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3596,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,Z6390,Z1931,Z1931⟩,⟨(R u117 Z2749 117),Z7522,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3809,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R (R Z5552 u48 48) u112 112),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6590,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2929 57),Z7738,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4234,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1500,(R (R Z5821 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2325,(R Z6855 u64 64),Z2325,Z2325⟩,Z3090⟩,⟨⟨(R u65 Z840 65),Z4925,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1738 u42 42),(R Z6118 u74 74),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2607,Z7333,Z2607,Z2607⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3647,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1137,Z5263,Z1137,Z1137⟩,⟨Z1972,Z6454,Z1972,Z1972⟩,⟨(R u117 Z2787 117),(R Z7596 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3868,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 (R u75 Z1370 75) 91),Z5660,(R u91 (R u75 Z1370 75) 91),(R u91 (R u75 Z1370 75) 91)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6642,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2945 121),(R Z7768 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4310,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1553,(R (R Z5852 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u78 Z2383 78),Z6943,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z905,Z5011,Z905,Z905⟩,⟨Z1796,Z6238,Z1796,Z1796⟩,⟨Z2663,(R Z7410 u64 64),Z2663,Z2663⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5076 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),Z6306,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2703 120),Z7446,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u78 Z269 78),Z3737,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1181,Z5338,Z1181,Z1181⟩,⟨Z2021,Z6514,Z2021,Z2021⟩,⟨(R u120 Z2893 120),Z7656,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4058,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u32 Z1413 32),(R (R Z5733 u48 48) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u75 Z2230 75),(R Z6734 u74 74),(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u75 Z732 75),(R (R Z4622 u48 48) u112 112),(R u75 Z732 75),(R u75 Z732 75)⟩,⟨Z1599,Z6018,Z1599,Z1599⟩,⟨Z2440,(R Z7008 u64 64),Z2440,Z2440⟩,Z3230⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5141 u48 48) u86 86) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z6350,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R Z7487 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z328 u67 67),Z3787,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5401 u48 48) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6550,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 Z2910 120),Z7701,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z615,(R Z4170 u86 86),Z615,Z615⟩,⟨Z1471,(R (R Z5797 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u106 Z2282 106),Z6821,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3072⟩,⟨⟨(R u75 Z750 75),Z4686,(R u75 Z750 75),(R u75 Z750 75)⟩,⟨Z1659,Z6074,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7126 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3617,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1088,(R Z5190 u86 86),Z1088,Z1088⟩,⟨Z1939,Z6402,Z1939,Z1939⟩,⟨Z2753,Z7536,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),Z3835,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1313,Z5563,Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R Z6598 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7751,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z639,Z4250,Z639,Z639⟩,⟨Z1505,Z5831,Z1505,Z1505⟩,⟨Z2344,(R (R Z6900 u64 64) u74 74),Z2344,Z2344⟩,Z3094⟩,⟨⟨Z859,Z4938,Z859,Z859⟩,⟨(R u106 Z1746 106),(R Z6130 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2611,(R Z7352 u64 64),Z2611,Z2611⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3684,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z5285 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1976,Z6460,Z1976,Z1976⟩,⟨(R u53 Z2819 53),Z7638,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z3876,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u91 (R u75 Z1375 75) 91),(R (R Z5687 u48 48) u112 112),(R u91 (R u75 Z1375 75) 91),(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6654,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2950 57),(R Z7793 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),(R (R Z4393 u48 48) u112 112),(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u32 Z1561 32),Z5914,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6961,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z915 u86 86),Z5028,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1805,Z6253,Z1805,Z1805⟩,⟨Z2670,Z7425,Z2670,Z2670⟩,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3445,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u27 27),(R (R Z5039 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1816 u67 67),Z6266,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2689 u56 56),(R Z7433 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z213 65),Z3696,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z5293 u48 48) u112 112),Z1161,Z1161⟩,⟨Z1992,Z6482,Z1992,Z1992⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7643,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z464 u42 42),Z3881,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z5695,(R u91 (R u75 Z1381 75) 91),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R Z2212 u11 11),Z6682,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u121 Z2974 121),Z7806,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z707,Z4414,Z707,Z707⟩,⟨Z1569,Z5974,Z1569,Z1569⟩,⟨Z2414,Z6979,Z2414,Z2414⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z5087 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z6316,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2710 120),(R Z7452 u64 64),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z303,Z3745,Z303,Z303⟩,⟨(R u32 Z1193 32),(R (R Z5366 u48 48) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2027,(R Z6532 u64 64),Z2027,Z2027⟩,⟨(R u120 Z2899 120),(R Z7672 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4098,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1429 91),Z5740,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2250,Z6783,Z2250,Z2250⟩,(R u121 Z3026 121)⟩,⟨⟨(R u75 Z738 75),(R (R Z4654 u48 48) u112 112),(R u75 Z738 75),(R u75 Z738 75)⟩,⟨(R u32 Z1611 32),Z6038,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2446,Z7031,Z2446,Z2446⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3570,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1027 53),(R Z5159 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1911 117),Z6364,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2741 117),Z7509,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5416,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2068 120),Z6562,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2918 57),Z7727,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4198,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1481,Z5808,Z1481,Z1481⟩,⟨Z2310,Z6831,Z2310,Z2310⟩,Z3083⟩,⟨⟨(R u32 Z766 32),Z4726,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u65 Z1700 65),Z6090,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,(R (R Z7144 u64 64) u74 74),Z2576,Z2576⟩,Z3325⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1098,(R (R Z5228 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨(R u53 Z2762 53),Z7567,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3858,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1335 u74 74),(R (R Z5570 u48 48) u112 112),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u106 Z2164 106),Z6614,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2938 121),Z7759,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4286 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1515 32),(R (R Z5841 u48 48) u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2356,Z6929,Z2356,Z2356⟩,Z3099⟩,⟨⟨Z882,Z4971,Z882,Z882⟩,⟨Z1761,(R Z6150 u74 74),Z1761,Z1761⟩,⟨Z2639,(R Z7369 u64 64),Z2639,Z2639⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z952 91),Z5048,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1825 4),Z6284,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2693 120),Z7438,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z225,Z3726,Z225,Z225⟩,⟨Z1172,Z5302,Z1172,Z1172⟩,⟨Z2005,(R Z6492 u64 64),Z2005,Z2005⟩,⟨(R u117 Z2844 117),Z7647,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u75 Z523 75),Z3885,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u91 Z1389 91),Z5719,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2220,(R Z6708 u64 64),Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7822 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z714,Z4493,Z714,Z714⟩,⟨(R u91 Z1592 91),Z5989,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,Z6990,Z2418,Z2418⟩,Z3205⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3531,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5109 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1862 68),Z6330,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z7458,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z315,Z3763,Z315,Z315⟩,⟨(R u120 Z1218 120),Z5371,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2031,Z6537,Z2031,Z2031⟩,⟨(R u120 Z2903 120),(R Z7684 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u75 (R u68 Z580 68) 75),(R Z4127 u86 86),(R u75 (R u68 Z580 68) 75),(R u75 (R u68 Z580 68) 75)⟩,⟨(R Z1446 u96 96),Z5745,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2266 u42 42),Z6797,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u75 Z742 75),(R (R Z4667 u48 48) u112 112),(R u75 Z742 75),(R u75 Z742 75)⟩,⟨(R u32 Z1618 32),Z6054,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2450 u112 112),(R Z7059 u74 74),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3256⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5172 u48 48) u86 86) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z6378,Z1919,Z1919⟩,⟨(R u117 Z2745 117),Z7518,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3805,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5534,Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z6570,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7735,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4222,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1497,(R (R Z5817 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2320,Z6845,Z2320,Z2320⟩,Z3087⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4914 u48 48) u86 86) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1734 u42 42),(R Z6106 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2600,Z7298,Z2600,Z2600⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z3642,(R u68 (R Z174 u67 67) 68),(R u68 (R Z174 u67 67) 68)⟩,⟨Z1129,Z5256,Z1129,Z1129⟩,⟨Z1966,(R Z6446 u64 64),Z1966,Z1966⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7586,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3862,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1339 u74 74),Z5576,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 Z2176 106),(R Z6628 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2942 121),(R Z7765 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4302,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1536 78),(R (R Z5846 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2380 106),Z6936,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3105⟩,⟨⟨Z892,Z5003,Z892,Z892⟩,⟨Z1788,(R (R Z6166 u64 64) u74 74),Z1788,Z1788⟩,⟨Z2659,Z7401,Z2659,Z2659⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z961 91),(R Z5071 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1833 4),Z6298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2699 120),Z7442,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z251,Z3732,Z251,Z251⟩,⟨Z1178,Z5329,Z1178,Z1178⟩,⟨Z2012,Z6502,Z2012,Z2012⟩,⟨(R u117 Z2848 117),(R Z7651 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u75 Z532 75),Z3939,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u32 Z1407 32),Z5730,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u75 Z2224 75),Z6717,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7841 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z721,(R (R Z4594 u48 48) u112 112),Z721,Z721⟩,⟨(R u91 Z1596 91),Z6002,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2423 u48 48),Z6998,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3209⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5135 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),Z6342,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z7472,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z322,Z3780,Z322,Z322⟩,⟨(R u57 Z1245 57),(R (R Z5397 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2053 u56 56),Z6545,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 Z2907 120),(R Z7696 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4162 u48 48) u86 86) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1464,Z5794,Z1464,Z1464⟩,⟨(R u106 Z2271 106),Z6818,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z746,Z4674,Z746,Z746⟩,⟨(R (R u32 Z1629 32) u64 64),Z6065,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7109 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3613,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1070 u86 86),(R (R (R Z5177 u48 48) u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1933,Z6394,Z1933,Z1933⟩,⟨(R u117 Z2750 117),Z7528,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z5558,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6592,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),Z7739,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4242,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1501 32),(R (R Z5822 u48 48) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2334,Z6860,Z2334,Z2334⟩,Z3091⟩,⟨⟨(R u65 Z843 65),(R (R Z4930 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),(R Z6122 u74 74),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2608,Z7334,Z2608,Z2608⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3649,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1146,(R (R Z5278 u48 48) u112 112),Z1146,Z1146⟩,⟨Z1973,Z6456,Z1973,Z1973⟩,⟨Z2806,Z7633,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z396 1),Z3873,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1372 91),(R (R Z5673 u48 48) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6646,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2946,(R Z7775 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z698 78),Z4374,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1555 32),Z5856,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u78 Z2384 78),(R Z6945 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z911 u86 86),Z5021,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1797,Z6242,Z1797,Z1797⟩,⟨Z2665,Z7413,Z2665,Z2665⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),(R Z5077 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z6309,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2704 120),Z7448,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R Z277 u86 86),Z3738,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨Z2023,Z6521,Z2023,Z2023⟩,⟨(R u120 Z2894 120),Z7657,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z546,Z4066,Z546,Z546⟩,⟨(R Z1418 u27 27),(R (R Z5735 u48 48) u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u75 Z2233 75),Z6767,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R u57 Z3002 57)⟩,⟨⟨Z733,(R (R Z4623 u48 48) u112 112),Z733,Z733⟩,⟨(R Z1603 u96 96),Z6022,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2441,(R Z7015 u64 64),Z2441,Z2441⟩,Z3231⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3563,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5142 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6354,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z7501,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z329 u67 67),Z3789,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R u121 Z1268 121),(R (R Z5402 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2059 120),Z6554,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u120 Z2911 120),Z7702,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z618,(R Z4178 u86 86),Z618,Z618⟩,⟨Z1472,(R (R Z5799 u48 48) u112 112),Z1472,Z1472⟩,⟨(R u106 Z2284 106),Z6823,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3073 u64 64)⟩,⟨⟨Z751,Z4690,Z751,Z751⟩,⟨(R u1 Z1663 1),Z6078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7127 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3619,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1090,(R Z5191 u86 86),Z1090,Z1090⟩,⟨Z1942,Z6406,Z1942,Z1942⟩,⟨(R u53 Z2758 53),(R Z7538 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3837,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1314,Z5565,Z1314,Z1314⟩,⟨(R u121 Z2125 121),(R Z6600 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R Z7753 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z640,Z4258,Z640,Z640⟩,⟨Z1507,Z5835,Z1507,Z1507⟩,⟨Z2345,Z6917,Z2345,Z2345⟩,Z3095⟩,⟨⟨Z864,(R (R Z4945 u48 48) u112 112),Z864,Z864⟩,⟨(R u106 Z1749 106),(R Z6134 u74 74),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2613,Z7353,Z2613,Z2613⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3689,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1154,Z5289,Z1154,Z1154⟩,⟨Z1977,Z6462,Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z7639,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z3877,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u91 Z1376 91),(R (R Z5688 u48 48) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2189,Z6662,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R Z7795 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4394 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1562 32),Z5954,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u78 Z2394 78),(R Z6970 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z916 u86 86),(R (R Z5029 u48 48) u112 112),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1808,Z6254,Z1808,Z1808⟩,⟨Z2674,Z7428,Z2674,Z2674⟩,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36952 ok36952)
