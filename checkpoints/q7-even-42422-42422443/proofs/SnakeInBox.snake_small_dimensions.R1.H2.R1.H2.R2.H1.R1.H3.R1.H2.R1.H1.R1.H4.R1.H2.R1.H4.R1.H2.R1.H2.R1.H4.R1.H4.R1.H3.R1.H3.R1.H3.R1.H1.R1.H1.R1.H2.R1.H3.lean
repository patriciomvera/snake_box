import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 8117306067439661121562) (lf 90117)) (node (lf 52228882882575) (lf 12080021532) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 8456405046) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364353055) (lf 8560081960708442816524) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1384593) (lf 3440987) (lf 846764696245076000) (lf 1384593)) (node (lf 1368103) (lf 6641611579735509680158) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 15033172054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 693632413309550606) (lf 893003) (lf 893003))) (node (node (lf 5436088337) (lf 229381) (lf 990883183795601446) (lf 5436088337)) (node (lf 97318390292621) (lf 95669054717996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 119852807929940) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 6493974571253223391252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942553) (lf 688133) (lf 990896377800818750) (lf 14563942553)) (node (lf 1080961229026328744) (lf 8855446057362144362542) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123159866572952) (lf 5903624713299868942348) (lf 123159866572952) (lf 123159866572952)) (node (lf 3260681) (lf 6493974572352735019030) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1138823) (lf 3309885) (lf 8117414153830718210074) (lf 1138823)) (node (lf 105014031999119) (lf 14630469660) (lf 105014031999119) (lf 105014031999119)) (node (lf 1135011022429913260) (lf 12483084346) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332555735073) (lf 7969849200743446724620) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13624254603) (lf 3457383) (lf 972865486348484640) (lf 13624254603)) (node (lf 3288670245) (lf 8855274911780210950174) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 15033417824) (lf 5973352521) (lf 5973352521)) (node (lf 130857723052202) (lf 7010555459613533536270) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10403111059) (lf 10604290078) (lf 8117423173124600873008) (lf 10403111059)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130855776862350) (lf 119855223881814) (lf 130855776862350) (lf 130855776862350)) (node (lf 8389566549) (lf 6789149498030877360148) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073868939) (lf 1106022) (lf 120952588042320) (lf 120409073868939)) (node (lf 93091568025198314593337380) (lf 12080300084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555817045) (lf 6936651388628737638412) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293461) (lf 8117315072439892623382) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3457357) (lf 1044919782925271066) (lf 1220741)) (node (lf 123705863954577) (lf 113256543404060) (lf 123705863954577) (lf 123705863954577)) (node (lf 11732696719070832541726) (lf 1008908579568877626) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 59930430971941) (lf 8117540246923703418892) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 774698310208405636) (lf 3473779) (lf 8117360116132747804708) (lf 774698310208405636)) (node (lf 3154485291) (lf 918821193858514974) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 112158642438220) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 8117423154432903200782) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 981879285692973100) (lf 7969840217733447778360) (lf 1237015)) (node (lf 97318524510351) (lf 810743594062610478) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933443) (lf 1080987064327864416) (lf 5704933443) (lf 5704933443)) (node (lf 8389500989) (lf 846758099175309332) (lf 8389500989) (lf 8389500989))) (node (node (lf 18143888187405) (lf 1026932871938015239) (lf 18143888187405) (lf 18143888187405)) (node (lf 31339772698647) (lf 981883680853770292) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718556749) (lf 8559982881516640485388) (lf 68725718556749) (lf 68725718556749)) (node (lf 3408159) (lf 7305757412386998288406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204817) (lf 3424597) (lf 8117315077937450762272) (lf 204817)) (node (lf 88253503491431971867082756) (lf 1135026961187029020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042086981) (lf 119860592590926) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 5903633721598635327502) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 113810124955787) (lf 3408255) (lf 8117360117232259432486) (lf 113810124955787)) (node (lf 1417261) (lf 1134993975838162974) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 981897974504931406) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 6936651393026784149524) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 1008905281503756340) (lf 882808887366418492) (lf 3825410071)) (node (lf 8781505959233624260750) (lf 119858445107246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 103360737558588) (lf 47834326425623) (lf 47834326425623)) (node (lf 211114689265776) (lf 990873288056635412) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 18144022454287) (lf 1008926172358901850) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 13825065014) (lf 1531963) (lf 1531963)) (node (lf 53332690034719) (lf 7969732107153134878732) (lf 53332690034719) (lf 53332690034719)) (node (lf 3391789) (lf 8117540252421261557782) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 6936768489915630878746) (lf 548871)) (node (lf 86441664369572614550798358) (lf 102258474139676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860077) (lf 119855223881782) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051161) (lf 828739302619283468) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1646761) (lf 3318163) (lf 8560136014899087638560) (lf 1646761)) (node (lf 88858040197222780681601030) (lf 810734797969588254) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927851487757353094) (lf 16912449622) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 909387) (lf 6789122473134578204686) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 112159112134684) (lf 828759094768107568) (lf 11879456911)) (node (lf 103915728511141) (lf 837764092583657516) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1008926169741606996) (lf 52232238784527) (lf 52232238784527)) (node (lf 1085498367919587504) (lf 7305631310497920057364) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437673631771) (lf 704519) (lf 8560280146579838173246) (lf 32437673631771)) (node (lf 1080961228892078224) (lf 1080959576537169966) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 104576584825608357357961290) (lf 6936642381429482881036) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 720658409120333846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3350935) (lf 7305766421785276301338) (lf 1204363)) (node (lf 855771900802187406) (lf 16107044892) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 8855355991966666555450) (lf 1564735) (lf 1564735)) (node (lf 6510288929) (lf 882782498147827724) (lf 6510288929) (lf 6510288929))) (node (node (lf 11476885643) (lf 3359083) (lf 8117540257918819696672) (lf 11476885643)) (node (lf 7046897705) (lf 10603888670) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 15301853284) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 792711606051405838) (lf 7584194637) (lf 7584194637))) (node (node (lf 29139004497941) (lf 86870478995486) (lf 8117450194722365145136) (lf 29139004497941)) (node (lf 34637904994347) (lf 138550008840236) (lf 34637904994347) (lf 34637904994347)) (node (lf 62127843434573) (lf 138546787434582) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852433461) (lf 7010555462912068419604) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952621706) (lf 16107233392) (lf 1044956066809102428) (lf 981886983952621706)) (node (lf 103916265447589) (lf 12080431156) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133398294605) (lf 675616915288408076) (lf 51133398294605) (lf 51133398294605)) (node (lf 3227927) (lf 7231916392896497319958) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3408207) (lf 8560280126788628873242) (lf 188423)) (node (lf 123156108132496) (lf 123151745450012) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015844126878) (lf 113263388508236) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076771388835266596) (lf 5534689832924518449166) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1171471) (lf 3449251) (lf 7010609514903689986084) (lf 1171471)) (node (lf 3154468875) (lf 8855364983772758523934) (lf 3154468875) (lf 3154468875)) (node (lf 13893198019) (lf 9298140910026889052236) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 882783598598979598) (lf 16980484269) (lf 16980484269))) (node (node (lf 84022336846697872777953286) (lf 1135001673023848492) (lf 855785090578890808) (lf 84022336846697872777953286)) (node (lf 131404458762415) (lf 11677384750) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133264076821) (lf 1080989263351119972) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980476124) (lf 8560136008302017871892) (lf 16980476124) (lf 16980476124))) (node (node (lf 51129505521677) (lf 981897977390645326) (lf 51129505521677) (lf 51129505521677)) (node (lf 11437260579116744491030) (lf 8265123228703135580212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709890977997) (lf 7010483400919983849484) (lf 123709890977997) (lf 123709890977997)) (node (lf 3211553) (lf 846759199626461206) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3359063) (lf 7010555469509138186272) (lf 598057)) (node (lf 125905424130211) (lf 125352782102556) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926681115943860034904068) (lf 131955220676686) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282128667113555558440) (lf 6936651389728249266190) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 828753596270444582) (lf 7600842263877932630150)) (node (lf 33538393350181) (lf 8855419026968287068190) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 113258154082382) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040714415) (lf 675621314274443284) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 1089590) (lf 972880879511273532) (lf 5972893717)) (node (lf 11215841098488869093392) (lf 131953073193006) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12617996332616565440534) (lf 5460875833932270125068) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3162371) (lf 972858889681436692) (lf 3162371) (lf 3162371))) (node (node (lf 34636831121431) (lf 783713199668314140) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 15033172022) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 7010510422517748121612) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522861) (lf 1044917583902130198) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 792718203121172506) (lf 286739)) (node (lf 88521357615247) (lf 138546787041308) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 138546921832502) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338137) (lf 7010609501709550452748) (lf 6510338137) (lf 6510338137))) (node (node (lf 1812045835) (lf 3375461) (lf 7969849211738563002400) (lf 1812045835)) (node (lf 92370185240710) (lf 810734802801426462) (lf 92370185240710) (lf 92370185240710)) (node (lf 1646665) (lf 14630568026) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7969714093854136991758) (lf 614443) (lf 614443))) (node (node (lf 792721505079378060) (lf 9060401180) (lf 846773492338098224) (lf 792721505079378060)) (node (lf 130304812916909) (lf 102266124582956) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 1135030259721961556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958563) (lf 720657310548230164) (lf 958563) (lf 958563))) (node (node (lf 50031738740763) (lf 15033475168) (lf 972885277960503364) (lf 50031738740763)) (node (lf 3557187603) (lf 1008905279020384308) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 7969660049559096819724) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162383) (lf 8560009908611962896406) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3260741) (lf 855768597904474138) (lf 1597587)) (node (lf 18144022470681) (lf 112155823800348) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576082975) (lf 927843786276061242) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101296856) (lf 891789697402585100) (lf 15101296856) (lf 15101296856))) (node (node (lf 42333143965709) (lf 3506539) (lf 6494001601647080685604) (lf 42333143965709)) (node (lf 15637749927) (lf 125354929586206) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 138554572243056) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 7010609502809062080526) (lf 7315693613) (lf 7315693613))) (node (node (lf 83418980732527781374738436) (lf 86870479323166) (lf 96763332132912) (lf 83418980732527781374738436)) (node (lf 25841409253391) (lf 981879282807242796) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 9298167939321234718810) (lf 62127843434513) (lf 62127843434513)) (node (lf 15638143161) (lf 792714904586289172) (lf 15638143161) (lf 15638143161))) (node (node (lf 33537319477275) (lf 16912539772) (lf 33537319477275) (lf 33537319477275)) (node (lf 846777897163456660) (lf 8855355988668131672116) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 51133398229021) (lf 5903651734897633214476) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162395) (lf 8560081966206000955414) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3178833) (lf 7305649331493499338784) (lf 1237127)) (node (lf 11208532131) (lf 8456405020) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 123158993305676) (lf 4765294659) (lf 4765294659)) (node (lf 129757943210180) (lf 6789068429939049660430) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 43433863667727) (lf 3391869) (lf 8117423166527531106340) (lf 43433863667727)) (node (lf 11611234467) (lf 981871586225848350) (lf 11611234467) (lf 11611234467)) (node (lf 14698504331) (lf 8855464088253328293964) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 78071634460686) (lf 7584211047) (lf 7584211047))) (node (node (lf 711652314142883974) (lf 1008901983103090734) (lf 7231979464182001549372) (lf 711652314142883974)) (node (lf 105015105872015) (lf 1135002771930923054) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 1135039055949430896) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104060407996) (lf 8117423157731438084116) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 51131384569877) (lf 113258758389838) (lf 51131384569877) (lf 51131384569877)) (node (lf 11511025036863824265240) (lf 1026919679543509044) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123160135155916) (lf 8117288045344570212364) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195173) (lf 855766398881218582) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3490135) (lf 792721501656055840) (lf 1253511)) (node (lf 99517413531813) (lf 131949851967516) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 14630469716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 8117243010447808053262) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 3342721) (lf 7231979452087373643814) (lf 1140973581)) (node (lf 59926403915789) (lf 9298185920734395400222) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 981897976920883278) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856716849) (lf 6936669407425293664276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893333) (lf 1026922976333217797) (lf 8117540273311982485564) (lf 10268893333)) (node (lf 97318524526761) (lf 918829989951537198) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210438565960) (lf 6789041407241773760524) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3449251) (lf 6789095455934860443670) (lf 3449251) (lf 3449251))) (node (node (lf 52231030448159) (lf 86867190202396) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399583387) (lf 16912449590) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 747674510265991180) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 6936696432321592819738) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 828747000140202010) (lf 1138821)) (node (lf 105014166282383) (lf 13690830876) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 12482953274) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338081) (lf 8117414146134136815628) (lf 6510338081) (lf 6510338081))) (node (node (lf 2885902347) (lf 3506533) (lf 8117450185926272122912) (lf 2885902347)) (node (lf 2751782949) (lf 1134993975837900830) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 125359358771296) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 7010510423617259749390) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 131948911755271) (lf 8560136023695180660784) (lf 1812127763)) (node (lf 130304812884109) (lf 113261241024556) (lf 130304812884109) (lf 130304812884109)) (node (lf 130855776895174) (lf 138546921832532) (lf 130855776895174) (lf 130855776895174)) (node (lf 811059) (lf 6936714443421567451156) (lf 811059) (lf 811059))) (node (node (lf 102815008776331) (lf 15301640199) (lf 972886377472131142) (lf 102815008776331)) (node (lf 33538930286629) (lf 837768495193604148) (lf 33538930286629) (lf 33538930286629)) (node (lf 120960977551514) (lf 5903633720499123699724) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326223) (lf 738672808569372694) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3260743) (lf 891797394923503642) (lf 172037)) (node (lf 87046200935750735069642768) (lf 112158642372636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823216672815) (lf 981886979388653626) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709823844512) (lf 972854491232206860) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 6936768495413189017636) (lf 81000834017446539126980612)) (node (lf 12416589993) (lf 10604232734) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 927853681880711244) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 846754801579950094) (lf 16175177957) (lf 16175177957))) (node (node (lf 83572884127876) (lf 11543085063) (lf 8560280138883256778800) (lf 83572884127876)) (node (lf 91277957943850287122169870) (lf 981879285223211052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 101553901350691461298454544) (lf 119855223980122) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007707) (lf 828743700665794580) (lf 1007707) (lf 1007707))) (node (node (lf 51129237069845) (lf 1106046) (lf 51129237069845) (lf 51129237069845)) (node (lf 103366241058964) (lf 981883680853753908) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332555767837) (lf 7010456379322219577356) (lf 53332555767837) (lf 53332555767837)) (node (lf 3473693) (lf 8117396137233185439766) (lf 3473693) (lf 3473693)))) (node (node (node (lf 139271) (lf 3293521) (lf 8560027928508030550048) (lf 139271)) (node (lf 1351717) (lf 138546787303452) (lf 1351717) (lf 1351717)) (node (lf 111063963566275) (lf 138552156323916) (lf 111063963566275) (lf 111063963566275)) (node (lf 13208364209916567371846) (lf 7969660050658608447502) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 81605370723245044590043142) (lf 3506557) (lf 990882084283973668) (lf 81605370723245044590043142)) (node (lf 12550791339) (lf 981871586225864734) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 113255469711438) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 5903633724897170210836) (lf 8523735143) (lf 8523735143))) (node (node (lf 86871553228934) (lf 12080021509) (lf 855787289602146364) (lf 86871553228934)) (node (lf 8781505959783715651750) (lf 112161863598126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400518164) (lf 846758100450377748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523849841) (lf 882786897133862932) (lf 8523849841) (lf 8523849841))) (node (node (lf 85837127663780156267462668) (lf 123154362794070) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1405154423310975000) (lf 12482723894) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 138553499295948) (lf 6493992581253686394892) (lf 138553499295948) (lf 138553499295948)) (node (lf 3227943) (lf 891795195900248086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253509) (lf 3277145) (lf 8117396142730743578656) (lf 1253509)) (node (lf 8412490009117514285188) (lf 774706002963824670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 16107044948) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 6125012664882062114830) (lf 16175145129) (lf 16175145129))) (node (node (lf 2214731789) (lf 98959536390149) (lf 855775194974240806) (lf 2214731789)) (node (lf 90673421238057828838834188) (lf 1080950780444147742) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062962225558880396) (lf 1026933973194670158) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584161841) (lf 8117261028144852451348) (lf 7584161841) (lf 7584161841))) (node (node (lf 10805780629) (lf 13690830855) (lf 882809986878046270) (lf 10805780629)) (node (lf 132503030849681) (lf 1135002771931185198) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691792317210438467608) (lf 8117206980551277395980) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3383707) (lf 8117261029244364079126) (lf 3383707) (lf 3383707))) (node (node (lf 34636696870927) (lf 11543085084) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295844155546) (lf 112158642372662) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364451359) (lf 792710505600253964) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 8117288053041151606810) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 738675007592628250) (lf 548869)) (node (lf 52231030431767) (lf 98961684070428) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064504349) (lf 138546787303478) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 6936804511016068513804) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1646737) (lf 3473755) (lf 7969840204539308245024) (lf 1646737)) (node (lf 56628003282983) (lf 95668115193886) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217785703672605851654) (lf 15301640278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 8117261024846317568014) (lf 892971) (lf 892971))) (node (node (lf 5436219409) (lf 1089564) (lf 6936804530807277813808) (lf 5436219409)) (node (lf 103915460059301) (lf 783720901618548780) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 131948912230484) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856689) (lf 6789122476433113088020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139161) (lf 1089620) (lf 104459913527358) (lf 14564139161)) (node (lf 8855234388183685070992) (lf 1008901982499110958) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 6789122477532624715798) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204359) (lf 3162431) (lf 846761398649716762) (lf 1204359)) (node (lf 7010483411371519295630) (lf 15033171996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138551150198964) (lf 131953878499386) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321697) (lf 8117423153333391573004) (lf 6510321697) (lf 6510321697))) (node (node (lf 10403045515) (lf 3506535) (lf 990879885126402080) (lf 10403045515)) (node (lf 3825541157) (lf 837756400565698590) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 15301656676) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 792711605111881742) (lf 1941613) (lf 1941613))) (node (node (lf 84672462880915) (lf 10603446279) (lf 855780692532379696) (lf 84672462880915)) (node (lf 8707709974640019669132) (lf 125355869110316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071970524325265550) (lf 1080987063388209238) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566517) (lf 7010510426915794632724) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402512576650) (lf 16107044869) (lf 1044956066809086032) (lf 837756402512576650)) (node (lf 93091568025198314593337364) (lf 119858847760436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332555817037) (lf 7010438364923710062604) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326229) (lf 747680007824130070) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3490125) (lf 8117540254620284813338) (lf 1351813)) (node (lf 88521290481808) (lf 113258154016796) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015911243935) (lf 1026922978078392378) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 972854491634925580) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918813498284261508) (lf 3506547) (lf 7010591500505180471332) (lf 918813498284261508)) (node (lf 3959791659) (lf 927828390428917790) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 1008918473160179788) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 855762000834707470) (lf 15906676941) (lf 15906676941))) (node (node (lf 47830836387863) (lf 1008900883457245228) (lf 8117414170323392626744) (lf 47830836387863)) (node (lf 105015240155303) (lf 98967723868206) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933395) (lf 1135030259856408672) (lf 5704933395) (lf 5704933395)) (node (lf 8389369917) (lf 7969840197942238478356) (lf 8389369917) (lf 8389369917))) (node (node (lf 33537319477269) (lf 1080976068271767559) (lf 33537319477269) (lf 33537319477269)) (node (lf 30239992635415) (lf 1008905279020646452) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995575837) (lf 6493974566855176880140) (lf 51132995575837) (lf 51132995575837)) (node (lf 3490079) (lf 846759198686937110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 335889) (lf 3473749) (lf 747685505382268960) (lf 335889)) (node (lf 88255274378863047984037892) (lf 119855223881756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926090784102505085681668) (lf 123159127523406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 6124994650483552600078) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113811198828687) (lf 3441023) (lf 792724800190939174) (lf 113811198828687)) (node (lf 26941055131661) (lf 86869875015710) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 1008919572671807566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449731119) (lf 7010438369321756573716) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 1026919680013271092) (lf 891816085681651772) (lf 5972893719)) (node (lf 1450033) (lf 123156980039726) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 104460249186366) (lf 52232641372183) (lf 52232641372183)) (node (lf 211114689265760) (lf 81370169344020) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 34636831121435) (lf 1026943869269082208) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576115755) (lf 688182) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690001999) (lf 8117306059743079727116) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440941) (lf 972859989193064470) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 7010555466210603302938) (lf 155659)) (node (lf 86441664369572614550798350) (lf 442396) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570860061) (lf 123153758814262) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 7969822179145682452492) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7379454317793767374980) (lf 3342687) (lf 7231979448788838760480) (lf 7379454317793767374980)) (node (lf 88859811120685952419553286) (lf 98966650126366) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 109964519030918) (lf 1032278) (lf 109964519030918) (lf 109964519030918)) (node (lf 909355) (lf 6936696425724523053070) (lf 909355) (lf 909355))) (node (node (lf 10805715085) (lf 113258757996572) (lf 7010609521500759752752) (lf 10805715085)) (node (lf 97318390243469) (lf 11543167020) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 1026940568519524436) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507124990128) (lf 720657309608706068) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50029859676187) (lf 14630469637) (lf 891820483728162884) (lf 50029859676187)) (node (lf 3691421747) (lf 1135002772065714222) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961242) (lf 7010429357724455305228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260685) (lf 7969714098252183502870) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3547567) (lf 855768596964950042) (lf 1335435)) (node (lf 855771900802154638) (lf 16912449564) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148527) (lf 918836587021303866) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 7969876222341210996748) (lf 6510223393) (lf 6510223393))) (node (node (lf 13624369291) (lf 3391851) (lf 972865486751203360) (lf 13624369291)) (node (lf 11342766245) (lf 10603905054) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 16107044966) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 6936804512115580141582) (lf 7584194605) (lf 7584194605))) (node (node (lf 46731190542357) (lf 86870479126558) (lf 882802290296651824) (lf 46731190542357)) (node (lf 34637904994343) (lf 11543756844) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523155985) (lf 131949851967574) (lf 44535523155985) (lf 44535523155985)) (node (lf 1908953) (lf 7231916391796985692180) (lf 1908953) (lf 1908953))) (node (node (lf 981886983751221386) (lf 16912449541) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916265447573) (lf 131953475846196) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605909) (lf 7969669056758351577100) (lf 68725718605909) (lf 68725718605909)) (node (lf 3277079) (lf 792716003158392854) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3440975) (lf 1044919782925385754) (lf 319495)) (node (lf 123156108083344) (lf 6845792284) (lf 123156108083344) (lf 123156108083344)) (node (lf 12819218590) (lf 13690896460) (lf 12819218590) (lf 12819218590)) (node (lf 130307766132933) (lf 5682263785514463297550) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 43432789811215) (lf 3187075) (lf 846766895268331556) (lf 43432789811215)) (node (lf 3959775267) (lf 9298086841542593069086) (lf 3959775267) (lf 3959775267)) (node (lf 14698537163) (lf 981896877409255500) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 8117459183229922230286) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 1135001672419213319) (lf 101161378644024) (lf 84023517438318590189256710)) (node (lf 131403519221903) (lf 918829986595913774) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 1135032458879664228) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980476092) (lf 7231979442191768993812) (lf 16980476092) (lf 16980476092))) (node (node (lf 51131384602653) (lf 1008919575154917454) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515577) (lf 8855419039062914973748) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 7305631306099873546252) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244321) (lf 855766397941694486) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3408215) (lf 792721500716531744) (lf 79791760605869320014184452)) (node (lf 99517413499043) (lf 131948912361500) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840311491) (lf 138552290541646) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282160193960348811304) (lf 7010438366023221690382) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600842271574581174406) (lf 3178881) (lf 7010609516003201613862) (lf 7600842271574581174406)) (node (lf 26941055082509) (lf 9298140884738121613342) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 8265123242996786741326) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 5903651739295679725588) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 12482723845) (lf 990895278289190972) (lf 3825475609)) (node (lf 91882494582086001678942224) (lf 138550143057966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 5534662810227242549260) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 990873288190951444) (lf 3227907) (lf 3227907))) (node (node (lf 52229017165847) (lf 86865042718748) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178115550791936065562) (lf 15301640246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332689936415) (lf 7231871351402665394188) (lf 53332689936415) (lf 53332689936415)) (node (lf 3408175) (lf 6051252716781923729434) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3326265) (lf 8560081968405024210970) (lf 548883)) (node (lf 105014166282395) (lf 8456159260) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 112162668904506) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690018337) (lf 7231970430594467725324) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 2885787659) (lf 3391845) (lf 8117423164328507850784) (lf 2885787659)) (node (lf 95668787273862) (lf 10603642910) (lf 95668787273862) (lf 95668787273862)) (node (lf 4899528773) (lf 131956025983066) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 8117288046444081840142) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1204243) (lf 123154228576284) (lf 7969840213335401267248) (lf 1204243)) (node (lf 130304007577741) (lf 8855274919476792344620) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1080989262411497556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958547) (lf 8560009907512451268628) (lf 958547) (lf 958547))) (node (node (lf 85231410240267290920763402) (lf 15033491552) (lf 990899676470018116) (lf 85231410240267290920763402)) (node (lf 3959873587) (lf 98964502659124) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 8117234002149041668108) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 6125057705276382412822) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8117450182627737239578) (lf 1597603)) (node (lf 18144022470673) (lf 981896874993221660) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705583) (lf 981886979388637242) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709823844512) (lf 7969885229540465754124) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 42334217805837) (lf 3539307) (lf 6936723459416915230756) (lf 42334217805837)) (node (lf 11879653541) (lf 10604036126) (lf 11879653541) (lf 11879653541)) (node (lf 1044953874296258756) (lf 16107159664) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8389501005) (lf 846754800640425998) (lf 8389501005) (lf 8389501005))) (node (node (lf 83418980840614172431630340) (lf 810742499852582956) (lf 8117540266714912718896) (lf 83418980840614172431630340)) (node (lf 34637770743823) (lf 981879282807259180) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 1008926171754922074) (lf 62127843418185) (lf 62127843418185)) (node (lf 15571026104) (lf 8560081965106489327636) (lf 15571026104) (lf 15571026104))) (node (node (lf 51129505521691) (lf 1032197) (lf 51129505521691) (lf 51129505521691)) (node (lf 103366442524836) (lf 918833288486420532) (lf 103366442524836) (lf 103366442524836)) (node (lf 68725718605853) (lf 6493947545257412608012) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277083) (lf 6936804516513626652694) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3211601) (lf 7969732118148251156512) (lf 1368199)) (node (lf 11476967587) (lf 119852807929884) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 125358016593996) (lf 13356277955) (lf 13356277955)) (node (lf 129757943210148) (lf 6936642382528994508814) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 81604190059559036492267526) (lf 3416479) (lf 855774095462613028) (lf 81604190059559036492267526)) (node (lf 12550774955) (lf 1080950779504394270) (lf 12550774955) (lf 12550774955)) (node (lf 8043708269824413548682) (lf 1026932873683042380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523751535) (lf 972855591146553358) (lf 8523751535) (lf 8523751535))) (node (node (lf 711652314142883974) (lf 1135002772669693998) (lf 855787288662622268) (lf 711652314142883974)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 666609717308719116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523735103) (lf 855765299369590804) (lf 8523735103) (lf 8523735103))) (node (node (lf 51131384569869) (lf 123154228576340) (lf 51131384569869) (lf 51131384569869)) (node (lf 1405154423445291032) (lf 98964503052340) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 138553499295962) (lf 720652912501719052) (lf 138553499295962) (lf 138553499295962)) (node (lf 3227941) (lf 8117450180428713984022) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384583) (lf 3178841) (lf 8560081971703559094304) (lf 1384583)) (node (lf 125905692598437) (lf 138546921832476) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026930679425286276) (lf 15033172052) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 675618015739559950) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731791) (lf 1105925) (lf 855775194034716710) (lf 2214731791)) (node (lf 90671650296583557193433100) (lf 1026907584915603486) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 8855446074954330406990) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722695761) (lf 7010456383720266088468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805780631) (lf 1080966172666970117) (lf 972880879913992252) (lf 10805780631)) (node (lf 97318524526737) (lf 927837189206294574) (lf 97318524526737) (lf 97318524526737)) (node (lf 103971162662587912732344344) (lf 7010402336126691033100) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3482023) (lf 6936669408524805292054) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 981871586225405980) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911211163) (lf 1032246) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938719) (lf 6936768482219049484300) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211569) (lf 7010483408616565243930) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7010609509406131847194) (lf 1204357)) (node (lf 87421577519247) (lf 13825064988) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 119859250413626) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800657) (lf 846753702068322316) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9597722763) (lf 3359079) (lf 882793494203629600) (lf 9597722763)) (node (lf 3288670247) (lf 86869874753566) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 15033221216) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 8117315068041846112270) (lf 1958091) (lf 1958091))) (node (node (lf 5570224147) (lf 8455946247) (lf 7231979457584931782704) (lf 5570224147)) (node (lf 6936768500368374268044) (lf 11543412780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813011087502) (lf 1008926169741606998) (lf 113813011087502) (lf 113813011087502)) (node (lf 679987) (lf 7010501419716539875348) (lf 679987) (lf 679987))) (node (node (lf 120407194820747) (lf 835589) (lf 990900775981645894) (lf 120407194820747)) (node (lf 33538930286613) (lf 112162266251316) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960977551514) (lf 6124994649384040972300) (lf 120960977551514) (lf 120960977551514)) (node (lf 3178773) (lf 6936723451720333836310) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3342663) (lf 972862187813601306) (lf 303109)) (node (lf 10625756950164884619280) (lf 113255335444508) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216672799) (lf 1080966172667199546) (lf 69823216672799) (lf 69823216672799)) (node (lf 827491) (lf 990868890010124300) (lf 827491) (lf 827491))) (node (node (lf 81000834017453136398098436) (lf 3359091) (lf 7010555471708161441828) (lf 81000834017453136398098436)) (node (lf 15637815465) (lf 918821191039942686) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 981896874993287244) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 7305766415188206534670) (lf 16980517101) (lf 16980517101))) (node (node (lf 810731505810817156) (lf 918828890909671468) (lf 1044931877553291312) (lf 810731505810817156)) (node (lf 91277957943850287122137102) (lf 1008900882987483180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 101553901350691461164236816) (lf 1080983765792981082) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1007675) (lf 8117396136133673811988) (lf 1007675) (lf 1007675))) (node (node (lf 33537051025421) (lf 112159112200268) (lf 33537051025421) (lf 33537051025421)) (node (lf 31339772796951) (lf 1026919677798547508) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057741) (lf 693631313797922828) (lf 68725987057741) (lf 68725987057741)) (node (lf 3490077) (lf 828744801116946454) (lf 3490077) (lf 3490077)))) (node (node (node (lf 204807) (lf 3342673) (lf 6789149504627947126816) (lf 204807)) (node (lf 29140078338083) (lf 8456421404) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 13691240524) (lf 1613893) (lf 1613893)) (node (lf 13208364209916567371814) (lf 8117234003248553295886) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 96217938927759) (lf 3539325) (lf 6936768496512700645414) (lf 96217938927759)) (node (lf 11745452171) (lf 1008893184392740894) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140365) (lf 981897974504915022) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449927759) (lf 6124994653782087483412) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 12080685108) (lf 8560145037491505184828) (lf 1253401)) (node (lf 8781442908838841073806) (lf 113261375242286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775721031) (lf 846773493613166640) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523849825) (lf 8117459186528457113620) (lf 8523849825) (lf 8523849825))) (node (node (lf 85837127663781805736230924) (lf 138547525812310) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12416622761) (lf 1008908577555300406) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 6789140486433576091660) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 990874387568263190) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384581) (lf 3342681) (lf 828750298675085344) (lf 1384581)) (node (lf 8412526037914533249156) (lf 774706003098042398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 16912449620) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992018976014504) (lf 6493947546356924235790) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288473613) (lf 98964972404764) (lf 990883183661285414) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 1134993975972691998) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472097464460) (lf 113258154213454) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454063665) (lf 693635712783958036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393365) (lf 13825064965) (lf 891817185193279550) (lf 12416393365)) (node (lf 132503030833321) (lf 95665968037934) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691792317210304249880) (lf 639588119208902668) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178761) (lf 693636812295585814) (lf 3178761) (lf 3178761))) (node (node (lf 52228882915343) (lf 94566456066076) (lf 52228882915343) (lf 52228882915343)) (node (lf 103366643761306) (lf 113255335444534) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364418639) (lf 7969786150348663422988) (lf 69825364418639) (lf 69825364418639)) (node (lf 3424565) (lf 720660609083113498) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3473719) (lf 7010510430214329516058) (lf 90119)) (node (lf 52231030431759) (lf 1026919677798285340) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860085) (lf 8456421430) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424395685918) (lf 7231952416195958210572) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1384601) (lf 3490139) (lf 8117414157129253093408) (lf 1384601)) (node (lf 56628003266595) (lf 7527055295275178770462) (lf 56628003266595) (lf 56628003266595)) (node (lf 98531217821735768226848774) (lf 835670) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 693632414249074702) (lf 909411) (lf 909411))) (node (node (lf 9731956877) (lf 229383) (lf 7010591507102250238000) (lf 9731956877)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 138546787303508) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507124990184) (lf 6936696429023057936404) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7969822190145161576596) (lf 1106004) (lf 972881979425620030) (lf 7969822190145161576596)) (node (lf 1080961229026328720) (lf 1080959575597563950) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52233044189211) (lf 6493920523659648335884) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326217) (lf 6936696430122569564182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335431) (lf 3277119) (lf 8560136011600552755226) (lf 1335431)) (node (lf 720663361889681550) (lf 15301640220) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138551150198956) (lf 138550948364346) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288977) (lf 855760901323079692) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476787339) (lf 3309929) (lf 87967239110688) (lf 11476787339)) (node (lf 7046766629) (lf 112160789856286) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 131956697071716) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 7969786151448175050766) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 10604306462) (lf 882802289357127728) (lf 1220629)) (node (lf 8707709976289488437388) (lf 11543560236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523156041) (lf 123153758814294) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852564565) (lf 8117315071340380995604) (lf 7852564565) (lf 7852564565))) (node (node (lf 981871590588432522) (lf 16107217008) (lf 127550328914000) (lf 981871590588432522)) (node (lf 93091568025196665124454420) (lf 123157382692916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725987057755) (lf 7231799293808627335180) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162391) (lf 6936768487716607623190) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3539277) (lf 972862188216320026) (lf 1613957)) (node (lf 1008894837821472912) (lf 5772050460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12819316910) (lf 1080966173606936634) (lf 12819316910) (lf 12819316910)) (node (lf 107598678076773038304280644) (lf 8560262104693537964044) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 918828891447050372) (lf 3539315) (lf 828752496758816804) (lf 918828891447050372)) (node (lf 3154468899) (lf 8043708244528061857822) (lf 3154468899) (lf 3154468899)) (node (lf 14698520779) (lf 8265123241897275113548) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 7305793436785970806798) (lf 15906676909) (lf 15906676909))) (node (node (lf 47830836371475) (lf 1026915281966759980) (lf 846777891324133432) (lf 47830836371475)) (node (lf 97318524477583) (lf 810743598894448686) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1135032458745266276) (lf 6107619411) (lf 6107619411)) (node (lf 114852565098911132447113276) (lf 8117414150532183326740) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129505521685) (lf 112159246762060) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638307581975) (lf 1135006070466068532) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718556701) (lf 6789122472035066576908) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522847) (lf 7969840199041750106134) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598033) (lf 3490133) (lf 8560036935707285307424) (lf 598033)) (node (lf 88255274414891845003001860) (lf 1135030259721961500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 125358150811726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 6493929531958414721038) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 6420178585566483398790) (lf 3473791) (lf 6936804525309719674918) (lf 6420178585566483398790)) (node (lf 33538124898341) (lf 8265123216608507674654) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344827939107644646129676) (lf 1080977167783477326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 675621313334919188) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214797333) (lf 98964502642693) (lf 7969885255928744820796) (lf 2214797333)) (node (lf 62125695688749) (lf 125356003328046) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617996333166656897094) (lf 6644547664) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 211114689167456) (lf 1044916484390387732) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 52229017165851) (lf 1080989262411497479) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 704566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 738667311011233804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 990874387702579222) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 792718202181648410) (lf 286731)) (node (lf 86441664369572614550765582) (lf 5637586972) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 33538661785629) (lf 125352782102582) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338141) (lf 8117396131735627300876) (lf 6510338141) (lf 6510338141))) (node (node (lf 1138699) (lf 3440993) (lf 7305766425083811184672) (lf 1138699)) (node (lf 783718705347707014) (lf 8043591150937750011934) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 113263121064070) (lf 123159932829786) (lf 113263121064070) (lf 113263121064070)) (node (lf 811083) (lf 7010483402019495477262) (lf 811083) (lf 811083))) (node (node (lf 11879456909) (lf 8926167068) (lf 7231970450385677025328) (lf 11879456909)) (node (lf 130304007577765) (lf 981879282806997036) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 1135026961187029076) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507124957360) (lf 7969714097152671875092) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 50029725442067) (lf 14630821978) (lf 891820484667686980) (lf 50029725442067)) (node (lf 3959857203) (lf 12080037940) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357895706) (lf 7305577262904345001996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293453) (lf 8117288050842128351254) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3178821) (lf 7969849208440028119066) (lf 1597579)) (node (lf 855771350710796430) (lf 1032220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148511) (lf 8043708259921224646714) (lf 34638576148511) (lf 34638576148511)) (node (lf 106389051217826615441096736) (lf 8117450174931155845132) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 1155085) (lf 3441003) (lf 990879885260718112) (lf 1155085)) (node (lf 11879653543) (lf 119857371365406) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 16912449638) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 7010591488410552565774) (lf 8389501029) (lf 8389501029))) (node (node (lf 46732801187861) (lf 1134993976576671774) (lf 972874282441506864) (lf 46732801187861)) (node (lf 26941189316623) (lf 9298086849239174463532) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 138546921832534) (lf 62127843434569) (lf 62127843434569)) (node (lf 1908921) (lf 792714903646765076) (lf 1908921) (lf 1908921))) (node (node (lf 18143888236565) (lf 16912523388) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973625493) (lf 138550545711156) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398294557) (lf 8117243009348296425484) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293463) (lf 8117360108436166410262) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3457359) (lf 6125057710773940551712) (lf 581639)) (node (lf 2617548835) (lf 131948912214044) (lf 2617548835) (lf 2617548835)) (node (lf 105015844126878) (lf 13690912844) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307766132901) (lf 5903624714399380570126) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 43433863553039) (lf 3219847) (lf 7969840206738331500580) (lf 43433863553039)) (node (lf 3959775243) (lf 927828393113272350) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 9298167931624653324364) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007367613317292) (lf 891790797853736974) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517546404981246148614) (lf 11677319173) (lf 972878680890736696) (lf 84023517546404981246148614)) (node (lf 96218744414351) (lf 927837185984872494) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610133) (lf 131949851967590) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980345020) (lf 855765298430066708) (lf 16980345020) (lf 16980345020))) (node (node (lf 33537050976269) (lf 1008919575289135182) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772813353) (lf 981883683269722164) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766861) (lf 720652911562194956) (lf 139103053766861) (lf 139103053766861)) (node (lf 3277089) (lf 7969849206241004863510) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1106053) (lf 3424599) (lf 7969786161343779700768) (lf 1106053)) (node (lf 125905692565667) (lf 8456552476) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 13825458254) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282160193960214593576) (lf 675618014800035854) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7600842271574514024582) (lf 3244417) (lf 846767994779959334) (lf 7600842271574514024582)) (node (lf 33538393350157) (lf 981871588641816606) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793849485) (lf 8855419053356566134862) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856913489) (lf 6493947549655459119124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972959257) (lf 12483338298) (lf 103360401899580) (lf 5972959257)) (node (lf 11216124826914795094032) (lf 11677974574) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 5903651740395191353366) (lf 3260675) (lf 3260675))) (node (node (lf 34636831121423) (lf 837756396002066460) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 835638) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701855) (lf 7969741114352389636108) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457327) (lf 6493974574551758274586) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 828746999200677914) (lf 548899)) (node (lf 88521357582479) (lf 12482723868) (lf 88521357582479) (lf 88521357582479)) (node (lf 11658617006051033448476) (lf 113262180548666) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510338129) (lf 846753701128798220) (lf 6510338129) (lf 6510338129))) (node (node (lf 5033271307) (lf 3424613) (lf 855771896439357472) (lf 5033271307)) (node (lf 95668720124038) (lf 918821190502891550) (lf 95668720124038) (lf 95668720124038)) (node (lf 5436416071) (lf 138553095848026) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 720654012013346830) (lf 1958125) (lf 1958125))) (node (node (lf 1543675923) (lf 125353251864604) (lf 8117414165925346115632) (lf 1543675923)) (node (lf 103915460010125) (lf 837764097147093036) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 8456552532) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 6125057704176870785044) (lf 958515) (lf 958515))) (node (node (lf 102815008776339) (lf 15301640197) (lf 990900775847329862) (lf 102815008776339)) (node (lf 1482805) (lf 102266661453876) (lf 1482805) (lf 1482805)) (node (lf 14765744330) (lf 666609716973174796) (lf 14765744330) (lf 14765744330)) (node (lf 3244303) (lf 7305649325995941199894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 882790195668746266) (lf 7158066364012550996100)) (node (lf 53328528793629) (lf 1080976068271767580) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 1080966172667183162) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101296800) (lf 8117459182130410602508) (lf 15101296800) (lf 15101296800))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 7010510435711887654948) (lf 80999653353768227677749252)) (node (lf 12416524453) (lf 131951999451166) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 16912466044) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 7969840194643703595022) (lf 8389500973) (lf 8389500973))) (node (node (lf 99516071190675) (lf 11543085061) (lf 972874282844225584) (lf 99516071190675)) (node (lf 34637770711055) (lf 1008900880974135340) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 1026940570264436826) (lf 62128917192781) (lf 62128917192781)) (node (lf 1024123) (lf 6936804515414115024916) (lf 1024123) (lf 1024123))) (node (node (lf 15944730714125) (lf 1089662) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366442524820) (lf 927840487741177908) (lf 103366442524820) (lf 103366442524820)) (node (lf 53332555767885) (lf 6789095450437302304780) (lf 53332555767885) (lf 53332555767885)) (node (lf 3375389) (lf 828744800177422358) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3244369) (lf 8117306070738196004896) (lf 1630343)) (node (lf 11476983971) (lf 123151745466396) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 13691043916) (lf 13624713411) (lf 13624713411)) (node (lf 129757741613220) (lf 7010429358823966933006) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 81605370651179753903570950) (lf 3441021) (lf 8117450188125295378468) (lf 81605370651179753903570950)) (node (lf 11611234443) (lf 1134993975838146590) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1080976069211586636) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 990869989656068110) (lf 7584211023) (lf 7584211023))) (node (node (lf 83573018345606) (lf 95665967710213) (lf 7969849227131725791292) (lf 83573018345606)) (node (lf 131404458745999) (lf 8264979110216524578862) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 792710506875322380) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523604031) (lf 8560145015501272629268) (lf 8523604031) (lf 8523604031))) (node (node (lf 85837127663781805736280084) (lf 125353251864660) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511025036863824265240) (lf 1080962875072053300) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1135030266232520908) (lf 8560009903114404757516) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260709) (lf 882787996645490710) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3211609) (lf 7010591498306157215776) (lf 1646727)) (node (lf 125906229502117) (lf 6641602572536254922782) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 15301640276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241449) (lf 8559964868217642598414) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 86863432089607) (lf 7969849215037097885734) (lf 3288473615)) (node (lf 90673421238059478307651620) (lf 1134993975838294046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464516) (lf 1008919574685155406) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194609) (lf 7231817312605183361044) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416393367) (lf 13690830853) (lf 990895278423507004) (lf 12416393367)) (node (lf 132503030849709) (lf 95665968021550) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691792317210438565912) (lf 639588118269378572) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 86869874556956) (lf 34636696870935) (lf 34636696870935)) (node (lf 104466222637226) (lf 981896874993221686) (lf 104466222637226) (lf 104466222637226)) (node (lf 69825364451407) (lf 7010555458514021908492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 720660608143589402) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 846761397710192666) (lf 1335429)) (node (lf 105014032031895) (lf 688156) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100905971885) (lf 123157785346106) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321753) (lf 7231979437793722482700) (lf 6510321753) (lf 6510321753))) (node (node (lf 10403029131) (lf 3408231) (lf 8117459193125526880288) (lf 10403029131)) (node (lf 3825541159) (lf 102265185058846) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 131956428636256) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 747675609777618958) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 9060728860) (lf 7305766433879904206896) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 11543429164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071970524325265550) (lf 1080983764853276758) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13651140117477859147826) (lf 738671708118220820) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 120409073901723) (lf 1089638) (lf 990910671452045392) (lf 120409073901723)) (node (lf 31339638464533) (lf 113261777895476) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698496154) (lf 6493929530858903093260) (lf 14698496154) (lf 14698496154)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3375437) (lf 990876586591518746) (lf 565253)) (node (lf 10625756950164750401552) (lf 113255469662236) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216607263) (lf 102263037804602) (lf 69823216607263) (lf 69823216607263)) (node (lf 843875) (lf 76972122832908) (lf 843875) (lf 843875))) (node (node (lf 112711552835723) (lf 3391859) (lf 7231916400593078714404) (lf 112711552835723)) (node (lf 15637881001) (lf 8043699237328807100446) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 1008918473160163404) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 855761999895183374) (lf 16175177933) (lf 16175177933))) (node (node (lf 98966046916740) (lf 918828887084204039) (lf 7010609525898806263864) (lf 98966046916740)) (node (lf 91277957943849737030778894) (lf 1080958477025542188) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 1135026961321525338) (lf 5839167571) (lf 5839167571)) (node (lf 2072701) (lf 828743701605318676) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 112159246417996) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638441930791) (lf 1080962874132299828) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332555702301) (lf 8117261023746805940236) (lf 53332555702301) (lf 53332555702301)) (node (lf 3522845) (lf 7010609507207108591638) (lf 3522845) (lf 3522845)))) (node (node (node (lf 335879) (lf 3375445) (lf 7010510433512864399392) (lf 335879)) (node (lf 55528894308389) (lf 1008926169741606940) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150531) (lf 13825114190) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208364209366475784230) (lf 666610816484802574) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 113810124972175) (lf 3359103) (lf 7010555472807673069606) (lf 113810124972175)) (node (lf 12550758563) (lf 1026907583170658334) (lf 12550758563) (lf 12550758563)) (node (lf 51132458639373) (lf 113256543453262) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 6493929535256949604372) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 918833288956182580) (lf 7969876248729490063420) (lf 1677910037)) (node (lf 8781505959783715651726) (lf 11677630510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775720983) (lf 846773495223779376) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523751521) (lf 891794096388620308) (lf 8523751521) (lf 8523751521))) (node (node (lf 1302559) (lf 9060728918) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1080966172666970166) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 6936714439023520940044) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 82469680971798) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646725) (lf 3359067) (lf 8560118000500578123808) (lf 1646725)) (node (lf 8412526040113556504708) (lf 8043555122140730982430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 1032276) (lf 56630687883331) (lf 56630687883331)) (node (lf 909421) (lf 6936669404126758780942) (lf 909421) (lf 909421))) (node (node (lf 5435957261) (lf 9060139036) (lf 91265773994022) (lf 5435957261)) (node (lf 97318390292645) (lf 783720896786710572) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1080977168723214414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 8559982885914686996500) (lf 7583965233) (lf 7583965233))) (node (node (lf 14563877013) (lf 13825515598) (lf 891817186132803646) (lf 14563877013)) (node (lf 132503030833297) (lf 9298140893534214635566) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272265) (lf 5534689831825006821388) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 8559982887014198624278) (lf 3211529) (lf 3211529))) (node (node (lf 52231030431771) (lf 11677319196) (lf 52231030431771) (lf 52231030431771)) (node (lf 104466155389082) (lf 113255469662262) (lf 104466155389082) (lf 104466155389082)) (node (lf 52232641437727) (lf 8117360102938608271372) (lf 52232641437727) (lf 52232641437727)) (node (lf 3506485) (lf 8560009910810986151962) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 8117315074638915878938) (lf 286727)) (node (lf 86440483642843358226989070) (lf 98964502642716) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064438813) (lf 1135026961187029046) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 7305739392490930634764) (lf 1843297) (lf 1843297))) (node (node (lf 1646745) (lf 3539291) (lf 846764697184600096) (lf 1646745)) (node (lf 56628540203047) (lf 9297942726354516951070) (lf 56628540203047) (lf 56628540203047)) (node (lf 927851487757353094) (lf 16107044950) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007727) (lf 6493974567954688507918) (lf 1007727) (lf 1007727))) (node (node (lf 10805715087) (lf 1105948) (lf 8117396151526836600880) (lf 10805715087)) (node (lf 103915460059277) (lf 810742499382820908) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271347279) (lf 8456421460) (lf 61029271347279) (lf 61029271347279)) (node (lf 1085498367919587504) (lf 7010483405318030360596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 1089622) (lf 990896377935134782) (lf 1269787)) (node (lf 1080961229026295952) (lf 95665968169006) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232909840411) (lf 6789068428839538032652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7010483406417541988374) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597575) (lf 3309887) (lf 7231979445490303877146) (lf 1597575)) (node (lf 855771900802187414) (lf 835612) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138551150149804) (lf 12483280954) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332287299617) (lf 8560145011103226118156) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624270987) (lf 3342697) (lf 1044923081460154400) (lf 13624270987)) (node (lf 3825606697) (lf 113260301500446) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 138553766936676) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 8117360104038119899150) (lf 8389533805) (lf 8389533805))) (node (node (lf 29139004465171) (lf 927828393717252126) (lf 7969876242132420296752) (lf 29139004465171)) (node (lf 1433647) (lf 131952938975276) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 125352782102614) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 6936768486617095995412) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983952621714) (lf 16107044871) (lf 990910671586295896) (lf 981886983952621714)) (node (lf 93091568025198314593222676) (lf 125356405981236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332555816989) (lf 7305586270103599759372) (lf 53332555816989) (lf 53332555816989)) (node (lf 3211543) (lf 7010555464011580047382) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3359055) (lf 990876586725834778) (lf 122887)) (node (lf 123156108132504) (lf 119852807913500) (lf 123156108132504) (lf 123156108132504)) (node (lf 12819316894) (lf 1135009369135480890) (lf 12819316894) (lf 12819316894)) (node (lf 107598678076773038304280612) (lf 990868890144440332) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 918828891648401540) (lf 3252619) (lf 8117396144929766834212) (lf 918828891648401540)) (node (lf 3959808043) (lf 8265069173412979130398) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 8855419052257054507084) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 882783597659455502) (lf 16980484301) (lf 16980484301))) (node (node (lf 47832447049751) (lf 1080958476085460999) (lf 7969849224932702535736) (lf 47832447049751)) (node (lf 105015240155279) (lf 837765192095285294) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 125352782119012) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104127525053) (lf 846758100114833428) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537319477261) (lf 113258758062158) (lf 33537319477261) (lf 33537319477261)) (node (lf 11437260579666835947558) (lf 98964502921268) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 68725718491165) (lf 6936696424625011425292) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178785) (lf 8117414151631694954518) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3539285) (lf 6936768493214165762080) (lf 598041)) (node (lf 99517145063587) (lf 123153758814236) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115941660810297348) (lf 13825261646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227497) (lf 6789077437138304417806) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 7010591501604692099110) (lf 7600770206283894702214)) (node (lf 24741897609229) (lf 8412697169198452523038) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114897932) (lf 1135020364117229646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 8117243013746342936596) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410069) (lf 98964502642695) (lf 891816086621175868) (lf 3825410069)) (node (lf 62125695672337) (lf 11677777966) (lf 62125695672337) (lf 62125695672337)) (node (lf 12617996333166656897046) (lf 120952923603036) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 211114554949728) (lf 8117540251321749930004) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 18144022421519) (lf 138547525812326) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 14630469686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001951) (lf 6936723446222775697420) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506477) (lf 8560280124589605617686) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 8117360110635189665818) (lf 548875)) (node (lf 88521357615255) (lf 125351036895260) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 8456552502) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 828739303558807564) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1006739467) (lf 3514795) (lf 855771895499833376) (lf 1006739467)) (node (lf 783718705347707014) (lf 9297969747952281223198) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 113263053914246) (lf 125358956118106) (lf 113263053914246) (lf 113263053914246)) (node (lf 811051) (lf 720654011073822734) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 9060384796) (lf 7305757426680649449520) (lf 11879587985)) (node (lf 103915728511117) (lf 94566456148012) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 119855223881812) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132506990739632) (lf 8117288049742616723476) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 50031738724379) (lf 14630838362) (lf 107758448410692) (lf 50031738724379)) (node (lf 3557187619) (lf 981883680853508148) (lf 3557187619) (lf 3557187619)) (node (lf 104576584816600607743361050) (lf 666609716033650700) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326221) (lf 720658410059857942) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8117423161029972967450) (lf 1335443)) (node (lf 1318945) (lf 927853678659469340) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 8855364999165921312826) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890961569) (lf 882782499087351820) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 24740957921293) (lf 3457387) (lf 1044923081460269088) (lf 24740957921293)) (node (lf 12416524455) (lf 123155906297886) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 1032294) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 828740403070435342) (lf 7315693645) (lf 7315693645))) (node (node (lf 83417800140907063963435012) (lf 86870345105438) (lf 990888681219424304) (lf 83417800140907063963435012)) (node (lf 34637904994319) (lf 927836089694666796) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 8855446081551400173658) (lf 62128917192783) (lf 62128917192783)) (node (lf 1777849) (lf 8117360107336654782484) (lf 1777849) (lf 1777849))) (node (node (lf 18143888236557) (lf 16912449543) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996881045) (lf 12080627764) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718605901) (lf 675616916227932172) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326231) (lf 792716004097916950) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3490127) (lf 7010501426313609642016) (lf 1171591)) (node (lf 2885984291) (lf 138546787287068) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 119860458373196) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 6124985643284297842702) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 25840603750411) (lf 3375485) (lf 846766896207855652) (lf 25840603750411)) (node (lf 11745468587) (lf 86867190644766) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 1008918475173527628) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 990869989521752078) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546408279848181766) (lf 11678031918) (lf 990893079400251448) (lf 84023517546408279848181766)) (node (lf 105015105904783) (lf 1008901980485500974) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132995510293) (lf 138546921832550) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104060407996) (lf 7969849205141493235732) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 51129237020685) (lf 1135020364855738446) (lf 51129237020685) (lf 51129237020685)) (node (lf 31339772813337) (lf 1008905281033994292) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218701) (lf 7969714092754625363980) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326241) (lf 8117423158830949711894) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187975) (lf 3473751) (lf 8117360113933724549152) (lf 1187975)) (node (lf 125906229436579) (lf 1135039055815114780) (lf 125906229436579) (lf 125906229436579)) (node (lf 918844288368394372) (lf 704596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175145189) (lf 7969669057857863204878) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 3309953) (lf 846767995719483430) (lf 1187857)) (node (lf 33538124849165) (lf 1008893186406088734) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 9298140911126400680014) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 6789095454835348815892) (lf 7584210993) (lf 7584210993))) (node (node (lf 5973155865) (lf 918836583665713157) (lf 1044938474622943292) (lf 5973155865)) (node (lf 11216124826914660876304) (lf 8855355985369596788782) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106603545) (lf 6124958620587021942796) (lf 48934106603545) (lf 48934106603545)) (node (lf 3416479) (lf 6493947550754970746902) (lf 3416479) (lf 3416479))) (node (node (lf 52229017165839) (lf 10603446300) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559963) (lf 16107044918) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 8117315066942334484492) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522863) (lf 6789122479731647971354) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8117396139432208695322) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 102263037575196) (lf 105014166282391) (lf 105014166282391)) (node (lf 103916399665325) (lf 12482936890) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332689952801) (lf 7969840193544191967244) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1812062219) (lf 3457381) (lf 8560145022098342395936) (lf 1812062219)) (node (lf 1384489) (lf 1008893184392478750) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 14630764634) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 8560009904213916385294) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 9060532252) (lf 846773493277622320) (lf 1812111379)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405532684431) (lf 131949851967572) (lf 131405532684431) (lf 131405532684431)) (node (lf 811091) (lf 6493992585651732906004) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 15301910628) (lf 108857960038470) (lf 120407194820755)) (node (lf 29140480991253) (lf 8855274923874838855732) (lf 29140480991253) (lf 29140480991253)) (node (lf 14765744282) (lf 8559955859918876213260) (lf 14765744282) (lf 14765744282)) (node (lf 3260687) (lf 8117306065240637866006) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3227975) (lf 8117459189826991996954) (lf 106501)) (node (lf 10625473221738958618640) (lf 1135019264605519900) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638307647519) (lf 102263037788218) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101264032) (lf 891789698342109196) (lf 15101264032) (lf 15101264032))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 7231871364596804927524) (lf 81000833945388945089052676)) (node (lf 15637749925) (lf 138549069316126) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 8043708269816829296716) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 8117414147233648443406) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 11543814188) (lf 990888681353740336) (lf 810731505810817156)) (node (lf 91277957943850287122169894) (lf 94566456410156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 101553310987325458780586000) (lf 1135026961187127386) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1040507) (lf 7010591491709087449108) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025429) (lf 1032199) (lf 33537051025429) (lf 33537051025429)) (node (lf 101167217803412) (lf 98961818550324) (lf 101167217803412) (lf 101167217803412)) (node (lf 68725987057749) (lf 6936669403027247153164) (lf 68725987057749) (lf 68725987057749)) (node (lf 3440925) (lf 7969822184643240591382) (lf 3440925) (lf 3440925)))) (node (node (node (lf 57349) (lf 3260753) (lf 738678306127511584) (lf 57349)) (node (lf 93469629776035) (lf 131948912230428) (lf 93469629776035) (lf 93469629776035)) (node (lf 13624729795) (lf 131955086458956) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 666610815545278478) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3473789) (lf 990882084149657636) (lf 81605370723237347941498886)) (node (lf 11745452195) (lf 86869874999326) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 1135019264740130892) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584210991) (lf 1044913185855619086) (lf 7584210991) (lf 7584210991))) (node (node (lf 86871620378758) (lf 837768490630152197) (lf 8117423179721670639676) (lf 86871620378758)) (node (lf 7010555477762724118670) (lf 837765196658720814) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762974726246480931749908) (lf 76972458491916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544365527102) (lf 8117450179329202356244) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85837127663781805736280076) (lf 8456404999) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1405154423445192728) (lf 1135006070600597556) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 138553297944780) (lf 6125057699778824273932) (lf 138553297944780) (lf 138553297944780)) (node (lf 3309861) (lf 8117459187627968741398) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3227993) (lf 7969822190140798730272) (lf 1187973)) (node (lf 6641602578041397330052) (lf 94568603549726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878649892996) (lf 835668) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175145161) (lf 5903651735997144842254) (lf 16175145161) (lf 16175145161))) (node (node (lf 5435957263) (lf 94566925828124) (lf 8117423167627042734118) (lf 5435957263)) (node (lf 90673421238059478307651596) (lf 9298239963929923944478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990904631520952460) (lf 9298185947122674466894) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584161873) (lf 693635711844433940) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877015) (lf 13691297868) (lf 8117450202418946539582) (lf 14563877015)) (node (lf 132503030849705) (lf 1080959575597432878) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691760790363645214744) (lf 7969633027961332547596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3547567) (lf 693636811356061718) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915351) (lf 94561624227868) (lf 52228882915351) (lf 52228882915351)) (node (lf 104466222637210) (lf 1135019264605519926) (lf 104466222637210) (lf 104466222637210)) (node (lf 52232909873183) (lf 7231916387398939181068) (lf 52232909873183) (lf 52232909873183)) (node (lf 3309873) (lf 7969714100451206758426) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 7969840201240773361690) (lf 1597573)) (node (lf 105014032031887) (lf 704540) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916332548268) (lf 125356808634426) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510321745) (lf 855760900383555596) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476770955) (lf 3424615) (lf 891800693458386976) (lf 11476770955)) (node (lf 7046766631) (lf 8264979101420431556638) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 138553498501216) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 6936768483318561112078) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 10603446277) (lf 7969849220534656024624) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855776895118) (lf 1135026961187029078) (lf 130855776895118) (lf 130855776895118)) (node (lf 8389566565) (lf 8117306064141126238228) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073868947) (lf 835591) (lf 118753564754000) (lf 120409073868947)) (node (lf 33538661720085) (lf 12080283700) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 6789077436038792790028) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 747680006884605974) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3440973) (lf 84668704227354) (lf 1155205)) (node (lf 123705863954585) (lf 981897974504865820) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732412989545260630046) (lf 981886981804605498) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 1044912086343876620) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3424627) (lf 7969786163542802956324) (lf 112711552868493)) (node (lf 1400875) (lf 9298077834343338311710) (lf 1400875) (lf 1400875)) (node (lf 6107521035) (lf 1135019264605585484) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 7969849201842958352398) (lf 16175177901) (lf 16175177901))) (node (node (lf 98966248267908) (lf 94566926155820) (lf 846777890384609336) (lf 98966248267908)) (node (lf 105015240155307) (lf 1135001672554086444) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107603027) (lf 1026943868799320160) (lf 6107603027) (lf 6107603027)) (node (lf 8389566525) (lf 7010609506107596963860) (lf 8389566525) (lf 8389566525))) (node (node (lf 51131384569883) (lf 1026932874152804428) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638441930775) (lf 98964502904884) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057693) (lf 693631314737446924) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359007) (lf 7231970436092025864214) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598023) (lf 3391829) (lf 7969741125347505913888) (lf 598023)) (node (lf 55528894341157) (lf 1080983764853276700) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 13825130574) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 5682272792713718054926) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3383707) (lf 7231916401692590342182) (lf 113811198713999)) (node (lf 12550758539) (lf 1080950779504410654) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 113258154065998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735119) (lf 6789077440436839301140) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 98964972666932) (lf 8117450201319434911804) (lf 2214797335)) (node (lf 8781505959783715618958) (lf 11677646894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48934106488855) (lf 96763667791920) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389533793) (lf 972858889278717972) (lf 8389533793) (lf 8389533793))) (node (node (lf 18144022454295) (lf 1008926172224684122) (lf 18144022454295) (lf 18144022454295)) (node (lf 101716906541208) (lf 13690830902) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701915) (lf 7010501415318493364236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 1044917583902015510) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253521) (lf 3391835) (lf 7010609512704666730528) (lf 1253521)) (node (lf 8412526040113757855876) (lf 774706005782396958) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687948871) (lf 14630469718) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 7010456380421731205134) (lf 893027) (lf 893027))) (node (node (lf 3288604689) (lf 102258473926661) (lf 972868785286086694) (lf 3288604689)) (node (lf 103915728511147) (lf 6862972516317008347180) (lf 103915728511147) (lf 103915728511147)) (node (lf 1062970472097415308) (lf 1135020364251758670) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111225344864161882050265136) (lf 6051252713483388846100) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416458905) (lf 13825531982) (lf 972881979022901310) (lf 12416458905)) (node (lf 797232803100295312) (lf 981880384734838830) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101272217) (lf 5682263784414951669772) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 6125039690877872898070) (lf 3227913) (lf 3227913))) (node (node (lf 34636696838159) (lf 98959670804508) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 113258154016822) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 792710506539778060) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522869) (lf 6125057707475405668378) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p36849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c04035532586820d1c1fe532380d64c0405d532180ee01ec1bf531f8cde194298ec75b1321225e45c8896a63710ec5ec53198db2196298bc5390476215c45a87cc8eff231c3bf806a90b7216c11c88290f9d4b3629c92cd00d54b5e03592d704c14c5644a88c911a94c4e14e9246a62321cc3d2c8cb0f494c3e2bf808aa61b4ae4441530b8f9608ea96fc17f25bd22f646988bd0e394c262af89c6a59708e496587a8a60f4c0c098930590ea1e76466879ca60712742bd53018f0e1df297fc7cb047932f62d28cbc998b34242e08cc4997b16bc2d58cbca5fb04540a552fba5f6176c2ee85df19d14bee97d8cf50bde349297dc5f10bea338a97ccceb0bf6346a97bcd210bc633c297ac5e50bd23382979cca1191a17c46404ccda5e64bd466685a91a214bd62d085a3197d4bce6988cc90b6a3432978c17702a14bbe1b683d7101a1fd2976ccb508662daa975c8c910054ba639388bf919222fc38e4877918e21da3c8c8cb0f214b2e46387ca99df33bc9658d1e99df17c42fd8ceea5cf30942178bf0a5cb159492c8658a5c7214c3c3c8cd0f0d4b860c092df821e022a96ec66f0e094b6e33b8704a5b332a43ad8c98a5af1f443be52d5a38a2002969c57b0f0301ac3c08878a59b4b343bf52d18a764b3e43b92cd918e21523e9c8c70fa522160c1808a835317c42a2858b110a223c40e88e707d21a2c3ab41a7835200a40d352cb8bea339a964c30f08494b1e65386b516454b161ba92c38dce0d72960c3e9257a164295fc2a104c14af640f882b110d21b6464886c909f223c42752018e76063c2d89200a57720ac40f52b99172228292ac73b085e495295bd1e5119d4ad62a285db0b114ace0448388908f237c423525b8c7a496a958c10901cd4abe23f8658a55b1aec3a551e18b7a1adc05991e0a55706cc0e28ef2a55302cc23084e4a54f130427a52a5895e022a94fd29f07f51ec646587b0a5471f34950c78100d54a7e34f859a901b231c40648119112204294ec5450acd1de63bc87dea5371af438252998dce1c2a457c8af0d254a5e35f84cb25014a56373835891a3172c3a6476f8ede2342949c2d90d414a46071851ea4ff49fc436528f91be21f2946c2df03420fea945c6e50e094a260688e94a50f051c7e8524580d649141ec4159824205621c2c2bb06fd0e061c2808107014a160ce859ca5071afc21352818dca1a8293fc8c911c549f626684c9006949ee31e865ca4f3130491548a98ef222a434952778e8a1a4c46788df11511dd63ba8884a4eb234c43f52738156067c2678034898f131c2618034a3c7478c43f527180620692937c41b0d920c72936c6610cb549ae44f88e2a4d3235c420c8b91081499e2e7874ea4cb1aac29484b70166138a915c6cb2455498e29f85a90b11498636086528fdf038c16c844306b91dce16c835c8a1718f440b881b0ede1dcc3f5889d115e0cf432e850b0d251dde3bb87ee913f232444f525f858e0cda92ec2c106ca0cda455c8ab0d25496e23f865ca4b3228445c886ea4931d5c9248336a4af1a4c44188b9115d476e8ed8756a4ab0e4c1f252538a7a1592928c58909c6493e43e88df107944ee37e86f72275493643e88df119d492e45c87eca4931fb445c88e482a703b4075802900fe054a923c3d700d649164078781916a1e02921c4530911490602182ab04a209ea91fc10f0495030601f830f018148f63ce88cd0f9148ee37380c701821af405082db0d4148e631286fd0a7148de020817b011548d6255921ea467094413c523180aa115c2608486a45f0ab4155831ca45b1b0c35e867aa4570b4c3505059a456419414c9058a4570a7c152904ca43f014c90f4137823e04da914c2a707a1489e08f817b026d489690780c324470b3c3659221898a1a82906d20d06d1487e1488033091548760bf8242a4370154255808aa14f1be437e90a6a4330c3c1c45217862a483a90ac3a907bd484e08f83ad026d484690780c30d960c72907c03f018148363f987d1919a1f42903c053240d482e155805304a20a42904c053055e481e148801d0115481602982ad052500060078005000201ac240877b106b232c41a52038e6a205440e87790eea233c442858b0b1a1c4c3408744a4030fac38d858ea3ff097c2068770a3fb1b043a551fb8e6e10ec3ab51f9a3f21d144678779102a22ec1f2868f0e3947e633f86830e3a0f948fbc8bf119220628fac11d027947ce39b8435239e471c3ab47718b86118439280b30c76192444a87710fc620fc8f8d1c30d2213928f7c07f0b0147b642186930eea22c28f5c53d0ada15928f4c6e90a45479e0cb819b0069479646f8814a3c71dbc47051e18a4e477e25b84e2a3bb454470884d922a5470e35b91c2a3b7471c1f451bf8c761c9c35891bea3b31b1c2e845598c7616d435784610ab20e7432451d790fa14fc230877910ba154a8eac227068e08928e9c7a9118e1e528e8c4c50b351d3e363874ea39f1cdc21a8189080e0b0c1f451cd828e08228e5c46b006947262658594a38f23848e2c8d3102d470e05982f8a3830e341f251bf84be19228dec791119621428ddc4cb0b3946e634988e11157234c45551b787260faa8dac7390a7e16ac2c451b38e7206441f451b191be2372124c5b50aa5091e123807f049146be22b848ea35b178c25b847f0a1d46ae03f80850711) (ReplayFast.packedGroup 6 0x1184357872509ca02b419182590c91476e21986e10e6e063c16391da903f207c41588e90ead49b6368863d24d921fe2fc843503220f9c38d873707d21a44345875711c2234c43f859087cb1cec1f243ed8e760fb21f3c73b07cd0fae39d83ea8e8b1cd43a247578e6e1d5a2c6c7390b19164639c85908b131ce42c4458b8e72162a2c7c7390b1d191e31d86468c9318ec32451ff8d6e47fa244c05509114cfe027933ea40f1afc90352f180a24bc2958c04f25614d3635e90968f631af43d852c5859e4b12060c10d0181490e02a9242a4df0b4c93747ef8dd21fba0acc05102b148ce1559232a44f01049135235856248d209bc041026d485e04e9216851f014c147429180a60a4214ac0530529122e02a848a891f0154247448780aa121a246c055091946be02a91ae8527014c1494279808609e23a7c5cd0e9d031601f80c4818700fc061413d808204f209cc041027103a602780e881db013c07651f5808247d20aac05102a9055e028815681d7013c07540e5809e0392073c04f01cd031e01f80c68277010409d415180a2054209fc041027d09de021827684ff010c13f427b808609ea13ec04304f911c6022847088df01142374475808a11d2239c04508e511de0228476a6671cd4999531f8d724c7a997c6bf265d1da63b48016a697040c9235349892a4b329a3c0e5014a029e05386a0a68b32c45b5836516514d0e9a190810c4a420a9a1c62b0c5245a2983c169007a4c1a9a0d0db22060f047d2465b8db2196a244c45709114cfe05380e6a67b4cf42fd860115c14cf65658ce78bfe339a99cc6b104be0bd2999c7390e6e34f2987c6dd0ead481e1be9096a1e346a486c86432325439e7118f510382424a85ac1810495332625484ad08b132fe2be930e902f205c51b8cbf0b5a3322859c1ad038236f2858c57f0c6d41363728fff8982147a7caccad08fe32227c9cf93038a07246ca4f939ed607047234f559b923c1c0e790929c3b3d8c72e85051eb9377e76191830a0a45f2490c5c308c2205246ece851cba06d46bd48a19ff23e340f98e9290fb008401181a4902f205c2e185b11a19205e52785a914c120567ab9033036a38b2402cab7193e08d451547ed8dca4b6a3bcc63d0dba0a1c32d442182ce491a146c3630e1d01b63bc8814803f26b439a8045263e0a34997801f132e256c49b86ad0e3e25a4036896d058610244da933d24a901b64b48045263e265c38f86ad0dce1cd416c8803136a0ffc48193390e8a233c46f887d11ba01b41fe8187084210ec490819d131a3d2c4c344219206010c02083b700f201dc03d807d0e5a481c9998e1d1bbd01b64da844307de24847aa91fb0db2267200fc28d265e1b9c4d68735008a4c7c020803f00860e543918997126e1ab4207825f003e10844b68f191bba0e34161806d11be20541f581b5120501b631d88910fbe191c17a865f06c61c1a00fc9b5072a0a3499789ad126e103c022931f132e097c00f8427008643243aa90ce803f26b41468045263e265c997893704be1ab439184431242006c03c806d02a225a431d8077003e010c03d807d133a481c24589870db2051c2ff8f931f2a47ec32b88e5112e191a3f2c8b90fc91ec601f804509fd197625d91b4851b26b4022931f008201b400e804300f61ec44da865d132e253c4b6895b0c761b841638433051a25a42228393133a0a1c87890b50c86196c44e88a111a622e440b880524aa0f1c1ff83cb076119764da8735008a4c7c03b807b132e253c4ad863b0d5a1c7c370880312d20ffc20b843906fe24dc481899d05824ce4143874511ae233c45c88df0fda228446e833d0cba196c3ab850d0cbe25f478ac6e50e0d200e020804307711f1e7f68f01036a370a3d8c9ad008a4c7c03c804100da0074021807b072a0a341ef89b510061ec44cb894f12d2267421c82870f8e3ffc4b4894f133a0a1c21c806d00f60074146844b04323c527ffc03f00860ffc207893705a60c8a78ac6ad0c7626744a78723072a010c78a933f126d3c563708735007e010c169831f06c6240c99c874511ae233c45c88df0fda228446e833b0cba1d5c23c850d12fa375e3728520900701e41ca807b07be01b400e828d0082010c222894f12da25a44ce8433050e1f1a3d8c079072a01ec1ef806d003a0a340208043132e253c4b4899d08720a1c3d887c7a1ce3c8c1ce90b48f6325a44a7899d050e0e2c35683e100da01ec00e828d0e4601dc020803f0086112c0ee880306fe24dc207825f21623c548268dd721661d6c07f816503820fbc11e8fff0f8e024408b87b10325200e21c86e10e6a00fc02182d3063e0c8c1b183ff07de240c99c874511ae235445c88c90fda200c19d83c90192050411251c1858e470299fc25f084e42ca99ec81511be233c3a2933912054cee17f86a0a12f1b943854ddf808200fc0218dde9eab17e4300898d237625f27a5c5450be2162a426c8b910993876020803f1c3a190c713cf551c4e070484b4e1d808200fc0228f4b2116070470e5339807e01142cf85c709fe25da99bd3351b8e06d47f85335835a07046db53078a964c1a999c0770082010c16c8361076e0ff4108921ca6631cec163842b07c9377e78d904f0382377a997c03f00860dd4167831ea65b225446487e2a6571a743855329a496206a8fbd1f70e394c9e23f918ca603)) (q (ReplayFast.packedGroup 6 0x4b429e8554a8ff3e1c6d1947d8216031aa3dc17302ad51e608380eaa8ef04bc3ce87a6a8eb02740d25473820a031aa38c43d28df1b843ab546d83e63a32a35c7fb074551a620c874b0d320feaa33c12d074551961c59404a167149c8f090b3108e20f2a31c2a52541503e390940ea8c3104c9bec72126f950ae357942aa8bf1e2c3cf545d80fe0e1aa2dc2d907f9516625c84e4a8af04b42ab4b818dc22e02a2ad28f0f69514e364841b0e95514607e853b25c602e2a27c4191755513621a8c22a8971b243a554498c4a137aa23c25908b61952a22c07f027148963709224a88704b4538544184be1c9c323543f8d220fb2a1ec63b117d50ee20288dea8731a0c3a25437859e0c82a1ac2cf0d4150ce0c883eaa863160c2e9542f831650b629f858aa8571184324542984ea0ee2a13c4bb0dc6144aa12c0d118d1508e11a8a28a84349f4350541f8fea20341ec541d8fee2162a0dc68d0b11501e39186b5280d506642f886aa82f1b64a0288e323f52e163708b84a82b063c0d453ab8e464eaaa09c38b0e465012a08c6df23f5503e3598744a7f70e4c9fd540d8d664dfaa05c14708fe15a2a04c2750ca5501e2078744a80b18f445f5403885a311292ec6e324b9500616f83f8a547223c4674237a54608da9ffc2fd07614ff63bf8794a7f70e2c5cb53f98d1e4e7a9fbc69f0641340e2a2853f1a054fd60a3929ca7e705dc0ab53f18ffe1c729f7c2af05254fb61f986a0a7d706241f353e9a10e42547fd93e787de069a9f2cfe303ce3b4a9f1c27527c31b1432a53df871a0faa9eec2c307d14f6e37486a0a7b314f42a953d787de111a9eac2d908954f4e05280eca7a30b4c1fa53cf813e483a9e6c26b06394f2e2629348a79316c42c653c78b9218d29e2c7bb03ad4f0e39488bea4ff49fc2b353c18eea162a9dfc12d0822155c9dec74510ca23629ddc4610aa6137c9dcc84110c54ede2e79374a76b4af443f53b385620a3a9d8c3ff0e954ebe90e8732a75b090c31b53ab88221d129d4c463106601aa9d3c6c10e914e96361846d0ca14e8e39b8435071a1d5c45e88e0a7430b641b0539f8eea22ca9cec6c10ca14c662309318a737028c0725277896e49da9ccc12102ea05429cbc2b907bd228e25d8545113a228c93a884f10e2164428981f30ad14e5693a91b4a7270d741af82d705214e462b2938f90da22029c6c7f70ef94e2e16c83f4a7134dfc2c65387886a207c43f5385814603b296fc6af25bd4c662d4931911714e0e13a83b2a703238493a88b8a6ff49343a2537d8d6a1d129bdc2a9053a196a124c4610ada14f43928248a6f305349bbc7a50ed94dd63638748a6e7028c95853718146039a9b7c5cb26db165434b8748a6d704840d153698c5e1cca9b3c4c10a314d962d184b9118d4d8e32293618aa6219444c535f8d8e4d762e68748a6b7149c85953598996172c2ca5357909a220a9aac6c70e954d4e2a285af26a312e42c453498b92165293bc735058e102c93b5347856609fa99ac53f264712ec2c453198aa64c3e4308880a5fb04840a852e58efa1fdc1b752df88c21912960c6ad0e894afe16383eca56b14f4425c84b10da1592931c10901d5497616088ae8a371a6c28d524788a6122a0a2c16b248d050e0a1814524a31da43b648b9897222e2285c6e30a1549260269348a47700dc99152398e764b02912c7372491486639c9250a3f31cd48fc45598e4e156290ac04f268d484e31e92e4a40312e490041a98e7606a2908c03f2475470601f9224a36f00fc90851ad894248e23b8c6b70ee142ce36d91ac8cb718f432d4f4b8e6e4c3a478c1c5216523be0e1933491bf1cec8e048d380924bf2466c63d2631232e15c92de91931cdc7a548c78e724ad2462c03b257d230e0ba83de91831b5c92e415380a2054a45cc73924c522de0bd9212916b0ad490a48ad821a48621f4c73b07d1191631d8644825f00e409746598c7a1962131c03b04c5099601d826484c300ec1304465807a1192231c03d08c5119e01e8466817300dc05c40b5806e02d205bc037016d02ee01b80ba829b01240a6414b8092052a0a7c049029d05260248148826700e409940d3808e034a06bc04701ad035602380d481b3011c06c428980960a22234c03d08d10a2e025828a826300e4098489b8e7646da241c04d090512060268480890b013424247e191a61f8242fc8d310bd224e4698892911f237c456486991be226a42bc8df10d11efe46f87be802f22d400b4831916a20c23edc8b50fb51f5645a87d48f1722d43c54797916a1e5a41cc8b510ad20de45a88388ed7231c3b547d9918e1f623d4c8c70f5120ae4638836900f20ac40347ff90561ffa3f4c82b0fd11f1641587c48f7b20ac3de4871911e21c2432c88f10c9210e44788428f87223c3e147bb911e1eea457c8b9115d225645c88b68ff723243fd486191922182445c8c9112920a6414888a906720a441948a79052229a43dc82910f5229641488f0907720a441d488991122292413c889104d208644488208fef22243fb47dd91121f723ebc8890fad22ee44488ee905f2334417476991961da2411c8cb10451c76462871c9167230c38e48b191821c72456c8bb0e391a4e45986928f0b22c43494783915a1a4a035c78500d51df63c1806a8ef71df4035476d8ef601aa00bc76d002d1dae3b58016a69f) (q (ReplayFast.packedGroup 6 0x37caaecc503222d474e8e98148aba30a5cae895d9220557e60178290aa97152c22880632a96119aafbc181197957d618294cf018557ce10894d6abe300a490755d1852e00bc39695d0abdf00c424555ed851e436aaf5c23d04760704ad68df2abd312bc23955e7a95a4432af2c4ab0915578e0da8df30216578627780c2abbf157488b446388c637ccaeec4d52bb7042c06155d9805e0a74ae455d78ab6445aaeac1ad20cd574e085920eaba3446414f95c8ab9f039c74f55cd89aa1364ae5c0c31be5572614890daab8f079c0f08fa502424022ae2c54b08de4432ae1c453094e11baae0c0fd09b202daadfc091016d56f624a8480a597057c0ef92cb029556ee40887acab730abc1ef55b78d2e148a107c20f25f956d6256808aab67023c07880d4ab6319bc35c8706ab5f18ac11c55ad83ba079ca6b8e9eab57026c08280c2ab530adc90d55a783ba07940f58fa525e24022498c58503f606f44f9492f926224bc04555a5813a46daad1c11f2af952ce02694b2ab43006c011808aab3f0064010808a846f01240ef8236ab3b1154238489d917a227493d559b89de11ba9d4c04d08a24ea2accd1ab059e5172acbc1eb2a99489e1d59226ab2b027c05086a0a95b12bca56552185565482ac9c50501a956460f9949aaae300e4ab8558f842a535aac6c4510cae120aa9ec21f273502e604784d90171333635f953c998b04149074cbd807e042c0454a31883a52c22ddca310b7528ce35c928a8b77333466285b70b7632ea518ccbd1999205e40b8a312b1a17142e08a32ab1b28c452385c7197528c62d985ab0b5e28c2ac5c5150a2e1a82ac4c34106961a822a7c1170372153ca6555878922020c416852109aa030aac2c55f0295560e08b839d025d0bee17580b885e70bcc34182faab031df440883d0a8c700ec0b18049094a518a978c12125e155fe15183bf07a155f60be8138a3df020c8f7557b851e00ac0725579853209341325577906e4a840018480a61703fc98540a5814a0d04074523d847248f409849ed812e034a477c8ef1afe06c46c449e993ea27b421989e891270c74191810d0185191e3238893113955d660e842f17d155ce0ae8115029100460088260aae34a843cf8130aadf041404d80e4aadb010c01f8322aad7024405a556982e2047409c556782f2092aab2c08504e204fa96bc24d25ad558e0848347070d5586010806f0185557e04d80e8aabb05cc10b8242aab705e409f555987ce07543dd881caaaf058c2ae814b262215caaaac11f0279554e5cf8ba708c22e6aaa8c79101a5553e01480c2aa9b057c0a5554b90621eaaaa4c0ff25c9551e2d38c70aa8b037428f5423a8462ad2aa1c3eb0d22163aaa0d30f0aa94d8e357846126c554fe2ed85450b1554f61be870aaa7705ec09f530b8efe4c2aa9cd38d06d154de2fd8ac699c71804671553586ea1c2a97cd2fb25f154ce0968c72aa630dd4383552f857a0f7aa96c88725760f9a3c0c7810ae554ae34a869906b954a63628650aa4f05dc0aa552588a611caa91c4cb0a3d54861288276aa3f04349074de79bce0f146d0551d85ba0fd2a8dc655056e1942a00c1a12801546608684f8aa2f3a547c781ff21295456083939aaa270144027822caa23542c1fd550f898a17242cc550d87fa542e34f859caa1315142c855078d76503620c874a8e1f4d4c2d7940c8e1b1c3c34a870ca55f18f4957550583fe3a2aa81c6f70a1d5406a328880a9ff051c7c754fd82ea055a434c869119d4bfe3bf92fea9f71b141905285a50a067434f83fca9f302741fc54f7898a1672a7ac19d237553ce2658518a9e30acc1bf54ef81f60da405a87870fe50a3635b87e5051a0bd2a76c8a90fbd22c645788b0a9d7225c44146458c8a137c421c843113153a62578476a9cf213428754e58d7219bc32983ad0e65538e12c8654a9c30b0c1f254df84a20a3a8e6c43b239953761dc83b302f604e2a04c6c52811536e33c801f011553660de81f30f25535e04d8105241e030ca5380e529ab130437494b68f33004c005850501aa120441d8798a9a7041c1088242a9a3152c08a813289ff1a5434d84f889ef13fc34b84f6a99f13cc27686a090b7040442d8536a99b0b741fd54cb8926114409887a308c553260bc8138a98f1b1432954c5806e03f43b654c382fe041c95245218a961144231451b8a361482419c04d00923f623fbc77d0fee0daa3c7c46310661e3aa2ec08528b953060a48011051152fe0bf824aa97b0e1c15c82bb0e6552ee255848ca9731a5434d84faa96f1b2ca1a47a390661e8a45ac17f116952d608590b4a96712643bf54b18d921d42031c169022a157c0a6406180c2018c1ea54af823e04e2a56c64f08e552ae04e80c2a117423c24a849b211a524c8454793811e035405b87870f2552a604780d6a94f026c08280e6a94b0ad413c52a5808a4a92a51c4a10c4e040496654a1888a038c223549f8be2476a78ccf271e320bac6c4549da3ee237aa4dc09701a921664448858a93304241a39214a92f1df4444866ca92b151429e8d0ea77f1c8c9df5493894e491aa48c24d04c1523e2038a00a91b5234200840313f15236588840d1429522e1a3810906fd522620889f8a90f0d0c9f754858eb632c29eac3fb27aa0fdaa41c17d027d0e3e16983f883b702cc0ed425b871e096c1d254818ada) (ReplayFast.packedGroup 6 0x52a000d23b0256446479380392ba2044c01780310002419c05d910f0952444408084a3047a572c0e08fa51be60124ad6876d0f221e940a484870a021e84147832701b23a7c07194d68f431cbc9a0423d8256446488884a30002419c08080bb221e12a491d8f270072574401884870a021e847d2812102ee4024ad0823d1d3e011cae393fd29351e8601c95d1222e040430b87a0847b419c0808f270072574406e91170c2e569c47a823c8f4301240f5823da5421f3411c40bba22202ecae8812b223248ec79380390002419c08094b30f96077411e8fa5024240240d695ae847b0774026812b22321264793803924765744000906702021db43d2960111a502ee02695d10256446424c923b1e4e00e4000906702024a843cf94b30f121f2c018823d010e01fc0bb81831f4a440c3d0910d12624c0405d4931838207146f9959b222902ee0009067020248ec7938113005e00c40978395073a42e413b82e1017637ccacd95ad222a188411c47a19e4e00e4026812b22321264ae8923b02021dec41780290f4108f67938039009a04ac88c84992ba248ec000906702021dec4178029047a5684256910d0f431144ae68465009a57440959119093248ec793803902024a843cf876d106a044c017863f0c8642e413d8395025e07046f994d71d3e14143d0423daba204ac88c923b1e4e00e40009067020252cc3e580830b02181c11e95eb1f4908f6303800120ce48ec79395cb0479000688b9579221e24c47d280490256446488884a3030248ec79380392ba2158c2818001095a44342288481106a20ec3b694c50f5e03dcacbcdf311a63a7c0ee94d68003140c2b180492ba2008c00d8cbd011637cc0778107298a000474f87910402564aabcc9311f4a012409591192222128c0c0923b2ba2008c00d84a9197a022c6f980ef020e531474f8791011e445c100850901a924c60c08023003604848049579221e12a465e808b1be6041c2c08e9f0c5e090488a85971262445aabcc121201204ac88c9111030248ec79380392ba2008c00d80310a9e443425695cb197a022c6f980ef012252cc3c480b726031354237454f809a048480484a3007257442a78df3036a024407e93012b81153e0909009030200e4ae8802902165774aec854f222a18bc122958f03ba3a7c07b94b30f2a526a91dcf2702d2059c501d1130e5e440a3d0d58d2b9104ae7938023247604ac0b2816920ce579c889449382e605fc9a0412ba47604ac24990b91e4e00c450187a12226152c2a4910d222a12bcacd47a1aba2044c3d04a03892604ac3968f272172440c1d8839d1405530e1ce83d8a4773c9cb0a8df32c123c9c0958df32476584c08995d12ae21244018848b2af148eeb09812b092642e479380392ba2044c01180311aba356c395911302d2152c2a68547221a12bc23784d5222203f425092a10ef61dfc91d879f0f0e215417882e7025e02dc1ce8397011e02548818e9f2986419c31388b10a761b5429b47a18e62440c1ce812f0f4220441ec5579a21e532e24a9110864b565c88b412b892642e47938325025604b4aea95fb1be606d480481211f4a5844a6580490072574401780310a96443423991110c7e03f4250877b0fa255e4ae455fb8052008c08580c32bce444c2a58549221a13bc88a55e7896257daaeac03120ce06b40e081c5201237cc88a81211f4a532cb0895878a965714277910c864b3c9cac395cb1f4a5754833872b222657f4192815d009200e4ae892a110f2580aaeacf272b0e572c7d295d52b42584488880ef02ba012401c95d109424a8443c86250af5575679384932b0e572c7d295d51be6057402490b900725744089802f030205fc8899103073a04cc3cf87d52bce5244ae455e7aba202bc95083258942444218dc31b0d320c92aeac15d217257440898029004600bc65e810b241e05fc8db82e122060b3c1ce81330f3e1f54a4895ecab97008c0909009035a06d48338df302e632f2ac3c083092212ac25884af221e4444889910d02d2532c7d281212752575480454cb8962444c0b484af221a12ac88784512222124404181130052157cac388350f4a56f4ac285010a0a581a9d4c0392ba200a40909009036a37ccac780c31d3e13549d444939e4e00e4ae880290046124c7d281212012582caf3906702e65854ae594cb036a06e46f99115197a042cac780c32bc612ac74f84d52222443488793a981ee4ea2ae5c031295a44342a59610a9973c9c2498fa52c2a584caf3906702e6582cae881130052006cafd9571221a03bc90d910f2222532c07e84d52b9558560b4816722261cc48815613805e5852af3c0312bce584c888561580965722b09c4931f4a04848048f272c1e58463959112ac1f04040d681650226152c313923da47a58360f29116ac1757ec886849b2221124e249910f095657bab01d1110c4e15ea249cf270062124cb019113105a579ab04c0fd222120b62af815d009200e4ae88113005200bc228854b2c1653441ca827b0c7e119c416882f106a1e94b04877aac17157c02495d1022600a43cd879f106a1e9495096098902561407785010196581e0ee95ceac07580c0a0802f05221cc49a056058a0a4442249c4932bf64432b01cbe52c03158c88b55ffa0ce57f60809110abf700c4a56558782ba0124ae88029095e444488694c52b0e)))) (q (q (ReplayFast.packedGroup 6 0x40408e8fa5023e40240ef802f1d3e04ac887823d0a0a1e5441588f5090504ae05d803d221a00c4253846f017600f488684a72ba2000408f9009023a3e940049067006204c405b8df302be077c26a84ef222a06cc310812b10b502ee0188001026200248338101023a3e940af811f2012077c02495d10eda1e44231910f01763a7ca4d8501091d02ee000811d1f4a0024833815f009200c409881012ba21db4231910f023e402405b8df30046006c08280bb222605f4234c4a9011502ee08995d10002047c804811d1f4a002483380310262057c02481010eda077c3d280ba88c7000408e8fa502260024833815f023e40240ef87a52c02052a11ec0972b2508de0188001026200248338101023a3e940af811f2012077c02495d1022608f43b687a5046e443cac29610847b00c401e803b221a52b485c42378956044cae88001023e402408e8fa50012419c0188131016e37cc080815f03be008c01787910f4a052414884872682140491b9591020a3a7a098c491026102de0d780370202057c11b40098002008c018817922220024ad08cbd1be602dc098c4950916443a05bc11f201204747d281071d3e07cc048803701de0124ae895ef221e1414ac980b70f2a44543bf8163222618bc8f7412b8a02121a05bc4db29b10026041800102f2092c00491130106008c00d8cbe801312448888001023a3e9408f900900c6577c08e8fa502c6044c0a587af10f60022031c1f7222d00263d091168003444403180b702e600048898f270012152c886812b009a011c8878e9f094e041cad0412b80523c9c0318121201202dc00091130012152c8868549222a578c11e812b2232129491d80392ba200c43bd87870262020c08595c51be60eee26a95be82633c9c089802900c6048480480b70002444c004854b221a152488a95e3247604ac88c84a52ba208f401c92a10f3e04bc1ca877b0f0e00bcaf08df3012202d4170827721720e744619102801302dc11e80630242402409591190002444c252923b1e4e00e4ae88113005200bc00495cb036a06e40418df3222a576cac795e109aa3a7c886804725421dec3cf882f08d204ca004c063016e05cc11e812b2232000488984a524763c9cae881130052008c00d957102620134023800500121e7c8878e9f0f1620c4083808b094e4434ae08462816f08f40318121201204ac88c8001222648ec7939067222202dcb07910c816f189c0909009035a044c91e86270072574405b84a7221e576437b9248816f152488a8627024240240d680312b8a561c26a8df3012202dc3c387c92c1a08e211ec0632222040407e80f720ce37ccac78e9e81b3575c887406382564464000911324763c9c0898fa501b2018c886854b2bbe1294233406381b23e9409591190002444c91d8f272bbe018c83384a5009200e4ae891110202189c97f406381b204ac88c80012226129491d8f27022600a40318df30216578488a854908cd018e031910f094e03647d28049025644640009113094a48ec79380392ba2044c01883bb220605fcad080ef020e1decab88e9f0f0e08f21ddd10f094e129401c95d1022600c46ae8d5b08ce15342a384730c7e444402480fd298a1df43d28889029a19a433683bb07821b4444e446782624c142bb406381b23e94024812b2232000488984a524763c9cae881130052119c24980630f4e1e943ce81310a924454af08df3298a4442249cf270256446491d800122263e9402484a50072574401788f5105a37cc2498e9f2222141407b8485107601aa249c02f0256446447a80d91f4a000488984a524763c9c08995f921b64d0424983c522160f7c10c8395294e04bc280879b106a1212416c02f0256446447a80d91f4a0004889923b1e4e58244165301a21624c61df9102905b012423384a500725744014876d106a1e9424288d30a02077441695ce91eb195cae4482d8402445a233c4a5007257440898031010603bc0858107296655c46f98e9f0f1208f6ae2808f09aa02da06ccfa5009204ac88c80012226129491d8f270072574401780d9221e157c498906708ce443411e80ef0216041ca59876d1be63a7c8888795106a1414a548485064e195caf644678002444c2af812b2232129491d8f270a96114441690b90c86119c41788750aed08f68888049025644640009113094a48ec79380392ba200a498093fd1be6578488a8549037223d430d9009042208f43c053fd8256446400091130092129491d95d1022600bca6287a5029a0a4424953018092129401c95d100524c042a491152bc237cc07e94c525421e9443c88d303ba091430385789263446488984a5005207040e289311be6445425980832bc103667d2812b2232000488984a524763c9cae880d9094e4444886854b2bbe4c02234c469072a18fc321827b21714c060248039222e183c2b9878110e603f407b87a52b2d24c601c95d1006207040e28df3222a4444afe95870c4e1e0247ac049025644640009113094a48ec79380392ba215240e78df329ae3a7c2bb887925421f2e07b911081b33e943e580d9222e077400091132476044c011801b0aba07ac0fb82010406053483390091d3e442c083939b06a2124c04547cb82564464000911324761ebc43d91170aba444425287a18c1e15e211ec0f71d3d03667d28001222648ec08980bbabbe) (ReplayFast.packedGroup 6 0x4640a648c38136529c37480e491131ba49cd48798ab6140c240485b8092058c3bf483b8112020c1bf86e7071120c63728386905f1b94384882d8d2e147a3eec2a902de1dfa3ebc6bf0e111f5608682648f9b04249cd47cba37a14da3d0c7a11f7e126c7e147a18f423f0424a8fc28f93115423745b78176297452385b714c11f1605580a90d411e86229849109151e7e37284c10d7a1a823cdc59d0f17067c01a475187260f2496a83e48cd31a44345884d2572143c37b86588caf1af4260904d0c0756242c2c109242915de2e093d88a9f12dc26f454da7560e2c95145478a8e2b8c56685ef15d9151e2a38ce90bee34822a3c5fd0be633c2249c17904850d7eac8811923a50d5e1af869d06ad121636b8338890718f436888a888cb1a643a84463a39a1f1447491fa847b08f427a4305860a082a192c10726e10c163e188e6855f00b401881a30b350a2e0858265813a483a05dc0bb0b42169c2d28a4e84c7297468485c51a610936769919f0a0a466211ec6cb241e13da098c2130b3102ee05d8a650b56292205dc5b30b5a3442031d2a110f215e200ad4930a35000e23795c308aa1462000c01522261cac88c8131221e126400080850112005488985810262443c0018fa500c61cac88c81212012445c11e80bb0c5e444438691150b2e576437b858519d902ee0018fa50242402408e8f2720ce06b4098910f009a181c05d80392ba257f497f4063802a018a11ec001010a000c7d28157047a000c7d291030262443c00a91130e564464017829521b6195c28d822122160ef45f6423d82620366071851a802b005409880d884731ae43294015802a443c098c001011257ba00ad4cb0176000c7d2811d1e4e04848048001010200a409890db0562446400a81ad0372419c88a95e3221a44449d4854b0a9e444a00ac0031f4a047479380010262436c1579103055642e41ce80bb0242402404495d10062560c3cd879f106a1f5488b8239090200542288265221a18fc2394239809a000404080290a02143474f823901cd04c602681311d3e08e40018fa5000202140ab42398176000c7d2811d1e4e00e409090090002021404495d103ba085488b9067035a57fc95087cd0472181c3098581222504c6b02804d0176000c7d2811d1e4e00e4090900900020204ae880290262121432b9119056e0af485c91030f964a843be879f0fae560c24181b51be504c60018fa5009a02ec08e8f270072574441a87cb0ed902ee0018fa5023a48ea001c00300020224018848b017504ae1ea8113ab76052205dd601221d02de04280810495000e888800302c2058c50140638e5e444a004c46f08e61b0c32940038092000404095d1022600a401880bb1e4e047c804813100060024031814b0f561e9495094c5007637cc90795652171018e0008081005207740f995ce8013000c01880bb1e4e04c408f90090092000404095d1022600a42808009221a08f40a587ab0f4a1e5c9509577298a564401d910f1be6483c0618e9f2172145c28a84f1060a1a82004c00301763c9c08f90090092574408980090f56018c0a54003806202ec7938131023e402400080812ba2044c01480fd01ee37cc74f94d7241e56ac0ee911705c21b2c26a814b0f5a1e9c3d787d7105e20a400190db05560ac491790b922320b3c074850109264454af0910d0c86119400a82628007044c07b8e9f01fa37cc05d8f270006419ca6b81dd02961ebc41487ab106e1eb43eb87dd0432442c00080810052483c1709117023e402404295d1078a02dc2808493222a5784886812b221e145cafa90b929220e5409f412b88a256f205bc001010200a490780892ba200c4aaf8327059e0a2c8db82b7090e02da05dc00320ce000404080892ba2044c018812b049a03f407b8df31d3e529caaf81dd04320c9c0a5911722161eb43d587dd102220dc05d90db078a0a2400a8487221e140cade40bb800202ec231424d8256012419287ab0072574412692a087770774121424d800202240188495090e443a095c03900920004ae8803107761f54095800925424434251911905620adc15e90db2172440c126839d04ca18fcaf4412b8006419c07e80f71be63a7c09595f3201104ae07b8e9f01fa37cc03283bb0faa20dc280800320ce000404081130052018c0a587ad0f5e204441494d70432445c8858493222a5784886812b21b60abc4988462825700040408029241e0b84280812b21720adcafa91190a2e5634887412b80020204ae88029049a120c13191030c8604aa249c60b0b0a180a241c39d29220b8490744638002574415782ab220642e41ce83d487771eac192c8d3047b07740019067000208de0428081048504ae15e911881770214040808924120d44980400380925744089803102be000c804811f1e4e00e4888810102624a843d583248007000c88840b7a21e195c88c40038092057c08981df2a9a1eac00187a70f0e000404495d1006204049658621222a0024886959b1be60eec2374009807a126c950400380020204ae88029006206bc6f98237221a00f4888810102624a82000d1110012419c000811d1f4a047c80495d1022600a40188101026202dc6f980bb007a443400181050256444c31382372bbe4b2a11bc1b32bc24452095c023003605f4ada40038176000c11b911900620004098800920ce)) (q (ReplayFast.packedGroup 6 0x5a1e8e29654acb7596c1fe568587e21a82b41d65511795a0635e9608acff3b047e781e7212559f626084f8a8ef04540ae9476acf74ddc0a55679839a36c2b3bc41b27a159d63f48886acd31684b3454358d9250d2b39c4ad08ed59c68f6854eacdf1b0432a566d808a010c32a566b820e4852b34c5dd26694abe29f92aeaccf18f436d84bb115d5996373844aacc7331428e5661ab2a0312affc8cf251e571429f88d510c2235c42095ff2c41594e1c987212ca5597e2528062acbb0674a87565b85a6109ab03d60707d5596639087352caf14f4a0256558d1e1c641f256538a7a47e2b28c1910312298ab27c5ab285959362bf8154aaf316acabc564b8b561714531564989461dfab23c1b51ba15916230854eac871ba428f433b8096011c19d5641896e22bab1fc1f31da958f61d48422a4ef1acc3719276ac771b8c45747db831e4942144c2890fb61eaa9f1c089051d494629f93e285931a4416484e5006e4942097c117025d51dea3b8148ac7300e401e8556ac6f132c2cc47fd90ca1ff2b1ac5290a9d58ce26592908ddb1184392863b097216a43548897108222bc96f86ed09bd58c695c91d2ac5f036c088562d827a3c9a421c8432c4158ae2a9962990ca22cab13c63d0db622bab12c18f2c364af41f456238db622a2b10c5a928b1587e94795c4ac3b1ba426586a0ac37063cae25543a51e4794aa15619805204e2b0bc7bd03a958561098242ac271ba428c5455ab8a51540ec4827904e1eb2498c9312b8958462c7868d117d583e2e18dfcac1b063c57655ff836a155aaeac4ad08dd57162d495d4914711fc45191d2a7c712ec2c74e978b5212e4aff4a61a15e3a5c1008f9084af0b4412b4275859e571436582cf27c609d453055c58d8a4f8cae284aea367010c01f831a94cb14fc0c885a9097229948d9560b805a00c40d144afa7c65024257846eac13130427d56078e3222ba910c6bd244157262d495c8ac0b02cc35b82f6ac07021403f837eac0312dc27255ffa4ae5752afecf451c32070484255fba0e23fb40fb8f80abf31adc45755f585720dfaaf6cf8b04023a42af5ce8b1f0a080484355e7839a073c842445588aa134a744ce931f1a08048564e679cce3f240f78e689ccf07ac0f38eb899db33b483d8f8304023a22676cced1f7607bc73355e39db23c441008e4cabc3374c6b682011b31577e0bd94aeabbb0b4c20b83faabb3105c9e855d789761642797c1ef1cc913c6797900f036a37f2275c4eb09e21a82ae4c72508c25724aeac53f2b99574680b9079035e3832ae7d45d2b054d3e44b8841269d573625c858eab97565406148939126027419155c9a9d61922ae3c4c12521571622a86a0ab7f043406355bd88aa11d2ad3c4ad08e5566e36392a688cb11941fd50e7ab36569c0e290e6a3971b0c32891cb0ca55596a92956508dd49c60169270ab6b110c9c555af8b8602cc6fe55ad8106021c12150e7ab4e06e47f64549a2423ca42a4911e9eab439c7aa81c50392362aad3ceed03663c02acdd06f1e5e06b480755979e76405c0da8e0cab271a6c2ce558fa4ae163aac6cd3106b20d84ac3c2b32a9956168d59583821e090a959c083256555fe2e185ad199555e629f858eaaef0144027822aa887510c5ea52b186b24ac41b05571a90a0ff2ab2d525011212bc13b8652aabf1aac17b55518e7214fc45e554d82120e2244ec63d08fe227445983c510e215a2aa5c0e30451472e13791caaa4b1954a8d8276a9f34ae493d54ed86ea1fbaa70c6bd0dca13048268519198a440c27c52918dd24a42a6fc2d908860ff2349c4b90d2622bc95d88832401536e3ba858ca9b3027406254a5a9b2047c1dc94a507695366a6e8279010a0ad409c83b4a79b0b449e654d181ba146aa66c19d2a21047608e8150a7db131435e93eca9970d8c38644d189a200d2a62c4cf0b2952ce262922a84af09ac12b54a98dca147aa51d485299952461609338a91f1abc31d825f0582103445487df2385522616786bf0d410c16370860101a20c143ab5485805600bc0d25389897216bc9c4546186ca0b04a7682f6a86f031404f94f88c8f1a9433086472821505e3f488daa82319843bc53fd871a100c9f553d9871a1004a7041438092050a44ec63d11394ea633b94da88cf05a4233412b82c204aa9c3c16d2945228e2fb88a2a6e31cdca0b52198972486298cc07f295d1f7625287dc8aef1c842bb435f83e60d7a980c15f2afd4b5624b954a88c717fc231479981ee1e628e6c5ff23994b2e2fc9386a55f1c9498c4d098726342247ac16311e921e624b887885f703ec17d52a382c6561205cc0f701710abe26782ae8f2703c43c94521892e1482921c16329a148f63ae9484a4771004a475237881e52228d6c103235948ce1588290a45f0a64a4851d38db64aba8dec4b1091546662e29460a22f1804a0848d382ba234a45bc041116d22b615c88aca21f03d41b695510fe1230e08288c2998b026c66242ab8556537a886c179295d029608480a4a207129ca924d5d820a557a6adc4a7248534c602192329a231ba407183609a130b0c21783e499db079c0f58eae94cb20743ba858e94c352dc275831e949f0dd4a1b46718ce24e92524c18f0b19291e20e874a940717d42c64931a57a0faa442d1e30ead15d615c88848ae30acc13b40678ae2019c2ba48f58abe) (q (ReplayFast.packedGroup 6 0x5ef62a58f3eace31184b38563b858e58eabddc4611fa5197632e85ab26fd5ee62f08ffaaf6f14fc23085a90aad5ed626591bb043652a2bd9c7370dbe12dc45797b191ca1d5a421c461108650aa3dcc8410f7153e6a7c8568a3ef1cdc1c991f724a95ebe2309192a4ef171c93b57ad8be64d4abd5c5c125be4c543a25439a38a1dbca1c83e8af5353842eb57a786c64892910c6e724415e9638186a0af474fb42ec48858be2221446457a18daa1b5c5b9579f98f628742d98c70ae935d242e285ab14415e7660f8c17255e304abcdc087010a19ec39957998cde1c32173c2e709c9512645c8883108212e423086af28924ababcbc8b929d650aaa17c5e1285d4dae051936aaf2b12a424557938146068a96ec6b925b95e460878388af1f108c810578d8b625e328f4c4cb23d15e3635b80b324315e2e2d99770aa8359a4096853f2a815e2616b961caf0f0e2c39488bca98300ac01781aaa5af147c26495e485330a6496b47d98f521f64a605785811e034a418c3092a4116160848585106203aabc1c49725415e0618787d4aeff05e409b50e7818a031ca6c95bf28fa00a403f813b21cd5df66e281cf1e055dee016802b2ac95de62308d34aeef1b9c94d57758b96165abb9c0c529b20b7c1fd47b381662caa0c9c0170f66064a9edc2d927b55dc62a285ef26455dbe8cc8c7caedb1af4949576b810e092abb4c6bf2a6951662d89458ae0b1b9c16783752e0a0c82bb3c5ef0e1d5d9635e870aaec712e445755e78382579aab8c2dd2ae11e6624a8798a8571c94a1557618d7a59f296fc72525bd51063589440a437486c045975f809e146a2a6c7230a99191625c8644aebb5bbcba1575bad1e04241154f939f2642b478881cf1ba55b9e1c996e726615d6695c8779195d5d5eb11883c84eb1b9c1ba8274aeab100c2038baf196a5d4e5238b2a95cf2af457391ff14f95d465d48cad148e2c929fcc53f0e76063cb0d93f91261506e01480e8a36b14fc2d5941b0e8a19fc34088bf110246d2ba7c4fb09ee52e426195e925354d7635e935cae9b16b42e18c4eae9716842dc8a20ae9332542d68a2aae8f14fc29e8d20ae8b5d142e285c1143116d62dc85b514315d1662c85c3145559b6360966ca3d3038c8f45671896e59c2ba1c393085a4faaba0d2bb07d55cfe5d58b4306ca2c12998c39326615cf61ba8444ae770b44147447188a611c2a1fd1c524ea50fab9cc65f2a631afc3739530ae6f1764b1b54218dca5082298c5310a1d5cd6025804907915cce0e18ee6a87f50fc2c856418d665902b97c63b0d5e5cbab98c18723755cbe39d86e1058e22baa23d44723855cb639d82c30d5622bab95c6bf09961b9484b928b0a320dec90d5729888a08a29c0d3810ead33aeb8685f519d55c9e93a858cae371ba4b8d57258bfe347ab91c2cf0dce0dd41ac5721a57623a440e87750a8a17c43ab86890b215c7e64a818f1455477e05986b723bd5c76373835aae37038c1ad57198d76425ab8bc5cb18e55c569d387490d763292ae6c18f0b625732b08c18f2c215c4e35d85cb0e915c462fd8c7eae1f1b9494d47db8b5a1f6ab86c6df0bea1d5ab85c6df0bf61d5ab84c2cf06b55c1e34b869b0e0d4f169e2881cae0b56ac1ad57038ad618dab15c63b08c258aab80c5c50b8228d2a7dc2d329f55bfe06886011d855bf620696fb85820d94b0256f985a60dfab7bc18b2b895bd6163840701660d941f2806d2abd5bce8f29254aa6f1304a9b54358dd250d21d1c12d08060e8a32bc6e50cad4fd62f993f4ade30f94b77d2b70e895bb61dc811f29b95bae36986df19e551aea3588d4add3101c68456e7850e206497583c682e305c459d56e591c61d5ab71c02f0345036e04080db2725506e46a88cf117e4a3ca0d489d8db62272b70c25905f153e6a7c886eadb71674b6d8596adbf207c1f656dda38a1dbca1c83e4adb713142ec56d98b8a102cb2956d7aaaa0fda9c7c1470be6062c94e938f0b1557e639d82c3096e57e2b6ac4cb23d15b4e158829285e30b9c17888aeada310641fa869928191e163588784ac0f1f140d55339880e0b0c3559606a65b4cb499c56cf813a576aa9bc6e52a6e440c27a5691898a5a42b66c8970fca4b7cb02865f29955b2e3e281a2a8e317e49c09470ad9322fcb63c8810b115b162aa930f0b115b0e07186e925221a7c1ae56c181920d82b5fc1ef1d61494692b925091531b8c25b88a8ad7b102c511563b897658eab5dc0e304555ae634e8320ad6704b4b5956b78d721942b5ac6bf063d5ace46a88610aa91346a6284d10b295ac635f8320ac4718f4b114adb8be22b6ab57c2c707d55ab6443877525760fac34788b2a8674794a1956ab820e039ab54c2ad07055a9e920835aad4b1b24a9ac6e72a69291e3648a46ad4753a438456a1ab7e1c2ab4fc19d0b2d5a7635d87489a7f501440c4171999e34fc53391ff179d04760b8811cad37038c1ab4d1b8bfe346ab4cc19d29bd5a5e143927aad2b17d499a5693a4ea506ab48c5cd0b315a0e39d91c52d05598e071904caa6f598cb404ce399c617fca9b4ce399c62b6a911c6e7244533ae8f19322958f2b1cb4886010bf233aab48cd330bee33d2b47c22b044e028c0744ac795de2b942fa8ac6a5271b9c94954898dce5222b46c2ad06fd5a2e41d870c8caf195c9a656898d8e503291cc18f2471) (ReplayFast.packedGroup 6 0x11c47ea405b80ae36bc1a6804b1f4620cc36586bf0d8a01647f4805b000e61d44e1405b869a1b14365883308e23f547ee883300963e8c1a686bf0d8a01647f486cb00ae36bcc3a84d91385015e1a6804b1f4620cc02b86cb062e1afc3628f9900b23fa4c3a851713c9016615884ab0cf5015e0238cc51ce5001e2538fdd09b23f52002c0471ce6012c7d18345069a1a64905836b000a0c6c082809b236d00161b5834d063236bc36486c50d960b84003804b1f46482c7cc80471ce60d147d7832700ae001402c805b00be01744d397ef29de26644cf89af12f222ac434926c86d7012c7d1920b1f32011c73983451f5e24e41758cc51b5d001e0258fa324163e640238e73068a3ebc193834d0d2e001c002805900ba1baca4486bd0d7651cc6d782eb06d6252c3fa87f30fa61e1c13080b5072a10442138fc88a2f190c244cfd506a7129c238434d808e39cc0258fa31066145c04191af069a0d4c06f84890d4146be28b808100960a4c7d1470985d661d44a345179066012c7d191af008e39cc9f1958b04aa145c7ee828f055a0ac47d787091fd21bec4d353e381d200b401593e3090d46be0238e7300963e8c419834d06a6562c35091af106561de0ca94deb0eb1bdc7ee5873865a0da2c38cb6d30df10d45a9586d86024f3a8c6c5d929ee174a2dbc5b7231e14148c645b78a1a14248c542638b6e02ee05d8262aa7b0e4ca1f428985120522682c5631a094a8624c92a0a59f0424a9e4a3b857a4a922b9ca45149611fc51d4537894214dc9678572b0d701c4125586985360bb419694eeb0cf023c88758658a0217a456358638a7a155ac30c6eb0cf54be60858492a5eb4bd497c420f82e6083ac2fc119029561762d38a2aac3358649074cc3a47a596a59acb350166330ac2dc215020e0912c2cc1790216092ac2bc09101f602d2a9ec3472a796156085961582fe5852c29c10724390db608186fd06d9614607e877ab09f05fcac1584d862a3312c25cc8f04be2c7a9c3c505270d61269928424b08f041c249565187de108a6a4c6a70d5a3522b06d6512c1a27d2b78c39305865bc2c22d8450822100c623584594e6101450b5843882228b2c20c08701120f7ac1fd829196560b6659982d194160f61d5953aac97592c65a57e3984e5f8c65a57ab8e4a5eaa6a8c6fd1aa160ee08794beb073309c2158bf2b06f0434c1ad59f241d60ce11a8ab8af571ab4bd558318552525ac17c173048533ee11a8a2c8da31b4436a8cfab05b1d7c65a582b8106020433d582996da0d9459558278bb6325ac12c2b304f1510e3178246a6970a9c9a5519da886345a854d0a90c5618a48ce50a9a1521894851582397ae29cc0968d18afd712e425d8c48a4a318f436d92509a1b043cafa45b7afd602ec2db85b91a195e7e05681d8ae935d24bcf574b9dfe2874aa3d54718e53bfeba58a230b5a32323f5c6291dfd1f863f087eab0432d841b28b1eacb732743ac8c9e87ef596c1fb482d8d2a20b2c0fc759134960762dc9540a8d751ac3a2581b8cee19e40455819962202cc50a55b78d2a56dac0bd1a11daa14148cd58158dca015402784c10a39604e2548518b02353148f38596ab53010cad4580fb01e17942f88d2eb01f348c2ef8d1c99cb603cc084ac999ca17fc2fd8ac899cb2b7c3008ce4b02332cc64385ff1569603e6598c23033a16742658c690bf6321a953c6cb254d2616662851a860b10f4182498393062614045580d8186031c35f959488d30154234580ba2ae388c0e68f50a78b101c05993c527b960260968d94ad830a9caa452ef854e4bba9eec40727b94c3614096c0918f12ec463930d24b551963949464a79312e49e453298dba4ca2c03c6b508261d12c02c42f2ca5600e2e180b3018a391a9abc4bb2ee24d5c289580183823842b90c1e11d8550fe2f885452e4250fc1f688e12fff1a2c3ab55d78a8a575abfece1f0eaa38f2bfdc5ff0ead5f2e0a38750ae5f12dcb9788e4a78714fc9e153df8806063c9ef51f98e2e1c4438c91f889cf0b1cbe544e189ce1a0427057f991ae225ca2043378dae1de414386f9066d5fde20486b50586207446c85b3031e1d1438a83eaafeb1abc38f85af0e891e1631d873b05861e12994c42b26620a1c9948336afe70adc13c57f19d6241fc0f38fbca4b71b6c92d54298e221d1222cc4cf08b1280e25d8a02a7071ca409683a4a57f55541fd48ab8b8e1acc9d5489f882e5774a1495df2705212638d8433103e4afa3c1c6db08fe18f43c188ab113e2124a81d50323a54bde97d92f6a85f16e4a1757ef85420da43fa87d30efe001c130429980960a62bf6c23514395fae2df85b68cb31b7432c57d38c765f4a316c5b9046a18b2527c6bf149d5fa635e97e7898a172427a57e58602547abf1c40b14595f8616095fea4a312ec92857df82120d14b46432584220c92beec5eb19e102c611980b103ad5f6e219843917b15f6621d8be6afaf175c70c4ad1afae2b442f88aceafaf17e42ff8d00afab1b9428c531782da040498b57d38d624972be8d26b0ead5f3e26594a8af9b12dcb9757cb88620fa2be4d1992bfe1dc446b884105cd57fe8cc95ff11ad5f1e2fb865caf8b1b9c1ba9764af87175c31842e78d220b9ab66c10d295557fe20996cca61f118435694592bfe1d140dd81cd2b8a4c3cbdb57c1886a0fa2bdfc0b31c59))))) (q (q (q (ReplayFast.packedGroup 6 0xdfa4aec17d0b01256e1db8426929f252471c84971c61252624a84a11c65250e36f85e90a8a12ec67585650c36143a4a0c2ed0376615a458c50130ca2b1c2ee8aec8e3b04249cd80e7098256222c3c53f0da610bcaa8871d1162238495d87570b0e0fb2240d2371401003e3cb883701aa003c24048c1822a4a8a413c149104e10fa3f0c2c106ca23043f09604927f1adc0c782c31d2d24ee07186e908864e8249bc5fb0c022b62499d50f2b55245601c80371b01243625b86d50a1d053e1eb95bb029d240e197832d21ed23ee7538e9b06563b0247bc6ab05820d9417a4367815e0d9c1794803805a00c40d547eb95de2a5c2178a9e8f6308749cc414b82c6052a349c6b90cde194a322c1690aba08042bc931111a5115e22b95e48b6f57bca9344fd8e4216ac9bf957886471a5434e8322803300644da43a38582101cb02806d2661026e34f84f880fb0d94a48407b838206b46d940798e921b2420f4077858e4ca202ec2c104be10348e14045850e496a020c5b71d8e3b242818ec4807f1ce4349401d8dca53ca00cc01d135a010439b801900f201dc01f804500f601f4b36894f134a265c370863b013624dc16086b1074625dc27e976100ba260c4c6897d1322156625d92572cd10e8eb368041132e026c49b86b10032253c16093210c76269439b807900ee01ec03e9719130625f4454889125be197c386409b80820e8c4c8966d132e026c4bb86af0c76269435d8019129e1b8439b92ad28a61d241ff896d0b96240c163869313190e8eb368041132e026c4bb8a4712b61c9c4d28019129e01e403b807b00fa4ab4a2983ff12da240c4ce8433071a237c40d88192576225c43087fb11d2260c1d18f4b0c22156204dc041134a00644a7807900ee00fc022807b00fa13f4bb0805d130626344be809b0a7e12ec956945307fe25b4481851788660b1c91c44898b5a5a5202ec5cf0f61010600c894f003a01044d640439e5237d40e0906880831d740218041148e264449b93b7091225dc4b689692fb6240c1c996f480871bac00c807700f60e1a020c75d00f201dc01f804300f601f428b80410d9246cc937831f07fe26444b682bf12064edc3a48433130625dc2e5962513190106b36875d003a0104022805d1266250c9db86a50e4e24fc47b893b025a170c23089c11e56172c37c86fd0c8a250228bd66d0082010c1b2851713c6258412f8f171006274a28bd66d007e01149db87eb121a097c4af88fb0a2e2572486c041007e258c48a89d5137e04b40598d848fd7010401f8043008a376485e8f170fd602cc48689148fd71fac4dd490d88c202cc486494589b64492200c39f073a380a00ec01d08010d3638f89a6803b00744b4401f886650ea00ed81f069a01ec00c801d051e1cf401f8043008a25144e197e9263e007c4bb8997133a1afc2308287264224dc85b8deb05d6437a4a2c019129d0d361a6873d0e6e0114c0f898d12b64c7c00f853f0b560e2c4cb86bf133224dc46a9406869b2514390873d00320114c0f894f12da007c98f834d0d7a265c49b89032fc225da4a2c7210e7a607c00f898d0d461afc2d589df126d244e1c58998921316ac39086b326fe22e2401c12d12251fae484812d12b91e1623085c113950dae29f8cea80bb2524b368944803746c43fc4019880226d4020801b003201141b5966d132e1e1449b932f00ba291c36489a5120625b44ad87490eba04b44c893b70b9625dc4c681ab08c227223c2c40106d659b44cb8725136a01e403b8041007e010c022880312ee13f49db898d13221d742d089a50496240cbb0897d0dbe59a425d87750f0a25b4244895b04be04b43f595409007200c4c3896890070dacb36899708020ffc48191ff1006256a4c3c9e512da0b0c200836b2cda265c392863b136a47dc29e898693cb10041b5966d132e12244ad91ff12050dae20089b5008a26b4c0f8721265e4c7c00f893706d6265c35e89770b8211844e5895b10060ffcbe4890293bf10bc20496f09397501c98a91be9393063c77a49c78d6e4aa24e1d31d135913f6363803f008a13142e684fc9383010402180451382118486a8f5704be04b447b49c1808200fc4a28915016604b46c949af85220d5a4d3c5f10e1d267e0249378933318ec974494b9e1a373c0da8ff6928f1acc9c4493d83f607cc7c749399d2a07dc73049199fe651b47c348698bce53fa419d52d0b151fce78796471ff11c262e296528c971b2c18f451788c202cc6fb44898832200a238cd891e0a06bc778440180f201dc03d807d13050e0e23f925280bb106c02e436b8d5a1ad44a2434d882e200a04dc09b13be17a44e443178e4a4d8a04dc5df0bea272a02fd44108024cb202ec2cf0d9255b202dc053009e1a7c34d836080b3015c49485fb124d015e2ff8601138d001e02a975e800b012c02388331f4639cc1a6800500ae36bc02d80070d7a1b0c69880591f323fa402e87091f5d017608496a8800f0d3441980070d7212247ee804b1f46016c1a680070d7234c47cc80571b5e136449e89c105d6190c7d787031fd1001e7ee80071fd261d402e4007800e016c02b8daf000a0d340238e7300963e8c158864b0c9a3f547cc84d9127a0bac7d781090705017602d80571b5e251c4e180b31231001e02d80571b5e012c7d188331a6201647cc8fe930ea27944e18643000e) (ReplayFast.packedGroup 6 0x1514463847f12e70f142b44957886651ba4a1c4b90b621622427c2b307651f9e1b58871109e11fc4a1436b8eb625cc91e88e70bbe1d5c345875d0eb625cc1b587e7103a1d243a686c90d8e5c545938c5712ae262c514495787fe255c12f91c31451268e8bb90d10c8646224b9c9a312e50fb61c9818f07d9268e1b5969c91ff063c47f436b86d6177c473899592de31da4c5c18f27b923fe473881d11fd25ce2ef88e712de32b21b5c97311ce0dac2ef896f12d71d746554957a89e308a1b5c36b0bbe239c4b7896b12ae181c2c185d10ba625ee4cd84c12ed925ae610818f144d255e473898a86d7181c2c185d311ce25ac2c185df0b3e255c4bd89950c0e17442ef88e70eba25bc655836b18ce266e20d970f269a0aec1bf8109209926562c186070ba2177c3ae896f05b232ac3cf898b8bbe167c4b7836b18cd25ee473896f184125ce2c1897292d71d742ef896b0c0e50c24b9c6070ba6181c4b8d1d90e9525be36c875692af177c473881d11fe0ffc4ab86d30db21d6c65592ad195925ae8fe92ad0e961b1c65290b718ad255e2ef88e70ead23febff83e891f31aec38248f3816621043f2944709c1210e260951902121476a49851c8f6f1adc3f28841016647c2338c7392ec516be4cb87290a7a58a2241c4830f6e00dc01d8039120216cc421899511f219c44ba86b30b5e211442087bd0fd2235c0ec93ab030e062c0c78959123e25acaee94df126a253416082f88ce32404421899511f216cc33889810e424ef4997467191e600dc01c86a70d6a268c49a86930cde19c4139870d26f20c2c184808b1d2e36222d7c6b30b5d23e648084110816104c4ac896b113e24d2421c71f10862264432932f1301210e01d803d0d5a4c723fec66f28111ee604e81a28f6f120c3db890107fe1044205841311e6262c4ac896b126a5764aee96ed033a09ac93989b308961d64a4489a28f6f120c01b80391302262c48087210b8a4f2c4ba86b30f6e1d144bd88d90f765cc40ec47b78d664c8493487448e2b1ee40ec4483933626ac9db8483130224d43648a4728a61d243a5859f0b96262c1ff803b00721c5447f87fd11f11c561ff803700761c544b7895710861ca44b893570d5225cc349866f06121c3238ac0370072063c38a87b703b1120e4c0938f276e00ec4d189750906262c2e593a70e9a26541ff87711201120e3558037007600f439c85a9108612e4b108995107e20f48fe886109064ca4161938ca71f4edc01b80392d3a4ab42e583ff130225d4480898b0d6e278c9ab818f271b1ca44b5841912b14e2635b9458a6f30df438653638d7e481c00c928aa6af170c01b803d28b24ee49945339847e090404552138db211fc2fd9212a4ff17fc0a3927f267128ce3378a32878721b429e9659078615a2935c43924d54ce62ff91fa8b5f00dc01e84b90b5e1392997c5ab2651139e20584e68ffb0e3429f87292c721ff41d2532d807600f439386488f6f1edc29f88612c711c5638a8713006e00e40c781d92a861ed2994c53f2c714c8601b803d2c014c7638f8648a62f07d40b083bf247256ec914417582ea085c0ab531588fe1b6c2f784bb0a8a212c28740198032606a234c01908d14c3e00c9810a437006490d530b8032508297bc0192e55479e00c91e689a3006426851cb8032472a3cdc0190f3515d600c8574997f006465f52e180324b82465c019119549f600c927ca4e7006493944c78032131a01ac0190069022e00c808aa5831b844424df7a21a4b024a2cdf7128a44bc26c9128928b13744a24df79bfa37e426b8df6a583084c9608107021e5994223844b07e60fbc974c3b924160d6a960d2c12c2a0ed2960c21327ad4aa60388242a4d70a1c935436f82c2507c1b752a3afe61cca269c32105aa0b4c0d140ab8156134a937c71f258149ae92d926b2e150ac614993ef05621cca936c23f216148e60b08148a46f128498b51bf8e4a4c3a8dac7352369376636b8dd8937712844dd51b38e724f0a4c1c1ef130546be2f79356853300ec14c51258d5e591287bc60725ed437e39097c685cf1a0c17350bd8e7258ea85bc5a128911976390865c9fab102cbaa4fa38d7e5c124cbc5b9132d0b7605482dc921b14a44864f99887a61ba02fc2c300bd212637088489e971304aa24f2b8e4a5eda451c6db1145210e35788429e2f10acb734f0d8d5e57224bbc1f112ed16de25485b69deb042ca5f4ec78b9e566a762c6d32f413a9e0789784800b01240024e9b8422545274bc17b02fa1cca164c683059138c6392962a9bd71cec99c4dd98d5651822a6c7350a99373e35e974e952f15149c749e58d7a54da4f1c5b128a914c636a853093bf1cd4b2049d5887a5bfa4e9c72928cd1bb639c86ec939717149df49c98d5258d24e1c01909620aec9704831875e20c24e0c2a7261526fe18587d49377183c322440f8826103c50349b5935a2ae42f5c5eb18d926b62f685e9154d1206240841308222c124d2c40b2e852676348868f0e7214fc9e196c6932f1ca4a4044e78312139a4c8c1e11ce126360f681ff1f11261e14d938d30e5260e02a805103ce25f67ec85051fb925de027805112db07b40f48e7292d3015402790a51d2a141484f49638c46187c852478b917253ac96f42dd80320b743c54961ab1216124afd70f269a0aec35e86e509825a0408692792526)) (q (ReplayFast.packedGroup 6 0x79c6d752a1809a4a82b64cb2106ca2d8ab63c12102a9393e195832f1c9d38fe37e8e3ea62f046498b56a98dfa3d92b4bd18916d9346e2f285db14c52f065e08d1a8bc31784bee566d88562db2addc29b29dd441eadd91070542431aaddc2a3054e430283ec29f0552416a832d065053a41f2a61d061053a41e2861c39b073e430a234c17708d14c06154964896970a8ca614a95868a202e156828e80230a8c1df93011012202c3d287d1002205221e8d5bb07a12a165a58a9508722a125a5c43d08762d2ab29c53f135523be23881c711dd4cde0db81bb1b0111c699b8470ac9f3dd47f981e71cfd591eb2381f903c607d47305647923207840ef8e6a85130cb4144493d927224f40ef81e51ce5550e50a89ef03222882aa0d5412a8524e6b23893d1271591e73b8f6d04023feaa65ca8b174a08d4500478fa3de42d2009c55d1899002e983854b0016004c3c74f719ee23b7c0da8d9ea8b7177c52945a39432168c510545782aa088a9c8c1ab08b200d21e6c3cd17c94df62a293912ee14b1e3949456a457131c91549098836499a340c1912a79162e2a285f30b150bd62fc85ab0e420bd4340877511b2239c3a2867d0ead1a062fc82f50a7e16ac390942d0b12062c34086890e8a233c8d897fb143d0bd617a87210bf21d6421e8435087610a42d58909119e4a3ca16818703164b1ca2d8bd8a58f10f44fe49098e8a49bc96342f58eb210ec5f7843d0bf224242d5853f0d2619bc12c96472c9e1ad49be88d7119e1f9494785890d22532c17a564f962e5ddc5805647885254c47cc870d06124f42963c6a30e7a4b1c652953516c949362d5964f249a4df2b22c1630abe15e2b20c25304ed58ee08c84a123e158e65558ab90be22ab2ac5c2ff0622562a054c0a301520d72b1ac1810b0124f60f0893cac6314f4b0b562b8a525e32b14c38d0be22674b0053fda7fa471cbfd5473a90651caa1fc18f287d58962ff91f2ac2f170c18b540b8a7a502a502c7250e522812b00c18f07d64af4464559f9de63fcc0e08db88f0715142f88943110621043f2959e8cd319a43c155c98cbe58c2acfc0b30d5617c490c94590dfa116ca7182f2ab3717c445c44e188c222443ef883d25be138417386fb2abd563e096825f1e3d2bfe8498f51035a40ba57ecafd15fd55b60a088a103be079c7415551831e20caaa1cffb0c5640faaa0c6150c323fd247fc4b911fd2a8eb068aa2a007406477d839d200554de0d981ad1ed5297614387e094ab29542f88a5ca2c345842ef85e51665458659c85db166d40ee8b091829fef40ec3158ff6aa5b14d4bc65519a04e40ac26c8db8aa2b10ac2198bf8aa2718f46074aff95fe2c5290dd4d1243553fe0da81af1e0d34ce084808a95cb2b645728aef1a4a17cc6994de59b2a383c1ce8de4a9e753cc7238d95037236faa79d4f3208e073c77d54f3836a06f47b554eb8b7a062411a93c4a9b7544c1168227020e022a6f5c0b30d560b0c25c961b031e1bc6441888710821f9495d84e32c0a1bc46f55491846a50bc0c59617110d4fc69f8938286a70d4c28c49c182d62702a40c53d2c52618a535c6d914d523fe0c7840329b623fa2c3c3930b0d51cea9d979b027d475e39291d72b8951b62a2978ca877181ca1d497192e21d32a33d1b10ead2f260e681c71e212f065e485df0bca2f025e4cbc90be22f0a68dcbcf179a176c5e34bd18e4a1ca45e84ae595b6346c5724adb8bf22b6a1d1c36507454e862f885f514794de69bc8dc920fe07347835379a742070c9bc53c38c5618a48cf51618c4a461244dc43913f901b6036889a9513386c7a381c1210d1fae3f58435151141068b08f470a9645ca809c55d23e12d065a086fd0df241025a0d00d0dee404a584c2eb1c2d2bb637c9130807f101c01f4a899512302a56ccad90bda179c2f08d2095b32b6457685db15c52b662f285df15b12a262168c4095032a045a0843d15112a0621c843b15012bfe57f843916112bf657e93c296ab2d546208c0b08562e0a5aad46716aa10e45ed5467886610bc5a75461a8c245b430c9080a8c318543159086a8ab10cc215843115354bee0c78a0299c726b45668aef0bc62b8a4d6c9ad19c543de97d90f6a89f063c4d55447a88e5126314862b22fd511e8488625211d50eec3285df0bda2b12a18d59f2b4206aaa10cf7b03ce3a12044c089010a160297ac6df0ead43de97a90f71a6500fe16186b7007d50260c589e2a7df238c4b753e38c86127ca4b53c3961e10ac5814afd886610bc57e53c192262202232c41908c94efe394981ca77b432489e839d1e7d4ee62c981a4a743600479f539ba36622021f4c2c708660fa29c7c07f07bd4e3636e9696a19f3d1c1ce90cea6f33c1c0e38d8aa6c311849b0942aa6ef04b405989e2a6af1ce4ac7532f807e4ca638c8930a4f702cc09685c31b252e163a8856324f50af615b82bd076d23161c689988feb17942ef8d1e8fe31b643698b84801b03d43fa87f10fa61e44462800d01a54c86167973aa63b043c18494f0a4d3012447a849726ed48f637e81030a7547c60b185792622052a524c5a71491476634486852d914626bed8b49085e2d4a276c6970d3613b4aca95da8f1f570426c878ea2ef315c1b28b58a1a317e42c549ab86d6177c9e047d99106221c95d8dea85130a6c3ec879501a6002c0068288918f) (q (ReplayFast.packedGroup 6 0x403c37d90488a5f14bca0f4dbb8faa579a4f6c9ed1d4e36ea478cd8d03923d6a3f9c7f311e246dc6d881cf1dd546de0de81b91b014656516875d144509ce13994c6884300e42104e5b876a09fa6bcce5b1af206d47414db7837236da12ac02b04aa46da28ec4c12972147427b4f919f2249f40f281eb1ef13e467fc8f8d03ee42b27bed54f29913b3e7679194862b10942118315076d195613686549ceb3a1c37c8a619cea2982797cf7d1f213a8e07d8ea280f301e421148338a7e20ca743cf2f1d0d5e1631794b89e5f5e147978fae9577171c2e28aba9d9f143476756a98a52286ab23d875035e06b46c3407babf61bf403d55fbabf63bdcc448ff4abf757ecc4481af1b1d57eeb238f0a9d1f5d3c74781c12d513dbe7b795fab0af101c2058b289e3b1bf478e56a99b52079c6ba556daada41ca7efcfdf1f5555b670081c11e65446637b86fd223141ae01592329daf288c62885c318e51f1e76b908e83a307447da81b91fe1130e27b86c7274e13ec2618472860f1b2c18386a080f701ec3e34f65a0e62d047b281ad20d546d639091b491e323c43f981b3039235fa6dbc1cf03a236da990c1b5037206dc70c4fcb8d960c827bbd32105560c7a481c9031eee3a040ff902a92073f2c4818e6c9f9707e40f98fcaa83f507c62850099d3e40240f98fa4a03b3f0c75981f320393d861a39262932326447b05337b0ca615c8425139805a5e527d8c6fd1f613d260d881ad1e9138fe0d781b31c75380670086f91c7d3f7e37c8fde9e673ccc37c96a88633030c18c9594a1c344e48704991932261fc78551a3861e56fa89cc6fd227126464c88f60a2731bdc89c50e1a25e1be48d1506b9e661becb5447f3a66e1fca7b0d03d1ec206b48514991838a06cc77b48a1b0f255b44c888a09ecb2d04839906b035a1be47b2490383ea3af247dc90311f6438489056f587fa1092835d00d1e5a06b483550a79ec238ec0da903ca0e7429c839527da08e077c7f2506783d207b47344fb5838a072c0d98ef09e4f521443e81a524fa3ed2780cf8d03fe3a4a76bce1f03823d326f9ced71be636140e38f269daf419c6e181cd1e0139d6b7a8ed71ce96236a629270b0df05841444df38382070c6f9409b8d32026ac32d86530de38640d79020b11706fc0e98db0b0cb06c40e598649ddb4cfc2ce4dc1a4160eda6cbcd971b823bf203dceed00f606bc6c24dc183823702c44c1ad038236ea98dd31b1cb5621e1f78424b10b27e41b289fca1c30cd4870588385a24c3ac40c1b71ff161fe0dc8ff49f233e4485781f71ff961f603a80710b010a261e08288b0f70d0c1c34ed783d63b5ac3cd56d1ef143a67be90e91edd59e60bb96c69edf3dbc0f581df20214cee188933aa66f23c477c81af1b2523be78581cd1b9911c64778471266e59e47754eed80f63bb2c3acdb503823bbac39ca9d046a30726cbc1ad035e365ac37c1c9036636da699c2bb1a6561960e38dbcb0af37440dd8ff8b03f36b40e08ee6b03b3e3484981f51ff1240e48188fab037100c2088c24817f07040e28e34817b02f405f823caeef0ebc18f524582d64912180c30106261a82b5cc23d01853d067a081ad20394fde34b93f6abfb1a54b5c55e7abfa5ddcaf38d8103a63c3aafed5fd038e070c0e58d92abfb57f40e281c91b11579e0e895e71ba15dde6e395e71e0941f6bbb907c9bab3c4c6ea81b51ff95ede254848cac8f06d46e6531b838207146bc518b8c7618f46a350e5886a4c6a368c6d30da1432e7d9913d078a439224fc49f0932462a862cf9518d53c7678e90c51e820e748654f1da18a0e6c1cc8f1c8c43185c3109174a18b431479c839f227d54963609524a0fb41f476c81611e05360e01c803b006e360a825c1e91ea53e06834907104063e027f4ca8306ca29da7becf7d03be07947f44f7d9efa07ac8254f8983ee3e22874c6fb2c8d3ed6051851e8a5f14bc29a8c489f3f43a47da83bd1f3d43a61df83c521d1593e7e98fe70c863e5a82dc3bf078a416a48cd64f12313a3ebdb8e8eac8f591c0ef81e51fb9398e0248e62b02307bc72f58018a3e5ffe28d84c90915591e81f81eb1eed0136024804c92332464b238e7703fe3db27bfc3bd1efd3dbe7b781e51f5d5fbe0ef81e903d640c2bbbc1652eed5cc608197309f3b00b4245404d809a012c7ce4e638096011c73157e9808e39c2805d7e9201607fc7b757e983f207cc7d34fa99f5213647d553c38c324f0a83ec16702ca05747c15065a0fa4192699c04f1a65593eb23964f03da07a472f57e19c7203dc6bb57dd87820f52751c0f101fa3a8a7d8c6f71f615f2615982b90761380670086f71bf15f1ebe397db2f915e86bd08e8eafb703f407b8d6caf9337340788e8eaf8f03e408080f31ae9099e13383b6af6f3e2410090a4af432634847578583ce07ac754577782d6057c76f5073a0d61bdc8394f339e661bdc7965763953a10bc55c576185660ae41db4e879d0e3e041009070aebf2a0c5b08b5f16ce228c5ad5705ae0a264abaad177162d5d3e7858ee503ce395ab9dc6eb1987330cc1642db85b6029c1ad541f8a52318a1b4d41f06d15cc607a8e8eae575cac58b852916315cae375836522ee14a45ad44a780aa129c0455557823207dcaab5715a4160ee2b82c75f13615bfe08a814cadeb07bc0f38fe8ade307bc0f38ee8adcf) (ReplayFast.packedGroup 6 0x4a7c0cf81a1033a188c35f94c5006a421485491619902328464f8a23155e17fc6b39174a153327c511841117494216a8e93cd04d6095ca4383b284db09b43494bc18996620c94042d785ae4882313c6230dd6320465090a9178245c4842916103ba45d42fd862722d545866508c81155e17fc8ba50a98c46327c5118d678b8a31ca5e0cc9f2d7a3072311c6232151257e1ee98948feb12045158b29081a2eb2204c40930ae2c442098c24881328544fc840914551d0615293e28e7f17a42f28c5e8c47183431145a599861cfc3a085a525e632046468ca1193e31449a9877511ce2fa464d896f085210e49c58b628e7f1cfcc5e87410e7e16943fa91a70c5242b23fac7f521ee2b6452a841108262f048b095dd05a61afc449c195112609ac98547418e7e1694999895f21ee469c8568d6722ea18a46318c81191a328464f977109761b7c2a28741110633ac4578429057e0fd23a1c2590d251cfe05d90830e861fd4311c61d0c4642aa2d2c5a50e7e3092870c77506d51cfe39f85a52dc26174c5e47f58fea4384696585d992a3224bf1971f2a795b8639f85a52dc143862ed90e0a10718743119082adc3617464a553da5ce54f45f845a58e7e16943ad8c268b4b1694b7098bda2e218a484256e1881650f63ad8a2c8b4b16943ad8c968e7f1cfc6408c8d183a328405d9575282a288a96cd6e10d251cfe05d973b317a4ccc6408c8d183a328464f92f3193a2fa4aba85450e7e10241c991d916421d5c3fe88e3287a4b62c5ecc9f183a10145d250d39ea645241ce90d2b1773a540ff8f8ea5031afc94058b9a0623d4c0da8e24b16b331406280a10a3d607ec0f8f8c85133b44898914b21fa0a247ee55b79846063c649531ba6363a4a792cdef1e4a07048304ccf9ea240bc0da8e229677333c0598b3aa00b62d47888dd3036a3fea73cc6192b6d393e2d385bd198d37a671e8f63036a40fa6b7ce4f1bd20cac1978d6e9bd337a46b94e4f9c9e06d4802832b065e39e2802ce7f065a4012727ce4f1e460cb472a58b5b16a3bec0d78d94b16b07040d68dbeac7f3f94b1f9046b03b62d4c0e58b7b16e07a40f38ec0b16f3f3c0f68e70b16b62d40f481df205d62d67bc81e31f9d412e8258ee8b1671b9429144b189621c32c4cc6bd313162c663c8ca508c2315ab4bc5ed2d2d62bec548426ad8b14fcb6258ad9daa07848234919923224921bbc37706f2022ac55c42531530dec1be808ab14f10bc5f758a58d5a437a8c7d18f20d1628e34b869b0e1562863ad8ab6b13f116c98f589d84560fbc112589b8d761c2ac4cc4ff0e15625e93786ad217a235ac4ac3db0115554e0969552a9c71b04a715891984610cc5b4465d8d5a1972c33c32f30cd60e62e2919924de2c8ac08d1c712ad5b8e01596e2ad2f177c574533fa67e5622abad575194157ae1a59262ab6f1854851433f867e0d243505105a35650d4a2e4e899d1262447f281e71da942ee0fd8e8ca0573ca488290bb21ba3e9c1e082a30255402e8158e1f036a3d3273dd00b1cf550868c498392d2d3ea624d829882570454095493d9f52367249cc93d127250840f59810aa9f3f7c5574833832220caa3ac1b5168150ee0ee8246a46f07ac5764fdf8eba2ae27d8cfb11fbd3e260909474958f553cadb86fb1f1122c64588ac728762b324e3c5c3138d189e3139236a37f16ac8df4e679cce57aac3dc2ad30f5594e2d09652927b061c49e4681885e1a02b33c7392ccd2d2e0b38b4a8bd717b42f55645892e59128ebc5a923ad55163729544926f17d449b49638c1a258a7bec10b1ef9127e251849eadff0574b7f573181fe5cc2bedc1012fb54d9e372936684e719d413942c9858a0b224c3c04b130d600e26a9802abff1c94aff52518e724942a35c72328d54bde90392f6b1273f3c81781f7230d39ee7508e6503ea39eac48c1eb03de39c2c38c1e503de3a0a7ccd0e517e51786563943b0bc110c6c388f990862309a183d595060d55de1159577024200d2c47c3ef0889622607f8101225d6206ab48224b0f3041c1254f5b9eb661e481b587f8dd660fc3ae96c8b0f306d471a53a1a14e14246bc4003895a000a76cc5a70b7a16e465d4d999b32073c76c51a59ada073c726518f9b920bac827513b945a286c2f48a228b6b288c2da8a1c9bd30cb46f44307860e483a870c7f51a7908f6260823c95db44ec57691a495772aec55f85c315a923c647890e089874e9c25684c32ce523c679981cf1c01135e26b91a11c8e13648c940bf817e23c2753cea7274228fc2fd8a529d4f296c53185ef14851376a53956f2b563314260943486ab0d541a784ea89b73a9c81e44d789b638bc26b8e3c89b7136c26e918eb0eb1a5434c8358ab6f42bc83886fb2149553e7f68ffd0df63fd2a2dd45b020203fc898545ba0e2040c852527da4fa516c0d981c91b7d516e7fd81bd1ba5346e5168a210be2287a533c37306e2022a52aca5514ce346c52d4a5594aa346ca2d553781ee03c471e4fb59f6a54dc7fd81cb208d54de0d881bf21593ed68439023036645d20e8d53703a23ed478781b11df13ed67da81bf1dd50746a9b81d103866202a9bd5371e0a3ed47a2553783a242140d69020a98f05ac0af8fb8a83f507ca638ffb03723c42a63d537038a3beaa0fd0471ed606b4856527d9c8e411c0d790aca36f1304adb84f49d4f)))) (q (q (ReplayFast.packedGroup 6 0x1514ae6407980f21d32234cc9f183a11a46508c7319022fa42e2980497234cc446f8b90a04b0a0492d4f03ac8e3c0a275c0c7241e533c27586bd014213d27fec0bf21393d268fc92769e270b64b7c4efd823e3d5271fce3f036206dc7894e3f9dfa070c7fe4dcda04a3d2484448599c7e3732336c4a30cda216429d434d991a320464f8c51069a32628f4cc8d28da32028eacc9f24de32628e3d68b0e09433e219981111bd2e063698b8086d30a9c1b44f5d88161a9c390874499e75b2464e44b18eea5fda234cc9f081630721a5d1c72e15098e511846909621e3c13191ef011233cc1a592ad2d3a1aec2e88f5d06fe1b9c8ea817725b616027aeca47061e0bfca4190050f3e43da1a5c389070e475416795691eba535487b9005283e533c1a4834b04513d762e887f323460742679c08923de098c23484b10f1e3d74b4e85d1219e0dfcb3184b104c63d743c792ad2f02568cbdb8cf2a19f5a742e892ad2f021aec1ba945305fe0c24401879f0d26569c86784ff25b5433e8f7858102ee348a7aed67923de12c40448389070e0b3c13195a308d21e3c7ae94b10ba2535487b8a89299e0d241a5822a9ebb098c8f784b101120e24364846907fe106c3a4859f31a5098e23484b10f1e098c8f785d325e649f47da941f061e05f4b0c426388d212c43c785d304c6568c9798f93215a3dacbc081c322e9274e867914488d3288c23489d31b75362eacf94ff1b9206b46c54dbb8b3a1cacc5b49d388d212c43c7819d13a64ab4b4e86bb0b2636ec37287ed26761604b018177067e5aea6ddc6bb23de36ec2c081771a460cfcac4822a9b771aec96d86e72cf2348e222968e99e732047b18c63193611fc5e0d09f1eba070471b49d3ab4647bcc3e846909621e3c4e994c5261e2f04af38dbb2956625413695a701792f060ce842506ea2f04c4796792d1d274e0ce859f1902328464f8c73183a102cc028be88b33108c212826b076d11a651184b10f1e274c8f78089070e0e248ea956908d216648f4918d2d22512c18790052bf614bc67949d389621e3c0cb91ef01120e1c1c48cc30d921d242c9833f2b12549c11544b18f1e274cc649707096216040bb8225144612c42c0817d1a46507c3f998d121ed5c1ec6489d30e565c1c2ce58c9b1b21cac97998c89e073c0c6e281b51fdd63664e98c9d23761cac7b18aec8b331fccc4a85989a4717449a68d230e19274e4e9929d8e561c327b1cc81194217ec63149d39446330cc6c8f63193a568c3c791ef31b64d549ba859f030e15ac6408ca1191a31cc369942d110a22043fd886d253a0ffcc6983ff08322e945f4838b077e274ac6dc5d129563e4a7b1d8d925e52f2671e8f6303824292544cbc91511636666195a323de1e3c9af94ab193a635e395956ca38f471c1f44d238ad6197c6408ca1191a326c6918c62a8db3144a368b20b1ab1bf490c58d3990232846468c1d2aea5052c68d34d2b552f265e48dd303863652c67c10d061660d2c66cb4120e606bc70058cba1ee49f2c63d149318e3f42c64caed1939631e1e090f8b18b3b0c8a491231fa243e4c37c0f530dd630e197833521c563068088dff036a3cc2c5fc52f193962f66ff81cf226d62de34b869b0e0951d687b9174a533460c37e91229a4715149094cf39a82348c2fd8cf289e7406c79f81b51c210c66a959298860f0c1c18c80c6860f13cc18351b79e6651d47005139a36e44e411e58958d2e1a6c26295caa0bf3fc40fb8f849d4b3a9482f90949edb43347f982031ed9624e74581fb1fe1620ea4c86bb0d920e02c34c08f30d161762978c690a4e315aa77c039006e362291ccc59192a4d946444ddd856a09da200cd8908023772850d2392141310662096e703ea39ca9e1c2a729dd48e69e19238a1434f0c8558615214110c621896e6b04f094cc12506d8c5241b2620c1f92dcd20beb908c41105d5c8637298009d4b417c75256e79d8640c40f98fd0adc3411c7f281f5312559fe21891891571222628c88890a3559060b1816902de3b7a0f1d64103c65c82b20d03103da3a1282fd05f2fde3dec0f88f74a473189430890a4a19b07dc0fe8f86a0db18947fa505f83c6077c7e8473f8e7e322c2f18c6c9f6f0efc91c4f01ade239726e3cdd32dce35ea692cec31fa2079c84a4c418956146a577c9ad1a4a2bbc2fe8cf497b762dc780967e953f371c0de8ff08cab1b1432a47eb8fd6310454f843b17b53e2e1e090fe9d23058c0b78f8281e703cc8368e9120ee3e2cc37905e961305ac0af8fb681ff03fc8668b0922253a967fd81f51f1d3446a9096411a2127ae4fe96e1087a10e44f548af915e3a92b70ca13086e27d2b5eca73081e27eaa01d8451732102c5eb50bf94fe2c3c2168b149d4b2fbca018af8915f2fbc2178ea4812b025404988ae9d4b10ec55042e99c1636ac1e08dec81ff03fc6fd82ef217d03fe17682e91bc103ceb5e80ff01e63a92b5ed06d01ea3a42a46c1611f152eee390871f0e462eea4d5c5451355119e2ae8466a90f1794c1353e38eba321a94fc19d253d3b6658d8b2308c22c5a2d1ced90b45231639d88c4a477523491d8b04a6671d745d5522188062e72841d08331794586643875d191516963a685a4a10b16e42de8c4a8c4f14f471845a5998616943118627210a45c494f819d22c145c664f8a2308262c82842c5a50c4e) (q (ReplayFast.packedGroup 6 0x145a6b0cc4f23b62d62693c40b181f3184a4f8b5a84eb09d46128275196a09d46078c8925ce4f2c62c8c6b2e1623944708897238a1b9c5f88c7b2dd22ca41ba95312b62197c96f8ca6981f09d465a8bfb99122dac6358bf124d632b2285c73b071a1ca4a4e427584ea142c61393cb1832303c6098bfb1829303e1ff841108122e5435f83752a624f347d1867905212fee25b85fb0b8e1acc3738c170e421d1446b88412ed22c44c0c8425138e386c60f86b92cc1142e13a8c27183230545a98bd924d630821f1c2c12bfd09d6285827507c6322a379d7ab1a4d0f8e9e5840b189a1acc2e38c6f0e421d1446b86e718be321436f92dd0c7a320cafc97ab2e722c7213ac50b279609d4205873518b61acc2e38c7d0e4214f43a288d711aa31b41f183930cc7501465743e3a572303c31e86db23a657e432f9531161d09d6285840b0e6a4f2c33186b30b8e1bcc36f85fb04ea1c8429e874511ae233c8d8970b2ed210946b089df07c6223a13ac6df17c60e4c217970b23f2239447095f90ede5b7458d926f0e1209d463a46f38b8e102c62e980517c1198e2058f491895142e2858b5f2796142c6458c5f0866102c62685c723f21bca285c50b16da142c5ad866327962d62331c6df08161acc2e38b5d16ce1c8431e874511ae235446789df2cb246c41f1970a869710cc1a5456597f63302285c5652796102c222850b0dc60b1c20584330bf65c2c6b188e50cc6277c7a4c5c5170b60145ef456598da102c2198565170933e6bd58cf899bb5eac632450b8a161c845fd8f4924ee10aca894bfbaa2a5b645fc450b858e1cd46008d15198210ac99882870d66142a5c2c4330dc20b1c66e8bfb050e495440d92bb257223a45c289569e93102c2e38f488de731bc6268b5f0e4249da368cbe72db231c2331cb5d17c6312c163933113be206a2b2d6d917c114c63688c8b0da232243688b908a5b11fc36d863d0a8a17bc25d846b1106220442692b910da144c287853123a615942b486f30a5a198c42d90bd2cce1e5416680d28da31b4465a86d11966309c6578c7d0b8a3d7446a965907262fca679d16722ca15747e046d199e632c405d8cf30da23092687c883235e4ae419a925a913b14f41c5872911391b463688d0f19de254465690c518d6325444184bb109a4ae4a814f29885e50fa687cc6b0bf632b423f92e72e162394426890d279631623e4c7c90b3925ce4b9925a99e7251c3ac8c9f97de31e421796d897231d64643499ba3c611aa4a8cc6b08d632524a3c75918451c263908723173d12d63ac8c9288d717bc84e434d919e4a3c46a87350a8a16ccb0843378806433a131cd0f16fe10ac38440bb9446328419b84b501760d3413194df13362e42131c337096a33cc05d92ad2a0e098c1ff969d0b3e1cf437581dd030e32046468b21174a1d9c63985451192229409687291102221c3e788610f7a15540ec81d50ade02bc11d434d896a02ec679826d8ba25a72131c33728a602ee67984b5066e4bcc05d917104c6537c5908c9b17d22d8c5c8826d058210e414397a7269909b61a68a331721098e05d8cf325e6327c0c39171191a2c849268c72817733cc97984b5066e02ecaee8c9f0e6e32046468ba517d2326ca6f85450e460e2c5b1940508724fba05dd2f301765764221821f04c641345c8426384c616ec2ea8950817706640ca81872152251c6408993191a02ec464877511b24754136931f08d600d24a3d0a9193e32345d2894718a1377625d92572ee1251e391894699e70cdca7a969917232d8c6408c6317d249ac64d4b81a8ce233a4f0c66f0d2637743994951abb2577420b84290886061c10985a513b2278496089509337266c95647e38cde1cca3e5c45b258d016ec3b84432eda547402d84c6896b0cdc25a8cc3083256d45c0852f28d25b443a68c81191a061c214859f11091d0e07b87cb293514be0ce9468896b32746618737066e1b4ca298c81174a14bc64692f30a8a1f8c363937518e6167c5f4838b11be1d5c21c8b630e862204bb8858918c612d49ed4743974a31cc394874291bf238c470969323651f8e6408c8d0a8a2c842068c5123d216c44a186f71106225ca208c990d821e0a297ccc3066e514c5908ba519021cdc9af8c5117d231cc8ff838b0a7a1ca40968c990d821f8c5b182d930ee110cb0e813d1ec6318c2978c9b113a3d323f1cc730e5214f45f4838b2dfa1f8c3a1d405193511a626093da866f3074650833708d231cc5908eff080e634a234cc8108d20cdc5238c73191a2e9477f818f08060e34394941e866f3284234833726ba320419b846911be4ab41ff8c7318a22c8464d8be90a7a0b0c31e96e923ee206c39287e519321d0c8e148df866e11a4b528b55148e4ab41ff8ba516c62e4440c88de866f3204234935f066d2e4639d8c73174a326c29e838d0e52501219bc469066e31cc64e8be918a22c84b7485c3080e0b0c059881b23ca1f948e1960509c21bf464c88f38d8223ca19bc33708d255d452386c9059e5874b75873b1ec61d24a2587572e2e0ffc470853d238a59545f4978717490cde640846926be2d8c2228b5504c60cdc1c08cf3223e31cc891855b0aba44747d395c32ad2446c2a58f28866f2d542348a47058e512c1ff8b911036492c95c8c9d17d20cdc64d541f8a8a232496dc73b2d5942760c795d6a113) (ReplayFast.packedGroup 6 0x32423ecc7290a7a0e342fd873b117a22fc47088810eae42744a846e398e226042968c768b1f488462e8b9d18c258a462f45318b9601e2258cc5d173a2c6462491ff18c911ae3ec846a869714c41a584b116da2d749db8b610b1e2d0c5ad86df0dc61aec9d88b5b0912221c95d86df031e1cec5238b5916020b0c49f871907d51b8e5b7989104ce2dda2c7cb5b091214fc0c7851788060e3439492da89630d2c25893b718fa0b1c63686e31faa316c64b818f12622c0c1c686b72ea62eba258d3b7069614c4258859f274e145c2c785ad0b865a74663458f8b1e16c4625458f886632ec6808d0b2e5e5c2a28bcc5d0b5a170c65b44b18696145c1ff8403080e47f42c784b110922e845238b1c909310cc29e970b19d6239462797cd191d163e5ce8a471631145e57e851708660b1c2fd970b282a0cdc47091c524aa5954219970b11ca1b845fa95f9171e291c58644b1886612c44a6818f19d617d442444b18866336c2588cd886974d7c2e585310696163cb4e8b888b1f0d2c2e594c5274e11d45ad8b5d16b2170c5af8b650bf65eba1a5c5310696172cb4e8cb28697163c2e58597030e5a74634834b190d14c69db8530929b2ee45238b308a6314c476281dd129a3f545a88b7316f625545bf852d170d2d461638c5b0d522c0e64b8c7d031e4cba4a6c1dd16062d844a68b5b16be14b45b34b039d8a10cc58183ff080e512c58b8b1b163e099c58e4b0388660b1c57e85170bf65c2c6b088e10d525a1cbd94afd981e317a298d35f0a62172c76286eb274e01e43a4859714621a8c1c0983f29b22bf45b88b032b5e2dd257ec73b058e316c6368c7d1952170c29489338c7659c2298d35f0a61163e1ff88d08a63172c03c874d0b2e28c41ff8187033614c45ac8b5b16be2c045ae85fb300514c61f4881b0fca14c41a58b1d2df63132298cc492df62c62070c7110b1d000e00180e11849099e2f8938084c706f480d40e184c602ec07095c701c6146cb1985d725221324bca8630847b579428d40e18176098c001826717160904976844501c218c4158859f0bae2bf4368839316a252f464f828721e643744998d5081c34bb4120862f0a6234a40708215042208f4a498c95031e40bc8188f75205216b46824d29802a44e264fcd291a9e50fc69b4c078a3616dc1124b8b8c6a167c5c2ccb512674bb4b8f8c8916d64b0464a426784c602ec003800304ce090411f92ed088a24cc31885c917160064a5e8b8523760844a559523105a146c34e95a9063d2e2e39991bb0c621724120821129565f3ca91882d297a1a745c295fd2c7a0c7a5c2d345084a615c88549338c5e58dca62821104e75e5428d426784c602ec003800303ba4bb42228933032e066c93693c70c6e08aca5796c701ba56ac65f93790f8e109421192f704e609c41ca83db04ce59cc14a93912b1640ac37e8cb0926708a411395691266362a115c22b2d8e08a25bed1e70b392de665f863696a30e4c5c58b791e522df257ecc0318222d446038433096114c6b8f8cb519122dac64a8c59086616c496044b1831e4b02198c6b30b8e1d12001cb85184e2e1413180bb0662322c4a38afd0da2111420580070dca175c298926d26c618c421298b50962000cb3691dc95fb102c9e5853127960074ae197cf2b560374222800724da4d8c00c84250e1a4774b468afd01665ed46f38bf2970b098c05d8331170a251c00386e5146649b4368936318261094c5a8445231210248ee8353ab7a0d4a5c2c26301760cc40038b852cc658cc94885d7314662dc31a89c30c612e1622291890816001c372926d0da24d8c21298b5170a5d242eb9156970b102c00e85652b8647746268b851895251e071882d000e49b441787ed06ed1b463728f4b0d7a001c93693a92e1d15962e285c718950d36945821110590cc61988cb30662309c198826317e6322c63e83930e4217147ae96d9069a10ac64b963316d901b6161806d2c0914c62b28b70896330245fc8b0f0a8a12c4ae643318eb2251c64f8c8684eb04840d542638a6202ec13a8263066232d43688c249e9311fc31e8545264646bc6ee888301920afc95c902506c11b4664a8c89031e54f2198c2750662306c60c8c152f161dd446c97691622466460b433186621b446458c6d2f161dd4bfb976916550cc619886d18da216cc7a48c5f25f61dd4bfb976916393d260c785b308161b9c464877511b25fdc937976925ba2c8a68fcb1918ca19bca9846d184ea31fc4a886d08ffb2c7c3fe8c8e92a310bc5f3426384c625446124d0f8a8a16c4675847f0a8a16c4687894292a3098c05d853104ea32d44a88cef191231ac235877511ce255c5b5495199de347c5be895711c249d44a84d27a4b62d5e19a94268b1f1c5c38c92db0b1d0cc613a8c9684c702ec29882750dd6098c6938b57187e30f461886e30b6617bc25d978b11061dd442692b911b25f8c9378c210c7a11fc8e9925b284e143c14f8331019a277c3364d2784c630641318275182a306c2a285b3231233aa131c2751a4e322c2058c6d04c616cc0c785ef08d6480c3ba88d92fee49bc5b6818f2d5e2cac654838d0ffa2eba131c40b04c63022693c2751a4e317c63f85f50816476c5af4d279a4e3d8c7a48b609ec7102c2d9918928293d262fd840b23b6255c47091c526622f9a28bcc7f16be31bc25d85f50a7e))) (q (ReplayFast.packedGroup 6 0xa0460c80bb00060cd414082750696038cae38b111826305cb198c1b0972566c44188412522146c4e384c92b86307caf2939c869702ec0018335050209d49db846b182e2c445a982c10dc2304c35b873718460e041b2834b183617c425c959b1abe495a1a5c5cb2c6e53641c08c1716222d4c6118c1306ca6064b07427598321b249db8749148e172c1a587530f6e50d426683e91826305c13a8429184e566c13386e311021a143ed4275ad7609d4aa547b7948e111460b8c13184e17c4acd91890f6e358c44087db972e2f749fd91b28f6f17c4369918927011d4e36487490b96306a371c6d304cd0a0619a8003017611ac371828119151bc616196050fbe4a3c8f2920085031b8c05d8003066a0a047ea87530de20a045238baf0f6e4edc62d47b78a8a063c40047538dc631f2378d3b719662cac62d86ab0586063c84485b1097202cc37846e38176000c19a846b0dc602ec001833505021f6c3a993b70f6d1d4e14087db0a7e063c2d688c9276e17c43ba88e712ae221c95d88f316d22c9c62b86e905861adc059898b097262d46ab875326ad23ce140818f0b5a4edc3698885085e23cc2038b0a91e716b45858deb17bd1f6e14087db148e14fc0c78ba1276e3134400c5172c351f6e14085ad0a7e063c2f888c90eea145c4738957148e2d0cae38bab17361b4c133842f17191b8e05d8003066a11ac37147b7831e321c6268b1d0da616c401fc4b9007e101c070471996ba0cdc5cf46e38176000c19a82810dc631bc9db8c790b061b4c38c46e398de1b243a583ff0e92167c14089352829163e2d686e285030a04235c6bb06975c6494582bb000e0d2a140c28108d6324c2e59637298a4d7c9d38749033611d435d86c9018a315cc58858f164d1a3e936801888d70a0463885cb0e921aec63c434ba5161fb493680192436115caa2428186960a049ac8c97148e4edcba68c4f163e101c161846b0a175ba45f3446b8166206c8f287e52c0a470c37e84e111e6323a1b9c36516bd0a06140935918fd0a061a59359192e4edc9ac853d189e2e8c201872908d62d84140841f163e47f41b8d1ff191d0a0637480e326b22e8c1c6898f00f250d426484cd07d2142caa5822508520504b418be710020f24140970906e20dcc5bc450b8e76061ca6095770852324469f83e688d7100c21989810a150fa6071862f2ffe146c25598410e650d2e23593b7148e31c42e59637030e58cc63e834b16ba0fa46258b1b10361f94b7d446b80f2172c638434b880e2c6a19ac34b000602ec23583351862311461e8c370a7a5c4c61f84bb0bde16b499a88831102218442093b7255a30ac1ff868f18864c7c349845b04b24b1c3db8b99148e2c52347c461138e4b1c58a841d17310cd605d8003069611ac3478c190be2151460a86df182e12242d68883110233ac95c886d18461aec610847f23a6496c8d785690cbe0f1419a87050dce2d1a347c7db0d1e30ecb898c388d1f1a3c2fd8c1b276e172c2cb969d00f228c40cd8c2930062c4a3edcc352e2630ca347cc2f2e2630b2235c34b000602ec9db846b186230ac61e8c370b861f6c61f85ef0d1e4cd23edcc37276e30ac2e185cb298a165c9d3874908ea066c62186c9018a1184bdf8b1488d74edc60a8c191826305c2fd85c308d6306cacd868f91062134486847f184111ae60b93b71826172ca6293a708ea5ebc60f42f78d560d9416082f68697000c05d846b26de0d2c9db8a471faa1a3c63e957f192e063c5958c5b05861adc9288cae8d1f33c466f8cb9165e063c1618bff072624c2235d36f069611ac347471998e2312c58d85b1080e0b0c01f87192c011a3e523868f127e256463f87db110e4aec58e96e917c9256636f8a47276e25640c785ad0fb62214441842f17be2c2c20382c3265257e24acc5fb148e4edc6278c91163e1adc31e82c312a25eca49fc93518de5c2c4cd8c70926b10bc5f1468f98d25a74956859f07fe317c296941518c114b62178be088d74dbc1a593b7148e14b4ba6846a8a5b11ac0ee868f0a5a101c49a8c7f1bd6313249ac2c3080e24d46f5926517ce20f48f28d08926b313c5ef83932c0114b658f8b1d126a14b4592468f98c22c643718c4888d71b4c62e8c6f18e25fac58d818f08d5163e05985c31c590d2e1a5868f0a62163a45ec2c32e81163e9db80790b3e163c45e8ce91a0e34844a68bc6917b163c45e8bbf17aa2ed45e692ad0fb6107c5e988832b9254c245ec58f292a3f5439d838d12b222f40968729127e34ec66586e7255a107c69c83750c7a56c4bbc948092b31f6468b458f92b2163c5d08c5f18fe2536201853f127d163e2c78bab0fb32534956458f92b214f4201858f0dbe24fc3ec89818c7a32424accc6f173e2556201838d18ba17ec36f873b18f231c437394152c0231dc21486831e912536bb4841e8d1f1a3c29893b71faa25346748d071a422f1cba3893e929b31f45d78fd5292a22f464b893f8e520e340c792db0fb522f66788bb51972063c1c6872925b64222347c1dd0a621a3a424c63b04be4fc2371c4071bd51a3e9db80790b3e1a3c6378ba118fe31343948403071a4fe2347c58f0dd61a3c20f923b23fa51cc3718b9f160a2e8c6f58b9a8dc71b4c371812d1ab21f62347c58f0e7a0b843478ba312b214b4ba8468fa8960ffc369838d0dc61f64347863d2c02) (q (ReplayFast.packedGroup 6 0x15142f8896f11c232b431e978718f50fa6019848a869b10e45c09198866302ec022800306620fa42c185b30a9a15041a6454d87d21d6439a8b91175632ac2a285f108221c8c3878c572b8e2da43fe8bee87d30fa42a686d1000e49b49b18427299a205c1a6454d8eb253d46494541800e49b49b184808663011400180bb053e0cc42c185b30a820d3637286d1000e49b42eb9363027e18d421398b504823d14990868f069a40822a0cbaf1966000c02283310b661a9c6578c8b0c7a15142a68bf2866353d464b405b80b62fca14fc411175d016e5d78913195101160228cb5008a322414f800300b601142a086e729be061c221858319de0b642a28c6b09761b7c2c88883066232b22a0cc8929be061c2c18cef0a8a31ac25d86df0a8216422a1c47f0cd11506441884d257232c46568f952a05143eaec95dd0852061c442429f808a32d4022829f19110b2616084bb0e7233ac38b91b92e190a7e02d8045053e16b463d429f80b615140228c6b19d603365b5843917e1011602d8003008a033414f8c8b18da17bc16444558dce1ae4337931f25264a6c22a42c9ab6a537c0c384432bb20ffc595924d18f90a7e00194df030e56d41ff84432bb20a7c62f85f5163a4934637429f8006537c0cc81872b6a0ffc221987705b216cc2c185f11192220c3ba88d924de0b2425d86df0a1e1b9c1988ca313421ae4337931f053e4a4a287c00329be16cc0c388c90eea23643ac84432bb20f32164c97f0ea6319437386b90cde4c7c350829fa3961152066c003008a110c14f805b008a03346458c6d2ed25e2c3ba88d90b662ebc9d586a71965033600180450886016c066829f884e4e2a066c0cd053e5da45c8429f8b661ce42a2978b0eea1d64bb48bab0cc60e2c5f740cd98be0b842f887532f8a347c5ce8c490e3e1044387404580b6000c066829f18da322c5b6978b11064ae45f98045195d0a7e2d9829f18be17d42878b5f163a150425d85b30e721ad4c0382c90e26220c99145418bea12ec39c88d7119e4a3c2c487170e222c72287d5d92bba10a40c38a030eea239cb86429f8b661ce42a285f1053e12ecbc58ceb110622043ba842910da2364aec92b90a1e2d242a08b668a1f10e42a18b0a853f17c42d98b5b053e2c64287919918b9143e37088cf23621d5c21c8be0853f5764aee8429030e1a12066c05b0fbe20046458baf18da16ccbc5877511b24eac33e872308225d9c9378883257221342f784bb0dd603345c3847f23a6496c8d7850f053e03dc33640cd8b665e2c3ba88d9275619f4208926f1102218444192b9109a1c8cbb385450dd6033468a8d47313e4b1a066c5ef097611fc8e9925b284e143c14f80cd0cd91f2e654931f0f9631f2400c05b0fbe322c5d785b30e4631b4bc5888311021dd495c886111b2501c9d586a71a922cf48ce8d1730c6116ca94865f23a635323efc05b0fbe200462f8ba10bea10445f2838b236a31ba400c5b30a8a17c44008ceb10922d0c21c8b8c90935e2c3ba88d91102218444192b9109a15142d987390822198c937838b10924c7c22d92c717c52126651847f24b62d5c5b24801973a17c42a287390e462d6c6338be10ffb1b8421c838b280a5b923efc05b172216cc2a2875319d61d645b487db88722fba3a9c75918d11c4635a925c8cff11fc693466391b21c8c9d5867f1165150e35a82c98592601a2a0c47f12e50b26388925c80b7000c02d82c91929144e394840d10910b2665a928508862fea02dc0030176016c1648513192d13ee35e84fa8a275974636819d2bba5a6439a8c5b18fa2db459586b3096e0b048cc88d72c4e32ba164c05b000602ec164875918c231fc6498541189e32442898c7123322c7cbe28b6124d62f9a289c51318e115062fd86df0b8e1acc25b8c710e42144c8cc8745163e1ff41ff82d32bb21afc9a784292f61144e2fd88d711aa4ae4648847f24b60f0c5f3433188fe213495c8513261a496a164c735033a597494296992bba10a416483310dbe1504b858b1d189a31bc5af86b5058212dc8cc88d72c4e32122a0c8e10ede1504ba2872123321d143598b168a8323843b788e51636312c5ae86b50582171ca1489de879b31e48cc8b2686631d6462e8c4916b631a458c91990d6602cc16088d72bfe1f9496c8c6485930ffca66405b800602ec02d8c972cba4a1422183e9191631b41988b4517662efc5c985c70d661c84164874486631c8c39a8c5b18fa2fcc455853d0716198c46a42c991ae4ae40228bd280b7000c05d83e90eb20b246308c7f1926016c2218b6117ce49ac648405b866232445f3926b16c25f14213805a866317ec36f8ba307d21cd462785c70d6622ac46b88cf23625c2c62784b70662109ca1b8b1f01665f5a198c84d2ed22d84648847f2c4e0ccc28942c98eb21cd4b2e92850852110c3a98331174231345af8c6f13122f9464385c70d6622ac096838b28d6235c46a88cf079e0f3442087fb270609643498c830c76449423089991152149429585410a860b22198c7092e1623843b787db06622e6a3edc8ab0f6f2d645ef926b18a91d4e3ac8b9d18be31746248c690a7a1acc4e5845b08c24c7c63246e38bde1ce436d8f488d0b317c9608b5a899b60e463a43e987fe1044a668ba286972f5c2068b3e8503505cb7d4275818a031c662802900fe515a001c281184e) (ReplayFast.packedGroup 6 0x4e9c9db874909621aac34a82752fd616444418841051a2c5c6258b9b18a65d34ac797d32b1a2d62146c5b10e2109d61b88c4e8477151429f8c6e84474e9c39b83e3276e51cc258822318962e6c6278c5317be122429f93c0844711b41b885b129e651f487382750852110c4c8972b0d1d06661988281000602ec1f194530d0a167c2e787470a86088ca6c9555030e0f8c236873707c207740cc8c4b18922e6c6268c4f18aa122429f86df0e5204b444297eb0c7a11fc44e888311025b1445f884d257221b42b783910cfe209c2b441998332061c37583e308da0ffc39e83e103ba1494bf585911106221c3ba88410f7a239c14686df09ca0c9c22a92f50ece23ac45288230f9e10fc28786b70166138c0ec81d70a56059411d44e58b22221c3de888310825fac39b86d10d6e02cc27281d908b64c7caa98752851b06641ff83e3163212c422a828c8a4b318458f8ba318fe31c41b88c91016604b498f847f1ab63632111c6eb05021d1c05d85cf0b3e000c1f1846d07fe1cf4111862f28fa556c6f4876711da21dca6f852518921edc626452588da1c4c39b86d10d6e02cc1468d951aae390c36f852502d215ec2bc812d1bba0b045a14713963e2e8c63880b33011088e14080030e8e02ec2e7859f07c611b4111871304ea468cb50842908865e6436784b10e2e1d5a111c46d23ea04fc09e807f1d2e00a4c3b80e90cde088c258842925ea1c5e47092750e2e312c2448c4e8e2f11b41b887170da10dc658f8ba306e231c2389c3e30e251d4e63a8b9f291e2d7238bc6df0d6e10a4164938116b90a3662f8b5b18ba12c4160959b0cde1a4c441825905191b4658c8b1d16022c9436f8d0e8a871d1c2e783e328a61a1436881870a851c56582812d1635150e1f183ff0b9e1aac3a385430d091aae5d58c93164e315c9bb8c788a87167c23687370e2a5fac2c888831082213438b8c49162e3134355854318a91c5e38b926518be1e0c258471796322c74486847f16491c566308b1f1746313c6389265016604b438a4711a4ca3b644e446d18da2167c236871728fa37a4a6f846d0e6e0e04c6086fd0e211c5e368846d0e2e110c13a90048e2f1b442cf83810e2609d406280c7085200b4015868f2aca60ac7b2471388da4012388cbab190e324c5b48b2718d2315c63c86e1058202cc35b812d1aa63772368c13d006200bcab294728d1f324c6348d0319d51a166368baf19162cac34293a71952097c64b85ef276e316cbcb8c7c8d0b167c2e785cb18b6325c63e949501661adc2f7977123fe58ac4418ca919662104c4f96208cd33cf470781cf229d198ec5e8f3088db11b42fa85f118bd1646bf5858d0b2216c42a28c4c8367198c33481c9036636ca334d00f035e37f2331cfed20de06f46e14541aba215040e481b31b6915062a08fee8c8f191c79d907903823832323d77d038a07246c34541837a3712236d71118c10cc6140800306625b44a34940d043e20b2198c0bb05020cc40014385870a1c12235d5552bcd104e3f983ef1ea90cc623594530cc6191c2a683810d0a19a41988b6d16022da45af8b590d5602cc2f885450b6263546ff43318e720e0423687f1082612e42a08c8719562c9c2f885450c7a0b0435b833088272f7c58b8c4d18aa104c8bb8287058217c491245418a822c2c58e843904ce2c6a334c66916c11a16a3e8cc529b2301c31b446d8e7232bc5d78c5b165632cc31e840d08d919a65d18c9719262c7c5f38c91189e103421c8a5c8cc71b1c2e78ec72c12524c4c246478b960674b1b454186ca1ce40598d551bfe11b42f8840d1741143e39c8b05163a2c5c591838b0be2151431d8727273e250a209cc5b08722f7a1f1c5cb2d3d0cc692b8942850302ec001804506620f8c001804506620a04209854d07024d1428785410006011405d83310502104c2a6850f08524d146448cb117e232b45b58b29050e0b0491285f1192a5974a668c5907fe1f822a0d2851912033464a85f12245143e1408cb488db02cc25c8dd88827576444f95dd0852110c0ce8c95196a1fc464484130be25f42209ccb117e2329c656941116d50d363728cc5209a62d2140c003066202ec0228281069a0f8e3728a33000e19a4a7a97a90c6a18c4120857d197e1a3c38698b72ec21464245803129910d3602280030cc6000c1f1834d079b1d645b4434d8dc20d343ac8b9117de17c421c875711c21dbc1e6434d8dc20f84209875917de324c63c8ce50699104e3ac8b2687c757740ce87f10eb22e4464985b30a1d0a0619880bb008a000c14089470da228cc003866916da2cac62d8c7d07c632a2140c0030cc6000c05d8647307e32cc5b68b2b08260a0464b85b30a8211b43f288d72edd11b6160955f11ee5bec056825918b61b0c936967d0ca6524c236867524351506654926f11ae4ae42a042818826597463e8c5b05024662323c003082e227caee8bf319662db46548caf0e3e191c12c96ec8a9b110c07187ef0a9a24ea334c6e505a6105caee86bf24f2224a331c44301c61fbc49d95d90a9b46ac1569791045515065f98caf282232a2198c331017601140018cb50a9a32245d68cb1128e15022a6c003008a0cc465a86d319122eb45f8838b195a18f42a084432b8e4a1462c8c9507ee1aa425c85b10a8a17c40c39357133a31ea2a0ccad17e21cdc06694f5192a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc24ad840458a8a554200bc04504b6005c0cc92ac802f096c0ed8045002e2e8462f873f19165a74956859f07fe321431e827528a60a3462685cd18de31fc111838b17c90a3658e87370dbe2e8425b852723c21adc059883d108a46c442396230fd21d5c28882bf066610a40648b5f25861b9c1b1836105e6548412f8693190509d695683ff17421aec60c841f219e54d45af425b83b6011400b825b18fe317c643827501760cd49db9453047631346458b1d0a5211b4bc6427583b6458212dc1db22c2011400b80bb07c60cd20edc275051a178c0ed8baf0dbe096c5d185a7058211fc5d4425b83b62ebc1468275008a2e7c2f1856d0eba2eacb4e85cd17522e6c23f92b526b5076e12d8275051a178c00b81db05a215b44cb93bf10ba215c16a91ea85a3178c63e8c71182e169c38c875d12a9076e022825b04ea0a34168935f0bc60bdc0ed847f12d64ab420f8c21066e5da45b342f7932e218c4268c5b26b632ba168c25b18fa305c13a828d0bc61c64022875d0fb231e212dc275051a178c16885a704b62204430899718fa1b7c160847f18ed0b4613a828d0bc601141688c7103b60b5623f8c9085a3178ca29935f05a2265c0ed886308fe210459291e118a90b4658d8c772166312a146c017173a09d41468c6d0e6e31742d7863d18cd0a361c58be084eb011400b80bb00060664a29827507c6499c8fe8b9d0d0a2c145d18b9f17362e9cbf5974d2d2a493c4e3427585a209d42f78545008a066405d926700060f8c00b94530d0a01148fe92ad0e9a1d2c2cf869919d610a41b8828d07f258ac20681870d5509d6022819923fa02ec933800307c6514c13a42d1808a06648fe80bb24ce000c00b94530961088e9cd9334808b088c5d68017008a088c3ad8bae84b7169cbb84223802e011439f825b0eb632248628222858312ecbb8937d11061894a73425b802e011439f8c6d191632bc23f81db18f9088e63d81db932e50648f5418d98da11fc65740cd819a32d2057cc4b01662c6a02fd8211925005e198801704b602bc372818d0eb64d34b8792dd06c6197c0ed841f255a329c6128bad00be2ca20edd70f0cf21af4372934d108613049ed837e831b096c05780170662076c3ad934d175a32241ba85e516d60cdc0c68c2483b71b9426092ad26764d320c6c6e524f102be057801727c60cc2057c18d0662005c111825b098202bc363875d0e96324c5d58c79083e265c9ed886516d21f6c1b5418d8662005c2f2822304b613040c694350eba514c64998912b6e594c0ed425b8662005c12d82c10c0e09b4198801704b60b0416882f705aa1fd43ad9239184a2ca4443971f071a22f216ac7f5084e1d6c30385bb0baa325462c9239165202cc3ba8e1906d610a4a1b42d18662005c12d82c105a20b521a5d81b172a102c5d642d588460cc430385bb0dca1d6c9038c25301a293c5c242d1a9da0b043ad8c952472033487042c18dca132c16082d10d764ab4b4e8ba10d420ffc2cf82d518de04b426594f5291230645af91bb071a10cc19b81870c325562168c2c10eb63222160c4cb0dca0b0435d92ad0d420b4416ac41f033a542a168c6e50996115435d86a1255a1cf42f282e129ea522499d82d505a2076c3eb95b12d4646ec32f8197272211e48f5886f10d64ae442f88cd132e5d42160c4cb2a8a181cb9b819d2956179421182c10812386c1a5875b18b10d2e059875b16510b06265948905820bde3ad8bac858317943ad8c25066e2daa12dc01706624f8c111801706624ccc12d85a30eba308c64995b70a8a232428b8c7884b7005c198818d04464ccca29825b19262c9c62b840d26ca1adc05984b9110621043f2945908b60b045b487ef12760d8ca9082f304be59bc65242c1881a1cdc37082c1291e470ca718ca484b71d741984223802e0cc4a7a93e32c6617940ed93330bca265c42e875d2362308c4ab8b6883b71c6460b418d866202be3038cc280b70d2c2078411160d005e0ed822306622ebc6458b2b192e005c372805b0d764ab420f80af12f6316a057d36511061c1444b865f0cde5104654405b8a8a169c39c8b2b175e32d4a0388d510c21f2c31f805a802f0cc464581db192e176c2a2822316560774659952d18b60e449aa8b2b191615142ed8cb32a5a316c36384c1175e140420f83e127b62db4c1f8c7d0582176c2d3840d136626dc2b68729025a265cb62886310ba219c25f84bd0fca492c95c928f0ffe01f447b82f72a7e096c6548259015e063400b876b0ca620943ca865f01aa32bc242877908810fc633993a487d7156c2b18fc483b7132c1118331191610fc0ed86bb0dca4ab4350841f07e2542a0edcbaf0662322c111843f18fa265c43387bd10ba479443187e5025a16e4595840d1966139420f8c270e9e0e3416193d918b60fac21496fb03b6061c5b6822f2a9513966598b2b033a1534b488b6d2df6316a21fcb2b175e32d42df9407087e2352111c3310446309c5d78c8b0e760e34657863d0b5e31f222ac04f00aa62ca21fc861132e31f21c8c6073059088ea298223053f0a7c65a4223866253d41698607196a2ebc6458c970e46176c3878c5b0f3e60b20ccc28103325a7414081990662000c05d83e328a6088c34243718e6e2e6c6268c5317be15149e09770851b143c585422387c611b439b83ff0446061c1f783f12aaa) (ReplayFast.packedGroup 6 0x27fe09e813f006227fa5adcb5b170d294e69d85f31a55283e265961293ff021c23749039d5a3a641e08e6a881f11c4ad5840e913b240c44e8a9c93ef2f945f388a317d927cea6c8b8a8f0b283c4ff878513ed27c652989f10be227ca520d2f512de29025bbca21143e2ddc5134b9387de3ae25c7c5f903164fa25c5d5ab018a031c49c802900fe0542527c6bf059e0dd4bbb8a4e970f34b42f98d3c95d72b842f88aea958b33842ff8ac4970b062c64b4a87950e2bea4e3c29b0efd13365548aa7099a2ac453b84b711ae21044e344cda4de133249fd5ab127e0314386906b06b50f0e63e8c8b195e2fcc63698390a7a11fc36d814711aa0f0ca7c4b818d3a59941fe4b7f828e05647c74b7b91c212e4b934aa383162a8a5bcc43528292dde36c888496eb2c045b8c60705012dbe78095e296d3294c52d85f314c5294e2fc85ff14a52d9e9318b6582124cfa5adc5f92e492d665ac95ed03de07ac7374b59a7ca42aa49dc93b15112d5e21284091ccd2d4e0f7840e96a356aca55835701020a4257bc0c72b7e02045a84ac78996590a45fcf2f12724c947b790e9158d1fc62058c228e8345448ad874121911f1e45f87c6897b180467344859eca12f424291a30fe112f637b8f65097a468cafd437386e62c72569d05f03ca07ac7b949a19d4a26847b697ef1ee92a8656f8bef15ee2b4cb6c8aa0927707c4102893a96a356ac062835700560a4249dc93b1d152d1e69294d7108d2d168258f10966307c47b641e39662078c0fe81f1040a39da0f1cb3103c63fec0fc8e9496632cc45a290bb1fe52d160f281ef1cfd2cc60f19094965f17fc21d8be495eb27bc21d8a0a947b18042ff8a3c908f211c7124acb956e10445454a99862656fa543cacb15c22a1c54c926b15e92ca622596f494bb2b0452e8ad6962710cc50a4b0d88762d22584c46100812c0e37e8ab4960325645164afd98fa2a7e63d875918f1297657997ab15f5280e62d8c590eb2315a4c3c49b130d217e42f827693bf061c620401182be00424e4c5c51eb926860f290cc933b183473c499982c2266217ec2fd304d00460f480108e8300ec3a046878d0e47624cdc16324d117be2f7937c93330a74bee498f8bfa502a2d3c5a7289d263621a93fc9317169ca4849898e4a4d824c3c4d901fa5704971853a930b04648f84981842a090a4bfc089071125ce8ca8a2892d7288451389ef143e228c50d400b8936002a4acc94b145125565108a19144a1e2c50e494b8eb228aa378c4070de1251e18594f09287008c0388138927f043417b980c927739340e68d6c926b1b9c9c9490d85560eda481c18b0312306a3d1c7ab0295148692187a30a4123de38097a48ecf1d9c89048f3835e37ba111ce410446410a476cfe9156923ae3a3928291930efc54948bf80861bec71348bd8f8e5d3c4c697a1038235d20e2c1c51eaa07b40ff8d9917b5071698d81c52349227e44f9074915341b47fb489f8782417244ec18f1559224e38087030f89103e2078e8a90df49849ce8277006611ba433c16f25dd06f66db8d89037a3bc205fcffd017e3c240e78dca82db05b4584948d20ed217e15b96b704f9215e08f87b8851f39ec37e890284ab0954147484da23245bc37c9110909361d494948479ea6070484a43f989424b441fc484596d62db43ad8b629087383c80c81b51e79209e37383770e15209620f88d090470fbc20f480185b24b0a3ffcbe308722d72287d4210a1d1ff61ab94208fb31f648658fbd078243aa368d52b0da11fc66cb8dd48fdf1f1c315861521291fa67e68ebf228e43d4c37911e8fc36314308861522fd1f2e3e5914e80db101c03647dfabf61894315894a8fb71a6499547cf821a1f3a3ecd0cb077e0ef47cd47d7807a00ec86a47cf85ee572a3e5ced5226e3f94c37910088d711ac35547b7827e04f403f95f08f073cd470181cf22851dae3b5980a8f033dac0e68e468ed7450c88a8eb71c3207261539866838b07240e28d688ecf37d40e490688e231c4480b475383a606fc6bf453789b214da38ccedf1e420f1479b446d88da3cf2279d42109e5143e89e850f22151c4e0b387128e2f38bc0e08f588e270584770414f82c2053a2b7c56f17490b5670c82d5204102f627b84c701791c467bc8e83201e61bc803470fab2e1c3c0de81b91b0d1c3e6da81cf1ddd1b4616785e3063d053e1df814e8d574cdcc32988b153d1a3e7f981b91e0d19fe33f8ece8d0b1a140e581c51dc11a16b998fc68cff140c2848eca8a573e3c838907b20c661bc74a44bd897a14aa2f1d20b06ad05b60b68e908a2f145c7c245d58092011c73445bb888a08b22dcd07f203606b479f45919aba5ca22b7c4031839153680f8e17036a3d0a2a1c4a109364572295cf41210114967bf8f8289cb44fc7e1911109ca3aca28bcee103823682288d0c31e360e6479b450f9d623ef4c3790ea84ab094412a44e5b0de43b225ec4bd0362070c77b44bd9fea06dc78544859c7e3732236d07b0382383a220d85d317d10fe2508780881f394c0d68e7c87f312842bc43919dfe551a1b8c0f5130d0cde041976a808b0e4c022433385a61b24afe93f70d410cc68b9855f1f910bde086986d299d0b560da8f4485a305e491f870a851b02049c741838306160213ac6150c4a453212dc06f30d5088e0da8f6683b7580c91f41998d26)) (q (ReplayFast.packedGroup 6 0xa042a3862f14a640149f380cd108d294e14085471511283638686bd0e0a1b9c31b8d0d26d110b6bb1843b085a309a4fbc0170c0e000ca34828093d327a4315907b1f1e0f0483149e99fba452c1e090fc8f9f1404068847f24c63b4cbdb8ecc85ef1f3c17b8a9891bf106400b46878d0e237a232c46505012726688952105665a6a4d2d453281a1064360874d2b6a172c5fd49a184265772053d3d3014e03b21e9c2c7050e5f2a089c16102260f4a49fc1790769143e204850e926f0f0c24f8af8918716c462048bf84fa00ac0624465802e119400141cb83a6072caf043cd96d60f345c4875916d914162828f111c9a07ec77545058a0a39740f08efa8a0b07bc0f28e4a801f03dc282800e917b583450b8aa3187d12be25796388fe31f6c1ad46b3aec20dfa257c22b192e17fc63f449f895e294a1e1c4af0d662b7a026c04d093e0f0c02686370fe215ac45e873d0b3e1d645cc8c8b0e7a325c54b8b00917b1d645f948aba46e41ca1e1c04d0e7a2dd42e4804d0c6e1fc41e1857f0afa1d6463e875927e62fcc645873d173214f439e8147160222ac225950d2b4622f421b8b6c915722fc2b5859f18b6230c4558bae917f52bc39588be9187230c3958fb114c2299cadf86f71d1d230e395872f1f620edc5339586917b2d1c7c38ee303de070473595ab1b4522ae39096b31155127e39e849e8fe3013431b873d16ea15ac39e8cb3153e1cf45cc8b910a7a2fbc93f87d98db232aa3e3c53d27ea49fc435868927291ace2ff85f115d112be2fc85ff1a390f0e026873d0786127e5b8873d16010f0e026873d1602111c026863727e615fc2be873d078612bcb3f8759093e2ae453380a516ae069c2c9960b02124dcc2dbd7951111127eb3f844727e61d6455c80a5034e5b8c2e48b510e56127a257c04d0c6e0f0c22393f30afe15f439e859f095e1d6455c89a50d66029453395a3034e582c3e68b470b925e5428d85fd0b6d1ace0268637088e0f0c94c93f31572269405285fd0d6617240d346b3a7e60294ad1873d0b3e175c61c97950b6e283c28d956f0e561f1a2dbccdf0e4230b2257c4250812456483f8fbd03d62e621e1c44727e61cf42cf88af0fe22a8405295a3034e164cb058b470b925e543ec83c30a32146c95d88c311b64de42128423095e1acc2db87448d671acc3568cd08fb32b2467e8aa10bfa34aa2dbc7210e3e344a24fd8cd2b4655b21e1cbef15425d0c67242c98892069c212840922b2078c8118f47210e06b44f4422b8bf217cc64540a59d4a2cc44d0404d8b6e18dc2bf857d0e7a2b0c1bb98a9009a28ccbd4801d2f9e1f6424587cd099d013631b857f0afa2b0cc5483770b6e0b241e1804d04565d6c05296c707f9013639e85d72f6e48142be856b09061bac2cf93f324c655c4395929b0d3a2e040c395a324e21f5427f84730c7e1a4c2b883f50752013442f89eb16ed0f0e16486370afe15f456185b70906167c2e492852a1a568c395872f193e4fcc1bb92052f6e498cc5495bf0dd61cf41ff98af072a0f0c31f804d13d6127c4f7404d809a133483e97c714c233b445e84a3306113365538a8315262acc555926b15710f0e9f997b72ce60f0c4f584cd093f30d451643c3809a5f1c83e84cd14c233b43a083c3168e127c154843b2b010b2631b857f0afa2b0cc5483770b6e1cf42cf842908962dc44fe87d90bae1cac94d86cf0591217e5318a4314da296c2f7c47f0bdd0b264fc8a2d14360b2451047d9833a36ea266c9ef099a2a923a0cae31391151e3a085468f0b2a4c4fb8be08e8324dc56245b78c6e15fc2be873d0e8228cc9b197a92f9e109420494e109960074a50848b0b6e00c401984cf2c165aecabe829516e2551400c808b0e1a5f2415c87d914321e1450647418c6e15fc2be873d0e82172435e8827088a4a74c55920531521024397885f04565d6c084941b2c99217e22293f3034e498c3ec81e315251d0631b97b70afe15f4375873d0bae24fc56198ab06ee4814c5484092b7e1cacc5b872f0b3a568cb3c83b520fa5d6c0268c3924c659fcb7195d52f8e217c3a04ac3a53a18da49fc447088a1b9cbb483770e1a1f6c00c893f2c5d24de2a389370be217e45614b7b98ee312c5bd896e99770cfc3854cb7823a53f41da4cad88762aa2653d18522f2152c7a9495192a2306a64fcbc707e927860c88721071a10143a284fd119e1a44a1942698cde1a4c4f0873304d261044374c65a4e25214ab24c61871a04b4aac4c5f8832528c621d1fd294a51a2620c03f0dde1bc21f5c93913dd0cc667983eb066130f656990229877051c5f84c39ac16133a562c937158930de50d8a1f24d6289a61aca3d1a492b8e2ff860118bd27d652d8a511426290c4fa898f14d9272664585fd18d9145e9bc851715111ece3d98c5a8e2f1c5c84d49a59a0e34ac5718c05187a272495b89a498671d6455a4c2f886e2fca616cbff197230c4359840b2eb930ae23f8a2698535da44fc489b9136282a4fdc9fb280e281a164c6b50591263e4c7925923a5303ebcf967c980f062c8684bfba7aa528ca5248df91be47ea5fac8d913912f760c58a9097b72da44f889f4978f1a6434e870496c35d84aa6403f831e00fa21ccb6108722f9a5dcc0b327112e6655c8b8b956a1d6455b44cf899e16725c3cc5d16ba275463e45178406145a49dc93b26f1) (q (ReplayFast.packedGroup 6 0x7041f79516922f07ac74649118eb6014a487c04f00a20894487425b9286579a09dc0bb155d014e4d8802300a6008409d81a3122104ee09d969d0b96096c2e5987d038b428405d413b80de01c4039805300ea50c40278051044a241c038806f13ee092a029c90700a6541c00b4053aa0e01c4037807300ea246443e80532ac260d42e6841b2961014e483891910fa245c0388023027601bc121804f00a259dc0298925038a172c386872b2142264a48cc91700e201bc121804f00a2246248bc6bb12220fbc3a5491180de01c4121890f809e0144530490b9fc607cc7694903a2fa3f442af918491fb49d4a8448fb93621d6c4c946038d5e180a458d70513511a460b08690914726e43ae899290ab01c4037807300ea24bc3ac892c90a3013c0288d2512ee25a2029c06f00e63c4c029837e8fff1d6c4e6405380a6013c37383608f9f157c76946c380de4aa2328c6c30ca119fe33f98168c1344bc30491308c37183c30d91368c13182489647938e52595a202c34b080a28aa3c2c6e12ff50f7e0bf83de880b0d2c3c2840514291e4628080ed13a91e161a58a008c0714fc25c93ba85b7132cbe786e50c06425a073c1fd03ee3ef2053c0a705b6039a343c7290a7e0e2c34341df9f92077c843477d868e620a282c9392ad2141238dcffb2046070c0e38efb1b7e55a4a6b8938881f30f47f890232ad207bc207403f8b6200fa348c29d0782267a329c4a102de1df231cd8b72fa90fa625583e9276517860b9985a887310e464b45a785524a82287c00305025b4400b44f592fa39ca274c5e1116110c600b8a0087f3063c2d3836b0e361dd452486910d125b7a1f6c42f06d61dd452486910d12207c1f643f78b82503a1f8c01714590dee225966506b50de630080e886032b345848af281374904b84408d97761d12013c09b004e023433b8679276e2dc4395830106f24ce431b4379804201bc47e891712162474488920f24d65da44fe409b811a1cac31b8027011a1cac180872d0cde4edc08583f10032026c1bc43018d7a1304372934d2b2a0c04a8f437982f251ec08594d70a8e18c4277837905160dea1bcc5470cbe5da422584cd0f0a5d7c5c382af886e329a04dd47b045e535c35e84c52fce5f3c2e4859d2bd2061c145803100660abcbb48379246648ac367844b013613321f8c02702164aa21bdd2112c064f3c59496d308964f54218850e86f31c04180409b81360de45b6846316bd0de621b88fb120603446358c5d0b8a286a04dcbf317c20c145a44027811a19dc33c866f0cbe4edc6e785c906f60de431b80272672195c1f8809b12d50fc60bc94c92b0600c4af498988137112c32b86770cf219bc32f8547013657a40199271317250841fb95dd0e5a5fcc1db409ba8f6195c2a3848d28f2112c26a809b3132043c465837f07e2069c1fa83ff06120fe47a98fd1230a45e4869852122f90fe61fc84e909ea10e426682f518d513d65b98bff086e2b32274c7ff19bd0fe62a380e918e22aa43ff8d07114634521f8c3fd284262e2013c08d0cde373c9db85c906f618dc303802700e26054af4989907e20a04ac143f1928601540278ea7121e03a44854379811a19bc6e797c529c20dec31b86e72eca0de419385c90cee19e432f84830d7a4edc26a86eb0c0e12341f88b710a8e2d94ac1921d28f6056c0bc843307f2109421382d9252637041b084e907de37a446e953709ea37c47078e371b7e390c6d7829d0782266a27ac08f09ea128429d885510a221dc3c8857b01d2035a27acf69036a41121fcd1730662386c8b68eb901e20fe2219c3ff076a1fd21f8c96b120e4ce21bdc72b01190c2e80293e715110b267668fd903e640e2074c0411c3a152c126408d81d21c34c5b808d09f6043435e84f50e0a1b9c164837d0ca60c2c1f8837b197e1ccc0bf939687e320ec239802d2ba50df6086894686171c3435e8705316e023427d84f506160304187802d10760022185c2c90e1a62dc04684fb021a0ecc15c8cbf0c610b2638698b7011a13ec35e84f500ea009c164865308e50b26038807300ea633a074c70d316e023427d86bd09ea18e42bf857d01d201cc01395a7319e1a4a074c70d011a18e42bf857d315262dc27d86bd09ea043465f82b30ca611cc016951e811b0b24399808d02fe18da046c70d059228341be93b70c0e023451582812759023638682c9141a0df439985c90d7a1c1437398b72e1e4edc37586070c6e48745b88907315202343999493091e13e4018830f061604e41dc9396811b0fc42488ea713fa1ccc90e82e10b3e135425984ef0f9e1e4c0748219011a254c4e78b130866285a4e7d18328a238924a9d5d907ed1f3e0c396150f9e57649cb47cf8f9e462cbf18a4314c629a4c4b8a168f9f2c4c5bb479383ba1e4c3994433886628b23c9d3972bba50842228e251bbe1e4c76142c98c5e15f42bf856b0b921af438286e70e1a5c3c9db860714a635740868a8714560a042a387cf31521f54b0c8b8105911f3e4ed892d12a6273c3e789e6950f18bc303804d00a2241c140887d14c324e44924a538c5e5c3c2be85c90d7a1c14373870d276e181c27f8a61009a01cc013806f128611cc1bf86930612294c4834a618c5e1af438286e70e1a5c3c9db860714560a04af58a612b4655a449c8a8694c35c3c2e493b70c0e1af438286e71456) (ReplayFast.packedGroup 6 0x160c0588a17002e4b1c45e961f10b902c662d85a908c212e429f82ef00d61c9c16980b1110622043ba889710c22364a1581290aae0e7cbfa812714e502c61778c5b0b5212e429f806b1172571405883f105a6118435789ef258e272c4318afb024f106c364934e8163160c0c58b6881270b9c03580b10c86049c42e8093198228e4094c53f0b5a4b1a049c12710ba20f417380b10c8601ac12e864100760e3417782e10e4e12e463e853f0b5258849638f2b04c2154c26f80fd073e129448d877b0f0e55ac05a8093126102c6058812780d60e343938c7d0c761ce429f888e816314e416582cd0d0601ac1c682e70e4e22443da87f90a0e1924996942b08be117452889d7002e16c40c7840315ae0e941d08129024e0aa43b480b10ed914e629c853f0a8a341a29cc06b071a1c9c31d8739111e01ac448850728562944ae692bd27bd141e3fc838d198228e4201938285df28b40358c5b18fa47fc59542e798b631f423085a90a7e01ac96f889910ca4b1c516424faff2501a035cbb3177e01ac96f8891251e093a035cbb30c062efc0358883049f5714503801717b901ae32f863f177e2f4435785a908c212e44b28967112e2104a1584df2c420a9407e84a300d6024c173824f0fa21f4c3bd878904c202d442e8017251e5bdc548406b977e118435788412c4212e42d484df01fa225ca15806b0c0e18fc5e8896512ce18ec33886ed0d9e141c5ea8539259a23e44298bd70f0e46fc130885d10c24a3c46a95790e8a0bbcab542618a7e16a42308f2b02d2154a035c6070d5e2efc2d48461097225944b388b90f164abcbcb888311020a94252884110c2137cb108f2b01fa05a43bd806b0fa2229c12786ed259a599c335424f849e0b9c1304603977e24445d98bcf0c7e2f442d492af0c2a180a488cbcf0c222f3c5df90b71765241e483950705e631e2483c2f3120e31e2487c2351551241eb4e859f18fa31c44838027121d241e63e890718e6091c55497ed255a0ffc6388a1d171e32b45f146fbac06560a179d45305e631d463886fb18fa24443ae8c7292234edc9d3859f121f287400b8be3155232b42fc818b16f5241e00b8a1c910b1d7463e46fb883247f463a82f398fa1d741798c7289c7097c58d42f38d4a31c49db8c4b097222141798b1b143a2e7c05985b1002e2aa42fc88b11106225c42094410df6138a179cc4b163628745cf80b3002e103412f8aa905e617e4b3a88b0910b4edc36986eb18e210644d28c5f18865b443a694692ee60e0401784290426167c0c38637110a55f41b98df314891a1e2fc86868f031e048ba48fba906556c31b48cb91965a5c69748cb8bbe2b6a413c82715c922c60c593c88fe348cc3f8477d8d761df4385486982ae21a2451c12d1df501c60d08070913f06dc843487dacfe40c2347caff25561a3a42acff3036e3c1a2c6ca47002d0b16a16858d0972312a0c9cc7512262f8a04cc099058e0b140c948518c0e603c69d85db1a55209e00b8a54806b00d4a5b4007800e209a026c007009902f600380bc8fff001c5be479b800e4ce2361c00712bd169600385a486ef001c1bb4575800e62a2292c00714cd148e0038a3a89a3001c9b142dd800e0b72263c0072bed0cd600389c28033001c00c425b800e4c3a122c0072615079e00391e68117001c2684073800e472a038c0070f3501be003857480b3001c65e4057800e4a9202ac007197d014e00392e080a3001c465404f800e49ca01ac007098d009600380348047001c04540218042416c44f40218a4a3e1a003c0510046241c00b8007148e013c02a851b004a181c19a84191885001e00389070042014c140885480a7014c30388b080a3001c49240239146008602989a8800f001c02b81dd00e201bc01082450046014485089d880a317f42f389cc804701bc0108071120e0774122805710a208d44ec825b13990086038806f00460084027805100e6030c0f38059125a24e222acdaf03e635ea1ddd03f0dfa404212dc05703ba01c40378055009e014412684f50abe3b344c18243213d015ec3e805700e74f2c03941e783ba079a039c1dd00e201bc0118021009e01440d2824312710166038806f0775015e0ee807100de090c02b802100de030c0388023009e014449c8c4d138a17fc4964057800e0774361802100de030c48381dd00a2013c49c887d004600840d183e100a6250c747891900b2339429489d080a701bc02b890700e201cc30380530e7a0a0412141e780b227442fe89dc80eb07fc7bd407380e201bc125805780a61cf44dc88fb00de01c4039890f120e01d402b94310042008c0d280530e7a013c0288027313a030c2eb825a80af014c48381e700ae167c2df85c50b8e148c63989bd08aa13ea291c90700a6079c02b85c70b8a13144de41e780aa013c37284cb0a45015e48881e70c0e1ffc02b80530e7a241c14089271252241c02a892b08fe250c5e0491183ce181c4dc80530e7a241c140805890a30154028909f1f1e42ac4b493088fff079c22ac06f312a4d24ab041e780ae26e4488813a80af26e44878053009e0144744859308aa015c48e894316de1ffc4838023004207740d18055009e014427a896910a2079c0e18b92925b04e448c491d8bda18044e6405780de00842e480c31286015c48cc907004600840ee81a3009e01446e38b6f1512)))) (q (q (ReplayFast.packedGroup 6 0x41220e4c0ad024a1fcc087800d02a206d41238017042e3704388400d824a02b46bc81510fe606d4667800d0e1e10fc1df8f7902e6072409280ad04961fca006c0ad024a333c0a881cd05aa1fcc0da817f001a090c197d4bf051b181c232400d815a1fcc087828d09e2429c1ca83a9065e400415082eb001a0db221fc0ad024a333c0a88d790fe61c3c21f81c9821e13c485386fd039110fe09280ad0fe606d438783bf1ef205cc1de90070c0e090c00b890d29be000a0a8c0ad024a10fc6bc80f102a110fe0ee8125015a06d41ccc7f3020e08dc121921d02e61c3c7bc83c1077e401c66782fb86a255ea0a8c1dd036a04940568d7902a2088ca79820127e63de20a8c125015a06d432486071af2023c02387f30c86077432e815107323de20a8c125015a1fccad68169036a00e40b9817502a2560c3878031214e13c4153965f0b1210fc82487870a96205423794ad09aa0bec800465d9af2333c10290468c93077412387f28c8707740a3947b1ef1190691a8f5a8c531fcc15382a10e1e22d480046058aba411a1ccc201208d04061598f9705c20ab47d082b91f720c3c7e3839905763f9c04294af1dce059c7ed84a3053203dc0808e711f1a0844ab74603851a090a007c495001d16aeae1851a8b531934bf9458982d200e425098508a5714ac3148559a1fe3b4c7f1913530de45322abc25306065fca2a7c221023914e63aa860480af0aec02b4513b1422ae2283cf531df607d477444fda60a490a275cf531dc6080472a44b9a2b23ef41008eb088bf5d841c44233955e04741238233052f0a5c22f81eb03de368ca6b8e6a88bf3494a6b8e24852f42547c38dc90402535c7464233848e0474208811f155e288c01b84eb0092568c11990952116424410081630aba3a3405181a3052e018c07e908e852f0a5c22f9075244e22dc396951d0522416222fc4b9054e0a74a8e8f81152a4172119c037046608c40e381eb22b234948c29227229213f422f82a7053a448c87c83450f9913f6250918288bf012422f814489730a8c25c904e89d72abc7e884df990217fc65044c19d4208048914411848e2abc51184c12ad210446c544c1814a2aba25cc2a7053a41a4418905c894b040c210845f828e018a22ecee3036a368a208d4d703c5100ea6b98b887e307dc77181b529ae368a1d0d6e7070b0e140fd81f71cd50e1673f82011ee9070e42a81b103863bca194c329087610dc5c14329969e10f460542f199420bbe21d8be885cf5ef48a841f9b01635e416a81f91b7a073477c42e595b249f2171d88514510b3630085fd14b50b2e04a86eb160102561658749059a288c2e58a210e72287429f859f14361b54b5486a9145a5a542fa8d6511061dd490c88412572225433888e7012a44942a78a2508b64e7432f8a270dfe196c4b782e3065256ea166c60723290b2e8ca8a2d0e6e1b0451286c913f2286c36a96a90d520b2c2cf87470b96288450e85f52f2e24cc172916c859728b436086c91436135431886352ce651f450f85fb09ad09f618793cf115a57d437384ea84c30464809425d80aa18da127cc2b1435064620e92ac824f1304372934d12f64cec20f40b18dca1af41c2934c81270dd416796b480b7160c0498a2d002e069c5518c7d0b5a016c03580b12fc6108c0c888fb0cae049c7784191afc6174cbc74093945a01ac02d80270125049e00b8c7d025a608c54898a51769024e093805b00d618fc2c181910ba627940494191824e016c035863f29c2005c63e805b0c7e2ae4123863b0b0613a495683ff1942062c2d6942d110e1ef444180170e72160c11a898b1ff6075c0969485176a2c1c5e9827d09761b6c1789056824f016c03582d30f3e049ca298093802e160c2748c7d053e024a093c05b004e01aa049ccb50cba31b202dc06b18fa2ebc02d80b11966024c352853f0b06592c5168cb5002e04b420893ab13962ae446c845b0316437c3dd81d518da08bc02692a6816301ac2c193b701620ffc4b840b180d64edc5d780b118f9016e02d8093998601ac3638baf18fa049c3a5407d8e72156202dc06b276e2cac0498baf18fa160cb25807d025a016c1c0983f084e0004b16407d93fa29c453996bd13f6505c03e412787fe02c65168ca1002e04b44c58ab8812701ac0588093276e1b1c2348583175e31f429f863f17a21ce463684bb024e005c2d684e917e632bca808588824f14fc39c8a23142629b4a8096688127024c61340b1975e024c63e853f00d602c46228c470d4a16ac09381910d96285cc22812d2756272c27e88d908b612ec3dd8c0f1861064662385ab162a093c3308c20824f160c50b8017117902c65d78c7d0c7e2f440588cb50d5a049c580801703162ae2093c5ab0a7e049c5218017025a4eac2088acd1316235446c8cf510c21eec2aa81d50ad604a61178636824f12ecc2184fc81632ebc63e806b016230441c594d5167e14fc39c851314e502c639c8c7d0a7e2ebc03580b10b56501c46a891317e502c62d584690d46535429f8739161e02c448988d481634eac4fd4093812628b400b8ab881270f842c181dd034e064463e806b145a16b409394030162108c0498baf025a23ec7784127975e04b4201898b276e3282058c3e1280650bc4c58775233a2fd4c114093979e35046a186a513c101ae63e8c5b0b52118429f809300d6) (q (ReplayFast.packedGroup 6 0xd400b95d914620414146824b297e05e418a4035801a535c0068065006a3314008838f020a50848179157036e034c7a84035817a00340ba8cc52b561b2c00b8057020a00d409180d382f2034a05ec00d198a005c51881050dce0194069823f1985019600880f103a1015e9e6834504ad00f612594bf127d00460068cc529ae005caee8445001a56ac082806529ae08646628017044247440ee86cb01c60d441a3834f06aa095c05e8057063a07447da83ad04e204d4ad0849101f20044024803d20c10046025803d20f20f04008403d836244548af916b0c42450c01e89c081f33f1c0d88f8c80af003403294d7043256ac1108355068e0d44193801703ba3314170984d0fae015c02580f91f1a3f6c7f28fd31f5a06b430b849b1dce27041d58fb881f3005c1ca80f920de426485190550936040c14c816102ba41e41d58f0e81f3005c1ca988902be044c14d80f9241a48bc86c4113a18244bc7d4912881f306b402587d7002e0e540ee829b241a48bc86b90d51e3e185c24d83ab1382431a02bd0612202015c87d4065801a535c10c8ff9208e40f402bc61708c90036006846500ca411c02b8ff90c2e40f2008cbe717c217d45f9400d801a611c0a68065001a1aac08983ab202e0ebc80083951ff255a47bc8dbd207a0544008900f02120ab41a2957a80230a8c07c815f009200dc175958100221254251902f206e41241a883e882a301940a6800d0d56044c1d59017075e40047fc95691ef2057c02483bf205e0d440a8802b005e5114072415180ca40f47fc8dbd006e2a549d981b32092136c17584a32d810536032800d0d56044c1d59017075e40041ca8dbd1ff255a47bc815f0092401c1e0903d029a124424a849b206e491c819414d854603e401b958082270034032956929063e448238ff92086184c3198aae80cb003403281130a9e053493e8f91133a04ea0a6c63502270194006810702f20864121406580ca003471181af212605e40838243230e119430a918080cb015c00686ab00ca60f42a0406580ae003403291f5029a046408986ab07960efc0b08fb70f5a20440a883d7053a0a9c0d9883111e6530a0a8c057001a01948fa814d0232044c7db87ad102205841df815105460f5a032c0570d5600341ca83af07561504089815105460194ab4814c82a341540d78de2829b36b40d78f8c822755a4c0e40f1aad2089a02bc00d020e05e402b80d3851a092a032c119077e05841e88fb680af611c006c00d0fe6041c0ba805701a6019410c8ccf077e0cbc3874065a9e61fcc083800d02ea034c03290a681a73b9c0da8dac80cb1fcc121818104461284123860700c307dc1304057801a1fcc0838057199e0864aae8243048e0604303822300ca06d46d680611c6a23d4988964480c31fcc0838057199e55740068065036a36b49908219243a1c3c12181810446056c11b806109e20a9c1eb88090f4a5bfc2ae94f280cb1fcc0838057199e0864121815b2aba0034773811900ca05240fb8f6a80cb00346c981bb05aa1fcc0838057199e55747738219243a1c3c12181810446091c303815b046e1eb43d7881110f659147ad806109e20a9c1eb4061a916562c7b04057801a1fcc083806100ae1fcc0b9817f1dce1c3c08c81f502260e5400b8a9280c300343f98117036a01840b9817f1b5a1c3c0fa8113072a04b400b8aa880c31fcc083805780c2092a006c7f3020e003402b80618c0e11941214057801a61e43f9400d9df236f43f9817303023de4111800d00ae091a006c15b0fe605cc7bc8ef91b7a003408a80f1029a1ebc43d8181044605fc38781cd05aa019403080d281e31fcc0c0822302e618147bc4061810a0a9c151900f00c24002032c60700ca15e2069c15b0fe605cc7bc8ef91b7a003408a8181044600dc4cf84a120790186184954d2c065a74c24405782d2049405687f3020e00340e682d5036a077400b957329e60e543d6855d1022015c0bf870f24520f544cc900f0546401c80083092fbd015e09280ad072a0034ab987a70f3a490c40a87ad10221eac0248169039a0b543f981b50072092c30380570e1e0ea429190012092518c07e903c80af48a4807805720920aa4030965e801b049405687f3036a0544006810701e2333c069822303923de408a83bf078a1c3c803817f297e48243038491202653ca0e4c125015a00343f98175820e0854c1740d38fe6041c0c080d313023de2069c0f1199e034c1df870e81e31fcc10c839881a71fcc08381c8801b054409280ad0fe606d46bc800d01a605d47bc80f10c8110fe2a584d9189503c60ae81b5024a02b40698d7901e2011c0a887950f52234c21f8605044510fe09280ad0fe6073416a81b50072429c0e4810f09e21cc4314964920910726197921c81a7049405687f3001a35e40da870f039255747bc80d30b121e5421f8223051a42d22c4c125015a53cc6bc8151274256ca069c1b5015a049438787f3001a0724aae8f790782401c6bc808f01e2054411b82430302088c21f879501a60c9c149443f836a0f0480380f1008e0544056812500721ea43ee88c1087d072605681250e1e1fcc0a881b5021e072427882410b1251ec3884589824a02b40da81cd05aa18a485381671af203c402381510072190c2c487948c8702b46bc8641ab664e8482345898efe4c0424a843f8c82) (ReplayFast.packedGroup 6 0x143c423872f150a2a0426c8de48133288451292af143101be2b581af120e106429e9483268e40144fe8a01140a0ff4214875711ca238c925886110da154c2aa92530ace0454228814100de62741f5406f86c610a419d80c91ec2042419c81dd00de026480141af888a508481890951c4a45f40d7824e87a7033435d857d0afe0f4a0d5c0cd0b9615ac01381ab06f90f4eb908d3325150df66548c9718fa4abc62d41ab8afe15f406686bb000e172c317859f0ad6009c98f866f0d265e64519846f05660df42ba802d006221bcabe940d10be06ac80243d18e1a62dc31c8377295204247ce80e4819b0334317804d145503360138b710c5e01341e980cd07a231621e9c04d07a632221e5c3cb19ad0f4e65a85ff156d0f46317804d0afa15fc2b584d10aea5e64386865f0796322463d853d2c2e35149098cf68797346469696311a950336317804d145615fc01385d7079618bc026857d0ad62dc406695bf13e65e643868ae115e22afc56a865f2c6103365449005310e211c395870d06ee03321e5d4af1b750f167e186fd1f490ef6026863487470e8c1de85f90bfe2cca1decb390be62cda1d1ca7f14fa17c453d43998eb6288a1c7d0911f0e157c8464373a142288a1b6ca37059629ba1aad3150c3e17ba1a2c12d174d02a605483298d921d22054c4d500da005c054822f06a20ca41a294d90f6e439cb4e8b0313210d16054822f068a13541a8832900da005c53b8a8b24f62aa21a8c06d08d601b4a6c87b703a10ca6054822f09aa01b49d3832929b21edc87389910dfa5a745938bab194a47fc63c4329865202a41178345044207c47c9434fa3fe31ca1a2c06d274e5a74a39432980da107a054c0a90b8616f42d8832918e50cd65568be7028e31fa194d36f18e102a626a806d002e4e9c05480ad01662c8c19483352b5a556c23b892116350cd619493a7015202cc59184d500da005cbbf833514f229d4230812d1eae56b423b4335865202a419a969d01661d341f784d5274e01b400b95ad08ee08dc13f8b230cf643c4107964f0406268a19ac32900da005c0d38825048d0cbe3ae8b2a865302a4059832900da555438a8f0e865301b400b80a9016602b400687f323ea228453b40a989aa01b4b4e80a90652374487386fd21450ca6036801728fa56146fe86fd1c7502a626a806d274e02a403693a717562c9c12f8ca48153005c054947d046e09fc6f140a99ba222fc82a406d80da02a43a486bb0d2e1d3420c93751462315c194859519250ca66118b27007e1f6465942e59846000c6438b79156901b63a6841900da309c0368c7d14624dd4054936d00da316c64b82d58b1e2caa036d36d01521d341ff841926ea28c49d3806d0da60b0416a8b11163e4b2c53b42d5913a02cc16a8c17183e306c2e18f0d2b8a4a3c27042d58166230c6478c71155a1dc42e191cf23ca1382160cc13189e4b2c55241358da64b2a036c0a900da181c3a68419000502a63a486bb14521d24351874d07fe10649ba8a31274e28644fc8a25142a02541618a2d0da6282c31d9255103619c48e48a2080db1d2435d897300da1d3420c80a90176111a054c06d0e921aec3a683ff08324dd451893a70152308c39d8bef18ae321c6528c79072616f42b68626815310a43ae8c5b17e62cac6548c2719160e4c16183e5103221841248c7c80db1d2435d89730e921aec3a6813526ea0b0416a80a9234601b216acc57190e32cc2de85e5230d0b063a486bb0e9a10649ba8a3128422bdc0368c23314e32ca036c74d026a0b5420c9375146202a43ae836317e62cac6138c5b00da14d40598858826b1d3420c93751462288c05d824705821faca6c813485ab28c43a486bb016e5e449ba86990d2e1a543a6841905aa02a42ca80b72f22214472782e506ba50848c342e58422003216aca310e921aec05b9791015228a2160c2c10e9a10640d1824726ea468c31193f305aa1d2434b859a85ab0b9405289ee8583091c3a486bb0e9a10640d180a9115e508c849860d212902a63a684190e921b2434c869526ea465405482c10176068e3f58410815346543a486c926ea5364054875d18b62cac29a85bd016638ea054c7490d924dd4a6c91950e9a106434c869505aa0d7405482110176068c3f58efc8423084412342d5a9b246545aa987f0ece02ec12342c18eba316c6138b2b17e616f41d1800d06ba2db215dd4e90e1903ae07586e524290ab687c9123065a3b0a154c2a9230618448bf42a98c4a18548c2429b955e0ca4119428d84ee4d1c019846f263d048e0bf812284e30dcc6434261886e0f4a0e1c1c30b71088e0b785788443104caf34215801a35e2038c89d2a85013e027807083f3177c1fc41c98bbe0fb20dec0171595038634680e08367086c9b54169857600641c4412f82d206dc09741b18e72161a0afc5dd058105462ee88c6829b028c38e413584663d52091c1812f35044e38c81131e460f047714113877e0ef476d4105866a18c207cc511277903c60de82d481cf07e46db87530379034e25c84eb039a38946b982011b4502f65ed8903143d0196339873280af015c7e4902303ea456202bc0e72036080c7b94035ae124f3c1ad4011a83a0db2006c01129ae0032008c00d00ae331401a801700225764ab4846500ca3314518831480cb05d4397862280af0044113800d198a))) (q (ReplayFast.packedGroup 6 0x5ac45808301033e5334a8883132886568c16996b107c22a24c6b8ce486274fdc2ca819f85a65ac41998cc3033e0b4cb58833316e9067e18082d32d623f2c19994fb095e067c18e862f06250c760cf863505a63f2c19985d6863718bc0264313940659cc26b430186020adc16983f507f6585408382132bfa0c6c225920b2e110c0631b819e856f0b4cb5893d1056e0ccc31b90a12cb6328215bc2d306365ac4a7d8733056e0fec10995ad0cf50b263ac8bae85572f145eb85ff151d0a965f88cb5156e32243698462851731ac3ac8c6c828717ec2fe81428507350467288ca84d70a9c14e90e284b335c472881cd1d5509566728936847345147d982011d5508c62ec85a483973a240e58e66838f045423341adabc65bc472481eb16dd067e16996b10666330a084c6bd09f1040654486190c2a23bca3040b583ba1c6c28281ad113d022e5ad8aeb15f500567ff801509fd00ee2cb803b05564b3c164403b8556165c94f8fc7011600ec77380b50faa36b40e689ef0506613c74440b5811600ec2cb929f1f8e02d47c69583021e091c0bf8283038e36b418994ab312a0cfc0138100816b067c01dc08b0b2e0fcc0d08fc7221a3e3405a81c71b5a1f540868313312a0cfc01d8101821a04041c3403b937e3e5c01d87d5021a39c419186eb250223dc7ed96b91fce568c6ad82a51fc24e1c7eb40b58b2e443494f8254811708c40458fad04b202d2045c28b1dce022c7d6859707e639c494f8fc7033e3e340848dad063653ecafe81cd2d4e08e20cfd29f045e1a1412a408b8516165c0cf83b904d6022a145c597253e443412a82319f8e4a7c2cb81c71b5a0a2c7c682310d0a39c4180931929550c067d6859707e64a7c365831d08961a142cb88b71f72531c17080f507e60c9c180839506d10c0695f86848517443414581091dcd0b262cb929f1f8e535c6d682c9038f07340e38ee7221a3e32164cfc70b2e3eb494f94d71b5a0bb41f989f91f9653ecb5895fd1432289451482cb06a65eec50e42ab8b2e06840cf951d298a0092142caf514590a0e7dc8fc71dce0ed41cd8a0084b33f1c17682591b5908e64fe82ab047109662cb828b253e27bc6628e888463165c7d68fc7016a0bb46d6826500fe0a2c7c694af0d0902d62cb81a1253e0f847d68e711f8e02d47c6825913f208c453b42599f8e39c47d683e10b2e068405a8f8d06460a0c12c89f8816b03d488695d31dce36b40e6808f30d202d47d0878d104210541ca839f2a423e5a141c59703423f1c7dc8283221a574c77383b51b5a0e6c0e68a0085073e344fc85971f8e1a140e38dad2632099212cc685116e3e5c01d82a11fb61bf4aa484a12b463f8212ace8913dd093608f885709a508e61968fa082133eb473880f5064600e4170810b30aa3ee40b382a7046e0424a9c8371064e09547d041098922131c7f084a11fb502f655a818b192501ae0358cd28083014439986770cf21e6ca3d83950cde009ca74865f0c0e043cac187010e06056c0bc980d1b820edc1da82590aae0ffc18488f72c06609422b80bd021237dc223949908325c840208a5d059234646a58b3f0ee2335a020c17b04720a0c62e86010082093470e84f509fa4c0a141c37919ba33dc3b88b2c8473313462585ff01d231220bdcab1156e2aa4bd58aa4821300ac1b092b12f125214ab8810902f643942168a9282f762e456883a302f654643b880b308ba0fc456e855d1c4105ee62685ff0be22af2084c8bd021240a4a8c90271eea3bcc290902c821310b485f8c0d17f21dc460040bd805627bc08492b12f1255c405e90e5145904264f7842929325c844fa8a3d1482239495c8109149615cc466410981d2286a028c63700a204240878107105d0426372817f0032090cc5b92910471014631b863107a205fc00c82830e1a0144142830104860264013817b0bae62dc2ce819d143e17ec192820f04260ae40ee8bc730820e541ea84a7091e00cc14883ad021250846538a1c87ab13d46ef8e1d28ee0f4e2178a14860305fc121809914350a1600c870d0d761c1441d8a4730810a0e31b817f07a2090c51680998c0e2dc404c92ac82872b5c1808ac0819f10f43c288e52572196c32c8283050a11ec23e83d3065a033c0a18fae87a71f3c73943d18c6e043c396870c85930f441e982c90bfa03a468a43d399be33e465c43d1989a1bcc68342c988fe17f416443cb991631b45f98caf131e31f21d6c0511a1a20ec1b0432380925fa20bdc63702f6009c7be953b0e5a04e4c1e94e5075a00c419184750e1a62dc0288d0d2b0612cc948848e864704241918238867728b461b89fc851b167cb4e828d18f60a34013856514390ce62be857f0c6a04141e842b3956e1704552428d804e167cb4e974484731c3438286bf1a1906be0d78abb0aca12f41e541af8cfe1d0455341ab8e5615fc3869583019904263739531199a0062066c63500df15f42bf80270c0e033435d92ad0b96001c0d78109035601bc6268a1f013231bc5558c7f28e22d7a0d7c0cd07a65c62084c5471d4e026646f800280df4a740d580cd090615fc2be86bb000e172c956862f004e181c2ba95bf07a612343958bc70e0a1b3c0378239263e0acc146846f281a200c0d7406f891a56fc2cf806f295e02640d39679088a5d6a04cd6732b7e15ac48383ef08324d1c04c87171792) (q (ReplayFast.packedGroup 6 0x1840898daf1b2a157c1048e368227056c0bc817f010e05cc03f80c7047e27bc03081af0942061c303855d0ab63dc46be8da70072073c0898d9d054e040c491876d25a620d412c4061847e27bc0c3807f018e05cc0bc81810c0e05046f481ab00c212740a74141894208fc4f7818700fe031c0b9808702fe05e4303815b04a20a747b88d7d0282045c0db8da1044621cc43a88350f3a09640998395083e109c2e5890684b3152c6d295c308de09646d3429d82e601fc06384a104a2181c14542939b0e152c70295c308de0964703428b8942018212cc44f10f1094630389851b5d073e4f780970c0e06bc0e78d950413570c717854b1551073e25080f70aba14246be80d50f2a21dc2bd854b2b8636920d7ce3d0aba06aa0a7c4a1129e570c71441419b5a06e46be411382e608fc042817f02f256fc0c38141036a044c46e88431dd2522c20183bf0a0e2a4a0a0c173047e02140bf8179030208bc30395bf030e053ca458141035e62e40fa8dae835f07f41f8414fab7e061c6ba81af11b90506adf8085030e522c0a08e25035e402a0a0d7df2b7e061c0a08843119236ba0a0c1af0eaa3e7c54d411382e608fc042817f02f20604bc886072b7e06d40e78209010a56fc0da81cf0dd6056c0c381130aba617c0a0814e822700dc0ad80851c923b947b8948b2fbe03f42508edb0226012c98941cf83fa07dc22e948b1c9106beadf8085035e12840e781fd03ee51fca458d6a839f56fc04281cf1ad6522c22e87551571073e04295bf00c206be6d58d7703ee522cbef8e2105d2073a0a0c6eb010a05040da81af04133964a4597df1e9e044c0e7c755153506be07e87ab1072128429d80b314ed053e3d7887b0f5a22ec0c381af036a3ce47af8e570446522c034814f201506be6ba948b2ffa1d920d5cee5036a36a20a1c5090a063aea078c01727ce069cb3b8c6481cf17dc2fc8c6c81a704b496940cf870a080c10281fd1cbd023e10282031ce1011e74182011ef100560548c56800f04fc04780170486041c07795ad046e01641b89583000e1ccc023801523fa4ab4c154047802e091c399860728f6033c023806901a6039c12c91451f66191479a40e7854e0a8c14e90b921b6094491940d3a2260a9c8a040cf8e2659048a04047802e091ca3d94ef0e66011c06784a1092e1e848b68eb322c6080491a84e4819f181c2ea806325a60cc4a4990410aba3b842a58fbe808f005c12394ef0c0e45a488991731d6a1bf4023850924924b348b294930a8500563fa819f0695001e00b8247011e18c41b8808f002e560cad68247046e090c02c810701a6001c399865f0846109c16980ef02ae120c00a85c901ce60ac362831f2416193c06785e306b65944ac940cf8896033c5cc8afd055e0f32067cb4917ca2a4c5f980cf17d9039e399865f2f3220bcbb482bb2976112c2668b870796329c074843d08762d3200ac2d3002a5e64bb496b504f6112cab840158e6660ac31f86c5063e482c32785d7002a13fca5d835b05160822003c73301ce172c00340e7ad3a4e9cc1540078e664edc00b86310b3e1d1c0738007305603c4c608de90dfa2fbc0a18447120e324c55a8cb30d0e2eaa0a1d8b9156a10ec65940f1a7ce1b4463240e78c62167c9db80170526039c1919271290a514c483846f0916549428d80e90961039e00b844b318262e46b7843916da2d245ae8b430d0e2a0a069c0d3002e12ba069c017048e034c2e485cb06e2023c3998243020e560c0ab80e715721d0463e8baf17e6146c8dd8ac7025a0fa4b28811281cf108c1f08427002e08bc073933d240e46ec67281870549039e21183e1084e03c490380e681e3005c399865f07fe1d045cc979902f5039e3ac8ce481a70c04047c0170486041c07795ad046e016412383712b06510c09f814301a6111c1f0808f03565944a7982550e5646da047c01708960c9c22393f3033e1fd43c180e701e2445475b8fc71c3245ac1538201011e1bf488740f181ce005c078988d051a2e64139874081cf1e047a381cf1c35034e0a18017048e4fcca2195ad035e0d7407380d3311a1e04146974927960cb21aec017037a2e64375828d0ed5034e0698b2f040a080c14f8e68835f050c00b8247288656b4211842703560d741bc81af2a1a0e6a0d7c3e10ad66234237838704e6013c672848711e2197c32a81ae870f24dc39588f086f35e1428e94b30a8d0d7616982472886181cad694f30cc619a4c4682a7065a1354bc284f70c9652cc23994ad2e9218fc47891a90cda4682196c46f0659050e00b8247288656b49db84c3274e5a743a680790e9202a4a2986950d3220b46268c4906f262341f7848706ba050cbaa866286f30de4a794301802e0c02145cb99079a0e1c068828a873712bca794387973250941e64379aeea1d24416854686e3005c3014353851631a219ad18704023b02196c4d714050c8e00b81a70a62108a18ece9f0dfa3aca189cf331c020734426403585a600d41fd43018c62091a104ce5d1ce63b4c7648e9d1d5e3b341e092d4806b0b4c0cf810b2b4a482c0cf96cf27a2084c123890930aa44341da844b2f8a2e6436584690216090c0c082d32b4a57cc0c38429045e00d43678b010e66048c32793cb0a8e2bf4820829f0eae238447392750f860824ba4942d066909d631282751f163f8a0cfc33305a6) (ReplayFast.packedGroup 6 0x8d4bdc41bf837e40bc71181bb22ad06fe0e98e11037e36e20e9c1d304c506be0c48c60834b0694386872b034a06bca8386370e161af411841af834a1f6c1fa929d029e59920d2c1a507f61a745e392dd05fa1cb41d941a5848a06bca83811f2b4618dca57807f1d2e3c4c38088930b4a0fd4bd1814f034909161dc824504b20fea122c3b9048a0fd412cc69d25ba0bf2128c72f076909161da872f076a541c31b90a10176428431b87b1259e2abc733844b2ed245c211fcc3b1911088ec618e9d06563aa2104c1af1e25009612282df0049071619d8a0a837b521c63f85df191506be15c884e829f18dc0e240558356053c21495d902f64e2c1d581af021e5d8422f805500a106be0bf814f085205ec9c584192bb20b64b7a94d32586053c214817b27161064580414f82f6053c0d5ca2d07a6282a0bdc89b1459053e0bf860308524a14adc93972a5e5a6c16c92951d4e2bb4514414980321c32092c017018d012e00b800728fa012a08ccc971942031c5d783ff18fa045e096898a80b7016c65440c780d2045c289406982322a9455480c7156211845578117156e1c84159814b155614f40a4865f062e05ec96f856b11320144432986313de04940344149822e2adc557814b02922a9c04b870d06360ce20a4c14b15562ae42fd85010291052e08b8b9882932abc5558aa702322a9455480c71562118408b82b3156e052404b8ab3297653a49934149863659cc8c940c7955e2aac08b8ab71572031c2fd8aa7146630ca099c17f06e1045e5548aab0a7a045c55789ef02322a9405485cb155a1ce45598ab9095e2a4c36c93812b3610b4440945318be5194545411782322a944f7860702662aa4555853d02323f7c55a86bb022e052426586e523762a7461c96cb0d42047c15f92ad0fda0ffc9eb8ab315722a4c237863d0bca10b48fb91790aa23d4a0a4c6bb022e132c37291bb2d0a4ab2099c5d10151046655c8133156a04645578aa9155615b43ad8ab72d3a17345598657155a0d545534133aa9e046655c93b7004e2e2a08bcaa715522ae4b4e85cb0b9a2acc5578aa50bd22aac06ac53d26b611fc2b6884a818f2e6455b866f263e009c519809708b62a94553856b15522acc2bb94190705025e028873280d30ffc1da81bc80cf0c241db406180c208fc08b4061848e012e030804b02e605e40c0860713de019c0348d911b1e0a2c6ca4069830e06dc2a68e150516386a033cd7d036e3682030c04b02e605e40c0815b010a021c03081170c0e08fc0a780671afa36ac6d48daf094204cc0348d6b012e03dc28480d50e861e5426a882b10ee09642bd40699b5e25845b385850d3e58742574067830205fc0b98061022e181c063814f047e0214025817902b6019c6c88e43007201a42b18e33026604644b0851516cd046671c8e0b009235dcbf081190a121e541af930105d248d47224133810a05fc0c0807f0d2e1a64188838911ee1cca034c18711a61eac3d787971052046408980690d320c443a396f4823338e46bb97e10a125642034c11316ce3884280853880cf05fc08b860700ce38241458e0e80cf04640c0817f02e6018408b8607029e012c0bc815b00ce38f46ca84a104a2157c71b80690af621cc43a87a50f3a3edc0a481331c4a0f046f2931d068637c2034c54b292638ba033c119022e181c025823f13de05e40ad855d02961eb43d7881110f606ac6c7822300ce01a409683d88357012c08c855d02961ebc43d81170c0e1284111414f9b3a37ec6fc828b1bfd045e08b804b0302073c0a741178096060471c8e430c2a04ea030c18100c238e4030804b02e605e40d580610302053a030c117035e018402581cf8c4a04ea030c4a1020605e46c1804b030e05cc0bf815b047e27bc0308f711c1e376c02481190aba0a84b3d41af822e012c0bf81790302382c6c88de1073a06bc11f83b7151506be0c081731b5605fc70581791b22045c6f0839d262e38840258247043235dcc378ded1b8210c208bc1af009605cc0bf81790302021c0e78d871c16367c08b84a10c4a383c2ae955702961eac41c8837247a135414941cf835e012c030818102f23644081817302fe021c0e7849b1292491c71541cf9b560124153842124160ba2030c2a70dfa040c25086250276056c11f8ab5123e248c972802705c201820d7c04b02e605e40c08e39029e06ae11f89ef035e2aaa0a7ce39048e38f40a0c6110175031e063823f0282053c0d58a230c22391a0d5c14f02e636b40a081ab0aba391a0d5c179029e061c0b98dad0282012c0d5861129e506ae0c3963b214d053e063823f030e053c51185970721053e30e8141818e08fc0bc81811c8236440dc8a230c1a390a063c04b02f2060406381411c76012c0a78625155d053e0a08e3b02e636b4303828b1c8d05060c086310096187455740c79c8236440dc89ee809705cc06381dd02e605fc0bc818102b601fc04281411afa36ac6cf8d6b007250ec3038da91b5e07f46d181131b3a0a9c08186fd029e012c17d8d9a829f128403185fd259905060ee81f703ea050412341138226522a0a0c04903ba05fc0bc818102b602143038e431b2a38f47078d7b1c4a00e42508141291637fc15384a48283056c04282e1022637fc15381030dfa4b92089d563068e1afc2c240c783e607ec6d7406182f205cc03f80c7047e))))) (q (q (q (ReplayFast.packedGroup 6 0x69c510844917462274b3f812d1de502a65108079ae2601e204ac63531460414c5b4079832a017c9af81e50b9601b403c809511f6172c0368351083e02a4a6c97748153031c054822108762f7a04ad35f0b9628a48e4826680f302f49af85cb05aa01e4b1b8267145101e60f280bd26be172cad6806d2ab611dc16a8a1d13de5614a3e807903022344a69841f104606843a4952b105a27f415780950f2228ba03cc9ef2b0a02f403687490e9a01e434a88230246534c3b989fd05c610f42a442d580da09a6091800684cf0b2c50c41e58b960ca20cac5cb145a02a49af8c5a80bf099c1f1805f002e288202fc3e300da291c9db96d1083251a4bb9950708860654109863703ca0e0402f957d1be5099e303826700da172c0018a2084cf005c2988a2082d701b431b85cb013201040b540bda74e0d0c05e4125a76a301a05ec267024a02f4360940d148e4e9c2e585cf04d20b9462d8c9705aa309a172ccb304d34e9c05e812504d20cac8fe86c1281a0ffc2cf833b0c0e0b9219dd3a7017a0494134832b0b96324a195c6c1281a4e9c2e586d306760cac0638c1b2c4a31fa19dc6c1281a4e9c2e5833b0dfa0cac06381a7113a17e481f433b8da647f4360940d07fe4e9c2e585cf0656031c0d3889d058217e40598dbf23464042195c6c1281a0bce303800284d302f452393a70b962c7c05e8a47165602f4360940d148e2c4405e8a47274e173c58b812504ce14fc8fe80bd0d82503452383ff0c0e573444392bb10fe000c53b4267817a291c58d86c1017a503460b8125274e172c63885cf189600fc36080bd148e50341338c7d0da631e2133cb1b182e1bc401f83630d9e1c2a092c125143907961c082e3001504969d3812513de07941a18a2883cb02f452393a70b9e1b040788a19012a038c948851b0992570c9ce951b09561e6c8de8636824b4e9c2e785cb23fa0ffc05e8a470d82503450c8a15145a10d44fc82c314ca288205ed3a70b96167c8fe80bd024a099c20f82f303ca28045168a210d0e282a0f2c267274e173c360977b018a172c05e91fd083e0bcc09281dd18ca23ec195804b80960794059833b1735079658f82691609012e1ad8ba3025a012c6bf81e506a90d6e0c585f91b7d0cae2e78c5b062e2caa133c12503ba4e9c47d85cb23fa106c0d38267142a309c0ee8c1b113a305c5ca85f91145099e8fe8125274e0ffc2e5859f04ce28041c68a2d086a288450e85f91065099e8fe841b024a02f41ff93a70b96173c1338c5b03ba1b4c1604267824a4e9c2e581dd23fa106c0d388fb07fe167c1338435065631c45cf85f911fd0cae195835d17450cae0c481dd025a12bc77d4267824a06249d385cb03ba47f420d81a711f60ffc2cf8c7d192e2ebc29f961b025a220477b89e310c213649634125824a0cac9d385cf13de286405e93a723fa173c04a835b13fa1b5c20d85cb143a28b45108b1304ce287a1adc2cf01c6146cae1952927c2195418492332e350cae05e93a70b9e47f420f812513de03c42218a19012a272407185ab2cdd03c63758381310a002a05ec32b017a03c48fe83ff274e172c2e7859f145204941ad8bb1172e2f2c5de835da76a586a1adc125289a005c6118c5719260f0c47f40f186864e9a05ec0f10179012e0258eeb28fa35fa025c0170096141426e8d8086ab3bec6ca804b198a141219dcc4f04d304b40c585f91df503c68fe841b04d102f61958bab145247f49d385cb120e23ec2e786c1002e03c409683c3017a3bea195d1fd07fe4e9c2e585cf06aa0cec20d826906562cf2134d3a70b9e01bc13443559a2e0d0e337806f012d0cee9d385cb145a325c5d78cb3184e25345198c6c8657335469d8a71233a02cc00b89e303162be215dc5ff0bf231fa0e3c0c7046a323202ac53d0655004e037863680170154c51870d0c0e01bc31b97990cf219dc01382bb0f3627bc0b5859d2d9e4434107833b002624f400591270aba287a005c00b225a13646fd4013947217fc626400b893a002c7968fab0a96071a005c00b1b0a3b7426c80128017002c98381151b390cee89a9131225637fc0058f3082d701bc31b870d0cf219dc3cd80270cbe175cb8c896a80ab05ac3178a2d1602173c2e583430e660cec02a8a4d146a297c52b8a6b04cd0d0e58085cf0b9628b40b5859f0cbe0d0c1aa867512a90d5632f8a1d1442286429f93510f161dd451288e70ce6289c3cd8af512dd0d0e58085cb1a3505ae51686370b3e181c58085cf0b960d0c3988a29120a240450e8a1f1442286468d853d26a244c4838945b2212220c299816b25724bfc9bd8a26868728a419dcd1b15d90ce664b875919290cb6613875918490cae39493a2828b097c44587fb28820e9c1d286670cca0e2c0a243238b66062c9bf858a862f2ebc00b80a90166103406385cb18fa325c09694088623514c62f4301820e0c9477642fd838207b40f48daf2b5639ca17dc20f25e218da174c5e10a3605ccaf7815485bf389470f860f1c410afe7a78f4d0c1e3d4a15cc24721410ab68ac8213210d01e603680788447088c15642b389823e9a03ac9df074201d474242af87020b8c4a28a34854707dc0fd8e70853b3abc0f98fba8527128442d428b887a30ba138cb0d16d9098eb6583f30f8a4ee4350425980be60fc4d58270848b51a410996d084631214a6c831283a7) (ReplayFast.packedGroup 6 0x1040738d9480f317b46e9405da3fa1b040208395002e091c0638119194233ec595935f18b631f4bbd80b3025a03146c0801b93fe04f40179524802b0e5405e80170082005495683ff0136514c00d811919522cac9af825f18b61dc463e401b82be026c00a92ad07fe0e5405e8017018e006c2c18078803702f40af809b002a4ab41ff86bb00362f9c05e809b28a64d7c5858be317be47fc5f5401b872a005c06385ed0e6e514c1c5843b00364d7c0b5863d12de01740c584e318e9062e2d78b1d04be320a0b5cb2518ee328c8ff8c5480bb239447188410fca1fec9c18c4b18ea2c6c8f0805d18ba2d7426593da80370e5400b80c708760e2c638984b19224e0c00d896e82bf010463980411932026ca298b2119420054b4e859f072a02f400b80c723fe31449af8c8d028b1a1c5f4409b80820e5405e8017018e026c6508c9b183a1b644c68c8081370e5405e8017002a4ab420f812707fe5a74063809b184e30842f6896f11c6218460b89971831026e1ca8017018e08d4093859f071a06249f581af103a1eec0eb80ad028a1124373809306ea1df404d41458082031c11a8247212a17b463e4127aed259fa02ac38d072a005c06382350b3e10d49f581af257623a44ca401580820e5405e8017048e031c02a8cb3193a508c2f6812707fe00542cf814528a6513461181af18f1051605e8041072a005c1238055193a508c65280c7196617b4593825f20ae09fc0428bef10d2321a00ad3750029049ea258b27081a421a02ac041017a0154a259355024e3264590834f18a1049e02a944b00820e5405e8017048e51cc093812d1109049e1ca8017018e08d4782840d065d01561ca947300820e5405e8017018e0154073c4df0bce17b4645405580820e5405e8017018e039c9af8055194232a462d8c7d1916092429a856d10c22234316405580820e5400b80c70da61d7464c8c5118e6320431d91ff00aa2c84a298c1c81cf01041ca80bd002e091c063811901ce0c2c423875d05dd039e0208395002e091c26e80e7034e4f9c7c48907025a2d12073c041072a005c12385050eba54ca05ec041017a4d7c50c8a23143a039c89d8a1b144e035450f40e7808202f49af85b5143a2864516873714460e542658a1f0a7a1d742b68a290d764ab437286a101ce28947188989071a097c50a945313f1039e34995b10332094c2b840bd808202f45118a2d0eba09b451440bd8082288c07380bd14360e549aa8127020b01044b940e78b3e4dd42d140bd944228b450f86df0a020104511824f02bd02a6aa08c9c80f3045c483406b834e01c47fd405b8bda3fea025d28b25ae375a020d3b7008201ac50c404180d6287405e806b144a012c05e804100b601ac2c1807928a628044fc825f1a365e5a03cc04b0082160c03c80c70862346c29f87391172220448988c5141101e6392863b0a7e1ce42fc88b92f2e22043ba886111ce22cc8728f2b12de0e5c5d4406ba76e010402580bd00f25a74146806f255a18dc04b83ff045e197c03580170e72031c11d822b031622c444088870f7a07540548193173d02a63c5834480d7005c0358c4b018e2e6c3438bde80f3010405e9473002e4edc0258583018e01e417080a9062e02cc13485f90c6e27cc9f98dd30616365417e82968153005c063818b00d62e6c625897512f2314c62b85f90e4e103409685ad04be0b144418881110e1f943de8367028a075203cc041002e4edc0258583017a01e40358b1718ae514ca2586d307fe0b0203cc04b0082005c063818b276e160c05e85b1045609a431b856b06fa01e4a29890723ae2c8a020c6070152041431b8041048a000a020c0e7017a291c9db80a9020a18dc0258583062222740d3804102d5039e05e8a47276e02a408286370096160c188889d034e05ac35d80c7212e1c2c07386e7088e21f20b5c0c7045e01b42cf958502d6111c09181570486041c147416b996651345938c57278a308a082c0a900da167c9db804b0b0602f42b5862f020a05ac18880798b06069c063889d0bf21c6c1ff80792f39041605493b7148e012c05e8c5b195231f4230810482d702a4523860702d6000c036862f276e1064a3497732b462a220b5d3b7009617c40ca816b189a02f42308c82832b17c4637416ba76e3134025856b0152291c05e8c83020b14fc036859f0e4a475c2a98187031e218ca348b1110822ee2054d3b70096160c05e8a19144a2874054856b1a364aba054d3b7143202f45128a1d08c228b402585830c6e02a418889ef2b5a069c03885f908ee40d2054c637276e287405e8a250e4a18ec50c8a4713f21adc516804b048a2854161816b145206c450540798bf221fc95e82c480bf1b9c65d404b820a01e402f80bd276e0794a3e95ad009611dc62f81a7088e325c0638c4f21ca546444e8a208097079402f95ad276e0414a3e8079017a0654638955b08ee0b5431780a9000e0abc09192ad05765f6465393e700950b56b4e82d5144106560ca8c7083cb017c31b93f3020a01e40f28c5f088e069c0528aac83cb01e408286371442017c9f98c71276e02f4b3988fb032a27cc0f282af9a6a2f3466591ff1671079615d830b0e2e554c5a24195951a2b9c4f74105817a017c03c8a47020a065431b9453034e111c06393f301490656091800714410416bb48a4711f601e4638805f28a6)) (q (ReplayFast.packedGroup 6 0x291c59340c38042057c4da935f002a1cf495680c305c21074ba88b9d17362e7c06a8ba08187057c9af80c7018604f451680bd18b62caca8394eb184d04f6010815f136a4d7c00a80c3027a2e6c5008ba912de46c45ce883d23c22c1209ec041048e00840af89b5018e030ca838c39091e058409e917d046a093c50f4161aa0e111a0afc041018e00540108ba51942318c30086df1446057ca838191183a47cc590415f804201049af8015174a11040af8a471641057e0208021018e4d7c650815f1446167c6318c5123be20f48d8911717d1057e020801500da2e920abc23504ce508a0a1d0a5027f17ac577413d935a425208cc0151401044614582708187030c08241018ade288a061c0c32a221d3c0208247085247f4b6896772dae53641428101151231cc3aa817081bb010400a94ca818b063464540c3820a1064063809b017b00545d7409b887600545c640218082132c00a91c90b9a026c12380210e8e46ec05e80c3083206849ed841b2d0a532c5009555018a1b940ac83812e7e010c7c090710eaa2a42061c09b01ba030c082c42d1f32031a06ec09b2376582c265804123de16da061c4cb2392026c0108747237602f402082470b9a0054a238041155e091c0618159052d030e0208a23155e091c06180dd29962f3c2ff909481bb02b40208a23155e091c20e8b3b046617fc42340c380822f0c20e8b34817b112c9ed8446815f568c8504021815e55a4020809b048e005405e94cb2aaa04fc09e953b010a00bc9ea8291088e00845c640bda392026c05780bd2376577c95684cb295e44142e6807f295603744448087023e537424580330185037636482b70499030e8fe92a2817b0464057c0af04a20374020809b048e02f405791c90b9a0104082928d23de030a082c09b09ba30e413940dda55a041205eca890136005402080c7174a17b45d740af8082026c1238015015e137406e8a89017a2abc0888bcf0bfe2f0a088c0412392026c12384dd08e22a2495685cd07720ed452391fd2b0e0ad4396827904625b8c1f0828281bb010404d824706e502f6020809b057102be56392ad0082472404d82470b9a112c08880af01060374b3f89eb2802030c05e40dd81ba050a088c09b0082112c95691c9048e17342658381220a055c088811b0287511c511411b83865b349bc4111813601042258247002a59fca8e95d91016532c54093972142008460540af8136112c95691c90b9a0054057967f13d602f4a1b95d915022eba05ec0410136091c1998df3127623b2057c0412392026c12385cd015e02f406ec1c329564de205ec01514021b0c1da40af8082026c123807f0222055c0568041048e511c14b8aae8137132c02080af017a4ab408d80bb0286020c06e929129a2147ca1084452892511c24582e90216043c01884cf05be57f4a64809b057e07341568eb11f7a45544dd9152828b508422294468287010400a8431023602ec05e80af09964a44a108445288e092c0bc8041288e049ea5f83b48237132c05e874b0d2a604c00a8431105a037436183b50233568c8dd40bd815e00548e484310b9a132c0208747083a02ec8dd94d902321cac8f795a32516010485a9291017904668dd80af099604640a740f38a56186430880f28233010405d82132522045ea1082a8817b508422287ef12e502be00a852f0861026e50f82e3223e3e9c2ae912280f3377c0a18ebd0a1a45ea03bc42b07260b1c3bb8807067a497c1e383c901ea0a9c1b7405d8eb60f8439e97e3064e0f84a10875b136e26cc5f9807903ba1d7c16387352662206c40c924b257232bc36e82871e2e01dc3bc938d067a1d44153849901ea0584a4b85a70e3e203c02e83d880fb58d41544079a8aa0f84193844d0eb61cf403c80c70c0e5f8c1238cfb20fd01e61ff8bf3018e322c1308cae80cb1d7c3ad8cb280bb4bac1c686dd058e0a1c78b8077280a1de49c68751067a5cd415383cf023603d42b084992cf5016e31e86db00f901561c6843507cd006e31e86d90ce100561ca8041017a005c063801523fa4e9c1ff801b00b601546508c1d2e2e1cdc1c68189086a0f9c40c8c9b0f26320202ac015274e016c1ca91fd0082006c20f859f07fe1b0405e8017048e031c11a8055184e31f40c481af025a59fc02e82cf2c3a55544da8f1080ab00549d3801b23fa0ffc1ca80bd002e031c2f6806500aa305a032c0bd072a005c0638235002a4e9c00d859f23fa0ffc0968065086a06ba032d1fd0082107c12380650eba308c09384471e0d01968fe8041048e031c8fa983d290604f403284470062306424590e5071d017677594831151016e00d8015274e167c8fe83ff00820e5405e8017048e031c08c81a700e2017411a805a80bb01041ca8017018e307464682f1071a17e44198c72803702f40208395002e031c00d8079191a0054a29805d274e167c0a2890680f3006c05e801528a601748fe8041072a005c12380c70bda1d744838395002e031c11a83ff025a045c7888c93307a520c3f1401b817a0054a29805d0d8201041ca8017048e031c9af977b018a006c639890f015e01e200dc395002a514c9af801b017a01740208017048e031c096816b0136057c590416b825a4d7c0208395002e031c628815f846a17b4788409b817a04b41ca801528a64d7c00d86c12ef6031400b80c70166) (q (ReplayFast.packedGroup 6 0x58c24b89c680e3010401f80b7066e091c109806d00b2056c08594bf00d6574c015802121ee086410b81dd00465e44148807122623b4407a828880e3008c020803f016e01acbc8824703ba085c10c802121ee084c03694b5021652fcae9802b0522156431280ba80db010401f802121ee035412380bb066e37a4b1a862500b741147b481b51c85011601f8041048e02ec19b807c808730142ed8c08807f0054036803f0086047cabe805a8087011401f806b0082010c0b882648087016c010803f1006167c02197952cf201140d3872b0e5e077400a83b72416036400a839501aa008402090f708da2f2431589e920ca3e3c0958f108087011401f81870046035403580210702508422282590085016e85080458082008401f80bb034d00fe01f80410176010422381a2807f01140358023008200fc0a191ab0b02016c3ef80d4808b00fc011814300822574850403f80e2026c3ae803f01aa008464b8c27031e011204dc01500da167c06a806b004201045908c1d191a101c639853f1942049409d4071807e008c06a8021008256dc64e80459fda18ac806403f80d600540118041007e2c8409e8b2a807f01ac01f80a901361bd437e86ef198a5cc41b2804500e1026e0108041191a1d7464b404581aa101c161806b002a01b42cf8cc5015a063c0708b411fea3a04022881b103a1f94b9687bb05f212fc25d81d901ae1e544068b4b0e5a4052022c0d5031e01ac66293dd085207b411480c6807f00fc038809b01aa02a403d801507fe01b42cf80d500420104ab480bb037a089c3ae8429192e322c0228bf28153008c06a8021008256dc0544071804601046118c1d0eba309a01fc04100d6035401f80c7046a2c84c3984070042071c00a806d0b3e31cc29f8125194100fe06a802100e200546d8809b01620bac7f583af07521fcc7758f030b3e059c15380c707fe00541ca802300421cf41ec8813114a00fc6498c230ec2321c21a81a8807f031c1ff80bd0eba00fa05ec02100821cf460e8763026a3232058c06b008200840388b2101aa01ac01080c703a62c7a04dc041004225c200ac023002a02f45d5875d02d5016e011806b235656fc086816926aa09f408c8732807f0354010804115ca60cc0d388bd1ff5008eb4e859f007e0084011971900b615ac64b8caf18da17bc645405b8082008404d92ad00465c6487b80c30176106435d870b0dce5084222903a8047026c0a880c300d6008402080b121ee008cb0186e72422026c1ee808501aa010406180bb255a106401f86bb00d6008438292dd0e56053c0bc81731b820edc13c94c11bd209d45f940238d7601ac02080190496471c0a7805b004502c603580b101ba580a06dc07f010610a406d415180fe026c95684190d76008402091ef02a2062c91f909731361b9ca10844521ee40ea0c5c04102e347bc85040dba8421b9c1bb80da82a3010401f8ca08187030c04d403f813600fc061d69d0042010406186570ba1030e9568419088e4ab420c8105018502c635d87ed0dca0104361802300321ccc383805b92ba5d8201fc09b255a10640108041007e324402d90f7016225444b740b18042062c04d92ad0832306c06a88e1238a142a02dc041004202c4b4e403f81365a740108041007e016c058c5d10dca01acb318f4b0161016e956841901aa010405d81f9184230543f38c18807f026c9568419031601048c49575007e016c06ed69d00420104b3185d080b701049568419182a03545ec8c212aea5a742cf8c17091222044368151183100fe37380d5058607245f686d9007e2f7cb318be317c2016c35892dd17d5026e06a8017018e02f406a801701ba0104123802102e24ab41ff809b171d062e0c5806b002a2c120c5d50700d60104590806b00422c7c0c5806b1655062e06a806b1622072458540d581aa287a0b8c021002a2e8a0b0c0410042174403640d5802a280406a84292da206aa0a1c06b25650466035804102c1035650e804114460464516836b0eea4d9450c88710bca16848f5969508f2286c06a9367145104660108a2081ab01048ca406b81aa291c00b945301ba01041238021002a2e8c0b58ba10bb601aa06aca470231030e01081a7008213a403890308043050c0b8875d0042030c6434021a6be00840c5814302e217940618c5718f20354655402181860084634818b82861d740b840c3802a030c35d8171028610c4523874b07fe062c010873f031a2c6463386d917c214b440f8d08831b00840a18171002a4d7c06184310e7e291c0c5818d1432312c6268b1718aa15b41c1886b238a5ba45ef418d802a05c40a186bb01861d242188a470b3e062c39b8527096e06440c68a1d163631dc8ef82c30d6e5d5a0c8c4b70dbe1cdc50f8c85163a477c31e82c30d6e47b20c6c1710a4e00840a180150d76030c3a484310e7e291c3a583ff0b3e062c06a8a27164a477c1618bed2de620f20c5c1710286008400a818b26be305460b8c130bd2306406a8c208317030ca83843082e3010405d80c282d7010400a8ba4828701040a18ca082c347bc4bf4143828628b20abc1570c11057e0bc9569221a536a0abc61b2266182c89a4143a6be31f40108c6d18b6030c39f8c8b0ada163459591e1107e21b41c18cae8187030c0af935f018e00840ab8041048e00849af80c30882050c063413d8eba) (ReplayFast.packedGroup 6 0x954390801b17de2eac1c593711955006e06e85c500d207745f781470a7a01f41f08255193a1c8400d804d02a6601c5938417196e00ea0a9cbef028e235443697030acd006e03e801b01ba171403481dd17de051c659843b0a7a0f8412a8c9d045e51ec0a98417164e466446a88cf10da46c43df8569222e083423c8c6901925b520a9d511251a00ec88685c92bb607346d7401b8036079203ec07d196601a406e8721086a321c02e85c508160624a1c88e12ff61a2c33e96ef2f81006e659806901ba10f40a983e1190e1e1447091c509ce006a0a9ccb301ba2e440a98c9d01ba4f2cb808cb300d2077412a86e1193a061c0ee80dd17de05640a38463048a3f92068c0d1060a091476a4153996601a421e878511c21dbc64e950f18ae03741fb83ff2a22308a054c4172bb2577401a85932dda02a4ae7406980d20654514413d8bfe473423187c10d1223f207cc13d01f23ae40f69158827b41fc7458205210d04be09e814702850056026801481f307c4b5f40f5a20648c427c40e781f20ec45004021825e03d40a98021033204bcb3f8ca1018e28b41238cfb0b7e039c0618657136a31b40df928881cf039c8564153825e041416c83fd1942031c1238a2d17e60714645412f818e10ec5f480c70eb610ec0a941258bfa0492072c94128be04ba008c2a7020e5aac0728501064e00448d6422ba59e067a0d5c99d035507e6572813f0996222209fc13f19c5073677481cd1f9103860ec80e08007017400184468183030458540cd83ba0b6c35c86bf0d465f3c00e81f9019a18da0fcc1dd030e08bc88682372b5a614ca6981f9030218c42cf81d70f7a236c245803304f205c470d83b10802023411540ff8d7234c41dc86bd0d72181c0ca95ad08ee34c4a3e800702e6060438680ff246a0cc207fcc4d163a03fc78c80b30a96384a12fcbb7159e341c66c860113a50916117804c83630cd47e741ab92c642b431591a08297179c94340e38296071a03bc70d0b521c2a02ec01b143d011eb1f82a3008d007e00f8ff91d2607ec856401fb0e262b200dca15027628b400d89fd003e06440d8805d14460a3450598051439007e516801f0bca17ec2ff8a23143627bc0d8926d09a1007e1708a2d003627f43708a150276255c47088e9238a007c3ac8a2714160a1c03b401b838e038c09d8a152ed227e40d582c30d6a346c5108a2d0276009c50c9353144e006c44141ab945a0e6409d40e3945a04ec1cc81c7145a28540138a190356289c31e86d901c6286cb85824511c9038ebe7801d2ed2528407194d72b8606440b091dc849b014439883db0afa014c3864245abf230a2120c051038d078683f81dd1d625fc40f092fd2035029ec3a80a6839724e41f781ca818302cc06041c58bce08d45bf404b8d7e333490a804a837f09149c283fc829737dc0d2407993425762004c1c5020e043c085808323de4434120862f2992556c01880092f2a4f5408284470a3606fc03c8a1a8013165c08e83af0e561c34004814b09ee059a0a5c4af2c7e052a0e2d5670afa18bc1268179299200c412f809502920ddcbca97d50389097e12681c684b331440af875b18b5094ead18022849f0bb404893c2849b124c85a910d0c0e18bc23242498402245a122c2d927a508fe18480d68477111cbb6844a83bf2b4c0ef902281171cd4a094015802a022a119c01506a508c600a8a02845b005411f422b802a0aaa114c0150549086600a836c842f005420241f9802a10ca0f2c0150799078e00a92c883b3005425e41d5802a0a7a0e9c01516b5073e00a8b708393005457e41c7802a2c020d8c01512b106be00a894a835300543fa41a3802a0d2a0ccc0151089065600a8280832700542cc4191802a10220c7c0150629063600a96f483170054b9d4171802a256a0b5c0152f8505a600a96da82cf005440b4163802a20120b0c0150849057e00a8c5882a700545f84151802a300a0a1c015142104f600a8a58827700545154135802a174a095c01514e5049600a8d2c8233005464440f5802a32d2070c01519fd037600a8cb081b3005464a40d7802a109a06ac0151759030e00a85d8818300545fb40bd802a1b32058c015084502a6186833e801f157c007409f947a0b34521409b802a175a03ec015065a308a038c01501820c3c04f96f480db054c9c280a480d7078c3dc893a808b1f6c04f97e4801f003c3cc87a28083005419c403fabb2577420b82130349008e00a918c8043330c00ac02102c20052010c0152d12010401f80b7066e091c038807d004205cc107805902be01b2010c071008a00fc0118041016e01acbc89421013608440108356813701f40388041007e02dc19b824700d608b4a6d8cc502f201b2010c041007e02dc01094c1052101f60388045007e008c02080b700d65e4412396c3284101c601f8041066e091c10c8071088a1ba4c004071808200fc12382190426085c0ee8023016e01acbc88337004243dc0388179049601640779635299200bc222848d05220c9c03e809b039e390a04dc023008200fc05b806b2f22091c0ee82170426086401090f7066e01c40bc8059049603bcb1a848d299200bc1488445064e01f405d86250082035412382190426085c0ee8023016e01acbc88015208a15640dd83ab22e501f600291311fba3b4471e89ed233e465c87e80370f2a)))) (q (q (ReplayFast.packedGroup 6 0x26e72e81f31dd1016e03d8237000a014c075801f0c0e031ca6b8107308e614c08982432c82018401b809b108606d4c608ee901f60a9c6f484a100b5026e029856b003e18c4048c01f00f6071c05280270135018e153816f03e63b44250810300b7018c0a3934a80a701ec11b95ad00b6014c3958aed0389016e075807b02ba02440b2956900b502468cf80eb00f6057472180912b5a007c30386310482071c3998027066a261c32f919101ea524cace831912d506ce0e3828c82cb03ac03d80c702ba3f8c02d81f3308e3b4a0aec2372b5a031c02c94d702e6242a0adc095061503ae075807b003e40fc0ad828d004e411c3178335012e41140ae958304da05e417b8efb1b7e53a421f903482bb0b542ce809a82b703ac1dd80eb00f60cb4ac1984f050605e40ad8447020a40c20add5dd07f602b411f900281d703ac06380f900ea112c2578ac70e810496147874081c303840ec812481f351ec03d40f5aa1e1f22075c07b095e02968dd830080f7007c31b80c700f64fcc49c407b80f655a407580f5014a031c395844b1e5e4c947b786f9038903d631b801e81d701ecab48447014901eea6b80f901d6000c00f807b01ea18d203dc01f0fe6056c31b806f264a01ea07ac0f50c6d056e22580a481f303e431a801e81f3007c31b93f329ae056c00f8637014a03e4aee806f038e0c5403d40f9803e172431b805d00de01ec242857d01f1056e00f83bd018e18dc0e9900501eb071c03740eb803e03769f98636803f0374ab4801f019205a4ba594d7026a085451182470355007e0b4813502d2091c063974b003d03760b480c7048e04d4ba58f90819f05940ae8f8680fb448c8c291491c4a03ec433405580aa01f473581ef1f0d01d6067807481631b2c07a409381623492040c3ef082e095416994d702b61a6c04980eb0f9a4e14040828506560b3406e4093839a024c1558285248106c6214822123ea072a0d1c3ef29ae08aa0adc2d3058e0a240df4101b09e24fcac140f99a660d1c14040d5839e0172058c96d317502b616480d4814b029411380c6811f5fc4833810080070d0c223800280cb06c40478ed503fe3f92001c00301f25dfc02e83432c16069c05881a3048e56b4003860702c6056c0b980ad27965b3c2378501020a45648aa91531f7a38448a8855d05ce0192056c34300ba000c07c80b10346001c0b980c7064a041425c406b818e01ac49d8121015a0a5a080d5051f0903e608080b10686000c02e81a3018e03e4bc981b329ae047c28b41898186579a080c343088d02d66cc981e80af09fc9c2405580fa07c41028e608007000c02b821700ba0d0c06380b100aa077c8fa810129ae2d4a02bc00300ba015c058847080af0d0c00191f5042e031c02b80b115a5015e05880558006085c843800300ba0d0c063805508e2535c05a40558006520c31b80548007015c1a182470c0e000a0b1c181000d015e10b805d0686031c058800702e6015a0a9d0090dfa407202ac05d0686031c11a805502c5040602e8343018e2b4cc4991f529ae11c202acc1d068601740808153174a328406381890e4610d402a92bb11b623a43ab867d1ace1d120a9c343183a2bbc1a180c700ba062408080b1048e062c151840f02a6069a1a1c01700b90cf619e860703150cf60638195038d006eb8e801a83cb1bac0f240a98dd602a2066c0cd003503fe07f801a8027004c00d407780ee006a11dc23b00350936126801a8097012c00d403f807e006a19dcf150035036e06d801a808b011400d43398dd6573a091c6eb0245025604a801a866b0d0c00d428d851a006a04cc099003508ce375823284631bac1184025804a006a084c10900350cce1bd801a80a3014400d41a5834a006a0a4c1490035025e04b801a865f24d400d406f80de006a075c0eb003508663758218865b1bacac2432bad6a006a194c7f10035024e049801a85b70b6c00d4027804e006a02fc05f00350c8eb90801a86335f5400d4317a952006a18ac6eb16c10c46527801a861b5da400d430b89f6006a0e4c6eb0391071e37581c6860b212400d42fd91d6006a17cc8f700350bd6b9e801a85e3200400d42ef8fb6006a168c2d100350ba6b58801a85cb0d3400d42e3b16e006a170c31900350b7e417801a85af0b5c00d42d5b146006a167d2c300350b3694b801a858f4a0400d42c58dd661ea161c6eb2b0d0b063759790857f5e6400d401d803a006a15cca3300350adeb32801a856b5db400d42af9bee006a00cc01900350ab6bb2801a85575c8c00d42a9a526006a152d22300350a8e32b801a853f5a0400d428faf9e006a145d3ed00350a26a44801a850f1e7c00d4285ab62006a141c6eb2b310a06375945c84ff425c00d427da69a006a13ad2c5003509c6381801a84db1c0400d42698dce006a130c6e50035095635f801a84931af400d42458d72006a106c679003507b633b801a839b0dd400d40bd8dd602f20e2c70d003506660e28607033107164fe81e501322d8a0a9c0c3239104f68428ed682531c8c353832281fb3ebc80881f31d510376a42827a80fb080c1244071af0201c2034c43d0f09019607e8536807710a43fe401b98f2037403280dd193a01a40ee8cb30036127c6438bef096a0bd434087c707fe308c2b593d5030e04a409e401b990e28a403481dd196601f429e80dd07c2) (q (ReplayFast.packedGroup 6 0x31c15b844b039a1f5401e8e6703620154090824904c5015606380c3036100f606392cf003a288c01e828b1cce4bc40619082809f005c511801d28c1013600e951d27164f442b89603026e013406387cd25fa023a01ec827026a5d2c8ba401d803a00f4001951d2efe4e2c9e88d0d0df615c4026c01702f6039a01ec01d021e00f410483f4807b040406a810f007900e600581a6803b084c123800b24e25214ac18181046e56b4967801d05821bec04b802704d2015419180aa803b084cad692cf00720ce400e8349300100e60e6844a803b084c123800b24e2043cb0a92cf2aba031c11c95830302124cad682c50a8e121c75c916721de45cc7a38fc90662125c01c81150d220f040658bfc80170074005804d00c21724317833500a2025c0f6820d0f36031c0028301221a164cb67820f009e0abc1db83b51b82155c17c82cf00f5013e026801d00c218bc04b81ed00161234028820d0f360c0400285c90b260cd4a7484590006013c16e82f90006001410796cf018e18bc03b83ef01ae0bf41788f7700f704443a098c7044601f203bc003000a083c88680c72a3a0ba422583330352396c154833104be03fc04f904080eb5d8415e81c480c3013404a8594809b00740268005030e08bc030806f8eb208a2031c12d01590186005823327960074005804d2b5a031c24682310a521d040629196803b00bc00593cb04ce0134002800b003a18dc9b994a72b46635a026c00b039e018c165950f1431007603080c7003a011c49c802f001618dc31a85c9009a568c070821900de0fbc3958a892d9a39d2037c04703ba111a030c01d00c60892017c0610c6d007606e800b0c0e18dc0bb86350b9259e40aa84cf032a00bc3ff82670e560b8a008c1610769002e0058011003a0014b1b81cf009a06bc09540118022002c030c06f0c69007600580110afe5b1c03180c7003a01844558fb080c7067406a406180164f1c008857f2d8e0184ad1857d00ea06740319761158e037c12e4075ad8e017406a8105088e018c08d852502c10186008806100de002c026857f0006067497e80c7003a15f403a8fb100f604ba03ac003033a018c16c8ac70a4a0d1c06b83f480c7031c22587cd008d01860058634803b1cac008c6370017002c02e81cf000a582c2658011020e2224ad6848a8023002c02e81cf000a01d4b05851b047a122c04193ae801753d4002807500160684886820f011a00cc11b95ad01260b6c00e828f04c2018c028809704e2018490f8077013605c404881a91f8a3f0c9a080111f65024e0058005030e08bc114408d800a013c03a910d046e56b404995ad046e001426583df0e6608f4083848b111101d6317807480170014005831b00eb531403a400b846e02941ef800b014a0014399865f2392167c0468e9b0896548c34e83f507fe1a9c38487450eb2235c0f2975917e50236ad68237014a00149e596cf221a132c37493db158e283c90f808d03464f4499d9874811b035c0d480bd015a071c3ac864d0f661002005c0a5000a061c9e580c7045e0b6c1478063051a18c412280970d460bf40648e9b0352197c9c5808d0852002c46787bf040e082c0a385ff17e50296002910d046e56b40538075009e024e0528051012502960028075221a56b426580a50916146a053c237000a44340c393cb045e132c01994c50b3e0c6c148809b01521a9c0528ac72a46112c07881c90d3a0fd439083ff0e8a23643dd81d70eb21eca052ce9b29a6614c9ed8123076e1934399409b89960b6c14782af012e09c41828e9a81270edc399848b04de618400e4091827601ee0e7822d018d01d60c094d304e5018e12a82da80c3050c06382a3000a0b9406080cc80bf16cc2e38c4e80b757846e381eb03de35aa00cc0190e650156194827100bd011e02a8092801731bc6268c832f560462003c107000e14640539478800f1a5c34f83592cd5001607580c7000a07dc0fe807b046e014c00394d702ea611c083824300c2071c0da845d1dca044c37e8edc800f01ec0058053018e03ac00281f703f603e403a80072b060ce40bc8349038e392417b80468017001407585970015014e03d80c701d6001400580a50249011e0da8d6a8017031c5b482bb1709001e73686fd1cc9001603d947b000e031c002801f001606ccb70400b800e0014063809100e9001e06380eb000a01d4a6b800700f606d4c238506800f36bc0fa8e24800b014c075807b003e08dc00283ff000e535c083984730a6044c12180610376011c00582ed01ca27e41ca819f0005002e00581b3226d011e0dd83ff1e7a3cc4176824f13f20c9c0cf8448800f0014075807b018e001c0db81bb0135001e00283ff27aa0172002c07b2b5a0014029856b01d6007c30380c700b6001c0238241038e0a743998027066a120c19194bb143613d40f980631d9a3aa408794e90ae6124c0744047803e031c0d980468137115497c809a800f016c03d82372b5a001402980eb003e181c063800708aa042c97c8059243a590404d829d007206e402384ed02a63f247398fdd060e128407b810301fa0a9c06980f482a713b4085860703e63ae418380631d52040e1a4830f2c05001e02d807b00a615ac075801f0c0e031c01b81b5013605e4ac1800701fa3a8c1ca80f5053a0eac0a9805081eb00140b782a707b2018c40886531fb9) (ReplayFast.packedGroup 6 0x91c00b801300f200540048445284243dcc5c401f803e004c0078247002e000412a800d0012008c190401f801e091c00b800930760ed4007983b0026091c00b800900cd006e061801b0026003c123801700f200540048445284204f4667401b8026003c123801700f202dc19b801500b256ac0b985ba802b00041868012801f004c007800104aa003400d86a1002a0b5200dc013000a005caee800104d2030c00d400f8026001400b95dd001a0004143801f04d21644007401f80020ab400ac013000a005caee8001039a005200dc0092842111434740158026002400082f5001e508403881c28027000400280990176004c0048169026a06f4a794013800a3314009800d001200040ee80170132005400f801b28fa042cae98ef5049200b40158029014205840c6955d29be0094098890d21ee5d2c3e5401f802e004c004810d03c6537c359401b8002026405d81ab002b004c000809902c2018409a40138012005423881d1198a003400983fb000a000400f83db07ba00c40a497150036036c22281c280630bdc41d9836803f00241da8012802b00540098009003e008e0858126803f00341fd8035000209a400a8013001a00241da983b297e041c9744015839e0012009c0170009003600080450002003400487f3002604d4061801f2bf5003e00484452842362a006c0090002001400b8099001a003c0118014801f003c006c001000a02640068009000a005c00080990062005201ac009088a06442794031b0760ed2011d83b27fd005600082ee801f000417f82ee801b058400082d903b60bba004c00100120264002400982d204d4006800930b2073c00692f90011003600281cf2ad200341128004801b0024ad5800d23a20e42004c015001e0004004829f23a2632a00ac635001f0004004815b0012000412494b905a100260028009002a6202004c0010132005405d8179247e165c011801703ba000400482df21ee51d472381bb208d002600080092ad205e491f83af0756441c125815705be03bc87b8e471fca46848d38ed521b200dc1758293001e1e248cd80b91ab6464a011c59700be03642d8815e802b00340b3800b027900060c58001039e0014a57910d216100060c58001000f0bcc018400180a6062c0058001004600540118005000e0fbc0c582fb018e000431b8a8929ae06b40e4825100c5001e011818b000a0bec00580c700a6000431b804729ae00544238b4517921cac02786f7215d00060c58607032a062c0058005046e52140038133006a3a6c19286e91e4e00e49c581a3259e06a413b80011e3a02b201cc007045e0ffc00281870316002c01c4035800e00140c3818b045e002c01a83ff00730104056806f018e08a40948c8a806b001c099818b00160014a42820f030e08dc063822f006a007403781d4806b00d40d48277078a00e405640078316002c00292712b5a015c74d9853064a1ba41da83b70916482c9f384170586001a02bd5ad046e015c1da810107ba0164396831280af062c0058041000a52141078237018e4f9c20b832d135e044494c85f930520aca029c18b001618d431881630e5e06040e780410392031c018800528f616b41da94d307de0192026c0bb053500e64e98201063900ce77a818e806300e4002402383ba0cf200fc031003e053c00f803f002e094c01184a902d2122c2298251095200fc00b8183011247bc129804d00661cac32883b7242e02c413c402384a6007c01f801704a2094c018801f007e005c8f7808900a613bc25686c30046066c0cb872b076e01ccad3803304f20c24ab681c480a7007c22c804d84a6008c0ce81e70e5e064a00fc04d0006007c0638031098a014c02e80470316092415a814d00ad01760ac801e809b007c01884c5009a0564029805b818e011c0c582b5054601b2029c4c5031608ea026c01f072a031c01884c518725b8c029811d2b46215caef94af023e05b43998087010a01fcbc99233091633b402397db16b2016c9168e6303f2113419f84a1006e13e413583271d0e52b4922804c80a7007c063805302b2111c0b080470d9605340c5830d00ad014e01f8105088e01aca6b9378806300c419b9635007e091c00b80bb03ba014c9428169041e084402e8069297e0ed41db8dc1061200ec3f04069ac6a042c08786d1022d01760c881610c2a18948b94053848e084c0b44031898a53240188179016e0cdc02c923f031604240e282bf2bd1013e0f481c11b5d012e7c981f1040602d201fc13b145a0e640e3804f051a00fc186805304c2012a027c04f1442071c146802700ba01a416c803f145a013c4f88a1f14324d4c3ba88d911ce01dc51282b915ea290203bc05d24de0ffc24083fb01c60fd2034c1c713fa009c03b8a1f007e031c516806911c249d4bd68a1880ef013c5104053945a00fc06389fd087a013c4f881c7143e014c0c393852582034451f404f8016013a01fca2d0732002c50f8a21038e017403b89f9007e28040138a2d0a8a17c450c93531102282c0458a2680ef002c0e3828d00ee1ad451681c7143e288450d854519d610a40bd82690dc6289a03bc00b1a36071c0138a2d00ba0ae450f8a21143228949a9871f0eea269c47383ff2b6a27f40bd946e80c3002c0ce8168809f50f4511404d86d20f64175880f20a65e0c828403d803a062c02692cf009e))) (q (ReplayFast.packedGroup 5 0x6641588013a1ee088a008c72f000201441234007a21a0012001c0050006047c00981388007001c001801f00260004397872d029e48fc0e240038032000c00a80108033000400d801f004202ec00980230032000406d94468047008c00280132d8e077410f80f28047370400140218036007c0098003000a000410782af042202dc91f80bb03ba000c1da800102c2064c13a829128421f8200dc78f0036063c00f801b000a004c0c980210046079c2c98cc90b01008e09a8021803e006c05d81931f26096c0de401f848e002200dc3b50005004e00183dd002605841da801302c206440bc817d001a00249a180ba8027000c1ee8013003600340bc80148037000400980050006073417a83dd002a05e4057804c802b019c1da4013800e004c03f8001001200540bb801b026a030c13e82a51a45006e009801502ee000c1ee817d1b82095c00480bb010e001412d88032e96122c1da818f303e3c943238f93017e0f042b180430eb6054200ac0130012000404280050176005410d821d065e051200ac0090002095405d800307ba01fc0028185023e0054b0380150012000c002819b028a00048e08310802b0024000826904c2348a009c00307ba0014000820f055e06040bc8211048e370400183dd03ba00ec3f481413189003e09a81aa801300242238009000a003c08f9793023a011c063400f8012111c0078009000a069c063800d0002011ca6b80130b26005400d87eb0e5a211c9bc813f02c2008412a833a803700540028009034e031c007804729ae004c2c98003046a245400d829726f23c1c7c383a90092413c01080cf1f0203ec150801e8043001400093730f9a0d041638160803f413c845800529ae000c1ca96e300020d8c8c787f705320c9c14a905c803700240824015800a00240d380c7001e011ca6b80130b26000c0518001076a0edc0b0828906060b34076400f82b20012004c001001e00240008005001e0fbc0d281a9089600541f980c7001a006c01e83331cce4bc497e873300fe48cc132948505ae015200dc001000a003c1f781a50352005406393991ccd00560068001000a003c1f792cf05aa08eca6b8189000200141f781a52aa9003e002800f2aaa0034063800f000a000400a80d7010201740234015801a003c9e88005018e06a40109379013a535c907807f03c1004e0258f54801f57640068021018e0014006800102b2011c14b800f0492053416a805a801f00140ac80c704b202cc5858b2102962c72006c001005d0026186844a800b00140e78009026a53dc00d400980364744006801f0026003c123801700f20024019400d801a000400d8287001e) (q (ReplayFast.packedGroup 3 0xfbc0088001221a0ed2000c005000e084c123801300020adc15681630015004e0018005000e084c000844b07de040400e81cd0351001e00180050002001c00a8013021e00641088247016e005c03c8f1306fe0edc134920b06c1006600980010132009cac181810017002c0b54013802a001c0018005000207140098019057e007caec801b076d007e00280010026009cb6782bf003208dc177800307ea035c12a831f001655c413d401bafe6002ca424019839e004e00082d5002a001c00180050422091c18b82e1002e06740cc890d00250056003800500060004099817f0e5e0044a69819d00ea093491f832f05be) (ReplayFast.packedGroup 1 0x7e001c0ca8001001a000c002819d0002003a003c0090003000c00280070426)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36849 : (runProg 6 (evenMask 217) (s36849,get4 s36849 0) p36849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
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
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h104 h106 h111 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7316,(R u1 Z4 1)⟩,⟨Z723,(R (R (R Z4786 u32 32) u78 78) u96 96),Z723,Z723⟩,⟨Z1505,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1505,Z1505⟩,⟨Z2421,Z6827,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z169 68),Z3737,(R Z7447 u104 104),(R u68 Z169 68)⟩,⟨Z917,Z4921,Z917,Z917⟩,⟨Z1787,(R (R (R Z5618 u32 32) u96 96) u107 107),Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R Z6926 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R Z7627 u111 111),(R u4 Z352 4)⟩,⟨Z1105,(R (R Z5060 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1977,(R (R Z5753 u106 106) u107 107),Z1977,Z1977⟩,⟨Z2892,Z7070,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7783 u104 104),(R u68 Z590 68)⟩,⟨(R Z1230 u96 96),Z5294,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2290 u106 106) u107 107),Z6733,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3355,Z7190,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3603,Z7358,(R u65 Z24 65)⟩,⟨Z748,(R (R (R Z4830 u32 32) u78 78) u96 96),Z748,Z748⟩,⟨(R Z1548 u96 96),(R (R (R Z5516 u32 32) u96 96) u115 115),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2469,Z6851,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R Z7474 u104 104),(R u65 Z208 65)⟩,⟨(R u4 Z982 4),Z4975,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6973,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4070 u32 32) u96 96),Z7656,(R u65 Z424 65)⟩,⟨Z1126,(R (R Z5120 u32 32) u96 96),Z1126,Z1126⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5795 u107 107) u127 127),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2952 57),Z7096,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z645,(R (R (R Z4452 u32 32) u96 96) u115 115),(R (R Z7837 u104 104) u111 111),Z645⟩,⟨Z1310,(R (R (R Z5343 u32 32) u96 96) u107 107),Z1310,Z1310⟩,⟨Z2349,Z6754,Z2349,Z2349⟩,⟨Z3418,Z7223,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R Z7386 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z793,(R (R Z4854 u78 78) u115 115),Z793,Z793⟩,⟨(R Z1576 u32 32),(R Z5571 u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2573,Z6874,Z2573,Z2573⟩⟩,⟨⟨(R Z275 u78 78),Z3839,Z7508,(R Z275 u78 78)⟩,⟨(R u53 Z1027 53),(R Z5001 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),(R (R Z5671 u106 106) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z7005,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z4158,Z7692,Z493⟩,⟨Z1158,(R Z5193 u91 91),Z1158,Z1158⟩,⟨(R u57 Z2091 57),(R Z5849 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z3173 64),(R Z7131 u104 104),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z663,Z4491,Z663,Z663⟩,⟨Z1349,(R Z5382 u107 107),Z1349,Z1349⟩,⟨Z2365,Z6777,Z2365,Z2365⟩,⟨Z3462,Z7250,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,Z7419,(R u4 Z152 4)⟩,⟨Z885,(R Z4881 u78 78),Z885,Z885⟩,⟨Z1729,(R (R Z5600 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2667,Z6902,Z2667,Z2667⟩⟩,⟨⟨Z322,Z3882,Z7574,Z322⟩,⟨Z1076,(R Z5027 u107 107),Z1076,Z1076⟩,⟨Z1946,(R Z5717 u107 107),Z1946,Z1946⟩,⟨(R u53 Z2821 53),Z7043,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4286,(R Z7745 u111 111),(R u4 Z554 4)⟩,⟨Z1181,(R (R Z5239 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2204,(R Z6557 u111 111),Z2204,Z2204⟩,⟨(R u64 (R (R Z3286 u32 32) u60 60) 64),(R Z7159 u104 104),(R u64 (R (R Z3286 u32 32) u60 60) 64),(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩⟩,⟨⟨Z707,Z4624,Z707,Z707⟩,⟨Z1447,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1447,Z1447⟩,⟨Z2405,Z6801,Z2405,Z2405⟩,⟨Z3528,Z7283,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z7333,(R u1 Z11 1)⟩,⟨Z728,(R (R Z4799 u78 78) u91 91),Z728,Z728⟩,⟨Z1509,(R (R Z5487 u91 91) u127 127),Z1509,Z1509⟩,⟨Z2455,(R Z6833 u104 104),Z2455,Z2455⟩⟩,⟨⟨(R u68 Z173 68),Z3756,Z7451,(R u68 Z173 68)⟩,⟨Z938,(R Z4937 u91 91),Z938,Z938⟩,⟨(R Z1814 u115 115),(R (R (R Z5623 u32 32) u96 96) u107 107),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u53 Z2728 53),Z6935,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4002 u78 78),(R Z7640 u111 111),(R u68 Z366 68)⟩,⟨Z1113,(R Z5088 u91 91),Z1113,Z1113⟩,⟨Z1986,(R Z5761 u106 106),Z1986,Z1986⟩,⟨(R Z2908 u104 104),Z7075,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z602,(R (R (R Z4435 u32 32) u96 96) u107 107),Z7792,Z602⟩,⟨(R Z1234 u96 96),(R Z5309 u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2316,Z6738,Z2316,Z2316⟩,⟨Z3375,(R Z7196 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7363,(R u65 Z28 65)⟩,⟨(R Z755 u111 111),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1553,Z5528,Z1553,Z1553⟩,⟨(R u64 Z2473 64),(R Z6857 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3801,Z7479,(R u65 Z218 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R Z6979 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z452,(R Z4088 u107 107),Z7663,Z452⟩,⟨Z1131,(R (R Z5125 u32 32) u96 96),Z1131,Z1131⟩,⟨Z2033,(R (R Z5809 u107 107) u115 115),Z2033,Z2033⟩,⟨(R u57 Z2956 57),Z7109,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4456 u32 32) u96 96),(R Z7849 u111 111),(R Z649 u78 78)⟩,⟨Z1325,(R (R (R Z5347 u32 32) u96 96) u115 115),Z1325,Z1325⟩,⟨Z2353,(R Z6758 u104 104),Z2353,Z2353⟩,⟨Z3425,Z7230,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3682,Z7393,(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4861 u78 78) u106 106),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5587 u32 32) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2585,Z6884,Z2585,Z2585⟩⟩,⟨⟨Z281,Z3861,Z7522,Z281⟩,⟨(R u53 Z1039 53),Z5008,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1909 117),Z5685,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),(R Z7013 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z514,Z4182,(R Z7702 u111 111),Z514⟩,⟨Z1164,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1164,Z1164⟩,⟨Z2149,(R Z5859 u127 127),Z2149,Z2149⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7135,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z667,Z4522,Z667,Z667⟩,⟨(R Z1367 u59 59),Z5390,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2376,Z6784,Z2376,Z2376⟩,⟨Z3470,(R Z7254 u111 111),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3716,Z7425,(R u4 Z157 4)⟩,⟨Z894,(R (R Z4893 u78 78) u127 127),Z894,Z894⟩,⟨Z1738,(R (R Z5604 u32 32) u96 96),Z1738,Z1738⟩,⟨(R Z2690 u60 60),Z6907,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z330,Z3886,(R Z7582 u104 104),Z330⟩,⟨Z1087,Z5032,Z1087,Z1087⟩,⟨Z1955,(R (R Z5724 u107 107) u127 127),Z1955,Z1955⟩,⟨(R u117 Z2848 117),(R Z7050 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7754 u104 104),(R u4 Z561 4)⟩,⟨(R Z1203 u32 32),(R (R Z5243 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2215 u59 59),Z6713,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3317,(R Z7164 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z711,(R Z4734 u78 78),Z711,Z711⟩,⟨Z1471,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1471,Z1471⟩,⟨Z2409,Z6809,Z2409,Z2409⟩,⟨Z3534,(R Z7290 u111 111),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R Z7340 u111 111),(R u1 Z15 1)⟩,⟨Z733,(R (R Z4811 u78 78) u91 91),Z733,Z733⟩,⟨Z1519,(R (R Z5508 u91 91) u127 127),Z1519,Z1519⟩,⟨(R u64 Z2460 64),Z6839,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3775,Z7456,(R u1 Z180 1)⟩,⟨(R (R Z967 u91 91) u115 115),(R Z4951 u127 127),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1818,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6941,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4016 u78 78) u107 107),(R Z7646 u104 104),(R Z384 u104 104)⟩,⟨Z1117,(R (R Z5102 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2001,(R Z5772 u106 106),Z2001,Z2001⟩,⟨(R u57 Z2916 57),(R Z7079 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z615,(R (R Z4442 u32 32) u96 96),(R Z7809 u111 111),Z615⟩,⟨(R u57 Z1245 57),(R Z5320 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,Z6743,Z2321,Z2321⟩,⟨Z3382,Z7200,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7367 u111 111),(R u65 Z32 65)⟩,⟨Z759,(R (R Z4839 u78 78) u106 106),Z759,Z759⟩,⟨Z1567,(R Z5541 u127 127),Z1567,Z1567⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6863 u104 104),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z243,Z3808,Z7489,Z243⟩,⟨(R u68 Z1006 68),(R (R Z4985 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z6992,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z462,(R Z4120 u127 127),(R (R Z7675 u104 104) u111 111),Z462⟩,⟨Z1141,(R Z5149 u106 106),Z1141,Z1141⟩,⟨Z2040,Z5821,Z2040,Z2040⟩,⟨(R u124 Z3098 124),(R Z7115 u111 111),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z655,(R (R Z4464 u32 32) u96 96),Z655,Z655⟩,⟨(R Z1335 u89 89),Z5359,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2357,Z6764,Z2357,Z2357⟩,⟨Z3441,Z7236,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3689,Z7404,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z840 65),(R (R (R Z4867 u78 78) u106 106) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),(R (R Z5591 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u113 113) u122 122),Z6890,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨Z301,Z3874,Z7535,Z301⟩,⟨(R u117 Z1056 117),(R Z5013 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1917 117),Z5694,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R (R Z7024 u104 104) u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4228,Z7733,(R Z540 u91 91)⟩,⟨Z1172,(R Z5220 u91 91),Z1172,Z1172⟩,⟨Z2156,(R Z5871 u127 127),Z2156,Z2156⟩,⟨(R (R Z3209 u122 122) u125 125),Z7141,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z671,(R Z4552 u127 127),Z671,Z671⟩,⟨(R Z1415 u32 32),(R Z5407 u127 127),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6789,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3489,(R Z7262 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,(R Z7431 u111 111),(R u68 Z161 68)⟩,⟨Z901,(R (R Z4900 u78 78) u127 127),Z901,Z901⟩,⟨Z1761,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1761,Z1761⟩,⟨Z2704,Z6913,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z335 4),Z3892,Z7597,(R u4 Z335 4)⟩,⟨Z1095,Z5045,Z1095,Z1095⟩,⟨Z1969,(R Z5731 u127 127),Z1969,Z1969⟩,⟨Z2869,Z7058,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z574 68),Z4397,Z7759,(R u68 Z574 68)⟩,⟨Z1209,(R Z5257 u127 127),Z1209,Z1209⟩,⟨(R Z2263 u60 60),Z6720,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3333,Z7177,Z3333,Z3333⟩⟩,⟨⟨Z715,(R (R Z4742 u78 78) u107 107),Z715,Z715⟩,⟨Z1481,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1481,Z1481⟩,⟨Z2413,(R Z6815 u111 111),Z2413,Z2413⟩,⟨Z3545,Z7297,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R Z7350 u111 111),(R u65 Z20 65)⟩,⟨Z739,(R (R (R Z4826 u32 32) u78 78) u96 96),Z739,Z739⟩,⟨Z1533,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1533,Z1533⟩,⟨(R u64 Z2464 64),Z6844,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u1 Z192 1),Z3782,Z7464,(R u1 Z192 1)⟩,⟨(R u4 Z973 4),(R Z4964 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z6962,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4035 u78 78),Z7650,(R u1 Z398 1)⟩,⟨Z1122,(R (R Z5116 u32 32) u96 96),Z1122,Z1122⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5788 u106 106) u127 127),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2927 57),Z7085,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z639,(R (R Z4447 u32 32) u96 96),(R Z7824 u111 111),Z639⟩,⟨Z1299,(R Z5339 u127 127),Z1299,Z1299⟩,⟨(R (R Z2345 u111 111) u125 125),Z6749,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3390,(R Z7212 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R Z7380 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z780,(R (R Z4848 u78 78) u127 127),Z780,Z780⟩,⟨Z1571,(R Z5551 u107 107),Z1571,Z1571⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6869 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨Z251,Z3830,Z7502,Z251⟩,⟨(R u68 Z1013 68),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z5662 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R Z6998 u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4139 u32 32) u96 96),Z7683,(R (R Z488 u78 78) u106 106)⟩,⟨Z1153,(R Z5171 u127 127),Z1153,Z1153⟩,⟨Z2055,(R (R Z5831 u115 115) u127 127),Z2055,Z2055⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7122 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z659,(R (R (R Z4468 u32 32) u96 96) u127 127),Z659,Z659⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z5374 u106 106),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2361,Z6770,Z2361,Z2361⟩,⟨Z3455,Z7244,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3694,Z7409,(R u4 Z144 4)⟩,⟨Z864,(R (R Z4874 u78 78) u107 107),Z864,Z864⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5596 u32 32) u96 96),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2634 u59 59),Z6896,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨Z306,Z3878,(R Z7561 u111 111),Z306⟩,⟨(R u117 Z1064 117),(R Z5021 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R Z5708 u106 106) u107 107),Z1937,Z1937⟩,⟨(R u53 Z2817 53),Z7038,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4261 u32 32) u96 96),(R Z7738 u111 111),(R (R Z545 u91 91) u107 107)⟩,⟨Z1177,(R (R Z5235 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2162,Z6129,Z2162,Z2162⟩,⟨(R u64 Z3266 64),(R Z7149 u111 111),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z677,(R Z4596 u107 107),Z677,Z677⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R (R Z5418 u32 32) u91 91) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6794,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3501,(R Z7275 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,Z7440,(R u68 Z165 68)⟩,⟨Z913,(R Z4911 u106 106),Z913,Z913⟩,⟨Z1765,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1765,Z1765⟩,⟨(R u124 Z2710 124),Z6919,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3985 u78 78),(R Z7602 u111 111),(R u4 Z345 4)⟩,⟨Z1101,(R Z5053 u127 127),Z1101,Z1101⟩,⟨(R Z1973 u104 104),(R Z5742 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u64 Z2877 64),Z7064,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4423 u32 32) u96 96),(R Z7773 u111 111),(R u68 Z583 68)⟩,⟨Z1218,(R Z5283 u107 107),Z1218,Z1218⟩,⟨(R Z2267 u60 60),Z6727,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3341,Z7184,Z3341,Z3341⟩⟩,⟨⟨Z719,(R (R (R Z4755 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨(R Z1497 u125 125),(R (R Z5453 u91 91) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2417,(R Z6823 u104 104),Z2417,Z2417⟩,⟨Z3563,Z7303,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7317 u111 111),(R u1 Z7 1)⟩,⟨Z724,(R (R Z4789 u78 78) u106 106),Z724,Z724⟩,⟨Z1506,(R (R Z5479 u91 91) u107 107),Z1506,Z1506⟩,⟨Z2423,Z6829,Z2423,Z2423⟩⟩,⟨⟨(R u68 Z170 68),Z3738,Z7448,(R u68 Z170 68)⟩,⟨Z924,(R (R Z4924 u32 32) u96 96),Z924,Z924⟩,⟨Z1788,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z6928,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7633,(R u4 Z353 4)⟩,⟨Z1107,(R Z5072 u127 127),Z1107,Z1107⟩,⟨Z1982,(R (R Z5757 u106 106) u107 107),Z1982,Z1982⟩,⟨Z2898,Z7071,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R Z7784 u104 104) u111 111),(R u68 Z592 68)⟩,⟨Z1231,(R Z5297 u127 127),Z1231,Z1231⟩,⟨Z2295,Z6734,Z2295,Z2295⟩,⟨Z3357,Z7191,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3606,(R Z7359 u111 111),(R u65 Z25 65)⟩,⟨Z752,(R (R (R Z4831 u32 32) u78 78) u96 96),Z752,Z752⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5517 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u64 Z2470 64),Z6852,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3791,(R Z7475 u104 104),(R u65 Z212 65)⟩,⟨(R u4 Z984 4),(R Z4978 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z6976 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4071 u32 32) u96 96),(R Z7657 u111 111),(R (R Z436 u89 89) u105 105)⟩,⟨Z1127,(R (R Z5121 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2029 u111 111),(R Z5798 u107 107),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2953 57),Z7098,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4453 u32 32) u96 96),(R Z7838 u104 104),(R Z646 u78 78)⟩,⟨Z1311,(R (R Z5344 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2350,Z6755,Z2350,Z2350⟩,⟨Z3420,(R Z7224 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,Z7388,(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4858 u78 78) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1593,(R Z5576 u127 127),Z1593,Z1593⟩,⟨Z2576,(R Z6875 u111 111),Z2576,Z2576⟩⟩,⟨⟨(R Z276 u78 78),Z3840,Z7513,(R Z276 u78 78)⟩,⟨(R u53 Z1032 53),(R Z5003 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),(R Z5673 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R Z7006 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z500,Z4162,Z7693,Z500⟩,⟨Z1160,(R (R Z5195 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2093 57),(R Z5852 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z3174 64),Z7132,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z664,Z4499,Z664,Z664⟩,⟨Z1355,(R Z5383 u107 107),Z1355,Z1355⟩,⟨Z2366,Z6781,Z2366,Z2366⟩,⟨Z3465,(R Z7251 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3712,(R Z7420 u111 111),(R u4 Z153 4)⟩,⟨Z887,(R (R Z4882 u78 78) u127 127),Z887,Z887⟩,⟨Z1734,(R (R Z5601 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2673,Z6904,Z2673,Z2673⟩⟩,⟨⟨Z327,Z3883,(R Z7575 u111 111),Z327⟩,⟨Z1079,(R (R Z5028 u107 107) u127 127),Z1079,Z1079⟩,⟨Z1948,(R Z5718 u107 107),Z1948,Z1948⟩,⟨(R u53 Z2822 53),Z7044,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4290,(R Z7748 u104 104),(R u4 Z555 4)⟩,⟨Z1182,(R (R Z5240 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2207,(R Z6589 u111 111),Z2207,Z2207⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),(R (R Z7160 u104 104) u111 111),(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩,⟨⟨Z708,Z4650,Z708,Z708⟩,⟨Z1458,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1458,Z1458⟩,⟨Z2406,Z6802,Z2406,Z2406⟩,⟨Z3530,(R Z7284 u111 111),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,Z7334,(R u1 Z12 1)⟩,⟨Z729,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z729,Z729⟩,⟨Z1510,(R (R Z5493 u91 91) u127 127),Z1510,Z1510⟩,⟨Z2456,Z6834,Z2456,Z2456⟩⟩,⟨⟨(R u68 Z174 68),Z3757,Z7453,(R u68 Z174 68)⟩,⟨Z942,(R (R Z4939 u32 32) u96 96),Z942,Z942⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u53 Z2729 53),Z6936,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4008 u78 78),Z7643,(R u68 Z371 68)⟩,⟨Z1114,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨Z1990,(R Z5762 u106 106),Z1990,Z1990⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7076 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z603,(R (R Z4437 u32 32) u96 96),(R Z7797 u104 104),Z603⟩,⟨(R u57 Z1239 57),(R Z5312 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2318,Z6739,Z2318,Z2318⟩,⟨Z3376,Z7197,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R Z7364 u104 104),(R u65 Z29 65)⟩,⟨(R Z756 u111 111),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1564,(R Z5531 u127 127),Z1564,Z1564⟩,⟨(R u64 Z2474 64),Z6858,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R Z7480 u111 111),(R u65 Z219 65)⟩,⟨(R u68 Z999 68),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6982,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z453,(R Z4104 u115 115),(R Z7664 u111 111),Z453⟩,⟨Z1134,(R (R (R Z5126 u32 32) u96 96) u127 127),Z1134,Z1134⟩,⟨Z2034,(R (R Z5813 u107 107) u127 127),Z2034,Z2034⟩,⟨(R u124 (R u123 Z3086 123) 124),Z7110,(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4461 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1326,(R (R Z5348 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2354,Z6759,Z2354,Z2354⟩,⟨Z3427,(R Z7232 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3683,(R Z7395 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4863 u78 78) u106 106) u115 115),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2598,Z6885,Z2598,Z2598⟩⟩,⟨⟨Z290,Z3866,(R Z7525 u104 104),Z290⟩,⟨(R u53 Z1041 53),Z5010,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1911 117),(R Z5686 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2789 117),Z7018,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z4183,(R (R Z7720 u104 104) u111 111),Z515⟩,⟨Z1165,(R Z5210 u91 91),Z1165,Z1165⟩,⟨Z2151,(R Z5862 u127 127),Z2151,Z2151⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7137,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z668,Z4526,Z668,Z668⟩,⟨Z1394,Z5393,Z1394,Z1394⟩,⟨Z2377,Z6786,Z2377,Z2377⟩,⟨Z3471,(R Z7259 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3718,(R Z7428 u104 104),(R u4 Z158 4)⟩,⟨Z895,(R (R Z4894 u78 78) u115 115),Z895,Z895⟩,⟨Z1744,(R (R Z5606 u32 32) u96 96),Z1744,Z1744⟩,⟨(R Z2691 u60 60),Z6908,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z332,Z3887,Z7588,Z332⟩,⟨Z1088,Z5034,Z1088,Z1088⟩,⟨Z1957,Z5725,Z1957,Z1957⟩,⟨Z2859,Z7053,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4369 u32 32) u96 96),(R Z7755 u104 104),(R u4 Z563 4)⟩,⟨Z1205,(R (R Z5245 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2242,Z6714,Z2242,Z2242⟩,⟨Z3321,(R Z7167 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z712,(R (R Z4736 u78 78) u91 91),Z712,Z712⟩,⟨Z1472,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1472,Z1472⟩,⟨Z2410,Z6810,Z2410,Z2410⟩,⟨Z3538,Z7293,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3587,Z7341,(R u1 Z16 1)⟩,⟨Z734,(R (R (R Z4812 u78 78) u91 91) u127 127),Z734,Z734⟩,⟨Z1520,(R (R Z5509 u32 32) u96 96),Z1520,Z1520⟩,⟨Z2461,Z6840,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z181 1),Z3776,Z7457,(R u1 Z181 1)⟩,⟨(R (R Z968 u91 91) u115 115),(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u4 Z1822 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6942,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z387,(R Z4022 u78 78),Z7647,Z387⟩,⟨Z1118,Z5111,Z1118,Z1118⟩,⟨Z2003,(R Z5775 u106 106),Z2003,Z2003⟩,⟨(R u57 Z2917 57),Z7080,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z620,(R (R Z4444 u32 32) u96 96),(R Z7812 u111 111),Z620⟩,⟨(R u57 Z1248 57),(R (R Z5326 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z6744,Z2330,Z2330⟩,⟨Z3384,Z7202,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7373,(R u65 Z33 65)⟩,⟨Z760,(R Z4841 u78 78),Z760,Z760⟩,⟨Z1568,(R Z5543 u106 106),Z1568,Z1568⟩,⟨(R (R Z2503 u111 111) u128 128),Z6864,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨Z248,Z3809,Z7491,Z248⟩,⟨(R u68 Z1008 68),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1865 u104 104),(R (R (R Z5649 u32 32) u96 96) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2761 53),(R Z6995 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z464,Z4126,Z7678,Z464⟩,⟨Z1143,(R Z5157 u107 107),Z1143,Z1143⟩,⟨Z2042,(R Z5822 u127 127),Z2042,Z2042⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),Z7116,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨Z656,(R (R (R Z4465 u32 32) u96 96) u127 127),Z656,Z656⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z5362 u127 127),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2358,Z6767,Z2358,Z2358⟩,⟨Z3446,Z7238,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3690,Z7406,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z843 65),(R (R Z4868 u78 78) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2608 u113 113) u122 122),Z6891,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨Z302,Z3875,(R Z7536 u111 111),Z302⟩,⟨(R u117 Z1058 117),(R Z5017 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1919,(R Z5697 u127 127),Z1919,Z1919⟩,⟨(R u53 Z2808 53),(R Z7028 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z541 u107 107),Z4248,(R Z7735 u104 104),(R Z541 u107 107)⟩,⟨Z1174,(R (R Z5222 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2157,Z5957,Z2157,Z2157⟩,⟨(R u64 Z3220 64),(R Z7142 u111 111),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z672,(R Z4562 u106 106),Z672,Z672⟩,⟨(R (R Z1417 u32 32) u60 60),(R (R Z5411 u115 115) u127 127),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6790 u111 111),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3491,Z7268,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,Z7432,(R u68 Z162 68)⟩,⟨Z903,(R (R Z4903 u78 78) u127 127),Z903,Z903⟩,⟨(R Z1762 u106 106),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 Z2706 124),(R Z6914 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3922 u32 32) u96 96),(R Z7599 u104 104),(R u4 Z339 4)⟩,⟨Z1097,(R Z5046 u127 127),Z1097,Z1097⟩,⟨Z1970,Z5734,Z1970,Z1970⟩,⟨Z2871,Z7059,Z2871,Z2871⟩⟩,⟨⟨(R u68 Z577 68),Z4405,(R Z7760 u111 111),(R u68 Z577 68)⟩,⟨Z1211,(R Z5267 u127 127),Z1211,Z1211⟩,⟨Z2264,Z6722,Z2264,Z2264⟩,⟨Z3335,Z7178,Z3335,Z3335⟩⟩,⟨⟨Z716,(R Z4743 u78 78),Z716,Z716⟩,⟨Z1487,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127),Z1487,Z1487⟩,⟨Z2414,Z6819,Z2414,Z2414⟩,⟨Z3546,Z7298,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7353,(R u65 Z21 65)⟩,⟨Z742,(R (R (R Z4827 u32 32) u78 78) u96 96),Z742,Z742⟩,⟨Z1535,(R (R Z5513 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2465,(R Z6845 u111 111),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R Z7465 u111 111),(R u65 Z202 65)⟩,⟨(R u4 Z976 4),(R (R Z4965 u91 91) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6967,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4047 u78 78) u127 127),Z7652,(R u1 Z402 1)⟩,⟨Z1123,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1123,Z1123⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5789 u107 107),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2928 57),Z7086,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z640,(R (R (R Z4449 u32 32) u96 96) u115 115),(R Z7827 u111 111),Z640⟩,⟨Z1300,(R (R Z5340 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R Z2346 u105 105) u125 125),Z6751,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,(R Z7383 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z783 u32 32),(R (R Z4849 u78 78) u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1572,(R Z5555 u107 107),Z1572,Z1572⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6870 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z254,Z3833,Z7503,Z254⟩,⟨(R u68 Z1015 68),(R Z4992 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R Z5664 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z7002,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4142,(R Z7685 u111 111),(R Z490 u106 106)⟩,⟨Z1154,(R Z5177 u127 127),Z1154,Z1154⟩,⟨Z2056,(R Z5834 u127 127),Z2056,Z2056⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7124,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z660,(R Z4474 u106 106),Z660,Z660⟩,⟨Z1344,(R Z5376 u106 106),Z1344,Z1344⟩,⟨Z2362,(R Z6773 u104 104),Z2362,Z2362⟩,⟨Z3456,(R Z7245 u111 111),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3696,Z7412,(R u4 Z145 4)⟩,⟨Z869,(R (R (R Z4875 u78 78) u107 107) u127 127),Z869,Z869⟩,⟨Z1712,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1712,Z1712⟩,⟨(R Z2635 u59 59),Z6897,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨Z315,Z3879,Z7568,Z315⟩,⟨(R u117 Z1065 117),(R Z5022 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1939,(R Z5709 u106 106),Z1939,Z1939⟩,⟨(R u53 Z2818 53),Z7040,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R (R Z4262 u32 32) u96 96),Z7739,Z546⟩,⟨Z1178,(R (R Z5236 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2194,Z6453,Z2194,Z2194⟩,⟨(R u64 Z3267 64),Z7154,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z678,(R Z4616 u107 107),Z678,Z678⟩,⟨(R u124 Z1435 124),(R Z5424 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2402,Z6795,Z2402,Z2402⟩,⟨Z3503,(R Z7279 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,(R Z7441 u111 111),(R u68 Z166 68)⟩,⟨Z914,(R Z4912 u107 107),Z914,Z914⟩,⟨Z1773,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1773,Z1773⟩,⟨(R Z2715 u115 115),Z6920,(R Z2715 u115 115),(R Z2715 u115 115)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3986 u78 78),(R Z7619 u104 104),(R u4 Z346 4)⟩,⟨Z1102,(R Z5056 u127 127),Z1102,Z1102⟩,⟨(R Z1974 u104 104),(R (R Z5746 u115 115) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,(R Z7065 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4425 u32 32) u96 96),(R Z7776 u104 104),(R u68 Z586 68)⟩,⟨Z1221,(R (R Z5284 u107 107) u127 127),Z1221,Z1221⟩,⟨(R Z2268 u60 60),(R Z6728 u111 111),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3351,(R Z7185 u111 111),Z3351,Z3351⟩⟩,⟨⟨Z720,(R (R Z4767 u78 78) u127 127),Z720,Z720⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5454 u91 91) u106 106),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2418,Z6824,Z2418,Z2418⟩,⟨Z3566,(R Z7304 u111 111),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3577,Z7323,(R u1 Z8 1)⟩,⟨Z725,(R Z4793 u78 78),Z725,Z725⟩,⟨Z1507,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1507,Z1507⟩,⟨Z2426,Z6831,Z2426,Z2426⟩⟩,⟨⟨(R u68 Z171 68),Z3739,Z7449,(R u68 Z171 68)⟩,⟨Z930,Z4925,Z930,Z930⟩,⟨Z1790,(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115),Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z6929 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7634,(R u68 Z361 68)⟩,⟨Z1108,(R (R Z5075 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1984,(R (R Z5759 u106 106) u107 107),Z1984,Z1984⟩,⟨(R (R Z2906 u104 104) u128 128),Z7072,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z595,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7788 u111 111),Z595⟩,⟨(R Z1232 u96 96),(R Z5303 u115 115),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2299,Z6736,Z2299,Z2299⟩,⟨Z3359,Z7192,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,Z7360,(R u65 Z26 65)⟩,⟨(R Z753 u111 111),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5519 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 Z2471 64),(R Z6853 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R (R Z7476 u104 104) u111 111),(R u65 Z213 65)⟩,⟨(R u4 Z986 4),(R (R Z4979 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R (R Z5639 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z6977,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,(R (R Z4072 u32 32) u96 96),(R Z7661 u104 104),Z440⟩,⟨Z1128,(R (R (R Z5122 u32 32) u96 96) u115 115),Z1128,Z1128⟩,⟨Z2031,(R (R Z5801 u107 107) u127 127),Z2031,Z2031⟩,⟨(R u57 Z2954 57),Z7103,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4454 u32 32) u96 96),(R (R Z7840 u104 104) u111 111),(R Z647 u78 78)⟩,⟨Z1313,(R (R Z5345 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2351,Z6756,Z2351,Z2351⟩,⟨Z3422,Z7228,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3679,(R Z7389 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z806 u78 78),(R (R (R Z4859 u78 78) u106 106) u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5583 u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2581,Z6876,Z2581,Z2581⟩⟩,⟨⟨(R Z279 u78 78),Z3841,(R Z7516 u104 104),(R Z279 u78 78)⟩,⟨(R u53 Z1036 53),Z5004,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1905 117),Z5680,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z7009,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z506,Z4166,(R Z7694 u111 111),Z506⟩,⟨Z1161,(R Z5207 u127 127),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z5855 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3183,Z7133,Z3183,Z3183⟩⟩,⟨⟨Z665,(R Z4512 u127 127),Z665,Z665⟩,⟨Z1358,(R Z5388 u107 107),Z1358,Z1358⟩,⟨Z2367,Z6782,Z2367,Z2367⟩,⟨Z3467,Z7252,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,Z7421,(R u4 Z154 4)⟩,⟨Z888,(R Z4887 u78 78),Z888,Z888⟩,⟨Z1735,(R (R Z5602 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2678,Z6905,Z2678,Z2678⟩⟩,⟨⟨Z328,Z3884,Z7578,Z328⟩,⟨Z1081,Z5029,Z1081,Z1081⟩,⟨Z1949,(R Z5721 u107 107),Z1949,Z1949⟩,⟨(R u117 Z2835 117),(R Z7047 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4309 u127 127),Z7749,(R u4 Z557 4)⟩,⟨Z1186,(R (R Z5241 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2210 u59 59),(R (R Z6661 u104 104) u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u64 (R (R Z3289 u32 32) u60 60) 64),(R Z7161 u104 104),(R u64 (R (R Z3289 u32 32) u60 60) 64),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩⟩,⟨⟨Z709,Z4679,Z709,Z709⟩,⟨Z1469,(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),Z1469,Z1469⟩,⟨Z2407,(R Z6803 u111 111),Z2407,Z2407⟩,⟨Z3531,(R Z7287 u111 111),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,(R Z7337 u104 104),(R u1 Z13 1)⟩,⟨Z730,(R (R (R Z4803 u78 78) u91 91) u106 106),Z730,Z730⟩,⟨Z1517,(R (R Z5498 u91 91) u127 127),Z1517,Z1517⟩,⟨(R u64 Z2457 64),Z6835,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z175,Z3760,Z7454,Z175⟩,⟨(R Z964 u91 91),Z4944,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5625 u32 32) u96 96),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u53 Z2731 53),Z6937,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4010 u78 78) u106 106),Z7644,(R u68 Z372 68)⟩,⟨Z1115,(R Z5094 u91 91),Z1115,Z1115⟩,⟨Z1995,(R Z5766 u106 106),Z1995,Z1995⟩,⟨(R (R Z2910 u104 104) u128 128),Z7077,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4438 u32 32) u96 96),(R Z7800 u111 111),Z606⟩,⟨(R u57 Z1242 57),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2319,Z6741,Z2319,Z2319⟩,⟨Z3378,Z7198,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z7365,(R u65 Z30 65)⟩,⟨(R Z757 u111 111),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1565,Z5534,Z1565,Z1565⟩,⟨Z2476,Z6859,Z2476,Z2476⟩⟩,⟨⟨Z228,Z3805,(R Z7483 u111 111),Z228⟩,⟨(R u68 Z1002 68),(R (R Z4983 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),Z6983,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z459,Z4116,(R Z7673 u104 104),Z459⟩,⟨Z1135,Z5146,Z1135,Z1135⟩,⟨Z2036,(R (R Z5816 u107 107) u127 127),Z2036,Z2036⟩,⟨(R u124 (R u123 Z3087 123) 124),(R Z7112 u104 104),(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨Z653,(R (R Z4462 u32 32) u96 96),Z653,Z653⟩,⟨Z1328,(R (R Z5350 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2355,Z6760,Z2355,Z2355⟩,⟨Z3428,Z7234,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3684,Z7398,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z814 1),(R (R Z4864 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5589 u32 32) u96 96) u107 107),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2599,Z6886,Z2599,Z2599⟩⟩,⟨⟨Z291,Z3868,Z7526,Z291⟩,⟨(R u53 Z1043 53),(R Z5011 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1913 117),Z5691,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2805,(R Z7019 u111 111),Z2805,Z2805⟩⟩,⟨⟨Z517,(R (R Z4201 u32 32) u96 96),(R Z7724 u111 111),Z517⟩,⟨Z1167,(R Z5211 u91 91),Z1167,Z1167⟩,⟨Z2152,(R (R Z5865 u115 115) u127 127),Z2152,Z2152⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7139 u104 104),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z669,Z4528,Z669,Z669⟩,⟨Z1396,(R Z5396 u127 127),Z1396,Z1396⟩,⟨Z2382,(R Z6787 u104 104),Z2382,Z2382⟩,⟨Z3472,Z7260,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3719,Z7429,(R u68 Z159 68)⟩,⟨Z897,(R (R (R Z4897 u78 78) u115 115) u127 127),Z897,Z897⟩,⟨Z1750,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1750,Z1750⟩,⟨(R Z2692 u60 60),(R Z6911 u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z333,Z3889,(R Z7591 u104 104),Z333⟩,⟨Z1090,(R Z5035 u127 127),Z1090,Z1090⟩,⟨Z1959,Z5728,Z1959,Z1959⟩,⟨Z2865,Z7056,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4370 u32 32) u96 96),(R (R Z7756 u104 104) u111 111),(R u4 Z564 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z5246 u32 32) u96 96) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨Z3323,Z7173,Z3323,Z3323⟩⟩,⟨⟨Z713,(R Z4737 u78 78),Z713,Z713⟩,⟨Z1473,(R (R (R (R Z5438 u32 32) u91 91) u96 96) u115 115),Z1473,Z1473⟩,⟨Z2411,Z6813,Z2411,Z2411⟩,⟨Z3540,Z7295,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7347 u104 104),(R u1 Z17 1)⟩,⟨Z736,(R (R (R Z4813 u32 32) u78 78) u96 96),Z736,Z736⟩,⟨(R Z1521 u32 32),(R (R Z5510 u32 32) u96 96),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u64 Z2462 64),(R Z6842 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3778,(R Z7458 u111 111),(R u1 Z182 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z4954 u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u4 Z1825 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z6943 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4026 u78 78),Z7648,(R u1 Z389 1)⟩,⟨Z1119,(R Z5114 u127 127),Z1119,Z1119⟩,⟨Z2016,(R (R (R Z5782 u106 106) u115 115) u127 127),Z2016,Z2016⟩,⟨(R u57 Z2918 57),Z7082,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z637,(R (R Z4445 u32 32) u96 96),(R Z7819 u104 104),Z637⟩,⟨Z1288,(R (R Z5327 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z6745 u111 111),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,⟨Z3385,Z7208,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7374 u111 111),(R u65 Z34 65)⟩,⟨Z762,(R Z4845 u78 78),Z762,Z762⟩,⟨Z1569,(R Z5547 u106 106),Z1569,Z1569⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6865,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z249,Z3823,Z7492,Z249⟩,⟨(R u68 Z1010 68),(R (R Z4987 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R (R (R Z5652 u32 32) u96 96) u127 127),Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z6996,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z469,(R (R Z4137 u32 32) u96 96),(R Z7679 u111 111),Z469⟩,⟨Z1146,(R Z5158 u107 107),Z1146,Z1146⟩,⟨Z2044,(R Z5827 u127 127),Z2044,Z2044⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7118,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z657,(R (R (R Z4466 u32 32) u96 96) u127 127),Z657,Z657⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5372 u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2359,Z6768,Z2359,Z2359⟩,⟨Z3451,(R Z7242 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3691,Z7407,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z849 65),(R (R Z4869 u78 78) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5593 u32 32) u96 96) u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2611 u113 113) u122 122),Z6892,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨Z303,Z3876,Z7542,Z303⟩,⟨(R u117 Z1059 117),(R Z5019 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R Z5704 u127 127),Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R Z7031 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4249 u127 127),Z7736,(R (R Z543 u91 91) u107 107)⟩,⟨Z1175,Z5228,Z1175,Z1175⟩,⟨Z2159,Z5981,Z2159,Z2159⟩,⟨(R u64 Z3221 64),Z7143,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z675,(R Z4566 u106 106),Z675,Z675⟩,⟨(R Z1418 u60 60),(R Z5414 u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2398 u78 78),Z6791,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3493,(R Z7269 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,Z7435,(R u68 Z163 68)⟩,⟨Z908,Z4905,Z908,Z908⟩,⟨(R Z1763 u106 106),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u124 Z2707 124),Z6915,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3975 u78 78),Z7600,(R u4 Z340 4)⟩,⟨Z1098,(R Z5049 u115 115),Z1098,Z1098⟩,⟨(R Z1971 u104 104),(R Z5737 u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u64 Z2874 64),Z7060,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4421 u32 32) u96 96),(R Z7763 u111 111),(R u68 Z580 68)⟩,⟨Z1212,(R (R Z5276 u106 106) u127 127),Z1212,Z1212⟩,⟨(R Z2265 u60 60),(R Z6725 u104 104),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨Z717,(R (R Z4750 u78 78) u127 127),Z717,Z717⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5446 u91 91),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2415,Z6820,Z2415,Z2415⟩,⟨Z3547,(R Z7301 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7356 u104 104),(R u65 Z22 65)⟩,⟨Z743,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z743,Z743⟩,⟨Z1544,(R (R Z5514 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u64 Z2466 64),Z6848,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3786,Z7470,(R u65 Z206 65)⟩,⟨(R u4 Z978 4),(R (R Z4966 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),(R (R Z5634 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6968 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4048 u78 78) u127 127),Z7653,(R u65 Z415 65)⟩,⟨Z1124,(R (R (R Z5118 u32 32) u96 96) u107 107),Z1124,Z1124⟩,⟨(R Z2026 u104 104),(R Z5792 u107 107),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7089 u104 104),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨Z641,(R (R (R Z4450 u32 32) u96 96) u115 115),(R Z7833 u104 104),Z641⟩,⟨Z1302,(R (R Z5341 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z6752,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R Z7384 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z784 u32 32),(R (R Z4850 u78 78) u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1573,(R (R Z5558 u107 107) u127 127),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6871 u104 104) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z264,Z3835,Z7504,Z264⟩,⟨(R u68 Z1016 68),Z4994,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),(R Z5665 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),(R Z7003 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4143,Z7688,(R (R Z491 u78 78) u106 106)⟩,⟨Z1155,(R Z5189 u127 127),Z1155,Z1155⟩,⟨(R u57 Z2086 57),(R Z5837 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3158,(R Z7125 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z661,(R Z4476 u106 106),Z661,Z661⟩,⟨Z1346,(R Z5378 u106 106),Z1346,Z1346⟩,⟨Z2363,Z6775,Z2363,Z2363⟩,⟨Z3458,Z7248,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3707,Z7414,(R u4 Z146 4)⟩,⟨Z879,(R Z4876 u78 78),Z879,Z879⟩,⟨Z1718,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1718,Z1718⟩,⟨(R Z2639 u59 59),(R Z6898 u111 111),(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z316,Z3880,Z7569,Z316⟩,⟨(R u117 Z1067 117),(R Z5023 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1942,(R (R Z5712 u106 106) u115 115),Z1942,Z1942⟩,⟨(R u53 Z2819 53),Z7041,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4266,Z7743,(R u4 Z548 4)⟩,⟨Z1179,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨Z2196,Z6455,Z2196,Z2196⟩,⟨(R u64 Z3272 64),(R Z7155 u111 111),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z705,(R (R Z4620 u107 107) u127 127),Z705,Z705⟩,⟨(R u124 Z1436 124),(R Z5427 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2403,Z6796,Z2403,Z2403⟩,⟨Z3505,(R (R Z7280 u104 104) u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3733,Z7442,(R u68 Z167 68)⟩,⟨Z915,Z4913,Z915,Z915⟩,⟨Z1779,(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),Z1779,Z1779⟩,⟨(R u53 Z2721 53),Z6922,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3992 u78 78) u91 91),(R (R Z7620 u104 104) u111 111),(R u4 Z347 4)⟩,⟨Z1103,(R Z5058 u91 91),Z1103,Z1103⟩,⟨Z1975,(R Z5749 u127 127),Z1975,Z1975⟩,⟨(R u64 Z2879 64),Z7066,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4426 u32 32) u96 96),(R Z7779 u111 111),(R u68 Z587 68)⟩,⟨Z1224,Z5290,Z1224,Z1224⟩,⟨(R u124 Z2285 124),Z6731,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3352,Z7186,Z3352,Z3352⟩⟩,⟨⟨Z721,(R (R (R Z4771 u32 32) u78 78) u96 96),Z721,Z721⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5455 u91 91) u107 107),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2419,Z6825,Z2419,Z2419⟩,⟨Z3569,Z7305,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,Z7328,(R u1 Z10 1)⟩,⟨Z726,(R (R Z4798 u78 78) u127 127),Z726,Z726⟩,⟨Z1508,(R Z5486 u91 91),Z1508,Z1508⟩,⟨Z2454,Z6832,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z172 68),Z3741,(R Z7450 u111 111),(R u68 Z172 68)⟩,⟨Z935,Z4935,Z935,Z935⟩,⟨(R Z1813 u107 107),(R (R (R Z5621 u32 32) u96 96) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2727 53),Z6934,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7639,(R u68 Z365 68)⟩,⟨Z1110,(R Z5087 u127 127),Z1110,Z1110⟩,⟨Z1985,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1985,Z1985⟩,⟨(R Z2907 u128 128),Z7073,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4434 u32 32) u96 96) u107 107),(R Z7791 u111 111),Z599⟩,⟨(R Z1233 u96 96),(R (R Z5306 u115 115) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2310,Z6737,Z2310,Z2310⟩,⟨Z3373,Z7193,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,Z7362,(R u65 Z27 65)⟩,⟨(R Z754 u111 111),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5520 u32 32) u96 96) u127 127),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2472,Z6854,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z214 65),Z3800,(R Z7477 u104 104),(R u65 Z214 65)⟩,⟨(R u4 Z987 4),(R (R Z4980 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z6978,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z446,Z4080,Z7662,Z446⟩,⟨Z1129,(R (R Z5123 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2032,(R (R Z5806 u107 107) u127 127),Z2032,Z2032⟩,⟨(R u57 Z2955 57),Z7108,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4455 u32 32) u96 96),(R Z7843 u111 111),(R Z648 u78 78)⟩,⟨Z1314,(R (R Z5346 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2352,Z6757,Z2352,Z2352⟩,⟨Z3424,Z7229,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R Z7392 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4860 u78 78) u106 106),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5586 u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2582,(R Z6878 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R Z280 u78 78),Z3854,Z7518,(R Z280 u78 78)⟩,⟨(R u53 Z1038 53),Z5005,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z5683,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R Z7010 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z512,Z4175,Z7700,Z512⟩,⟨Z1163,(R Z5208 u91 91),Z1163,Z1163⟩,⟨Z2140,(R (R Z5856 u115 115) u127 127),Z2140,Z2140⟩,⟨Z3204,(R Z7134 u111 111),Z3204,Z3204⟩⟩,⟨⟨Z666,(R Z4520 u107 107),Z666,Z666⟩,⟨(R Z1363 u59 59),(R (R Z5389 u107 107) u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2368,Z6783,Z2368,Z2368⟩,⟨Z3469,Z7253,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3715,Z7424,(R u4 Z156 4)⟩,⟨Z892,(R (R Z4888 u78 78) u127 127),Z892,Z892⟩,⟨Z1736,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1736,Z1736⟩,⟨Z2679,Z6906,Z2679,Z2679⟩⟩,⟨⟨Z329,Z3885,Z7579,Z329⟩,⟨Z1082,Z5030,Z1082,Z1082⟩,⟨Z1950,(R Z5723 u107 107),Z1950,Z1950⟩,⟨(R u117 Z2836 117),Z7049,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4311 u127 127),(R Z7751 u111 111),(R u4 Z560 4)⟩,⟨Z1198,(R (R (R Z5242 u32 32) u96 96) u115 115),Z1198,Z1198⟩,⟨(R Z2212 u59 59),(R Z6689 u111 111),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),Z7163,(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩,⟨⟨Z710,(R Z4704 u115 115),Z710,Z710⟩,⟨Z1470,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1470,Z1470⟩,⟨Z2408,Z6808,Z2408,Z2408⟩,⟨Z3533,Z7288,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z7339,(R u1 Z14 1)⟩,⟨Z732,(R (R Z4807 u78 78) u91 91),Z732,Z732⟩,⟨Z1518,(R (R (R Z5502 u91 91) u115 115) u127 127),Z1518,Z1518⟩,⟨Z2459,(R Z6836 u111 111),Z2459,Z2459⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R Z7455 u104 104),(R u1 Z176 1)⟩,⟨(R Z966 u115 115),Z4950,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R Z5626 u32 32) u96 96),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u53 Z2732 53),(R Z6940 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4012 u78 78) u106 106),Z7645,(R u68 Z377 68)⟩,⟨Z1116,(R (R Z5101 u91 91) u127 127),Z1116,Z1116⟩,⟨Z1998,(R (R Z5767 u106 106) u127 127),Z1998,Z1998⟩,⟨(R (R Z2911 u104 104) u128 128),Z7078,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z609,(R (R Z4440 u32 32) u96 96),(R (R Z7805 u104 104) u111 111),Z609⟩,⟨(R u57 Z1244 57),(R Z5319 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2320,(R Z6742 u104 104),Z2320,Z2320⟩,⟨Z3380,(R Z7199 u111 111),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7366,(R u65 Z31 65)⟩,⟨Z758,(R Z4838 u78 78),Z758,Z758⟩,⟨Z1566,Z5538,Z1566,Z1566⟩,⟨Z2493,(R Z6860 u111 111),Z2493,Z2493⟩⟩,⟨⟨Z242,Z3806,(R Z7486 u111 111),Z242⟩,⟨(R u68 Z1004 68),(R (R Z4984 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R Z6989 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z461,(R Z4118 u127 127),(R Z7674 u104 104),Z461⟩,⟨Z1137,(R Z5147 u127 127),Z1137,Z1137⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R u124 (R u123 Z3088 123) 124),Z7114,(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩⟩,⟨⟨Z654,(R (R Z4463 u32 32) u96 96),Z654,Z654⟩,⟨Z1331,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1331,Z1331⟩,⟨Z2356,(R Z6761 u111 111),Z2356,Z2356⟩,⟨Z3430,(R Z7235 u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3686,Z7402,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u1 Z817 1),(R (R Z4866 u78 78) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,(R (R Z5590 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2602,Z6888,Z2602,Z2602⟩⟩,⟨⟨Z295,Z3873,(R Z7528 u111 111),Z295⟩,⟨(R u117 Z1053 117),(R (R Z5012 u106 106) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),(R Z5692 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z7023 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z518,(R (R Z4202 u32 32) u96 96),(R Z7727 u111 111),Z518⟩,⟨Z1169,(R Z5215 u91 91),Z1169,Z1169⟩,⟨Z2154,(R (R Z5868 u115 115) u127 127),Z2154,Z2154⟩,⟨(R (R Z3208 u125 125) u128 128),Z7140,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z670,Z4548,Z670,Z670⟩,⟨Z1397,(R Z5402 u127 127),Z1397,Z1397⟩,⟨Z2388,Z6788,Z2388,Z2388⟩,⟨Z3475,Z7261,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3721,Z7430,(R u68 Z160 68)⟩,⟨Z899,(R Z4899 u78 78),Z899,Z899⟩,⟨(R Z1760 u106 106),(R (R (R (R Z5608 u32 32) u96 96) u106 106) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u124 Z2703 124),Z6912,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z334,Z3891,(R Z7594 u111 111),Z334⟩,⟨Z1093,(R Z5041 u127 127),Z1093,Z1093⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨(R u64 Z2868 64),Z7057,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4373,(R Z7757 u104 104),(R u4 Z566 4)⟩,⟨(R Z1208 u32 32),Z5254,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2246,Z6718,Z2246,Z2246⟩,⟨Z3331,Z7176,Z3331,Z3331⟩⟩,⟨⟨Z714,(R (R (R Z4738 u32 32) u78 78) u96 96),Z714,Z714⟩,⟨Z1476,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1476,Z1476⟩,⟨Z2412,Z6814,Z2412,Z2412⟩,⟨Z3543,Z7296,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7349,(R u1 Z18 1)⟩,⟨Z737,(R (R Z4825 u78 78) u127 127),Z737,Z737⟩,⟨Z1531,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1531,Z1531⟩,⟨Z2463,Z6843,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z186 1),Z3780,Z7459,(R u1 Z186 1)⟩,⟨Z970,(R Z4959 u91 91),Z970,Z970⟩,⟨(R u4 Z1827 4),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),Z6944,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4032 u78 78) u115 115),(R Z7649 u111 111),(R u1 Z392 1)⟩,⟨Z1121,(R (R Z5115 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2022,(R (R Z5785 u106 106) u127 127),Z2022,Z2022⟩,⟨(R u57 Z2926 57),Z7083,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z638,(R (R Z4446 u32 32) u96 96),(R (R Z7820 u104 104) u111 111),Z638⟩,⟨Z1296,Z5336,Z1296,Z1296⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z6746,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,Z7379,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z779 u32 32),(R Z4847 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1570,(R (R Z5550 u106 106) u127 127),Z1570,Z1570⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6866 u111 111),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z250,Z3829,Z7493,Z250⟩,⟨(R u68 Z1012 68),(R (R Z4989 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5655,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z6997,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4138 u32 32) u96 96),(R Z7682 u111 111),(R Z487 u78 78)⟩,⟨Z1151,(R (R Z5164 u107 107) u127 127),Z1151,Z1151⟩,⟨Z2052,(R Z5830 u115 115),Z2052,Z2052⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7119,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z658,(R (R (R Z4467 u32 32) u96 96) u127 127),Z658,Z658⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5373 u106 106) u107 107),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2360,Z6769,Z2360,Z2360⟩,⟨Z3454,Z7243,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3692,(R Z7408 u111 111),(R u4 Z143 4)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z4872 u78 78) u107 107),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u65 Z1698 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6895 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z304,Z3877,(R Z7553 u104 104),Z304⟩,⟨(R u117 Z1062 117),(R (R Z5020 u106 106) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,(R Z5707 u127 127),Z1935,Z1935⟩,⟨(R u53 Z2810 53),(R Z7034 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4257,Z7737,(R (R Z544 u91 91) u107 107)⟩,⟨Z1176,(R Z5234 u127 127),Z1176,Z1176⟩,⟨Z2161,(R Z6017 u111 111),Z2161,Z2161⟩,⟨(R Z3237 u59 59),Z7148,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z676,(R (R Z4587 u106 106) u127 127),Z676,Z676⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5417 u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6793,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3495,Z7274,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,Z7439,(R u68 Z164 68)⟩,⟨Z911,(R (R Z4908 u32 32) u96 96),Z911,Z911⟩,⟨(R Z1764 u106 106),(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 Z2709 124),Z6917,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3978 u78 78),Z7601,(R u4 Z341 4)⟩,⟨Z1100,Z5052,Z1100,Z1100⟩,⟨(R Z1972 u104 104),Z5741,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u64 Z2876 64),(R Z7062 u104 104),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4422 u32 32) u96 96),Z7772,(R u68 Z581 68)⟩,⟨Z1215,(R Z5281 u107 107),Z1215,Z1215⟩,⟨(R Z2266 u60 60),Z6726,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3339,(R Z7182 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z718,(R (R Z4753 u78 78) u91 91),Z718,Z718⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5452 u91 91),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2416,Z6821,Z2416,Z2416⟩,⟨Z3550,Z7302,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,Z7357,(R u65 Z23 65)⟩,⟨Z745,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),Z745,Z745⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5515 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u64 Z2468 64),(R Z6850 u104 104),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R Z7471 u111 111),(R u65 Z207 65)⟩,⟨(R u4 Z980 4),Z4972,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),(R (R Z5636 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z6972,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4069 u32 32) u96 96),Z7655,(R u65 Z418 65)⟩,⟨Z1125,(R (R Z5119 u32 32) u96 96),Z1125,Z1125⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5794 u107 107),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2951 57),Z7091,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z644,(R (R (R Z4451 u32 32) u96 96) u115 115),(R (R Z7834 u104 104) u111 111),Z644⟩,⟨Z1305,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1305,Z1305⟩,⟨Z2348,Z6753,Z2348,Z2348⟩,⟨Z3417,(R Z7221 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R (R Z7385 u104 104) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z791,(R Z4851 u78 78),Z791,Z791⟩,⟨(R Z1574 u32 32),(R Z5565 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2560,(R Z6872 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z270,Z3837,Z7507,Z270⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨(R u53 Z1891 53),(R Z5670 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),Z7004,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4150 u106 106),(R Z7691 u104 104),(R (R Z492 u78 78) u106 106)⟩,⟨Z1157,(R Z5192 u127 127),Z1157,Z1157⟩,⟨(R u57 Z2089 57),(R Z5842 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3171 64),Z7128,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z662,Z4490,Z662,Z662⟩,⟨Z1347,(R (R Z5381 u106 106) u127 127),Z1347,Z1347⟩,⟨Z2364,(R Z6776 u111 111),Z2364,Z2364⟩,⟨Z3460,Z7249,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3708,Z7418,(R u4 Z147 4)⟩,⟨Z882,(R Z4879 u78 78),Z882,Z882⟩,⟨Z1724,(R (R (R Z5599 u32 32) u96 96) u107 107),Z1724,Z1724⟩,⟨Z2666,Z6901,Z2666,Z2666⟩⟩,⟨⟨Z317,Z3881,Z7570,Z317⟩,⟨(R u117 Z1069 117),(R Z5025 u107 107),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,(R (R Z5716 u106 106) u127 127),Z1945,Z1945⟩,⟨(R u53 Z2820 53),Z7042,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4274 u106 106),Z7744,(R u4 Z551 4)⟩,⟨Z1180,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1180,Z1180⟩,⟨Z2198,(R Z6481 u111 111),Z2198,Z2198⟩,⟨(R u64 Z3278 64),(R Z7158 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z706,Z4622,Z706,Z706⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5431 u32 32) u91 91) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2404,Z6797,Z2404,Z2404⟩,⟨Z3527,(R Z7281 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3735,Z7444,(R u68 Z168 68)⟩,⟨Z916,(R Z4920 u127 127),Z916,Z916⟩,⟨Z1782,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6923,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3993 u78 78),(R Z7624 u111 111),(R u4 Z351 4)⟩,⟨Z1104,Z5059,Z1104,Z1104⟩,⟨(R Z1976 u104 104),(R Z5752 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2882,Z7068,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4428 u32 32) u96 96),(R Z7782 u104 104),(R u68 Z589 68)⟩,⟨(R Z1229 u96 96),(R Z5291 u127 127),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2287 124),Z6732,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3353,Z7189,Z3353,Z3353⟩⟩,⟨⟨Z722,(R (R Z4784 u78 78) u91 91),Z722,Z722⟩,⟨Z1500,(R (R Z5463 u91 91) u127 127),Z1500,Z1500⟩,⟨Z2420,(R Z6826 u111 111),Z2420,Z2420⟩,⟨Z3570,Z7307,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36849 ok36849)
