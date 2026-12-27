import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s9792 : Store4 := (node (node (node (node (node (lf 548875) (lf 1062963875027697804) (lf 1022431477239513148) (lf 548875)) (node (lf 10268893333) (lf 7315497005) (lf 10268893333) (lf 10268893333)) (node (lf 8707655931444491223180) (lf 3244301) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16980091067) (lf 125356808634426) (lf 16980091067) (lf 16980091067))) (node (node (lf 909820592747806859) (lf 2105553) (lf 1153029266142167052) (lf 909820592747806859)) (node (lf 1351717) (lf 132506789224625) (lf 1351717) (lf 1351717)) (node (lf 12282405043) (lf 3244369) (lf 12282405043) (lf 12282405043)) (node (lf 4094107697) (lf 1022431474018287628) (lf 4094107697) (lf 4094107697))) (node (node (lf 3288604689) (lf 57181517660230) (lf 846777889042399264) (lf 3288604689)) (node (lf 3825541159) (lf 1859763) (lf 3825541159) (lf 3825541159)) (node (lf 9076653869361651925158) (lf 6863008545114027376684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 125358017413317) (lf 124804636344342) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 12147957909) (lf 1941731) (lf 1153025970023153712) (lf 12147957909)) (node (lf 15637815465) (lf 2072827) (lf 15637815465) (lf 15637815465)) (node (lf 9224227824150620029098) (lf 131955086458956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14027399367) (lf 1022408385884373028) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1188989886728962064) (lf 12396716465226405969936) (lf 1022431477776384068) (lf 1188989886728962064)) (node (lf 14564139161) (lf 16980484325) (lf 14564139161) (lf 14564139161)) (node (lf 7583703085) (lf 3227927) (lf 7583703085) (lf 7583703085)) (node (lf 16980091053) (lf 126457528238156) (lf 16980091053) (lf 16980091053))) (node (node (lf 13758472331) (lf 1876195) (lf 140747018076174) (lf 13758472331)) (node (lf 10773132750418941878306) (lf 8892402629997261095088) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4279914871868140961828) (lf 3285391) (lf 4279914871868140961828) (lf 4279914871868140961828)) (node (lf 34088887451696) (lf 1022418280012775438) (lf 34088887451696) (lf 34088887451696))) (node (node (lf 11879456911) (lf 7584161893) (lf 140750776483872) (lf 11879456911)) (node (lf 7046766629) (lf 958565) (lf 7046766629) (lf 7046766629)) (node (lf 3825655849) (lf 131952938975276) (lf 3825655849) (lf 3825655849)) (node (lf 126457260597442) (lf 1044959918186889238) (lf 126457260597442) (lf 126457260597442))) (node (node (lf 12282175639) (lf 1958091) (lf 1153040263674527792) (lf 12282175639)) (node (lf 3959791659) (lf 141304224653501) (lf 3959791659) (lf 3959791659)) (node (lf 1126004372998078634) (lf 131956697071716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638012101) (lf 1022413883576811558) (lf 15638012101) (lf 15638012101)))) (node (node (node (lf 1384601) (lf 1080978823225868432) (lf 1022435875957178438) (lf 1384601)) (node (lf 1540244) (lf 15906480301) (lf 1540244) (lf 1540244)) (node (lf 97318323159184) (lf 3277089) (lf 97318323159184) (lf 97318323159184)) (node (lf 516155) (lf 138553766936676) (lf 516155) (lf 516155))) (node (node (lf 148435143614474) (lf 57731139018789) (lf 140747420729364) (lf 148435143614474)) (node (lf 1026915284316102818) (lf 958563) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9002857885867424759972) (lf 98967589650476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 13356277955) (lf 1044959917650018318) (lf 13356277955) (lf 13356277955))) (node (node (lf 172051) (lf 1080992019110461608) (lf 8560118002699601379364) (lf 172051)) (node (lf 11342766245) (lf 16980549861) (lf 11342766245) (lf 11342766245)) (node (lf 466997) (lf 1474612) (lf 466997) (lf 466997)) (node (lf 7047028807) (lf 124806918242336) (lf 7047028807) (lf 7047028807))) (node (node (lf 1677910037) (lf 1663147) (lf 1153035866164822072) (lf 1677910037)) (node (lf 26941055082509) (lf 1139548161054703804) (lf 26941055082509) (lf 26941055082509)) (node (lf 8389107771) (lf 102266661453876) (lf 8389107771) (lf 8389107771)) (node (lf 8560262142083443769540) (lf 1022435874480783408) (lf 8560262142083443769540) (lf 8560262142083443769540)))) (node (node (node (lf 106507) (lf 1024077) (lf 1044959922616074328) (lf 106507)) (node (lf 1564815) (lf 62129655578704) (lf 1564815) (lf 1564815)) (node (lf 1080961228892078224) (lf 3350935) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 4228358177) (lf 1022399588180606988) (lf 4228358177) (lf 4228358177))) (node (node (lf 3288473615) (lf 9003074085041039229124) (lf 1153018271696814102) (lf 3288473615)) (node (lf 1035927981128999074) (lf 2007219) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638307581975) (lf 131952938975276) (lf 34638307581975) (lf 34638307581975)) (node (lf 125907840344261) (lf 1022413882368851988) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 14161191059) (lf 892971) (lf 8560118003799113007142) (lf 14161191059)) (node (lf 11879653541) (lf 7785480280) (lf 11879653541) (lf 11879653541)) (node (lf 101717040857240) (lf 131953610063926) (lf 101717040857240) (lf 101717040857240)) (node (lf 5973352521) (lf 124808529051680) (lf 5973352521) (lf 5973352521))) (node (node (lf 3825410069) (lf 7584194605) (lf 1153035866970128452) (lf 3825410069)) (node (lf 3984766962290204639244) (lf 3227913) (lf 3984766962290204639244) (lf 3984766962290204639244)) (node (lf 12685107381) (lf 138550545711156) (lf 12685107381) (lf 12685107381)) (node (lf 5436448781) (lf 1022431476971077688) (lf 5436448781) (lf 5436448781))))) (node (node (node (node (lf 1204363) (lf 1062963875027648652) (lf 1022435875286089788) (lf 1204363)) (node (lf 12416393367) (lf 16980517101) (lf 12416393367) (lf 12416393367)) (node (lf 8707709976289488486540) (lf 3162383) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12685058221) (lf 131953878499386) (lf 12685058221) (lf 12685058221))) (node (node (lf 1206988890464952330) (lf 17181638864) (lf 1153035863212032012) (lf 1206988890464952330)) (node (lf 55528357437477) (lf 141303419117745) (lf 55528357437477) (lf 55528357437477)) (node (lf 12550840499) (lf 3260753) (lf 12550840499) (lf 12550840499)) (node (lf 4094107681) (lf 1022435872064864268) (lf 4094107681) (lf 4094107681))) (node (node (lf 5436088337) (lf 1908841) (lf 140749836845088) (lf 5436088337)) (node (lf 7046766631) (lf 9224480056518695862450) (lf 7046766631) (lf 7046766631)) (node (lf 9076653868811560468630) (lf 102266124582956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630279) (lf 1022413882503069718) (lf 1630279) (lf 1630279))) (node (node (lf 98966248267922) (lf 1941707) (lf 1153029268558086192) (lf 98966248267922)) (node (lf 15637881001) (lf 2056379) (lf 15637881001) (lf 15637881001)) (node (lf 1126004373065261234) (lf 1867876) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564270279) (lf 1022413883442593828) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1253521) (lf 16174948557) (lf 1022435875822960708) (lf 1253521)) (node (lf 972878684850667668) (lf 15906676909) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11216124826914660876304) (lf 3178785) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1135011022429913260) (lf 131955086458956) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 11611021453) (lf 1892579) (lf 7674638246268285353998) (lf 11611021453)) (node (lf 10773348927599102173218) (lf 9445818464107209818288) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 103916265447573) (lf 3252619) (lf 103916265447573) (lf 103916265447573)) (node (lf 34088887451680) (lf 1022424877082640398) (lf 34088887451680) (lf 34088887451680))) (node (node (lf 11879456909) (lf 7047258185) (lf 140751447654432) (lf 11879456909)) (node (lf 3825606697) (lf 958517) (lf 3825606697) (lf 3825606697)) (node (lf 3825655833) (lf 138550008840236) (lf 3825655833) (lf 3825655833)) (node (lf 15436669122) (lf 124805575901216) (lf 15436669122) (lf 15436669122))) (node (node (lf 12282159251) (lf 1958059) (lf 1153024871048380472) (lf 12282159251)) (node (lf 3020251147) (lf 1153060609606975724) (lf 3020251147) (lf 3020251147)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 14564335817) (lf 1044959919260631078) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 1646745) (lf 5973270551) (lf 1044959921408114758) (lf 1646745)) (node (lf 1540236) (lf 16175194343) (lf 1540236) (lf 1540236)) (node (lf 131953275011240) (lf 3195173) (lf 131953275011240) (lf 131953275011240)) (node (lf 516151) (lf 131956831289446) (lf 516151) (lf 516151))) (node (node (lf 9664848010) (lf 4280131071041755430948) (lf 1153018271562596372) (lf 9664848010)) (node (lf 1026919682362613922) (lf 811059) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9002839869819446395028) (lf 100067101294636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1613893) (lf 140752723230734) (lf 1613893) (lf 1613893))) (node (node (lf 188435) (lf 8855486620552901755048) (lf 6789194543922755797030) (lf 188435)) (node (lf 11879653543) (lf 16980549813) (lf 11879653543) (lf 11879653543)) (node (lf 466985) (lf 131953475846196) (lf 466985) (lf 466985)) (node (lf 5436416069) (lf 124807320944672) (lf 5436416069) (lf 5436416069))) (node (node (lf 2214797335) (lf 7584194661) (lf 1153025970828460092) (lf 2214797335)) (node (lf 2213825486369090469900) (lf 17249050865) (lf 2213825486369090469900) (lf 2213825486369090469900)) (node (lf 33539064504365) (lf 8412553066105004310580) (lf 33539064504365) (lf 33539064504365)) (node (lf 13758980235) (lf 140752723509296) (lf 13758980235) (lf 13758980235)))) (node (node (node (lf 2885787659) (lf 23354900556) (lf 140752723837016) (lf 2885787659)) (node (lf 158331889188880) (lf 62129655578672) (lf 158331889188880) (lf 158331889188880)) (node (lf 3691421747) (lf 3195205) (lf 3691421747) (lf 3691421747)) (node (lf 4228325425) (lf 124803965255692) (lf 4228325425) (lf 4228325425))) (node (node (lf 5435957263) (lf 9003074085041039229092) (lf 1153022669743390742) (lf 5435957263)) (node (lf 1384489) (lf 2023651) (lf 1384489) (lf 1384489)) (node (lf 279253966913945622) (lf 138550008840236) (lf 279253966913945622) (lf 279253966913945622)) (node (lf 112163609419970) (lf 1022425976996937748) (lf 112163609419970) (lf 112163609419970))) (node (node (lf 945853788350218387) (lf 811051) (lf 8560118009296671146032) (lf 945853788350218387)) (node (lf 12416524453) (lf 7785480248) (lf 12416524453) (lf 12416524453)) (node (lf 101717040758936) (lf 1523770) (lf 101717040758936) (lf 101717040758936)) (node (lf 7047094345) (lf 124809065988128) (lf 7047094345) (lf 7047094345))) (node (node (lf 5972893717) (lf 8389501029) (lf 1153035867104346182) (lf 5972893717)) (node (lf 103915728511117) (lf 3260681) (lf 103915728511117) (lf 103915728511117)) (node (lf 139100906021045) (lf 8855464075059188760628) (lf 139100906021045) (lf 139100906021045)) (node (lf 5167947789) (lf 1022435875017654328) (lf 5167947789) (lf 5167947789))))) (node (node (node (node (lf 1597579) (lf 5436399631) (lf 1022431477373730878) (lf 1597579)) (node (lf 12416393365) (lf 16175177933) (lf 12416393365) (lf 12416393365)) (node (lf 8707709974640019669132) (lf 3195157) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 139100905971885) (lf 138550948364346) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1207006482650996746) (lf 827491) (lf 792711602964267022) (lf 1207006482650996746)) (node (lf 55528894308389) (lf 9445818464107210014928) (lf 55528894308389) (lf 55528894308389)) (node (lf 12550856883) (lf 3277149) (lf 12550856883) (lf 12550856883)) (node (lf 4094042145) (lf 124804099473422) (lf 4094042145) (lf 4094042145))) (node (node (lf 5436219409) (lf 7047274597) (lf 140750105313312) (lf 5436219409)) (node (lf 3288670245) (lf 2007157) (lf 3288670245) (lf 3288670245)) (node (lf 1515577) (lf 125355869110316) (lf 1515577) (lf 1515577)) (node (lf 843847) (lf 1022424877619511318) (lf 843847) (lf 843847))) (node (node (lf 1237015) (lf 1941675) (lf 1153030368069730352) (lf 1237015)) (node (lf 1400875) (lf 2072701) (lf 1400875) (lf 1400875)) (node (lf 1126004373065261226) (lf 1966192) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14027399365) (lf 1022431475628900388) (lf 14027399365) (lf 14027399365)))) (node (node (node (lf 1384593) (lf 16174948553) (lf 140752723673156) (lf 1384593)) (node (lf 12684796045) (lf 16980484301) (lf 12684796045) (lf 12684796045)) (node (lf 132503030833321) (lf 3211553) (lf 132503030833321) (lf 132503030833321)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735))) (node (node (lf 13758734477) (lf 1859779) (lf 1153018271159943182) (lf 13758734477)) (node (lf 125906229502117) (lf 9445818464106941382832) (lf 125906229502117) (lf 125906229502117)) (node (lf 101716973625493) (lf 3187075) (lf 101716973625493) (lf 101716973625493)) (node (lf 34088887386144) (lf 1022431474152505358) (lf 34088887386144) (lf 34088887386144))) (node (node (lf 14026940557) (lf 132506789388457) (lf 6789194542823244169252) (lf 14026940557)) (node (lf 7046832169) (lf 8389566565) (lf 7046832169) (lf 7046832169)) (node (lf 466999) (lf 100067638165556) (lf 466999) (lf 466999)) (node (lf 4899528773) (lf 124805710135328) (lf 4899528773) (lf 4899528773))) (node (node (lf 100065759912082) (lf 1859787) (lf 1153025970560024632) (lf 100065759912082)) (node (lf 12550774955) (lf 1153060609606975676) (lf 12550774955) (lf 12550774955)) (node (lf 4094124085) (lf 6863008549512073887796) (lf 4094124085) (lf 4094124085)) (node (lf 15638077641) (lf 1022420481317765168) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 1646761) (lf 1777753) (lf 1022435876628267088) (lf 1646761)) (node (lf 1237135) (lf 1974385) (lf 1237135) (lf 1237135)) (node (lf 131953275011216) (lf 3227941) (lf 131953275011216) (lf 131953275011216)) (node (lf 4228341815) (lf 138554572243056) (lf 4228341815) (lf 4228341815))) (node (node (lf 1187857) (lf 4280131069392286416932) (lf 1153022669609173012) (lf 1187857)) (node (lf 1026919682631073957) (lf 7785431090) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1499191) (lf 1409068) (lf 1499191) (lf 1499191)) (node (lf 1459208065542299714) (lf 1022399588717477908) (lf 1459208065542299714) (lf 1459208065542299714))) (node (node (lf 10134659219) (lf 1049465172316979368) (lf 8560081975002093977638) (lf 10134659219)) (node (lf 12416524455) (lf 16443547829) (lf 12416524455) (lf 12416524455)) (node (lf 101717107974297) (lf 1490998) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286981) (lf 124807723647008) (lf 5973286981) (lf 5973286981))) (node (node (lf 5972893719) (lf 8389533805) (lf 7674737355146901635140) (lf 5972893719)) (node (lf 3984766962290204688420) (lf 17249042672) (lf 3984766962290204688420) (lf 3984766962290204688420)) (node (lf 4094074925) (lf 125356405981236) (lf 4094074925) (lf 4094074925)) (node (lf 1679437) (lf 1022420481854636088) (lf 1679437) (lf 1679437)))) (node (node (node (lf 122891) (lf 1777873) (lf 140753059471464) (lf 122891)) (node (lf 2617548835) (lf 62129655382064) (lf 2617548835) (lf 2617548835)) (node (lf 3959857203) (lf 3342661) (lf 3959857203) (lf 3959857203)) (node (lf 4228325409) (lf 1022413881831981068) (lf 4228325409) (lf 4228325409))) (node (node (lf 2214731789) (lf 9003074083391570215076) (lf 936845484885409824) (lf 2214731789)) (node (lf 2751782949) (lf 2023603) (lf 2751782949) (lf 2751782949)) (node (lf 105015777091735) (lf 6715425585324827770924) (lf 105015777091735) (lf 105015777091735)) (node (lf 125357748953282) (lf 1022435872601735188) (lf 125357748953282) (lf 125357748953282))) (node (node (lf 1220629) (lf 7248560170) (lf 1153022671488221232) (lf 1220629)) (node (lf 15637749925) (lf 7785349176) (lf 15637749925) (lf 15637749925)) (node (lf 101716906541208) (lf 126456320278586) (lf 101716906541208) (lf 101716906541208)) (node (lf 7047159881) (lf 127558583386144) (lf 7047159881) (lf 7047159881))) (node (node (lf 3825475609) (lf 8389501005) (lf 1153049061244076102) (lf 3825475609)) (node (lf 103915460010125) (lf 3293449) (lf 103915460010125) (lf 103915460010125)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 1062963875027697860) (lf 140752723574840) (lf 1062963875027697860) (lf 1062963875027697860))))) (node (node (node (node (lf 106663500726410) (lf 1712209) (lf 1022425980218163268) (lf 106663500726410)) (node (lf 14563877013) (lf 16175177901) (lf 14563877013) (lf 14563877013)) (node (lf 1450033) (lf 3326229) (lf 1450033) (lf 1450033)) (node (lf 16980091061) (lf 125358016593996) (lf 16980091061) (lf 16980091061))) (node (node (lf 11610988683) (lf 843875) (lf 936826793187606542) (lf 11610988683)) (node (lf 55528894341157) (lf 9445818464107210014896) (lf 55528894341157) (lf 55528894341157)) (node (lf 1482805) (lf 3318163) (lf 1482805) (lf 1482805)) (node (lf 3825606689) (lf 1022413881966198798) (lf 3825606689) (lf 3825606689))) (node (node (lf 9731956877) (lf 7584161895) (lf 140750239547424) (lf 9731956877)) (node (lf 3825541157) (lf 1024117) (lf 3825541157) (lf 3825541157)) (node (lf 3825655861) (lf 126455380754476) (lf 3825655861) (lf 3825655861)) (node (lf 13423403202) (lf 1022435872735952918) (lf 13423403202) (lf 13423403202))) (node (node (lf 1252030384833749010) (lf 1958115) (lf 1153035865627951152) (lf 1252030384833749010)) (node (lf 3020251171) (lf 68727262249020) (lf 3020251171) (lf 3020251171)) (node (lf 1126003273486450858) (lf 2064508) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564270277) (lf 1044959919126413348) (lf 14564270277) (lf 14564270277)))) (node (node (node (lf 1646737) (lf 16174948497) (lf 1022431477910601798) (lf 1646737)) (node (lf 1212556) (lf 16980484269) (lf 1212556) (lf 1212556)) (node (lf 132503030833297) (lf 3244321) (lf 132503030833297) (lf 132503030833297)) (node (lf 4228341815) (lf 131956697071716) (lf 4228341815) (lf 4228341815))) (node (node (lf 918828891648401546) (lf 1859747) (lf 6936804512115580141582) (lf 918828891648401546)) (node (lf 810742502202319010) (lf 9445818463007429755056) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 103915996881045) (lf 3219847) (lf 103915996881045) (lf 103915996881045)) (node (lf 4765294659) (lf 1022435872199081998) (lf 4765294659) (lf 4765294659))) (node (node (lf 1543675923) (lf 1080992019110461640) (lf 8560081973902582349860) (lf 1543675923)) (node (lf 7046897705) (lf 8389566517) (lf 7046897705) (lf 7046897705)) (node (lf 3825655849) (lf 112162266251316) (lf 3825655849) (lf 3825655849)) (node (lf 5436416071) (lf 124806381305888) (lf 5436416071) (lf 5436416071))) (node (node (lf 1253401) (lf 1859755) (lf 1153030368606601272) (lf 1253401)) (node (lf 12550758539) (lf 1153060609606910140) (lf 12550758539) (lf 12550758539)) (node (lf 4094124077) (lf 100067638165556) (lf 4094124077) (lf 4094124077)) (node (lf 15638143177) (lf 1022421580829409328) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 109962438312080) (lf 14564262040) (lf 1044959922079203408) (lf 109962438312080)) (node (lf 1564823) (lf 62129454063665) (lf 1564823) (lf 1564823)) (node (lf 131953274978448) (lf 3309873) (lf 131953274978448) (lf 131953274978448)) (node (lf 12819325111) (lf 1022395190134030348) (lf 12819325111) (lf 12819325111))) (node (node (lf 2214731791) (lf 128108474179749) (lf 828744798566613014) (lf 2214731791)) (node (lf 126455112851618) (lf 2007267) (lf 126455112851618) (lf 126455112851618)) (node (lf 34638441930775) (lf 125355869110316) (lf 34638441930775) (lf 34638441930775)) (node (lf 1459221259681833026) (lf 124804502126612) (lf 1459221259681833026) (lf 1459221259681833026))) (node (node (lf 12013707411) (lf 1080992018976014504) (lf 1153018272770555942) (lf 12013707411)) (node (lf 15637749927) (lf 7047159865) (lf 15637749927) (lf 15637749927)) (node (lf 101717040857256) (lf 125356540198966) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047028805) (lf 124807857881120) (lf 7047028805) (lf 7047028805))) (node (node (lf 2214797333) (lf 7584194637) (lf 8560181070686570725444) (lf 2214797333)) (node (lf 3984766962290204688396) (lf 3211529) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 8389107757) (lf 131953475846196) (lf 8389107757) (lf 8389107757)) (node (lf 5436448837) (lf 1022421581366280248) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 9597722763) (lf 2105561) (lf 1153018271025725452) (lf 9597722763)) (node (lf 11208532131) (lf 141303419314353) (lf 11208532131) (lf 11208532131)) (node (lf 3959873587) (lf 3211601) (lf 3959873587) (lf 3959873587)) (node (lf 4228259873) (lf 1022425976460066828) (lf 4228259873) (lf 4228259873))) (node (node (lf 5435957261) (lf 57731273252903) (lf 140749299908640) (lf 5435957261)) (node (lf 3288670247) (lf 1859795) (lf 3288670247) (lf 3288670247)) (node (lf 101717107859607) (lf 98967589650476) (lf 101717107859607) (lf 101717107859607)) (node (lf 125358017388738) (lf 140752723279892) (lf 125358017388738) (lf 125358017388738))) (node (node (lf 151734215417874) (lf 1958125) (lf 1153024870511509552) (lf 151734215417874)) (node (lf 12416589993) (lf 6980042808) (lf 12416589993) (lf 12416589993)) (node (lf 279256166205636650) (lf 1671244) (lf 279256166205636650) (lf 279256166205636650)) (node (lf 13490512069) (lf 17181728800) (lf 13490512069) (lf 13490512069))) (node (node (lf 5972959257) (lf 8389500973) (lf 1153049061915164752) (lf 5972959257)) (node (lf 8707709976289488486564) (lf 3195149) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 139100906021037) (lf 8412634134196832010298) (lf 139100906021037) (lf 139100906021037)) (node (lf 936861435992506508) (lf 1022421581634715708) (lf 936861435992506508) (lf 936861435992506508))))))
set_option maxRecDepth 524288 in
private def p9792 : Prog := (q (q (ReplayFast.packedGroup 6 0x79e169836682070a1c08141bb82a20b2c16d419583ce0124161418f833e11b20afc04b0231046e0ba811a827708a418b41298592098a08fc28f0935004e10584ab04bd002e009800a815b061c0f9400b80160842015c18f015a00ac0af848f023e0b241a2411f823e00ac0af82f1091e063c0568345094a120208fc195023e063c056802b058a0b4c12c833e824b0a0c17982ee815b00ac079802b051e057c05682c505e102b60ca811f04b20d42040c16d025100ae0158171010100ae0af8195023e09a40a6818f027601941a584a70122024c030802b050a0b241c880ad047a090c09281bb05be038c12682f506d50a1608f849d056a090c11280ad072109a61bc8195023e0b2c12cc16d04b507ce16982ec830b0a1410581ef03ce09a4242415f82be05ac1b38081858e02020afc1f305960d440c2833502d6057a0f9c16b032a047c12d4081823e065412c4029805207cc100406d810201b220ec0df05b9020e041806c862f08ac127841c85030a04237425984b20c5a159c18102250a7613c829c84b7096c15a41c183ce07020c1c183094d096e12d82b2863b048c18e44af83b60be2196c1a9035a076c067804300fa122a07fc0a1020e039407f428d865a026a045c109066101a6034808a846b0a341dd40a7814e08d2256c425011d009e01380928223012c08844ab8022002c0884497809600ba11ac273046909a613481fc82cf125c0b344a98302123a07bc27901ed129e0168092894b092424e420382460c8a082c20b005a042c0ff82030209128e24881a10943092416d449184e6092414d40f982ea042407c448185060a3c1a4431782e20b9a0b9c11d02e60c5a035c24900d509d613a82e680b301dc02c4001807a00020afc11f02bd0fb60a283ec8777061c240416182f6058204ec0bd0139071e144849082bb07840e3403b807605720ecc04503b10bee0ef82fa808f011c1dd449f83ce124a11ec2d5047903460ef80d082bf03a40ca815e893b053416d449b83120bba12cc25902bd0b0e06f82c282cb01d417c40af815e05940584499850e0aa20e4c1e10391058e0cb8162891f0a24247416182c20b4c24bc26505e112560e9811489170454188809a83d3087c15541bd83d206f20ddc1b103be06ea1fbc01900490c2603b830883c7078c0e34309809e01620dac1f70369000617f82fd03f606d40008024828f0b1c17340f98326051c0d440f3830a122a033c0f304b203e2029c07300a60c24033405f8016003c10b40598136016402f401d803a00c21f6c3ad033a0ffa1e4c21307910f560cf819907d90eb60d1819907ed0a5e01b83ac848f0a5c1ec4143876e01ec1ed406b848e0e32010c2bb0582050c035802086570f5419583e6853f0a7c127443d80fe01dc1de40b9827e02e2011c0190045106e114822f08790f5606480c307c10e8601e8043074104b609683d48777007c01943b58776084c1da429984e60a621f9c389048a0e1a1eac229045e0fca118c23107a90ff620e841b05ae0ff2059c229045e03740594493845208b40de43f381b602ca069c3df07fa069c1f940b781a602da248c189091f0b4417840ad85aa02b217dc1b103790abe06a80b8855b020417d411b814e046a12fc2af04be0ab2242c28504160a9207ac10901e90ca613c848484a70bcc129431781d2057a14cc2490531098e11982db01420ca211ac2490465080e0d98234815b0a2c05641ff8406098c0ff4307839a06bc02f8307036909c6021830f0135042e13282710401002600483170215123618080248633097c1348200860f0c64183448b851e120616982f0884b011c212446f84ba0ace159815e887b0364059411b8236051c0944425803e00ba0aec039006e10f2042c085025605720ecc04300761092054c1d9082d027604e80a884af0ae40b3423b83de095a0b1c17902c5059616a8164815b02b411d41638246058a235c24304750c8e0be8322847b02b4145823c85230a440168200887709fc0bb82e686d711bc109843a865f0a2416882ea8653051409843278592091416d432381da059a18ec17902cd094e14682ea84830384129410585220412113c22704810c6e194832286330c6418e4317864e0c5a17ec32f0635002617e800885ef0bdc0044235814208d2119c225046508d6112823482b30b8c0ac42e185c212020b0c2e302c105a6171816885db0b84176423b845208ea0b1c2e302c5059e1718166847b08a411e42f185c20bc2177c2e105dd0bae17082ea86770dac084833a804309bc136802109051116222846b034e117a1f5c2cd04f60b9a0c7c0e902de063a195c0bd07d50be619582f90011005e04180168613026c2458308865b0c2c181c32d0605122e195830e85ff0cbc17f41038056040a244c10f002d0c5606f811086270cac18a42c38112005a0acc17d02b1063e0c78312824b07a400b411585860022089c2e3024a065c0b1400d822a00340894487845608bc05b448582120a6a241c22d045e001a240c28d05dd0a76084829c820b00b40824313823e057a182c08902b90bee02a806285870ca417d40d18362072204fc0d1013e02ca02cc305065e0c3202bc05900ae0b0a0b0c12302c10b76042801684730cbc1894165845208e20acc0ed02c9055e0ac801102ad09f6163827d05cd0946165815105b9093e127801504a1) (ReplayFast.packedGroup 6 0x1141e7400f801e01d207ec00703a6075420a40dd887a050a062c0fd01b901d61ed8075078102fe06280bf07c104fe0a8834c8117022c1a9413783260d32067c151032206aa066c28305e60baa04fc0cf055501e603c809f08a2031422d409f819a027a094c19f08be0664230401b80360972086c2c905b5033e149823d03de07ac12f40c9821a1222060c09d0959027e06480cf0182027c22640cb84ee049a054c1cd015101e6065807881a30b04068410585a20412051c28b0145047e15b8128820f118421c813708b9016e02d8106807709cc13c8336807300ec01c4003815a047c00180628187030c09f4147808612540fb83250435031e21881a7086901b6130826d03f9017602a806c802b0174063848a80230054008821681f704240a6833c818f075c0e88474813b023c07d809080bb010c04d830f06220be404e805c8077010401d40398076011401c4079818e033c227407180f201dc0388436827f10fc22f81a308b904f609e847f03a211ea09ec1db039e11f201dc03b03b210aa083c45d087e067423040c3820e11140d281a1088502f623881a7089500e601c84268007000c01740af845e098416080af0179030606080c3019a02fc22c40c38182114c061845a8183030406780cb08a9020e09e80828267033c2574131826207e40fb8420826311e40fd8422825f0534024412d82120cd2094c26105d503be077812302f6059a093c0e9032205bc237412184ee0972080c1210201045e1078222822b0b24250410b82ee079a080c0ef026103d607781288103047404040a78596029a078c27901e9036e0d8815c813b010c04e40d184de05a2027c04f00e20c1a05ec0ef026502e601b8050803b00dc00e40b1835e07340db40a9835e06d2051c10b063207fc0808237093101760e981db08ed016e02d84470336110a02dc1a7031d01260c98109035100d60158370804708ac11681ca803f00f400f83a100460e640e4839f042608741d14023803e00f401b8095072d007e021801f0046001c02481b304b2100404c81990809007e01b801f043a008c02c803500b6037c08b83b280b70ebc1d882d7075101660f68210803f007c01a80328047010412b802300b2007c241805b01320fba02dc3d500b602341dc405b80ca0afc160805d00b5016604a83c280a3014402c409d839e0452003c263093e001a03dc0cf01920fe409683e4800f098c114822d037a001a014c0bd07d1001e13181e5000d008e020803d0739003e03f8073078d001e014826304ca124c00780b1013a09b4114822d037e0a44114800704ce09841158023068e0e3403d806b07260c54154407b8152106420b83e700fe010c13880a305f1008e1168263045206fc0a280a9000e08ac193834500f60e3c0358419082e01fc021827105f20cac09f802280f701ec11482b704a60e440bb814680f708a415b827904fe0e3c12983908053098c058809d005201ea058c015092502761368229045e08b40588291037d01ee003807b00fe01f41fd407b800e0124054800701360c4408a80bb090e0caa00ec28d0039012602182968053012404a826304c209a4014848305820afc02d404984c6001c136822904c208b40df8201011a026411f402388320f24209400781a2098c114822d074a06f40f283dd01b60f2c064822b045e0f640ed8007093e0f6c01183cf048e04bc0228049062605941e080550906007c078807b01aa02e203dc3cd013a049c1564049808a0c84114822d04aa0822011c49f07b60f7401182d707a1008e00380b7009209bc160822b01be0b740ef81dd01320f4c0b4819106b9001e1ee83d903b60edc003839b007e008c120807900f60f440ca83da8483036c1e583dd019208a411682f705fe09541fb402387b2001c1cd803f07ba076c06d83cb019203c41cd83b700460c0417c807b0481001e116822f003e001c15f82c1012a016a120c49f07b504be1e882d707b9036e1ee80db07a2127c16b83da81b70794114822f01b602c4136829104d102ce09780b281a3098c11580d107ae08141204211845208ac108424183ca0f62108c2a1048104fe09f821084d308a411681be84cb08a417d426384c6087c206426384c6088420642638812102c115822d0396101c10283ab012a084c1e241c9845608b40e4425984da098407d81fd0849045e151811684af00dc02083a6847f0eb41f683f483bb08fc1eb40a9815207740ed8414815302a420c423f879a08fc1ee425583ea06fa108c22b045e0aba070c1ef01c1034e1338261054e0aac069816381c60842070c0e102c503c61cd83cf01e20f2a06cc229045e036424480b0816f08ac11780b683cb0794249423184620f2a06bc0d7090d091e1ee8247079d08460f6816283cf09fc0a3419f834a067c239417f832205ca0bcc28f02fe03b412b82f082c708ac114825481bb0374058410585d211ac14d40ef8422079c1f581e702ee05ac10880ef02c609ec10882c5020a0cd20b1c21103ce09ec162814702e209ec0a3843b09460e0c101834881df079c077835502c608441228178849b06441ad40ef8056079c077817984320df2077c211058a05342508179063a080c049826504d603bc126849d005e125c121820f055109361268219071509361698394848b05c41f5423d84aa097a108c2d506c507ce1c782450725)) (q (ReplayFast.packedGroup 6 0x54101831d01ca007c0018334800300141018000800b0d940cb818d0022005400d81f50046007c13a82cf059a0014198401f80420cca00dc01504ea0b3c10c834e80070054001401982160cd200ac177066a0114011821906bd004e0878102801b0564000c013001a000419d401380020bd2008c00106cd003e0008384801700d41b74009829a04fa002c2790212064c14d829d03b603e40bb8003009206b407580e70296052402182f705fe08e4012804c8007042413c83290092052c17382b101ee0a7401f8121003604cc24640018002049400a82e10012088c049805f0122002c0014001801e002401b802b002a088c00981c100be00441af80b5060a04c40468425003200bc11d815f000a01e401c800100b6078c05e80c7012e04f4038848b085208142244019822200ea009c0150012003c01580370062088c008805f042a094416c82430026046404580008027061400982168013007c007835b0032082c14a802b00120cdc020835e801300dc1af804100120cfa00cc037005600a4023802b040e006401e404786e20e040538342807b0a6419b403b8506027a005c087001500de00a80ac80570054197402182120a741968328802b003c1798015067200f42478015004200ac007833700760b241248115046606ec0a280a1066204041994021801e00f42478015066e00ec0108037008e0d6a01bc04b006e0d02025c14d022900de1248036804300f42478015066e008401e811306b500f60c3800f007a05ac00a82f306920cc40c88151025a06a201ec18106b50086248802102290056028818100a203bc179848f002a00f416482cb06f500f61798015091e00f41a9835902360da200ac01500960534097811502d6123c00f8380809700f4025818d00a205840278357014e04da028c01506b5013e00a84a906b5012e0848015007a12441ab8289091e05ac0d4815109520eec1b64015807a00ac074804b021212441ab8015091d012e179802b06b200f6179803d009605fc1a9823500820d82026c0ab00cd012e159835a807b012c24781810096123c084803d0029012e026804f009609e4028805306b605bc074846e80a7064411a837e80a3032c1ad404f808e012e08482b3009a012c0a88175049a06a2026c2490651012e00c8372802b09e40b58014808f065c0b0404582e20d6a020c19101d205bc140403d81d20d6a00fc03d003e0d9201ec00f007a12a41b1403d825a124201bc17b024603d2018c2cb05920dd2007c00f03120a3c018822504e60924164825d046603fc14d4031838e0d8a007c00f01e6071c0bc802986ee0e3c0048382801f06240924007800e018a005c00b04450026164819102da0544007825102e6020403f80a5035206ec020824b0011006613c8126801b0034000c019087e01f422e8001087201dc219805501060ab40958128803310fc0008439012a007421640018032087400084690052118a00cc0310445000621f8073043a11a40ea8019085a00dc184809b091610cc186821301760004232841f03c2013416e845d029e014a00cc21d08d210fc00c8047083d00c621f84670086014c01e8031085900f6039801c806304d4032809908c2041c09c808908ae03540ad401980fe00f404d830d0002118c00c8031087200a61098028806301fc04d830b06060254018842c80030754000402981b61192011c17d094d00860a880fa803f06040924017858e09d200ac0f101420412003c00700ad003e0b680ce800f003c08f8221001e047c10f8007036601b4007822b04520adc066824f05ca01ac1ee8419082e01fc0fb8147070e0b240a982da801f005410e800e802b00541338261001e087c152813a802b003c133822904c208ac07081e9049d003e02c82210046001c0d9806d00b2030414a82670452098400b8029055207c400a800f07ba0f6411881f7070d005620d806101b1003e00381b300b2030414a8017005207c413082670552003c02e80b705760b0404b8141012a0084025841c801f03f400780b9003e001c0d9809b002a0c4403d831b03ee0822014c0fd000e08a4115829f008a02a4022824301fa014403f804f012e01d4059802880a30fc40d281a7080602141fd404f801e03f4022809b09160c3417e8153000e030c08680b0802f001c0d9806d045208ac05f801707ba0f640fb83f2802f001c0d980bf03e2098413380c10552037407e804f003e001c0d98091011e027402580970916034405d818b002e02ba027c00700a210541de8411078e07dc0274051876a007c02840bf81fa030414a8059000e08a4115829f008a02fc054c3d707b202a40fb82fd063e082205fc22b0452016414f80dd01fa0114048808f017e00a606b80290915030e00381b300da08ac061840e81830164110822b0452093c00381b300da03040e1806b082e030e0fb8227071103061158229049e01ac05cc007036601b41158417082607dc0e2838880b302e4111813b041a045c133826101820164153841d07f9016602c816301850306133826101820a9c06f83fc8183031411140b9844604ec105826704c2031415380c107be0ecc05c83be818b016406940bf845208bc062408581c6021203ac3d500ea0fba014c0bf00520f8a09dc13b00d708a4115806b045208ac0f940df81be021203ac3d5034a0ffa022c01f07b2) (q (ReplayFast.packedGroup 3 0xc00b800d066a0004016837103fe09141ba81b9000e0012004c011003200541af800b010e002200ac01504f9002e005800f06a1002e005806102aa01a2005c017001e0004005400f801e00041ad8001049a0474165825a802f0044085833503060d7c10c801080270044163801504e9003e0b680150002003a004c02d011d001e0648364800b028c1b2400384160d92000c01100020b8c0018197002a00140048157001a0cd4076832302fa009c15c82bd002602442208033085e00740378006801b042c00840058022080c00c400382b200640084001800600040064003802a005c1b24001832e06341b280050002) (ReplayFast.packedGroup 0 0x11001e004c004821906be))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9792 : (runProg 5 (evenMask 217) (s9792,get4 s9792 0) p9792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h64 h78 h87 h96 h106 h111 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4213 u23 23) u42 42) u87 87) u106 106)
  have u66 := (R (R (R (R Z4214 u23 23) u42 42) u87 87) u106 106)
  have u3 := (R (R (R (R Z4215 u23 23) u42 42) u87 87) u106 106)
  have u67 := (R (R (R (R Z4216 u23 23) u42 42) u87 87) u106 106)
  have u79 := (R (R (R (R (R Z4927 u15 15) u23 23) u42 42) u87 87) u106 106)
  have u60 := (R (R (R (R (R Z5274 u23 23) u42 42) u87 87) u106 106) u124 124)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u39 := (R (R (R (R (R Z5258 u23 23) u42 42) u87 87) u103 103) u106 106)
  have u43 := (R (R (R (R (R Z5268 u23 23) u42 42) u87 87) u106 106) u107 107)
  have u45 := (R (R (R (R (R Z5269 u23 23) u42 42) u87 87) u106 106) u109 109)
  have u63 := (R (R (R (R (R Z5276 u23 23) u42 42) u87 87) u106 106) u127 127)
  have u37 := (R u53 (R u45 (R u39 Z1885 39) 45) 53)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u55 := (R u63 (R u53 (R u39 Z2820 39) 53) 63)
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u191 := (R (R u63 (R (R (R (R Z3232 u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u173 := (R Z3735 u207 207)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u46 := (R (R (R (R u45 (R (R Z2316 u37 37) u41 41) 45) u47 47) u61 61) u173 173)
  have u13 := (R (R (R (R u45 (R (R Z2321 u37 37) u41 41) 45) u47 47) u61 61) u173 173)
  have u110 := (R u46 Z2348 46)
  have u77 := (R u13 Z599 13)
  have good : Claims4 f s9792 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z1974 u110 110),Z6546,(R u1 Z14 1)⟩,⟨(R u68 Z574 68),(R u53 Z2763 53),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1125,Z3375,Z1125,Z1125⟩,⟨(R u78 Z1536 78),(R (R Z5545 u42 42) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R Z225 u77 77),(R u112 (R u111 Z2488 111) 112),(R Z6862 u64 64),(R Z225 u77 77)⟩,⟨Z864,Z2904,Z864,Z864⟩,⟨(R u121 Z1265 121),Z3691,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u32 Z1617 32),Z6006,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z2634 u55 55) u59 59) u179 179),(R Z7434 u80 80),(R u4 Z351 4)⟩,⟨(R u4 Z978 4),(R u121 Z2943 121),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1389,Z5088,Z1389,Z1389⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z6174 u80 80),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩⟩,⟨⟨(R u78 Z478 78),(R u117 Z2738 117),(R Z7659 u64 64),(R u78 Z478 78)⟩,⟨(R u68 Z1015 68),(R u121 (R u117 Z3136 117) 121),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1495,(R (R Z5254 u23 23) u87 87),Z1495,Z1495⟩,⟨(R u68 Z1851 68),Z6350,(R u68 Z1851 68),(R u68 Z1851 68)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z2056 u48 48),Z6606,(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u68 Z592 68),(R u117 Z2784 117),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1197 32),Z3425,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u78 Z1546 78),(R (R Z5667 u42 42) u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u78 Z263 78),(R u121 (R u117 Z2538 117) 121),(R (R Z6945 u64 64) u80 80),(R u78 Z263 78)⟩,⟨(R Z885 u2 2),Z2908,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1310 u154 154),Z3823,(R Z1310 u154 154),(R Z1310 u154 154)⟩,⟨(R (R (R u32 Z1628 32) u64 64) u160 160),Z6058,(R (R (R u32 Z1628 32) u64 64) u160 160),(R (R (R u32 Z1628 32) u64 64) u160 160)⟩⟩,⟨⟨(R u68 Z366 68),(R u60 Z2677 60),(R (R Z7473 u64 64) u80 80),(R u68 Z366 68)⟩,⟨(R u4 Z986 4),(R u60 (R u57 Z2948 57) 60),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1399 32),(R (R Z5153 u42 42) u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6226,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩⟩,⟨⟨(R u79 Z525 79),(R u117 Z2744 117),(R Z7681 u64 64),(R u79 Z525 79)⟩,⟨(R u53 Z1032 53),Z3199,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1499 u77 77),(R (R Z5299 u23 23) u87 87),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u68 Z1860 68),Z6402,(R u68 Z1860 68),(R u68 Z1860 68)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z2079 u103 103),Z6634,(R u68 Z171 68)⟩,⟨(R (R (R u78 (R Z701 u77 77) 78) u80 80) u110 110),(R u117 Z2789 117),(R (R (R u78 (R Z701 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z701 u77 77) 78) u80 80) u110 110)⟩,⟨(R (R Z1229 u87 87) u96 96),Z3472,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z5777 u42 42) u106 106),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),Z2576,(R (R Z7081 u64 64) u80 80),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨(R Z913 u66 66),(R u57 Z2916 57),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1336,(R (R Z5057 u23 23) u87 87),Z1336,Z1336⟩,⟨(R u65 Z1689 65),Z6094,(R u65 Z1689 65),(R u65 Z1689 65)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z2714 u124 124),Z7520,(R u13 (R u1 Z392 1) 13)⟩,⟨(R u68 Z999 68),(R u121 Z2977 121),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R (R (R Z5198 u23 23) u42 42) u87 87) u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u4 Z1828 4),(R Z6306 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩⟩,⟨⟨(R u4 Z548 4),(R u117 Z2751 117),(R Z7722 u64 64),(R u4 Z548 4)⟩,⟨Z1088,(R Z3209 u110 110),Z1088,Z1088⟩,⟨(R u32 Z1504 32),(R (R Z5330 u42 42) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z1865,Z6474,Z1865,Z1865⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),(R u46 (R u45 Z2356 45) 46),Z6682,(R u13 (R u1 Z180 1) 13)⟩,⟨(R u111 (R u79 Z751 79) 111),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1234 u96 96),Z3613,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u32 Z1609 32),Z5962,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨(R u4 Z340 4),Z2607,(R Z7237 u64 64),(R u4 Z340 4)⟩,⟨(R Z967 u67 67),(R u121 Z2934 121),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1358,(R (R Z5069 u23 23) u87 87),Z1358,Z1358⟩,⟨Z1750,Z6122,Z1750,Z1750⟩⟩,⟨⟨(R u65 Z422 65),(R u53 Z2725 53),Z7586,(R u65 Z422 65)⟩,⟨(R u68 Z1008 68),(R (R (R u60 (R Z3073 u59 59) 60) u64 64) u188 188),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5218 u23 23) u87 87),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u4 Z1836 4),(R Z6326 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩⟩,⟨⟨(R u4 Z560 4),(R u53 Z2757 53),(R Z7807 u64 64),(R u4 Z560 4)⟩,⟨(R Z1102 u150 150),Z3353,(R Z1102 u150 150),(R Z1102 u150 150)⟩,⟨(R u78 Z1532 78),(R (R Z5380 u42 42) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z1939 46),Z6510,(R u46 Z1939 46),(R u46 Z1939 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z1976 u110 110),Z6550,(R u65 Z28 65)⟩,⟨(R u68 Z580 68),(R u117 Z2781 117),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1126,Z3382,Z1126,Z1126⟩,⟨(R u78 Z1543 78),(R (R Z5547 u42 42) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R (R Z249 u2 2) u14 14),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z6873 u64 64),(R (R Z249 u2 2) u14 14)⟩,⟨Z877,Z2905,Z877,Z877⟩,⟨(R u121 Z1268 121),Z3692,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u32 Z1618 32),Z6010,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨(R u4 Z352 4),Z2666,(R (R Z7443 u64 64) u80 80),(R u4 Z352 4)⟩,⟨(R u4 Z980 4),(R u121 Z2945 121),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1393,(R (R Z5105 u42 42) u106 106),Z1393,Z1393⟩,⟨Z1765,Z6186,Z1765,Z1765⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R u117 Z2740 117),(R Z7666 u64 64),(R (R Z490 u66 66) u106 106)⟩,⟨(R u68 Z1016 68),(R u121 (R u117 Z3149 117) 121),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1496 u77 77),(R (R (R (R Z5271 u23 23) u42 42) u87 87) u106 106),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u68 Z1853 68),Z6354,(R u68 Z1853 68),(R u68 Z1853 68)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u112 Z2070 112),Z6610,(R u68 Z168 68)⟩,⟨(R Z595 u80 80),(R u117 Z2786 117),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1205 u23 23),Z3469,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z1548 u96 96),(R (R Z5668 u42 42) u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨(R u78 Z268 78),(R u121 (R u117 Z2544 117) 121),Z6976,(R u78 Z268 78)⟩,⟨(R Z888 u2 2),Z2909,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1326,Z3854,Z1326,Z1326⟩,⟨(R (R (R u32 Z1629 32) u64 64) u160 160),Z6070,(R (R (R u32 Z1629 32) u64 64) u160 160),(R (R (R u32 Z1629 32) u64 64) u160 160)⟩⟩,⟨⟨(R u68 Z372 68),(R u60 Z2680 60),(R (R Z7478 u64 64) u80 80),(R u68 Z372 68)⟩,⟨(R u4 Z987 4),(R u60 (R u57 Z2950 57) 60),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1400 32),(R (R Z5155 u42 42) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6294 u80 80),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩⟩,⟨⟨(R u79 Z531 79),(R u117 Z2745 117),(R Z7696 u64 64),(R u79 Z531 79)⟩,⟨(R u53 Z1033 53),(R Z3205 u110 110),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1500,(R (R Z5308 u23 23) u87 87),Z1500,Z1500⟩,⟨(R u68 Z1862 68),Z6442,(R u68 Z1862 68),(R u68 Z1862 68)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R u43 Z2198 43),Z6646,(R u68 Z172 68)⟩,⟨(R (R (R u78 (R Z702 u77 77) 78) u80 80) u110 110),(R u117 Z2833 117),(R (R (R u78 (R Z702 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z702 u77 77) 78) u80 80) u110 110)⟩,⟨(R (R Z1230 u87 87) u96 96),Z3489,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z5779 u42 42) u106 106),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R (R (R Z330 u67 67) u87 87) u103 103),(R Z2582 u178 178),(R Z7117 u64 64),(R (R (R Z330 u67 67) u87 87) u103 103)⟩,⟨(R Z914 u66 66),(R u57 Z2927 57),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1338,(R (R Z5058 u23 23) u87 87),Z1338,Z1338⟩,⟨Z1712,(R Z6098 u64 64),Z1712,Z1712⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z2715,Z7567,(R u13 (R u1 Z398 1) 13)⟩,⟨(R u68 Z1002 68),(R u121 Z2979 121),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5204 u23 23) u87 87),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u4 Z1831 4),(R Z6314 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩⟩,⟨⟨(R u4 Z551 4),(R u53 Z2754 53),(R Z7740 u64 64),(R u4 Z551 4)⟩,⟨(R Z1097 u150 150),(R u112 Z3304 112),(R Z1097 u150 150),(R Z1097 u150 150)⟩,⟨Z1505,Z5334,Z1505,Z1505⟩,⟨(R u117 Z1907 117),(R Z6490 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R u46 (R (R Z2374 u14 14) u42 42) 46) u48 48),(R Z6686 u64 64),(R u1 Z181 1)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z2881 u55 55) u64 64) u184 184),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u57 Z1239 57),Z3633,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u32 Z1611 32),(R Z5970 u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩⟩,⟨⟨(R u4 Z341 4),Z2608,(R Z7247 u64 64),(R u4 Z341 4)⟩,⟨Z970,(R u121 Z2936 121),Z970,Z970⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z5071 u23 23) u87 87),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6142,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩⟩,⟨⟨(R Z436 u77 77),(R u53 Z2732 53),Z7641,(R Z436 u77 77)⟩,⟨(R u68 Z1010 68),(R (R (R u60 (R Z3074 u59 59) 60) u64 64) u188 188),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R (R Z5225 u23 23) u42 42) u87 87) u106 106),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u4 Z1837 4),(R Z6330 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩⟩,⟨⟨(R u4 Z561 4),(R u53 Z2758 53),(R Z7822 u64 64),(R u4 Z561 4)⟩,⟨Z1116,Z3355,Z1116,Z1116⟩,⟨Z1533,Z5404,Z1533,Z1533⟩,⟨(R u46 Z1942 46),Z6514,(R u46 Z1942 46),(R u46 Z1942 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u39 Z1984 39),Z6578,(R u65 Z30 65)⟩,⟨(R u68 Z586 68),(R u117 Z2782 117),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1127,Z3413,Z1127,Z1127⟩,⟨Z1544,(R (R Z5549 u42 42) u106 106),Z1544,Z1544⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),(R u57 (R u53 Z2512 53) 57),(R Z6934 u80 80),(R (R Z250 u2 2) u14 14)⟩,⟨Z879,Z2906,Z879,Z879⟩,⟨(R u121 Z1274 121),Z3746,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u32 Z1620 32),(R Z6042 u80 80),(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R u4 Z353 4),(R u60 Z2668 60),(R (R Z7452 u64 64) u80 80),(R u4 Z353 4)⟩,⟨(R u4 Z982 4),Z2946,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1394,(R (R Z5151 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u43 (R u39 Z1782 39) 43),Z6202,(R u43 (R u39 Z1782 39) 43),(R u43 (R u39 Z1782 39) 43)⟩⟩,⟨⟨Z493,(R u117 Z2741 117),(R Z7672 u64 64),Z493⟩,⟨Z1023,Z3158,Z1023,Z1023⟩,⟨(R Z1497 u77 77),(R (R (R (R Z5273 u23 23) u42 42) u87 87) u106 106),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u68 Z1857 68),Z6378,(R u68 Z1857 68),(R u68 Z1857 68)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u112 Z2073 112),(R Z6626 u64 64),(R u68 Z169 68)⟩,⟨(R u78 Z695 78),(R u117 Z2787 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1221,Z3470,Z1221,Z1221⟩,⟨Z1553,(R (R Z5774 u42 42) u106 106),Z1553,Z1553⟩⟩,⟨⟨(R u78 Z274 78),(R u121 (R u117 Z2550 117) 121),(R Z6981 u64 64),(R u78 Z274 78)⟩,⟨Z908,Z2910,Z908,Z908⟩,⟨Z1328,Z3866,Z1328,Z1328⟩,⟨(R (R (R u32 Z1630 32) u64 64) u160 160),Z6078,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R u32 Z1630 32) u64 64) u160 160)⟩⟩,⟨⟨(R u68 Z373 68),Z2705,Z7501,(R u68 Z373 68)⟩,⟨(R u4 Z989 4),(R u57 Z2951 57),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5193 u23 23) u87 87),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R u4 Z1822 4),(R Z6298 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R u117 Z2747 117),(R Z7704 u64 64),(R (R Z543 u67 67) u107 107)⟩,⟨(R u117 Z1058 117),(R Z3207 u110 110),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u32 Z1501 32),Z5313,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u68 Z1863 68),Z6454,(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z2242,Z6654,(R u68 Z173 68)⟩,⟨(R u111 (R u79 Z749 79) 111),Z2859,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R (R Z1232 u87 87) u96 96),Z3491,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u63 Z1566 63),(R (R Z5784 u42 42) u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z334,(R Z2585 u178 178),(R Z7127 u64 64),Z334⟩,⟨(R Z916 u66 66),(R (R (R (R u57 (R Z2929 u41 41) 57) u59 59) u61 61) u185 185),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1341,(R (R (R (R Z5063 u23 23) u42 42) u87 87) u106 106),Z1341,Z1341⟩,⟨(R (R Z1734 u2 2) u42 42),Z6102,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2716 u124 124),Z7576,(R u65 Z415 65)⟩,⟨(R u68 Z1004 68),(R u121 Z2981 121),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1423,(R (R (R (R Z5212 u23 23) u42 42) u87 87) u106 106),Z1423,Z1423⟩,⟨(R u4 Z1833 4),(R Z6318 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩⟩,⟨⟨(R u4 Z555 4),(R u53 Z2755 53),Z7797,(R u4 Z555 4)⟩,⟨(R Z1098 u150 150),(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z1098 u150 150),(R Z1098 u150 150)⟩,⟨(R u32 Z1511 32),(R (R Z5376 u42 42) u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z1924,Z6494,Z1924,Z1924⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),(R u112 (R u111 Z2485 111) 112),(R Z6710 u64 64),(R u13 (R u1 Z186 1) 13)⟩,⟨(R u1 Z814 1),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z1242 57),Z3641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u32 Z1612 32),Z5982,(R u32 Z1612 32),(R u32 Z1612 32)⟩⟩,⟨⟨(R u4 Z345 4),Z2611,(R Z7428 u80 80),(R u4 Z345 4)⟩,⟨(R u4 Z973 4),(R u121 Z2938 121),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1373,Z5073,Z1373,Z1373⟩,⟨(R (R Z1762 u66 66) u106 106),Z6150,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩⟩,⟨⟨Z440,(R (R (R (R u53 (R Z2736 u37 37) 53) u55 55) u61 61) u181 181),(R Z7642 u64 64),Z440⟩,⟨(R u68 Z1012 68),(R (R (R u60 (R Z3075 u59 59) 60) u64 64) u188 188),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5230 u23 23) u87 87),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u4 Z1838 4),(R Z6342 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩⟩,⟨⟨(R u4 Z563 4),(R u53 Z2761 53),(R Z7832 u64 64),(R u4 Z563 4)⟩,⟨Z1119,Z3357,Z1119,Z1119⟩,⟨(R u78 Z1534 78),(R (R Z5522 u42 42) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z1971 u110 110),(R Z6530 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z2030,Z6602,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u68 Z587 68),(R u117 Z2783 117),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1182,Z3420,Z1182,Z1182⟩,⟨(R u78 Z1545 78),(R (R Z5666 u42 42) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u78 Z262 78),(R u57 (R u53 Z2518 53) 57),(R Z6940 u80 80),(R u78 Z262 78)⟩,⟨Z882,Z2907,Z882,Z882⟩,⟨Z1288,Z3756,Z1288,Z1288⟩,⟨(R u32 Z1623 32),Z6054,(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩,⟨⟨(R u68 Z361 68),(R u60 Z2671 60),(R (R Z7460 u64 64) u80 80),(R u68 Z361 68)⟩,⟨(R u4 Z984 4),(R u60 (R u57 Z2947 57) 60),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1395 32),(R (R Z5152 u42 42) u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6214,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R u117 Z2742 117),(R Z7677 u64 64),(R (R Z514 u3 3) u15 15)⟩,⟨(R u53 Z1030 53),(R (R (R Z3180 u61 61) u64 64) u190 190),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1498 u77 77),(R (R (R (R Z5275 u23 23) u42 42) u87 87) u106 106),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u68 Z1859 68),Z6394,(R u68 Z1859 68),(R u68 Z1859 68)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u112 Z2076 112),Z6630,(R u68 Z170 68)⟩,⟨(R (R (R u78 (R Z700 u77 77) 78) u80 80) u110 110),(R u117 Z2788 117),(R (R (R u78 (R Z700 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z700 u77 77) 78) u80 80) u110 110)⟩,⟨Z1224,Z3471,Z1224,Z1224⟩,⟨(R u32 Z1554 32),(R (R Z5775 u42 42) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨(R Z277 u66 66),(R u121 (R u117 Z2551 117) 121),Z6982,(R Z277 u66 66)⟩,⟨(R Z911 u66 66),Z2911,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1331,Z3868,Z1331,Z1331⟩,⟨(R u1 Z1663 1),Z6082,(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2713 u124 124),Z7510,(R u1 Z389 1)⟩,⟨(R u4 Z990 4),(R u57 Z2953 57),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u60 Z1403 60),(R (R Z5196 u23 23) u87 87),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u4 Z1825 4),(R Z6302 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩⟩,⟨⟨Z546,(R u117 Z2748 117),(R Z7717 u64 64),Z546⟩,⟨(R u117 Z1069 117),(R Z3208 u110 110),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u32 Z1502 32),(R (R Z5317 u42 42) u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u68 Z1864 68),Z6458,(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R (R Z2292 u106 106) u107 107) u124 124),Z6666,(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u111 (R u79 Z750 79) 111),Z2878,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R (R Z1233 u87 87) u96 96),Z3550,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u79 Z1591 79),Z5954,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨(R u4 Z339 4),Z2602,(R Z7191 u80 80),(R u4 Z339 4)⟩,⟨(R (R Z966 u67 67) u87 87),(R u121 Z2932 121),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1347,(R (R Z5067 u23 23) u87 87),Z1347,Z1347⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z6110 u80 80),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩⟩,⟨⟨(R u65 Z421 65),(R Z2718 u124 124),(R Z7577 u64 64),(R u65 Z421 65)⟩,⟨(R u68 Z1006 68),(R u60 Z3072 60),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5216 u23 23) u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u4 Z1834 4),(R Z6322 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩⟩,⟨⟨(R u4 Z557 4),(R u53 Z2756 53),Z7801,(R u4 Z557 4)⟩,⟨(R Z1100 u150 150),Z3352,(R Z1100 u150 150),(R Z1100 u150 150)⟩,⟨(R u32 Z1515 32),(R (R Z5378 u42 42) u106 106),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 Z1935 46),Z6498,(R u46 Z1935 46),(R u46 Z1935 46)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R u112 (R u111 Z2486 111) 112),(R Z6828 u64 64),(R u65 Z202 65)⟩,⟨(R u65 Z840 65),Z2903,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z1248 57),Z3690,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u32 Z1614 32),Z6002,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨(R u4 Z347 4),Z2623,(R (R Z7433 u64 64) u80 80),(R u4 Z347 4)⟩,⟨(R u4 Z976 4),(R u121 Z2942 121),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1375,(R (R Z5078 u42 42) u106 106),Z1375,Z1375⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z6166 u64 64),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R u117 Z2737 117),(R Z7651 u64 64),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R u68 Z1013 68),(R (R (R u60 (R Z3077 u59 59) 60) u64 64) u188 188),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1469 u61 61) u157 157),(R (R (R (R Z5248 u23 23) u42 42) u87 87) u106 106),(R (R Z1469 u61 61) u157 157),(R (R Z1469 u61 61) u157 157)⟩,⟨(R u68 Z1848 68),(R (R Z6346 u64 64) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩⟩,⟨⟨(R u4 Z564 4),(R u53 Z2762 53),(R Z7842 u64 64),(R u4 Z564 4)⟩,⟨Z1124,Z3373,Z1124,Z1124⟩,⟨Z1535,Z5526,Z1535,Z1535⟩,⟨(R Z1972 u110 110),Z6534,(R Z1972 u110 110),(R Z1972 u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9792 ok9792)
