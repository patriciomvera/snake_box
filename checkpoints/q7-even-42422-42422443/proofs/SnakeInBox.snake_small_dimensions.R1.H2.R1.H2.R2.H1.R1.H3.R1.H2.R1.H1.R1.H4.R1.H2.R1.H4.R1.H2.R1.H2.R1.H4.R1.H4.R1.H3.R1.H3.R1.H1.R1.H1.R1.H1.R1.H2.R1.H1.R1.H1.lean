import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32240 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3408175) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 136353133035596) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865450695) (lf 5903633721598635327502) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9076870068535266394278) (lf 7305793455477668479024) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113811198713999) (lf 3457381) (lf 113811198713999) (lf 113811198713999)) (node (lf 8707709976289488486540) (lf 1022407284896333838) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 5903633724897170210836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 8560262142076933308496) (lf 15906676941) (lf 15906676941))) (node (node (lf 117657945956498) (lf 1425454) (lf 117657945956498) (lf 117657945956498)) (node (lf 103916265447589) (lf 1022424878290599968) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 7969840199041750106134) (lf 52232775721031) (lf 52232775721031)) (lf 16712114357)) (node (node (lf 88521357615255) (lf 7600977379558972555294) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135011022429913260) (lf 1022425980218163268) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8389369933) (lf 7010609512704666730528) (lf 8389369933) (lf 8389369933)) (lf 17114718399))) (node (node (node (lf 598041) (lf 3473723) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 139653278580836) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 8117261024846317568014) (lf 14564270279) (lf 14564270279)) (node (lf 108807751456828358694338600) (lf 1044931877553291312) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957261) (lf 3482023) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 1022418280415428628) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858267791) (lf 6789194534027151147028) (lf 114912858267791) (lf 114912858267791)) (lf 7449731119)) (node (node (lf 12416393367) (lf 119859250413626) (lf 12416393367) (lf 12416393367)) (node (lf 4228177943) (lf 1022435873675477028) (lf 4228177943) (lf 4228177943)) (node (lf 1108004270019068054) (lf 7010483408616565243930) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17114783975)) (node (node (lf 1318945) (lf 113261241024556) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 124808529166416) (lf 105015911243935) (lf 105015911243935)) (node (lf 6375989279) (lf 7969930276531855818784) (lf 6375989279) (lf 6375989279)) (lf 3178761))) (node (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 12550791339) (lf 9371927891819419615318) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 6936723447322287325198) (lf 14698520779) (lf 14698520779)) (node (lf 909355) (lf 7969885255928744820796) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 1022421579084578838) (lf 1450033) (lf 1450033)) (node (lf 114912858317001) (lf 5903651740395191353366) (lf 114912858317001) (lf 114912858317001)) (lf 974947)) (node (node (lf 102815008776331) (lf 138552156323916) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064422427) (lf 1022420481317765168) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006220952) (lf 990876586725834778) (lf 136354006220952) (lf 136354006220952)) (lf 16711884985)) (node (node (lf 12013887651) (lf 119858445107246) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 693631314737446924) (lf 14161600707) (lf 14161600707)) (node (lf 6241853473) (lf 846766896207855652) (lf 6241853473) (lf 6241853473)) (lf 3178773))) (node (node (node (lf 112711552835723) (lf 3490135) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915460059301) (lf 1022408384273760268) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 8117414147233648443406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 972881979425620030) (lf 2056395) (lf 2056395))) (node (node (lf 1243022086067363858) (lf 102265185058846) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 483379) (lf 1130507970409906202) (lf 483379) (lf 483379)) (node (lf 14698569923) (lf 7969714098252183502870) (lf 14698569923) (lf 14698569923)) (lf 2056371)) (node (node (lf 18144022421519) (lf 138553766936676) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 124806918553656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 6936768493214165762080) (lf 120410684874907) (lf 120410684874907)) (lf 114852565098911132447113276)) (node (node (lf 810742502202319010) (lf 9150611980239078457396) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 56629748359235) (lf 7231979437793722482700) (lf 56629748359235) (lf 56629748359235)) (node (lf 64328208785445) (lf 855775194974240806) (lf 64328208785445) (lf 64328208785445)) (lf 3211553)))) (node (node (node (node (lf 548899) (lf 3244337) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 126457662455886) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 6936651389728249266190) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 8560172052492199690288) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908618) (lf 3424615) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189349391) (lf 1022424877082640398) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 675621314274443284) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 990910671586295896) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910037) (lf 119858445107246) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025301) (lf 1022438072430329888) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 8117423158830949711894) (lf 52232641372183) (lf 52232641372183)) (lf 8523817079)) (node (node (lf 105014166282391) (lf 8486430102297896402974) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150149804) (lf 124807723860036) (lf 138551150149804) (lf 138551150149804)) (node (lf 16913244378) (lf 846764697184600096) (lf 16913244378) (lf 16913244378)) (lf 17047716088))) (node (node (node (lf 1384593) (lf 3244349) (lf 1384593) (lf 1384593)) (node (lf 8560118009301034123428) (lf 8412643151291691417676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012101) (lf 6125039686479826386958) (lf 15638012101) (lf 15638012101)) (node (lf 1117020816129425576) (lf 7674737348549831868472) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9731956877) (lf 3473779) (lf 9731956877) (lf 9731956877)) (node (lf 96218744414351) (lf 1022425976996937748) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416656582) (lf 8117360107336654782484) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17114718415)) (node (node (lf 14563877013) (lf 1753174) (lf 14563877013) (lf 14563877013)) (node (lf 8120639541) (lf 1022413883576811558) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 720660609083113498) (lf 1777753) (lf 1777753)) (lf 66527500640313)) (node (node (lf 88521290481808) (lf 126455380754476) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015844126878) (lf 124809066037336) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364451407) (lf 8117540257918819696672) (lf 69825364451407) (lf 69825364451407)) (lf 3293449))) (node (node (node (lf 10403045515) (lf 3375437) (lf 10403045515) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 8486529214475047567450) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 747675609777618958) (lf 13893197963) (lf 13893197963)) (node (lf 109412288176133264657432618) (lf 8117540273311982485564) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (node (lf 3288702993) (lf 1022435872735952918) (lf 3288702993) (lf 3288702993)) (node (lf 941365585509941392) (lf 7231817313704694988822) (lf 941365585509941392) (lf 941365585509941392)) (lf 811059)) (node (node (lf 120409073868939) (lf 139651802185806) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550600218) (lf 1022435874480783408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 6936714450018637217824) (lf 1794139) (lf 1794139)) (lf 1040507)) (node (node (lf 55528894341157) (lf 138550143057966) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778593349) (lf 8117288045344570212364) (lf 6778593349) (lf 6778593349)) (node (lf 1585318752055656480) (lf 6789194543922755797030) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3293461))) (node (node (node (lf 112161729912970) (lf 3473755) (lf 112161729912970) (lf 112161729912970)) (node (lf 97318390243469) (lf 1022421578413490188) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 8117423154432903200782) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 7674737355146901635140) (lf 1941613) (lf 1941613))) (node (node (lf 98966248267922) (lf 117658348077086) (lf 98966248267922) (lf 98966248267922)) (node (lf 12550824099) (lf 1022435873004388378) (lf 12550824099) (lf 12550824099)) (node (lf 6241853509) (lf 7010501420816051503126) (lf 6241853509) (lf 6241853509)) (lf 9224480056518695862450)) (node (node (lf 52229017165839) (lf 95668115193886) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 1022431477239513148) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 7674638256163890004000) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 16980484285)) (node (node (lf 1026919682631073957) (lf 117660227125306) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027736546106405347394) (lf 7969885229540465754124) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9003074085041039229124) (lf 972868785286086694) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3178809) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 126458199326806) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 7969669057857863204878) (lf 5973286981) (lf 5973286981)) (node (lf 8121032807) (lf 7969930285327948841008) (lf 8121032807) (lf 8121032807))) (node (node (lf 927837191354310794) (lf 3391851) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34637770711055) (lf 1022438071222370318) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 6936696429023057936404) (lf 52232238784527) (lf 52232238784527)) (lf 1040495)) (node (node (lf 2214797333) (lf 112162266251316) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 1022408385884373028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 8117504223624242528278) (lf 119311441748119) (lf 119311441748119)) (lf 8523800679)) (node (node (lf 105014032031887) (lf 9298140884738121613342) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 1022438074980466758) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 855771896439357472) (lf 6376087639) (lf 6376087639)) (lf 3162371))) (node (node (node (lf 1646761) (lf 3547567) (lf 1646761) (lf 1646761)) (node (lf 3959808043) (lf 9371909871923351961676) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 7010483402019495477262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020815994978472) (lf 936849883871707192) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10805715085) (lf 3408249) (lf 10805715085) (lf 10805715085)) (node (lf 131403384938639) (lf 124804502634516) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416623758) (lf 8560117993903508357140) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 7449944145)) (node (node (lf 1269787) (lf 2031736) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 1022424878693253158) (lf 101716906541208) (lf 101716906541208)) (node (lf 8120901719) (lf 828747000140202010) (lf 8120901719) (lf 8120901719)) (lf 16712130793)) (node (node (lf 10805772432) (lf 9298077842039919706156) (lf 10805772432) (lf 10805772432)) (node (lf 139650795946142) (lf 1044959922884509788) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364353055) (lf 1044923081460269088) (lf 69825364353055) (lf 69825364353055)) (lf 3244301))) (node (node (node (lf 13624369291) (lf 3440975) (lf 13624369291) (lf 13624369291)) (node (lf 26941055082509) (lf 124807724097604) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8117360104038119899150) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 7674728344649111994430) (lf 1941707) (lf 1941707))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 1022405086678351898) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 8559982887014198624278) (lf 1728595) (lf 1728595)) (lf 2007267)) (node (node (lf 981886983952621706) (lf 138552827412566) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105016045559979) (lf 1022420481854636088) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 6494001599448057430048) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2089211)) (node (node (lf 10773348927599370633253) (lf 102266661453876) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 125907840311491) (lf 7231916387398939181068) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 8560081975002093977638) (lf 827491) (lf 827491)) (lf 3277079))) (node (node (node (lf 43433863553039) (lf 3375457) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577741) (lf 1022435872064864268) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 882783598598979598) (lf 130306155323589) (lf 130306155323589)) (node (lf 892973) (lf 8117504248913009967172) (lf 892973) (lf 892973))) (node (node (lf 5838675991) (lf 136350046027806) (lf 5838675991) (lf 5838675991)) (node (lf 31339638579221) (lf 1044959918455324698) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241689621) (lf 7010555464011580047382) (lf 6241689621) (lf 6241689621)) (lf 8121131061)) (node (node (lf 52228882915351) (lf 102265185058846) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570810925) (lf 1022424880303865918) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241869901) (lf 8560081971703559094304) (lf 6241869901) (lf 6241869901)) (lf 69826975096895)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 990868890144440332) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 828759094768107568) (lf 1892455) (lf 1892455)) (lf 3326245)))) (node (node (node (node (lf 106663500726410) (lf 3309881) (lf 106663500726410) (lf 106663500726410)) (node (lf 12416524455) (lf 139652607492186) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 5903651735997144842254) (lf 7047159881) (lf 7047159881)) (node (lf 7047258185) (lf 8117540266714912718896) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473615) (lf 3375473) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155307) (lf 1022405086275698708) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465358) (lf 8117288049742616723476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7449927759)) (node (node (lf 5972959257) (lf 126455917625396) (lf 5972959257) (lf 5972959257)) (node (lf 4228325415) (lf 1022421580024102948) (lf 4228325415) (lf 4228325415)) (node (lf 118211661586583) (lf 8560280124589605617686) (lf 118211661586583) (lf 118211661586583)) (lf 974935)) (node (node (lf 855771900802187414) (lf 98967589650476) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228243487) (lf 990906273875329104) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 882793494203629600) (lf 6376054863) (lf 6376054863)) (lf 3416479))) (node (node (node (lf 1812045835) (lf 3342661) (lf 1812045835) (lf 1812045835)) (node (lf 11611234467) (lf 8412679181188222074958) (lf 11611234467) (lf 11611234467)) (node (lf 6107553867) (lf 8117288046444081840142) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1044936275599802424) (lf 892971) (lf 892971))) (node (node (lf 14027071633) (lf 3506553) (lf 14027071633) (lf 14027071633)) (node (lf 8781442908838841073806) (lf 1022407285433204758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465229) (lf 8117504222524730900500) (lf 5436465229) (lf 5436465229)) (lf 1657385143260479536)) (node (node (lf 10404369013426501148690) (lf 119860458373196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1116994424494424216) (lf 1022438072832983078) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043081) (lf 7674701303260138422298) (lf 136903762043081) (lf 136903762043081)) (lf 16712114393)) (node (node (lf 11476967587) (lf 102266258800686) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 7010402336126691033100) (lf 13356277955) (lf 13356277955)) (node (lf 6376071249) (lf 792723700679311396) (lf 6376071249) (lf 6376071249)) (lf 3211535))) (node (node (node (lf 1207006482650996746) (lf 3424597) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 90673421184014633310388236) (lf 1022399588180606988) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458639373) (lf 7674674275065304383502) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 8117504245614475083838) (lf 1958091) (lf 1958091))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 97318323159184) (lf 1022413882771505178) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107619411) (lf 6936696430122569564182) (lf 6107619411) (lf 6107619411)) (lf 2023635)) (node (node (lf 18144022454295) (lf 138553095848026) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911276699) (lf 1022431476971077688) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 8117315077937450762272) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14020088513050675347548)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (node (lf 125357748953282) (lf 792710506539778060) (lf 125357748953282) (lf 125357748953282)) (node (lf 1892579) (lf 7674692302657953431590) (lf 1892579) (lf 1892579)) (lf 3195163))) (node (node (node (lf 9961593105863934074890) (lf 3514795) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 130304812884109) (lf 1022398488803180558) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 972855591146553358) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 990899676470018116) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171548823) (lf 1409068) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 1022418281220735008) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063285182484) (lf 7674674279463350894614) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 958565)) (node (node (lf 34636696838159) (lf 119857371365406) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100906021045) (lf 1022438074443595838) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 7969822190140798730272) (lf 68725718605901) (lf 68725718605901)) (lf 14093884496544902398014)) (node (node (lf 126455112851618) (lf 113263388508236) (lf 126455112851618) (lf 126455112851618)) (node (lf 127008023109831) (lf 7010429358823966933006) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 846773493277622320) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162411))))) (node (node (node (node (node (lf 286731) (lf 3440943) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 138552156323916) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865442498) (lf 6124994650483552600078) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8781695141208057757862) (lf 7674728336952530599984) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113810124955787) (lf 3506533) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709974640019669132) (lf 1022408384407977998) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 6789077440436839301140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 990906273539784784) (lf 15906676909) (lf 15906676909))) (node (node (lf 117658348617879) (lf 112161863598126) (lf 117658348617879) (lf 117658348617879)) (node (lf 103916265447573) (lf 1022425977802244128) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 8117414151631694954518) (lf 52232775720983) (lf 52232775720983)) (lf 16980549861)) (node (node (lf 88521357615247) (lf 8043699237328807100446) (lf 88521357615247) (lf 88521357615247)) (node (lf 138551150198964) (lf 1022431477776384068) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103053766861) (lf 7674692299359418548256) (lf 139103053766861) (lf 139103053766861)) (lf 1148555360443678910))) (node (node (node (lf 598057) (lf 3506491) (lf 598057) (lf 598057)) (node (lf 12416589993) (lf 136354877866086) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 693632414249074702) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 7674692312553558081592) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 3359091) (lf 3288604689) (lf 3288604689)) (node (lf 131404458762415) (lf 1022420479438716948) (lf 131404458762415) (lf 131404458762415)) (node (lf 131405666967695) (lf 6936768486617095995412) (lf 131405666967695) (lf 131405666967695)) (lf 17114718439)) (node (node (lf 14563877015) (lf 139650460008506) (lf 14563877015) (lf 14563877015)) (node (lf 11437512784544570687526) (lf 1022438072698765348) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 9076770979996205891734) (lf 7231844337501482516506) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783959)) (node (node (lf 2214846481) (lf 117659287601196) (lf 2214846481) (lf 2214846481)) (node (lf 140200551866543) (lf 1044959922079203408) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523603999) (lf 8117504229121800667168) (lf 8523603999) (lf 8523603999)) (lf 3211529))) (node (node (node (lf 10403029131) (lf 3293511) (lf 10403029131) (lf 10403029131)) (node (lf 11745452171) (lf 8486529212276024311894) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 7010510423617259749390) (lf 13758980235) (lf 13758980235)) (node (lf 811083) (lf 891816086621175868) (lf 811083) (lf 811083))) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 3288719405) (lf 1022424877619511318) (lf 3288719405) (lf 3288719405)) (node (lf 114912858316945) (lf 6493947550754970746902) (lf 114912858316945) (lf 114912858316945)) (lf 974931)) (node (node (lf 120407194820747) (lf 119860592590926) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576115739) (lf 1022424879364341808) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117012018962432152) (lf 8560280126788628873242) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136904835801273)) (node (node (lf 8338730055520019054755) (lf 125356003328046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 6493974566855176880140) (lf 14161633475) (lf 14161633475)) (node (lf 6241787937) (lf 7674701308757696561188) (lf 6241787937) (lf 6241787937)) (lf 3195157))) (node (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 1022413881831981068) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 846754801579950094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056363) (lf 990896377935134782) (lf 2056363) (lf 2056363))) (node (node (lf 99516071190675) (lf 1294366) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 1022424877887946778) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 8117288050842128351254) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 34636831121431) (lf 136354877866086) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150619963546) (lf 1044959920468590648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820241098) (lf 7010555469509138186272) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 16980549853)) (node (node (lf 1026915284316102818) (lf 9150620987438333214772) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 47834058006599) (lf 7674701295563557027852) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 7674737338654227218470) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244321)))) (node (node (node (node (lf 1161964990027153418) (lf 3260721) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 3825541157) (lf 136353267253326) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 7010438366023221690382) (lf 5973286983) (lf 5973286983)) (node (lf 7047274597) (lf 8117459201921619902512) (lf 7047274597) (lf 7047274597))) (node (node (lf 927828394321764490) (lf 3457383) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34637904994343) (lf 1022425976594284558) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 6051252713483388846100) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 1044953867785846872) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214797335) (lf 126455514972206) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 124805307940896) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 855766398881218582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147495)) (node (node (lf 105014166282383) (lf 9298086841542593069086) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 1044959921273897028) (lf 1564735) (lf 1564735)) (node (lf 138553297944780) (lf 7674701306558673305632) (lf 138553297944780) (lf 138553297944780)) (lf 2081020))) (node (node (node (lf 1646737) (lf 3277117) (lf 1646737) (lf 1646737)) (node (lf 1400875) (lf 9371873843126332932172) (lf 1400875) (lf 1400875)) (node (lf 14564335817) (lf 6493974567954688507918) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 891813887597920312) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715087) (lf 3539315) (lf 10805715087) (lf 10805715087)) (node (lf 105015105904783) (lf 1022431474555158548) (lf 105015105904783) (lf 105015105904783)) (node (lf 936862535504150670) (lf 792714904586289172) (lf 936862535504150670) (lf 936862535504150670)) (lf 17114718383)) (node (node (lf 12416458905) (lf 1785946) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1022418281623388198) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 729175) (lf 8560009910810986151962) (lf 729175) (lf 729175)) (lf 13872496543863466164312)) (node (node (lf 10805821592) (lf 136350985551916) (lf 10805821592) (lf 10805821592)) (node (lf 139650796044462) (lf 1044959922616074328) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232909873183) (lf 972865486751203360) (lf 52232909873183) (lf 52232909873183)) (lf 3326217))) (node (node (node (lf 11476787339) (lf 3440973) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 9298194960918998990938) (lf 1417261) (lf 1417261)) (node (lf 14698504387) (lf 6936768483318561112078) (lf 14698504387) (lf 14698504387)) (node (lf 1958125) (lf 972880879913992252) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 1022438071759241238) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791199888) (lf 7674539171474529533974) (lf 114912791199888) (lf 114912791199888)) (lf 679987)) (node (node (lf 837756402512576650) (lf 119861129461846) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94905178115550791936065562) (lf 1022438073504071728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52233044189211) (lf 7010501426313609642016) (lf 52233044189211) (lf 52233044189211)) (lf 1007707)) (node (node (lf 10773132750418941878306) (lf 139649654702126) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 6778626117) (lf 720652912501719052) (lf 6778626117) (lf 6778626117)) (node (lf 1585318752055590944) (lf 6936768496512700645414) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3162391))) (node (node (node (lf 112161729937549) (lf 3490139) (lf 112161729937549) (lf 112161729937549)) (node (lf 130304007577765) (lf 1022424876948422668) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 855762000834707470) (lf 112713566560397) (lf 112713566560397)) (node (lf 893029) (lf 891820484667686980) (lf 893029) (lf 893029))) (node (node (lf 12080816274) (lf 119857371365406) (lf 12080816274) (lf 12080816274)) (node (lf 12550824083) (lf 1022438072027676698) (lf 12550824083) (lf 12550824083)) (node (lf 6241853461) (lf 7010510428015306260502) (lf 6241853461) (lf 6241853461)) (lf 8389599349)) (node (node (lf 52231030448159) (lf 7600842271570151194654) (lf 52231030448159) (lf 52231030448159)) (node (lf 33539064504365) (lf 1022435875286089788) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020317460381850) (lf 7969786161343779700768) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 16980353213)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 8117504218126684389388) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041039229092) (lf 8560280133385698639910) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 136353804124246) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 8117243010447808053262) (lf 7047028805) (lf 7047028805)) (node (lf 7047274569) (lf 8117504237917893689392) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187857) (lf 3457387) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 124804099981326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 43435743043599) (lf 7010483405318030360596) (lf 43435743043599) (lf 43435743043599)) (lf 909391)) (node (node (lf 3825410069) (lf 117659824472116) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 1022413883442593828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 936831192174034966) (lf 135804250415303) (lf 135804250415303)) (lf 8523800663)) (node (node (lf 105014031999119) (lf 8486529181489698734110) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 124807858077766) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376087631) (lf 8560145022098342395936) (lf 6376087631) (lf 6376087631)) (lf 3195139))) (node (node (node (lf 109962438312080) (lf 3359043) (lf 109962438312080) (lf 109962438312080)) (node (lf 3959775243) (lf 9298140910026889052236) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 7231844330904412749838) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 972878680890736696) (lf 909421) (lf 909421))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 131404458745999) (lf 1044959918052671508) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 7674701299961603538964) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7315726417)) (node (node (lf 50031738740763) (lf 2064508) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858458792) (lf 1022425978204897318) (lf 136351858458792) (lf 136351858458792)) (node (lf 5973401625) (lf 7010609509406131847194) (lf 5973401625) (lf 5973401625)) (lf 16712130777)) (node (node (lf 1335331) (lf 9150620983040286703660) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 127558583386206) (lf 4765294659) (lf 4765294659)) (node (lf 6376104025) (lf 8560036937906308562980) (lf 6376104025) (lf 6376104025)) (lf 3260685))) (node (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 127558583541864) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 792711606051405838) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941675) (lf 7674737351848366751806) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 97318457409704) (lf 1130491477735243802) (lf 97318457409704) (lf 97318457409704)) (node (lf 712787) (lf 6125039690877872898070) (lf 712787) (lf 712787)) (lf 2007251)) (node (node (lf 981886983751221386) (lf 139652339056726) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 1022421581366280248) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 6789149504627947126816) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056411)) (node (node (lf 99517145063587) (lf 112162266251316) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840344261) (lf 7305703363693911605260) (lf 125907840344261) (lf 125907840344261)) (node (lf 843875) (lf 7674674288259443916838) (lf 843875) (lf 843875)) (lf 3293463))) (node (node (node (lf 43433863667727) (lf 3408225) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 1022438071088152588) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 8117459183229922230286) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 936856480941473860) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838725143) (lf 138549069316126) (lf 5838725143) (lf 5838725143)) (node (lf 33538930286629) (lf 1022407286104293408) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262711205956) (lf 8117360108436166410262) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 8389566565)) (node (node (lf 34636696870927) (lf 112160789856286) (lf 34636696870927) (lf 34636696870927)) (node (lf 1423171021246464044) (lf 1022425979815510078) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8389369947) (lf 6936804522011184791584) (lf 8389369947) (lf 8389369947)) (lf 69826438225983)) (node (node (lf 127005338427555) (lf 138550948364346) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 5534689832924518449166) (lf 118211393151171) (lf 118211393151171)) (node (lf 65427989127207) (lf 8560118009296671146032) (lf 65427989127207) (lf 65427989127207)) (lf 3162407)))) (node (node (node (node (lf 204817) (lf 3359035) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 126459138850916) (lf 15637749927) (lf 15637749927)) (node (lf 99135754527527676485877828) (lf 6493947546356924235790) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258153) (lf 972874282844225584) (lf 7047258153) (lf 7047258153))) (node (node (lf 5435957263) (lf 3408241) (lf 5435957263) (lf 5435957263)) (node (lf 97318524510351) (lf 1022407285298987028) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912858300615) (lf 720657310548230164) (lf 114912858300615) (lf 114912858300615)) (lf 7449927727)) (node (node (lf 5973155865) (lf 136351522422836) (lf 5973155865) (lf 5973155865)) (node (lf 4228325399) (lf 1022424878559035428) (lf 4228325399) (lf 4228325399)) (node (lf 135804116066455) (lf 1044917583902130198) (lf 135804116066455) (lf 135804116066455)) (lf 17114800375)) (node (node (lf 855771900802187406) (lf 7527082324569524437036) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8523341871) (lf 1022438075651555408) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 8560172043696106668064) (lf 8523604055) (lf 8523604055)) (lf 3482023))) (node (node (node (lf 1812062219) (lf 3162439) (lf 1812062219) (lf 1812062219)) (node (lf 12550774955) (lf 8486466157483194499150) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 720654012013346830) (lf 6107521091) (lf 6107521091)) (node (lf 909411) (lf 7674701321951836094524) (lf 909411) (lf 909411))) (node (node (lf 14027202705) (lf 3187075) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651726) (lf 1022408384944848918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 663631) (lf 936830092662407188) (lf 663631) (lf 663631)) (lf 1657385143260282928)) (node (node (lf 10404369013426501148682) (lf 125358016593996) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1531963) (lf 124805710594086) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 855768597904474138) (lf 136903762043033) (lf 136903762043033)) (lf 16712114361)) (node (node (lf 12013838499) (lf 112161863598126) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 6493920523659648335884) (lf 13624713411) (lf 13624713411)) (node (lf 6376071201) (lf 8560081973902582349860) (lf 6376071201) (lf 6376071201)) (lf 3244303))) (node (node (node (lf 9887797121270329483274) (lf 3490133) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318390292645) (lf 1022401787203895308) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 8117396132835138928654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 936853182406590526) (lf 1958059) (lf 1958059))) (node (node (lf 14161240211) (lf 94568603549726) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1022418280818081818) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 7010483406417541988374) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 18144022454287) (lf 139652607492186) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015911211163) (lf 972878681226281016) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 747685505382268960) (lf 121510733439179) (lf 121510733439179)) (lf 14020088513050675347516)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017388738) (lf 8560081960708442816524) (lf 125358017388738) (lf 125358017388738)) (node (lf 1859779) (lf 7674701309857208188966) (lf 1859779) (lf 1859779)) (lf 3244315))) (node (node (node (lf 9961593105864873607183) (lf 3375461) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 6936768500368374268044) (lf 1022399588314824718) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 990869989656068110) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 8117504250012521594950) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171532435) (lf 112161729380396) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447603) (lf 1022420480244023328) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308438262308438036) (lf 8117396137233185439766) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 958517)) (node (node (lf 52228882882575) (lf 125354929586206) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 124807321206846) (lf 139100906021037) (lf 139100906021037)) (node (lf 761933) (lf 8117396142730743578656) (lf 761933) (lf 761933)) (lf 14093884496544365527102)) (node (node (lf 126455515512999) (lf 117661435084876) (lf 126455515512999) (lf 126455515512999)) (node (lf 963883583378350274) (lf 8117234003248553295886) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 108203214782563297027211302) (lf 7969849220534656024624) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))))) (node (node (node (node (node (lf 548875) (lf 3457327) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 117661569302606) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 6493929531958414721038) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 8117450194722365145136) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113811198697611) (lf 3359079) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707709976289488437388) (lf 1022413881966198798) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 7010438369321756573716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 8560280156475442823248) (lf 16980484301) (lf 16980484301))) (node (node (lf 117658348609682) (lf 113261375242286) (lf 117658348609682) (lf 117658348609682)) (node (lf 101716973625493) (lf 1022431475360464928) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 846759199626461206) (lf 48934106488855) (lf 48934106488855)) (lf 16980549813)) (node (node (lf 105014166282395) (lf 9371864810638310735902) (lf 105014166282395) (lf 105014166282395)) (node (lf 138551150198956) (lf 1022435875822960708) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553297944780) (lf 7969840204539308245024) (lf 138553297944780) (lf 138553297944780)) (lf 17114833145))) (node (node (node (lf 1188989886728962064) (lf 3522875) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 15637815465) (lf 138553901154406) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 8559982882616152113166) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 7674701319752812838968) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 3391859) (lf 5436088337) (lf 5436088337)) (node (lf 131403519221903) (lf 1022421578950361108) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 7010555462912068419604) (lf 113813078204559) (lf 113813078204559)) (lf 16040911055)) (node (node (lf 10805780629) (lf 1671244) (lf 10805780629) (lf 10805780629)) (node (lf 11437512784544167936022) (lf 124805576376356) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1108004270018969750) (lf 7674566195271317061658) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16577781975)) (node (node (lf 1297054836638023696) (lf 119858310889516) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551866527) (lf 990910671921840216) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938767) (lf 936836689732173856) (lf 52232909938767) (lf 52232909938767)) (lf 3227913))) (node (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 12550758563) (lf 9150611998930776129622) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 7674593210272011567118) (lf 13893198019) (lf 13893198019)) (node (lf 811051) (lf 7969930291925018607676) (lf 811051) (lf 811051))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 3288719377) (lf 1022425977131155478) (lf 3288719377) (lf 3288719377)) (node (lf 114912791199944) (lf 6936669408524805292054) (lf 114912791199944) (lf 114912791199944)) (lf 974899)) (node (node (lf 120409073901723) (lf 125358150811726) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550665770) (lf 1022425978875985968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 1044919782925385754) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 9187586568371679461560)) (node (node (lf 1351717) (lf 126455514972206) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 7231844329804901122060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 5973352481) (lf 8117504231320823922724) (lf 5973352481) (lf 5973352481)) (lf 3227925))) (node (node (node (lf 94567664820362) (lf 3391835) (lf 94567664820362) (lf 94567664820362)) (node (lf 103915460059277) (lf 1022418279878557708) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 7305766415188206534670) (lf 114912724082885) (lf 114912724082885)) (node (lf 1663147) (lf 8560280146579838173246) (lf 1663147) (lf 1663147))) (node (node (lf 98966248267922) (lf 112160789856286) (lf 98966248267922) (lf 98966248267922)) (node (lf 12148170915) (lf 1022425977399590938) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 720658410059857942) (lf 981902380672499858) (lf 981902380672499858)) (lf 1859763)) (node (node (lf 52229017165847) (lf 139654620758136) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224218816401005428890) (lf 1022424880169648188) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020867820241050) (lf 7231916398394055458848) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 16980549821)) (node (node (lf 1026919682362613922) (lf 112162668904506) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 56630687948871) (lf 855760901323079692) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076773038304280612) (lf 8117504232420335550502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277089)))) (node (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 138552290541646) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 7231799294908138962958) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 891809489551409200) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837190414786698) (lf 3211625) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 26941189316623) (lf 1022431474152505358) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 6493974571253223391252) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1044956066809102428) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 138550143057966) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 137999447474208) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 7674728322658879438870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147479)) (node (node (lf 87421577519247) (lf 8043744273325080887326) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341807) (lf 1022431477910601798) (lf 4228341807) (lf 4228341807)) (node (lf 138553297944780) (lf 7969849211738563002400) (lf 138553297944780) (lf 138553297944780)) (lf 2081016))) (node (node (node (lf 1384601) (lf 3309885) (lf 1384601) (lf 1384601)) (node (lf 3154485291) (lf 8412679180088710447180) (lf 3154485291) (lf 3154485291)) (node (lf 15638077641) (lf 6789122473134578204686) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 7969930289725995352120) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456911) (lf 3252619) (lf 11879456911) (lf 11879456911)) (node (lf 105015105872015) (lf 1022435872601735188) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 7674674278363839266836) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16040714415)) (node (node (lf 14563942553) (lf 1867876) (lf 14563942553) (lf 14563942553)) (node (lf 136901614280873) (lf 1022420480646676518) (lf 136901614280873) (lf 136901614280873)) (node (lf 8120901719) (lf 8117360110635189665818) (lf 8120901719) (lf 8120901719)) (lf 13872496543863466164280)) (node (node (lf 10805821584) (lf 138550008840236) (lf 10805821584) (lf 10805821584)) (node (lf 139650796044446) (lf 120952923603036) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451359) (lf 990879885260718112) (lf 69825364451359) (lf 69825364451359)) (lf 3178765))) (node (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131661) (lf 9150621013826612281444) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698504331) (lf 7010555459613533536270) (lf 14698504331) (lf 14698504331)) (node (lf 1941731) (lf 8560262131081817030716) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 124804636852246) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912791167120) (lf 8117261029244364079126) (lf 114912791167120) (lf 114912791167120)) (lf 111830139851395718072385586)) (node (node (lf 981871590588432522) (lf 125358687682646) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 94905178124557991190806554) (lf 124806381682736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398278171) (lf 8117306070738196004896) (lf 51133398278171) (lf 51133398278171)) (lf 1007675)) (node (node (lf 10773348923201055662114) (lf 7600977388355065577518) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 11953940561512800755778) (lf 8560009903114404757516) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585318751787155488) (lf 8117360117232259432486) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3211543))) (node (node (node (lf 1171471) (lf 3539291) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 1022425976460066828) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 7305793436785970806798) (lf 121509793849485) (lf 121509793849485)) (node (lf 1024109) (lf 8560181070686570725444) (lf 1024109) (lf 1024109))) (node (node (lf 12080840853) (lf 125354929586206) (lf 12080840853) (lf 12080840853)) (node (lf 837768498751226002) (lf 124804905287706) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7852466245) (lf 7674593214670058078230) (lf 7852466245) (lf 7852466245)) (lf 8121131109)) (node (node (lf 17044242358287) (lf 98966650126366) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 124807186989116) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 8117360113933724549152) (lf 1810525) (lf 1810525)) (lf 9335178535360133824700)) (node (node (lf 6912598055) (lf 125356808634426) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504854519879) (lf 936825694615896076) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9003056068993060733092) (lf 6936804530807277813808) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260709)))) (node (node (node (node (lf 1597587) (lf 3227961) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 139652339056726) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 675618015739559950) (lf 5973352521) (lf 5973352521)) (node (lf 7047274537) (lf 936845485825196080) (lf 7047274537) (lf 7047274537))) (node (node (lf 1140973581) (lf 3506539) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 1044959917650018318) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104501263) (lf 7674566191972782178324) (lf 52232104501263) (lf 52232104501263)) (lf 909359)) (node (node (lf 5972893717) (lf 119858847760436) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 1022418281489170468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 972859989193064470) (lf 119311441649815) (lf 119311441649815)) (lf 1040503)) (node (node (lf 7010483411371519295630) (lf 9298185920734395400222) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705583) (lf 1044959921408114758) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523604059) (lf 7674728328156437577760) (lf 8523604059) (lf 8523604059)) (lf 3260675))) (node (node (node (lf 1138699) (lf 3195205) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 9298185946023162839116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302231115) (lf 7674566188674247294990) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 990893079400251448) (lf 893027) (lf 893027))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 7010555477762724118670) (lf 1022401787874983958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 855765299369590804) (lf 1712209) (lf 1712209)) (lf 7047094321)) (node (node (lf 50031738707979) (lf 2080894) (lf 50031738707979) (lf 50031738707979)) (node (lf 136351858458776) (lf 1022431475763118118) (lf 136351858458776) (lf 136351858458776)) (node (lf 991321) (lf 8117414153830718210074) (lf 991321) (lf 991321)) (lf 16712130745)) (node (node (lf 2617548835) (lf 98967723868206) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 5903597691702104670220) (lf 5033730115) (lf 5033730115)) (node (lf 6376104017) (lf 6789194542823244169252) (lf 6376104017) (lf 6376104017)) (lf 3293453))) (node (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 1022395190134030348) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 7010591488410552565774) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 891817186132803646) (lf 1958115) (lf 1958115))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 1022407285701640218) (lf 97318457409680) (lf 97318457409680)) (node (lf 745555) (lf 6493974572352735019030) (lf 745555) (lf 745555)) (lf 2007219)) (node (node (lf 8043618172539877081226) (lf 125358956118106) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648939) (lf 1022424879901212728) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 7010510433512864399392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056379)) (node (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163609419970) (lf 7674638245168773726220) (lf 112163609419970) (lf 112163609419970)) (node (lf 811075) (lf 8560118003799113007142) (lf 811075) (lf 811075)) (lf 3326231))) (node (node (node (lf 9961448981879765196810) (lf 3473761) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 130304812884133) (lf 124803965763596) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 8117504219226196017166) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 8560226106682844512324) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777031044749778962) (lf 139648580960286) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 33538930286613) (lf 1022408385615937568) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544200349672228290580) (lf 792716004097916950) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 1024117)) (node (node (lf 52228882915343) (lf 113260301500446) (lf 52228882915343) (lf 52228882915343)) (node (lf 1423205656064065580) (lf 1022431477373730878) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6241869901) (lf 7010591498306157215776) (lf 6241869901) (lf 6241869901)) (lf 14093884496544902529118)) (node (node (lf 95668787273890) (lf 139650460008506) (lf 95668787273890) (lf 95668787273890)) (node (lf 127007486173379) (lf 5903624714399380570126) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 7010609521500759752752) (lf 57731273252903) (lf 57731273252903)) (lf 3211559)))) (node (node (node (node (lf 335889) (lf 3391803) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 136354743648356) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 7010456380421731205134) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 8560262124484747264048) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731789) (lf 3441009) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155303) (lf 1022408384810631188) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300559) (lf 8560009907512451268628) (lf 114912858300559) (lf 114912858300559)) (lf 8523735119)) (node (node (lf 10268893333) (lf 138550545711156) (lf 10268893333) (lf 10268893333)) (node (lf 3825524759) (lf 1022425978070679588) (lf 3825524759) (lf 3825524759)) (node (lf 1108004270019068102) (lf 6493974574551758274586) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16712130791)) (node (node (lf 855771900802154638) (lf 102266124582956) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341855) (lf 990906275485941840) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 8117459193125526880288) (lf 6376054815) (lf 6376054815)) (lf 3514795))) (node (node (node (lf 2885902347) (lf 3211591) (lf 2885902347) (lf 2885902347)) (node (lf 11611234443) (lf 9371909873022863589454) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 8560009904213916385294) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 7969849227131725791292) (lf 1007727) (lf 1007727))) (node (node (lf 7674638256168252850316) (lf 3219847) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715618958) (lf 1022413882503069718) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663629) (lf 8560226080294565445652) (lf 663629) (lf 663629)) (lf 958563)) (node (node (lf 102815008776339) (lf 126457528238156) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399019) (lf 1044959919260631078) (lf 34638710399019) (lf 34638710399019)) (node (lf 136354006221000) (lf 8117504225823265783834) (lf 136354006221000) (lf 136354006221000)) (lf 16712016089)) (node (node (lf 11476983971) (lf 113261375242286) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 7010429357724455305228) (lf 14161584323) (lf 14161584323)) (node (lf 6376005665) (lf 8117396144929766834212) (lf 6376005665) (lf 6376005665)) (lf 3260687))) (node (node (node (lf 1207006484530044938) (lf 3408215) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 103915728511147) (lf 1022405085738827788) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344237589254090412032012) (lf 828740403070435342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 8560226103384309628990) (lf 1859787) (lf 1859787))) (node (node (lf 7748434236364146507923) (lf 95668115193886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 1022420479841370138) (lf 434227) (lf 434227)) (node (lf 14430134467) (lf 7231844335302459260950) (lf 14430134467) (lf 14430134467)) (lf 2056419)) (node (node (lf 34636831121435) (lf 126459138850916) (lf 34636831121435) (lf 34636831121435)) (node (lf 102816351084699) (lf 1022435875017654328) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 8560036935707285307424) (lf 121510733439131) (lf 121510733439131)) (lf 14020088513050675216444)) (node (node (lf 125906229469349) (lf 139650057355316) (lf 125906229469349) (lf 125906229469349)) (node (lf 125358017413317) (lf 8117414146134136815628) (lf 125358017413317) (lf 125358017413317)) (node (lf 1859747) (lf 7969849215037097885734) (lf 1859747) (lf 1859747)) (lf 3277083))) (node (node (node (lf 96217938927759) (lf 3391845) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486564) (lf 1022401787338113038) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 8560280120191559106574) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 8117540284307098763344) (lf 7315497005) (lf 7315497005))) (node (node (lf 86871620378770) (lf 126455380754476) (lf 86871620378770) (lf 86871620378770)) (node (lf 101716973740197) (lf 1022421579755667488) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262711091220) (lf 828744801116946454) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 16980582645)) (node (node (lf 52231030431767) (lf 138549069316126) (lf 52231030431767) (lf 52231030431767)) (node (lf 139100905971885) (lf 138001460740158) (lf 139100905971885) (lf 139100905971885)) (node (lf 1024093) (lf 828750298675085344) (lf 1024093) (lf 1024093)) (lf 115457101795695841518534718)) (node (node (lf 126455515504802) (lf 125358016593996) (lf 126455515504802) (lf 126455515504802)) (node (lf 1035941177416278210) (lf 666610816484802574) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407143297191) (lf 8117423173124600873008) (lf 131407143297191) (lf 131407143297191)) (lf 3522861))))) (node (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 119860592590926) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 6789077437138304417806) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 882802290296651824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113811198828687) (lf 3408231) (lf 113811198828687) (lf 113811198828687)) (node (lf 1433647) (lf 1022418280012775438) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7969669061156398088212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 1044949469739335760) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253401) (lf 117659421818926) (lf 1253401) (lf 1253401)) (node (lf 134702591025317) (lf 1022435873407041568) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 7674701301061115166742) (lf 52232641470535) (lf 52232641470535)) (lf 16443547829)) (node (node (lf 88521357582479) (lf 8043708244528061857822) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135011022429913260) (lf 1022438074846249028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14832845004) (lf 8117414157129253093408) (lf 14832845004) (lf 14832845004)) (lf 17047716088))) (node (node (node (lf 1253521) (lf 3195197) (lf 1253521) (lf 1253521)) (node (lf 15637881001) (lf 139654620758136) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 6051252710184853962766) (lf 14564270277) (lf 14564270277)) (node (lf 1117020816129425608) (lf 855785090578890808) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5436219409) (lf 3424627) (lf 5436219409) (lf 5436219409)) (node (lf 105015105904807) (lf 1022424877485293588) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 7305703368091958116372) (lf 131405532684431) (lf 131405532684431)) (lf 16040911023)) (node (node (lf 12416393365) (lf 1687630) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 1044959919126413348) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 8117288053041151606810) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2039929)) (node (node (lf 88521290481808) (lf 125355869110316) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551768223) (lf 1022438076188426328) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451415) (lf 8560226086891635212320) (lf 69825364451415) (lf 69825364451415)) (lf 3260681))) (node (node (node (lf 13624254603) (lf 3375433) (lf 13624254603) (lf 13624254603)) (node (lf 12550758539) (lf 9150621006130030886998) (lf 12550758539) (lf 12550758539)) (node (lf 14698537163) (lf 8117315068041846112270) (lf 14698537163) (lf 14698537163)) (node (lf 614443) (lf 936852082894962748) (lf 614443) (lf 614443))) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (node (lf 3288703017) (lf 1022431474689376278) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 7010456384819777716246) (lf 941365585509941392) (lf 941365585509941392)) (lf 811091)) (node (node (lf 120409073868947) (lf 126457662455886) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665754) (lf 1022431476434206768) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354006106264) (lf 6789140497428692369440) (lf 136354006106264) (lf 136354006106264)) (lf 1024123)) (node (node (lf 55528357404707) (lf 136351119769646) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 7674566187574735667212) (lf 1613893) (lf 1613893)) (node (lf 1585318752055656528) (lf 8560280132286187012132) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3277077))) (node (node (node (lf 112159850864778) (lf 3440987) (lf 112159850864778) (lf 112159850864778)) (node (lf 103915728511141) (lf 1022420478901846028) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 7674701296663068655630) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023323630321834) (lf 1044939574134685758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10201768082) (lf 113260301500446) (lf 10201768082) (lf 10201768082)) (node (lf 12148170899) (lf 1022431474957811738) (lf 12148170899) (lf 12148170899)) (node (lf 6241804357) (lf 8560009908611962896406) (lf 6241804357) (lf 6241804357)) (lf 1728691)) (node (node (lf 34636831121423) (lf 94568603549726) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227823600260169882) (lf 1022425979681292348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820175514) (lf 7305703374689027883040) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 16980484317)) (node (node (lf 1026919682631049378) (lf 113262180548666) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664488512367419458) (lf 882782499087351820) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 107598678076771388835266596) (lf 936839988267057190) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178789)))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 139651802185806) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 7674521152677973508110) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 8560181059691454447664) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927837191354318991) (lf 3309929) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 34637904994319) (lf 1022435872199081998) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 6789122476433113088020) (lf 44535523106831) (lf 44535523106831)) (lf 909415)) (node (node (lf 5972893719) (lf 1474612) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 1044959918857977888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 882787996645490710) (lf 119311441748167) (lf 119311441748167)) (lf 991351)) (node (node (lf 105014032031895) (lf 8412697169198452523038) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228341791) (lf 1022435875957178438) (lf 4228341791) (lf 4228341791)) (node (lf 16913244364) (lf 8117423164328507850784) (lf 16913244364) (lf 16913244364)) (lf 2064632))) (node (node (node (lf 1646745) (lf 3350935) (lf 1646745) (lf 1646745)) (node (lf 3959791659) (lf 8486466156383682871372) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 6936696425724523053070) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129196200) (lf 8117504242315940200504) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14026940559) (lf 3375481) (lf 14026940559) (lf 14026940559)) (node (lf 131404458746023) (lf 1022438071625023508) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074416656526) (lf 8117396136133673811988) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1144045712428351662)) (node (node (lf 14564139161) (lf 1884262) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280857) (lf 1022421580158320678) (lf 136901614280857) (lf 136901614280857)) (node (lf 5973401673) (lf 792718203121172506) (lf 5973401673) (lf 5973401673)) (lf 13872496543863466033208)) (node (node (lf 88521290481808) (lf 139649520484396) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 124809334472796) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364418639) (lf 8560280130087163756576) (lf 69825364418639) (lf 69825364418639)) (lf 3195149))) (node (node (node (lf 11476885643) (lf 3490125) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350181) (lf 124805308178464) (lf 33538393350181) (lf 33538393350181)) (node (lf 8043708269824413548682) (lf 7674638246268285353998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056429) (lf 990895278423507004) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 97318524526737) (lf 1044959918186889238) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912656949392) (lf 693636812295585814) (lf 114912656949392) (lf 114912656949392)) (lf 2023669)) (node (node (lf 981886983952621714) (lf 126458199326806) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105016045559987) (lf 1044959919931719728) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 738678306127511584) (lf 50033349713947) (lf 50033349713947)) (lf 2072827)) (node (node (lf 10773348927599102173218) (lf 8486430111093989425198) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125907571876035) (lf 738667311011233804) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859683) (lf 792724800190939174) (lf 1859683) (lf 1859683)) (lf 3227927))) (node (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812916909) (lf 1022431474018287628) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 7674728318260832927758) (lf 121510062301381) (lf 121510062301381)) (node (lf 893005) (lf 7969930296323065118788) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 126454441230366) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 137999044821018) (lf 1482805) (lf 1482805)) (node (lf 5973254165) (lf 6936768487716607623190) (lf 5973254165) (lf 5973254165)) (lf 991349)) (node (node (lf 34636696870935) (lf 8412526032412612132894) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570860077) (lf 1044959920737026108) (lf 68723570860077) (lf 68723570860077)) (node (lf 761947) (lf 792721501656055840) (lf 761947) (lf 761947)) (lf 2089087)) (node (node (lf 10847144907794660253730) (lf 126456320278586) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 118210990497987) (lf 972854491634925580) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003074083391570215076) (lf 8117396151526836600880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861)))) (node (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 126458467762266) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 8559964868217642598414) (lf 7047094345) (lf 7047094345)) (node (lf 8121032805) (lf 8560226095687728234544) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731791) (lf 3285391) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 1022399588717477908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 7969714097152671875092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8523735143)) (node (node (lf 3825475609) (lf 125356405981236) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 1022420480512458788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 990874387702579222) (lf 135804250415255) (lf 135804250415255)) (lf 974951)) (node (node (lf 720663361889681550) (lf 95669054717996) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 1022435876628267088) (lf 69823216705567) (lf 69823216705567)) (node (lf 6376087583) (lf 8117450185926272122912) (lf 6376087583) (lf 6376087583)) (lf 3326211))) (node (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 11745468587) (lf 8043744299713359953998) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 7969714093854136991758) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 8560280143281303289912) (lf 893003) (lf 893003))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 1022405086409916438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 7969930269934786052116) (lf 5436465229) (lf 5436465229)) (lf 1657385143260479568)) (node (node (lf 10404368998033136959498) (lf 113263388508236) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136351858360472) (lf 1022435873809694758) (lf 136351858360472) (lf 136351858360472)) (node (lf 8120901705) (lf 846761398649716762) (lf 8120901705) (lf 8120901705)) (lf 16712114409)) (node (node (lf 11208532131) (lf 8412526041208705155118) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 6493893502061884063756) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6376103969) (lf 6936768495413189017636) (lf 6376103969) (lf 6376103969)) (lf 3162383))) (node (node (node (lf 1206988890464952330) (lf 3391829) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 90673421238059478307651620) (lf 1022398488668962828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 7305739393590442262542) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056431) (lf 7969930293024530235454) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 97318457376912) (lf 1022408385213284378) (lf 97318457376912) (lf 97318457376912)) (node (lf 680003) (lf 6789122477532624715798) (lf 680003) (lf 680003)) (lf 2023651)) (node (node (lf 1302559) (lf 126458467762266) (lf 1302559) (lf 1302559)) (node (lf 103916399648923) (lf 1022425979412856888) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584816600607743361050) (lf 7969741125347505913888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2072701)) (node (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026932878649893058) (lf 8117360102938608271372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876195) (lf 7010609516003201613862) (lf 1876195) (lf 1876195)) (lf 3162395))) (node (node (node (lf 9961593097067841052682) (lf 3490145) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130303739076749) (lf 1044959917515800588) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 936826794127523854) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 8560262135479863541828) (lf 7315693613) (lf 7315693613))) (node (node (lf 118207768879251) (lf 98967589650476) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 1022413883174158368) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262711205908) (lf 7010591492808599076886) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 8389566517)) (node (node (lf 52231030431771) (lf 117658348077086) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916399665325) (lf 1022435875420307518) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369947) (lf 7674674284960909033504) (lf 8389369947) (lf 8389369947)) (lf 14093884496544902529086)) (node (node (lf 1035923583082487970) (lf 8486529196882861523002) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 127008023044291) (lf 6493920524759159963662) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 7969840213335401267248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309863)))) (node (node (node (node (lf 598033) (lf 3440955) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 138553766936676) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 7231817309306648477710) (lf 14027399367) (lf 14027399367)) (node (lf 8121032745) (lf 990888681353740336) (lf 8121032745) (lf 8121032745))) (node (node (lf 3288473613) (lf 3457393) (lf 3288473613) (lf 3288473613)) (node (lf 97318524477583) (lf 1022413882368851988) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 6494001592850987663380) (lf 131405666967751) (lf 131405666967751)) (lf 8523735087)) (node (node (lf 10805780631) (lf 1523770) (lf 10805780631) (lf 10805780631)) (node (lf 3422871575) (lf 1022431475628900388) (lf 3422871575) (lf 3422871575)) (node (lf 972895731106496662) (lf 6936696432321592819738) (lf 972895731106496662) (lf 972895731106496662)) (lf 16712130775)) (node (node (lf 855771350710796430) (lf 112161729380396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216607263) (lf 1130524466708447312) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523604047) (lf 891800693458386976) (lf 8523604047) (lf 8523604047)) (lf 3383707))) (node (node (node (lf 5033385995) (lf 3227975) (lf 5033385995) (lf 5033385995)) (node (lf 11745452195) (lf 9371927887421373104206) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 7010501416418004992014) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 855787289602146364) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 1022418280549646358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663569) (lf 972858889681436692) (lf 663569) (lf 663569)) (lf 958547)) (node (node (lf 120407194820755) (lf 136353133035596) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 1022418282294476848) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374549144) (lf 936833391197290522) (lf 119311374549144) (lf 119311374549144)) (lf 16712016057)) (node (node (lf 12013854883) (lf 117659421818926) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 6493929530858903093260) (lf 13624729795) (lf 13624729795)) (node (lf 6241853521) (lf 8560118002699601379364) (lf 6241853521) (lf 6241853521)) (lf 3293455))) (node (node (node (lf 1207006484530069517) (lf 3424599) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318390292621) (lf 1022407284762116108) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 7010609502809062080526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 8117540274411494113342) (lf 1859755) (lf 1859755))) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1022421579353014298) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 7674566193072293806102) (lf 14430134419) (lf 14430134419)) (lf 2056403)) (node (node (lf 52229017165851) (lf 136354743648356) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150620029098) (lf 1022438074040942648) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 6789194540624220913696) (lf 121510733373595) (lf 121510733373595)) (lf 14020088513050138345532)) (node (node (lf 125906229502117) (lf 8486529193584326639668) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 846753702068322316) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 8117423167627042734118) (lf 57731139018789) (lf 57731139018789)) (lf 3178785))) (node (node (node (lf 113810124972175) (lf 3424613) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 1022405085873045518) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 1044913185855619086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 972891875030270032) (lf 16980484325) (lf 16980484325))) (node (node (lf 963857191877664914) (lf 136350985551916) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 103915996995749) (lf 1130507970812559392) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 7305757412386998288406) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 52231030431759) (lf 139648580960286) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916332548268) (lf 1044959920871243838) (lf 103916332548268) (lf 103916332548268)) (node (lf 8389369933) (lf 8560118000500578123808) (lf 8389369933) (lf 8389369933)) (lf 17114783935)) (node (node (lf 1384489) (lf 126457528238156) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789314) (lf 5682272792713718054926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9076870068535266394310) (lf 855780692532379696) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359023))))))
set_option maxRecDepth 524288 in
private def p32240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e2401c80305251d6e3a3875a8ff722843fd475d8e8e1d72751c2311d453f7e12e86669fbb13642d3855290a722844294fdb8b4e1dd27ecc50f0dd13f5e17686e89fab1d34118838d06893f4e40288209fa330b417b8bf49f9f080459e4fbd9f7a00927e6c29b05420d9a7e5c0251f7a017a431c863119e21c42e348499092116a440c8a111013f263a8875505420eba7e3c39d12e13f1634b85f68f4b22b43d280249f5300947d481ca90ff21fc45a88c49f8704840194fc1853a07da7dfc51503391f2e45d87ca9f6704ac7d948a59186229436647c3917a1f0a7dec7af0f453eee06080f4948316442c98595147928fe5208599147d28de2cd859f146d28ce2b7857b14653ee609180fc9f6f0ffc259480f916a203a453c8b5114e1b323dbc8bb0f6d3ed644588208f5f22f43d74fb3816e00ca7d8c0b900653ebe3d788bd0f993eb62d385a914713eae01281cd1f531fa43d14fa78aee25527d2c45513f93e8e17783308fd722b43f54fa1815e00ca0a8c12f0065053e0a8800d029d3e7e117836f06913a6e74d86f50c6e1d627cec349104a15627cdc4db07820fea7ccc7530d52111c3c186d90ac53e5e17582e91e993ace3a582e102663acc2a98825904a20c44364f958e9a0e4443b4ec39d86218a7c9c0b7035d217e45a885e9f2302ec0194f8f90622092445c8a111153cb63a683911e591dde3a487770d8a0d127c6cec9117d3e2e26c85910aa13e263a681330b2e15527c3c0bb099e3e1601882d89f073cfc3334f81918621ca7bfc7110d2e1dd27bec0ad01153dee32e86e30ad13a5621480329d271d5474983651d2a0ba41758f528faf22ec3eb4f798fca1e9e3d380249d271d543328245048e3a4a40ac8ad1029206643788189eef1a443ba4893912619227a7c7550dce0ba41758f4f0ad51e663cc88c09eeb09043334f738eaa09041d186ab0f061b6c1b34f71810e12ba7b7c75504820e8c355835f0db61e0a7b6c8cf10c53afe3aa8149089a3afc7b5477b8e921dea7b5c755048e05241b24f69805600bc0d44f6790e6172a43bc7150ef11e763ce88769e3f009478f832a9ecb034c08245418d221c543ba450d8a56143229ec53d005e150216ac755074a1e0a169c2d500520b4a292c755028a224228fc5250db2147a7b1c69f0e921c541cd87769ec3112422280189ebf1d2438886970eed3d76112862c8bf7174c2fd4f5b8bb21a941fc87250c0d3d6621e8f369daf086c10a85ea9d2f17642ee81f690d721ac74b8ed69eaf1e744354f55918621927a9c44d1e9d3d4602881471e9f112c00c4f4d888610fc00c4f4b8eea132e26588649e9300540a64f478dd23d1602883c301b600627a1c37b0d0e09f27a0c29d05ad222644488d29e7f176c2ee80189e7b1c4c2d78774909b22844264f3b9182230c44d4f399d3222623ffc6711e661ae43ff88cf11313cde3448f009e6b13542ba85509e4f1d243bb48cd8bae1c0c33f85ea903b06fc0fe480184820aea3cdc5d70d063c02249cf2711990a5e2e9881d10421e643cd8801110e224c14b85fb09261922401c803111322d44444f33845a0b0c1494335866a1922798c0b305ad3cbe32488691142224a796c2e106890a2631c86470d760a2424c4f2b84620b841a647758e921dd2424c863119e2122794c8631e4f233c45f480591422012792c091011e003401380fe9e4707d435381f89e4307d43538eda81cb3c4c0724f1f902e1e9e44b87a69e3b0ee41fe4317842a06dc0f2430d861a1b5418b4f1b816e06c278cc26d00c93c5e3e188bd0fc104ee26d8564827304ec00081389e2b02740d24f1381a2033c3744f1185c60d7a787c70101d93c3636d86e70a3935fe6bf8d5f042635c26bfc20f042235fa785c127006517f62ec85fd0ccd3c260db81e29e0f0efc21e83fa9e0b085c10a827c854f0a9c1ad81bd04913c0e108820d1abe09a46a34f018eaa08ec3334eff8d4a3bf621e86669df703340724ef9819a049c0724ef7846e1a2422086669deb108c0194ef384da0b62778c5d90ea21c843744eef84e60192776c33706621c0418a4eeb86020cc2774c0cd060a0392773c06500ce1a2413e4ee58162069a771c73f066e00bc3174ee1885a1cfc31747e9917a1fa276dc2151db53b7e00181cb0cee073a76ec12b035d3b6e0db81f89db3001401283e70f4220ee45d883a9daf1d2438a839d0ef9206e21680328f3f3b5c3b088bf0f3e206c45183450c8a1b3276bc6350c721b341a288a7116a207a76ac0cb01d53aae3a98eaa9da7009c29f4ed187be3b3e269852b0a153b3635684b29d9704fc0a180189d93233c40d4ec78e920b8438a834d1d4e1dda762ceb10b8d3b0e467887089971e6446844c5898a00ac2654ec1896e10d42304ebf8dce15aa748ce910ad53af61f980189d770b8c18a4eb983320a840cb4eb78a56171a2f4c5d70bd13ad63e788ad0f753ace099834c9d633a644384eaf87a20062756c75309b63aae22385629d3f1d4c74f4ea98dee19ec1b8875a9d4f2344752c8c310393a8e16f83449d4310a43174e9f888e224626d856a866b230c4484333866a00b41994e9d85d207e274dc74b09aa15dc2a84e99919e233274bc79d11ad3a562b486e706c93a4e2b48e9189c206b62718018835706ac01381ac9d1f166421a83e5092d18a6013802d05b1189e31380310c51) (ReplayFast.packedGroup 6 0x435e054806aa1ab05b461847618dea1d822f3c6750bcd434e01382d6a1a309041b350cf81a603fa866c63f0aa1432e352872507f217fa864c2dd114d431e323834ca18b0db445550c38dea1d72860c237050142fe11b82baa17b08dc333434b82660d2a85dc4d50aa542e635583a30f05179e1e585e6a16f077c18a50b585c63ff478850b3843a0b5a858c3570dd142be21b8f88a15b2024855c815065542a6141847b0bdd429e7fe8364a14b1c9437450a3887a411e3529046a1431c1c2f4509f8c86154284ec0410031426e33d8758a1331c7430350978e4a181a467c11d01f921ae09988cf0aa61904435509583be17aa849c2e306c142463048600905320a43e280e0a11f1ea445f4f799ef20692846c7a50f75422e0189089805a151a843c0f30e321436269850ca10b19941405083887201cc3508498a103048c081507f8162120a83ec21903f541ee014802d035141e630485ea9f0705240a3835b1f053d1e3c0877f1e8e3c0283bc12b066d41d601384cea0e70b8c188507186a6053a837c7230f0531e668a816118f141b613a8666a0d7047c07e50698f861e82833c1df20cb1a0c2f75063804e151a830c68107b1417e37a90071e52221282ec3790ed9416e35686669d631c4c29587791d62172282cc23b06bd415e17186e8a0ab09041d850539072211445384f705e21cba828c6730de61d62827c04b0121413611d8f10a0970114032504983aa09f2823c3f9095141161de83d4a0871bec45350419d32154431f8774a07f003c176503d9eae154a81bc5ff0c0a192c3538ed7206e07d281dc4930eb540e60dd81e0a06f06dc2f550358eb63e341a350338d461c84210842f0bfd40c607e800d012140be10d81f4a05b2104457502b8f3221721e9c68107a617a2807c67f201d40a60248088a04f1e64458502581a6408e09080fca043089c315501f8dda1834396501d844e18ba80dc2230661406615d82bd047e07e280bc24106bd405602480909dd319d477447618cf61d82461cf550f32230a809c67f0bd140463e58796a01f1c0c2f4500d8092022a805c0d3029540262b88437112d3e7e2b88f9ea00f15fc7f7c6790eb11a6625b86989fbb02bc0474fcd90a621a27e2c5350ade171a7d9c15b0b953ade2be8eb69f3f10dc2a84f9d843a07a27c5c2250c553cd626a8f3388721542795c83910cd3c0e06980fc9de71bbc29a872a8a3f147c28e84df01f93bae26d85629dd30f2c2f14ee384620d32763c2250c5d142e42f850a9d6702b404744ab8cb212aa751c3b907fd0cd619a88869d3714b43954885886e221214bc6a1052d3a463a68f9c85131a84144479f8e8e1e7a747c5d71fdd233e1c78eb291871d1c74d47ff85861ffa072c12501c922f63a98e909177084c78148b584463b8a459c3911d8d1a6634c8e8e915b1d547e648ab8e9a3a8a454c5d31f89228e1118fb291431d247ee489f8e9a3e7a44bc74b1f152256090833091271a54799488f871a3caa43bc74910ed22163a58f3490fb049c7744879843e3baa437c0b31de50d263a683488bc717442f145f78ba617da3bcc7490ef117e62e985f890af230c42b4865918621f23d4c8cf0f510ede46783b69083233c4424795912e1e523f6c8970fd91ece44b87b29017225c40547bd912e1ef241fc89710811f3e45687ce8f8b22b43e24831915a20fa3fec8310ff9218643c886090b721e442d484f90f2213a42cc8a11125211e450889e908b22d44594839916a2162417c82f107120d64178844906721bc447482d90de20b2406c86f10191fde43787f68fdf21bc3f74793917a1e4a413c8bd10691fe645e88268fb322f43ec4235917608d23c8c8bb0f211fce45d87f28d9b22ac36647ab91521b323d4c8a30d99192644a86488837211c20d43b790660eda11ac7f9046900963d580248f471ea401247a18f4600923cbc7a10049002e3cb800a8f2b1e5400547938f26002a362c5ad072e04cc1a386cb0e920d2432386c50c821df446888c310ca15621a2c74d06890d363a6834c868f1d341a3434b8e9a0d2a3acc7470eb11d863a387608ebf1d1c3af477d8e921df22aac74b0aa915663a585588aa31d2c2a845538e96154a2abc74b0aad17962e885e48bcf17442f34f21842a3c8278cc0b31e313b5e2eb8ed69e8708ec7a14f3d8d3a3cf2448c753112104ee3a9813a9e231d547884f09842a3c22153c04f054d3b861138ee0a00b010c77747838ea21e0a2b3c7530acd15963a9856486cf1d541b3456b8ea615aa2b1c7530ac515a63a98568838717740e143c58bb60f12303c5d90c0d17ae2eb85ea8bdb175c2f646058bb21812301c5d90c0518062ec86008bff17642ff435f8eaa0d7a1b0c75506c10d8e3aa836286cb1d541b24ea98e8e3aa22f7c5d70bdd1db63a7876c9ef71d4c7bd47918f22002a801c089009640060268666935b272416189ac87830ffc2ed83c10dd13ffe37480dd1fed3ff632f8247048a3fee3748ff989ba137c00c4ff78cbe19740298f3e9feb02bc24e8ff2877f0efc1fe4ff3809a022a7f8c6770392095a7f7c5dd0cbe079413f4fed9b2e177c6a64fb7802211247db4feb8892020c0294fe9825a06c27f3c43d095d3f9629d851e9fc7353c64d82f71af939566358e5b091e39527f0cd2719c605b461c4f818ba61a6c38b8fe091833e044604fe183da)) (q (ReplayFast.packedGroup 6 0x495c5849243160d495e92b85c50b862e9a92bcb9b0b822e5a919c76b246549563238556a4a7175c2ee822103c9494625e83cb1705493e58084ef160d49362c884d90aa5492e2eb85db07b13a3e01480b501763a3a924c7af00ad491e237842507ad491618e8ab6a48716fc5825233a46624c24b1cb2715660bdc5b1495f8bae17644af860b12c548ce343878506fa48ca920c12701d948fe17b8b22a47b255c3058954a477175c2ec923991de182c47652378bae176448c860b122d48d621280b508e6133a919c935245a175c2ec892f125a182c335923517621cf491952358d2e48d4587873d160e16fc2d99198a46b1a5c2db85c3233148ce3488b09174e16ec2e29199a3323dfa916d21f0dae1b4490a922d036248c690c8744a45f2c542ef8b54a45b48547f4516f816a45ba915c12f0066088c10f827ea45302d42635227828604fc79f5225843e0792911caf915e60bdc54c522197262ea42828acca43f48548b5521d819a486e0218f3ea433175c2ec9217805e00b43155215805202dc0588e8ea42700a40d85211885a483e05d84cca41b1c0c3b650958e0e4252905c1bf05d9482618b91fb240f1a0c2f4520587720f62901c447095d480628c851b0dd147fe10c81f8a3fb032c08e8100a3f706dc0f051f9816601926e5c2911b9547de174824506bd47d6303902f0bfd47ce2f782210bd147c607e85250201273625e84bb1399468e34482829b831bb48d14bdf97be37041288df8a3df02cc05d8482a3db1cd439d86e8a0ff02e483f51eb815640a28f4c1451e9e47928f3c24706c947960a2824706cd3d3e3738f4e848f199412282471179478e05b8fe8a3c303cc68b48838796220a8efc7151e4d22be457872e9e531d647948f32a3bb1aa416a51db90c63cca813cec31f893ece3ac90270e55155625d84390d2619b42b98759118e22fc46488531eda1e7424c8fb30aa947661fc90cb2392149c3038fb90436004c0fa51b9a3721ada8ebc3df23ab12d425451d38242040a8e8c02701f93d3e2b5844d1e9d473e39186a91d3e0d643c151cd89b614728e5c1d5235547261fc87250a393f6e3898fdaa38f1a0c14051c5886a125a8e1c6170e553bfe2ec8efea24b08e411e9124a3833e3c46c8f26a37f110444851a1a3421792403c09f0596015c3d78806a37b468439551bb9e4e19041a251b9908a22728dbc8590f55220e2f1845b109e220a79ec3e51e7a16bc46a8853092d46d61e3845aa36715cc79991b19eae23243af51af8d2219bc25e86b6a35b182416086b8a33b467446a51ab85c63aec187812701cd46a636d8364a34f077c341827ca34b219444d51a38c2e178a8d0c8651161467e142828103aa08f400c519d908e1ae28cdc6f706da1d6a79ccf390ee942563419094a16b1d5485a51999e721ada8cbc57d0dea1d628cac4c5099e02bc25940f78026003407b88a8a327025c0ad81a4a3230bdc0e5518f8202463606b80d50dd1462e02080a900ca019c8918089213310f435691628913192c32c8482890318ac84c863088fb1224328848088db11f42368666a3130b94198518785d209141b2518590321f228c1c12501cd46063f7883685630ac48b1517f8bea07ba8bec6830bd53bf61ec83d50d023bf284bc53d0a8e00b484b862ea2f7194c3328484a2f3004c00781530b060e1a8bbc013001e06040a55175885a133a8acc42f22b11f5638385ee896320d43ea44ab895612c28b9c6a30f0515160168544a2e302ec267516f88ee133a8b6c0b50999434e01690d2a2d704ac0d8516984460b5a7f3c6a91fcd457e096915f22cf00ac0d851658c96196424251638d1242f28b0c54b0f59457e0968544a2bb00c401484cca2b7182c1e651598e8618ba8abc0d31f71455605b82d722a700b40d8515181623fa28a7c40d0f49453605d84cd229700c416b51498ca2199413e51478d0e1c143b6514588d211e43335143841604343d351418942023289fc0d900860d5c0a9513d8f8a1eea89dc0d90dd144e60dd81e4804708540fa40218042007c01181cb0fde1f243da913781c2000402b5135819a039a899c04300cd44c6027814ca25f1fbc3e4512d806e01dc02c912b8f5e1ee2894c6830cce098c2f55127804e133286ec0e121ba03d2892c2e700311f6e1fc862e80f300dc03c47cf819204dc07a87cf0fb51eb601c8057026e1f5c3d65123808202a404547778e9a448442c882111aa1dda890c6c10d92447e7938ea706894476223856a9d7b3fe4454851d01f63af288dc21d03c9446610f81e2a22f1bd488ac57d0eb9444e05b8edca20b0584085910501921eec3e780f4a2230eac04383aca21f136c290510d90ae22c2722ce4b1c8a16f46c2510b8a62164470d51098f5222ba3cfc2e10f3d441e04c80971ad1441601d8076a207029404d8c2aa203049c18a50ff971e2cdc2fa8baa9f9302b41508fc9200543f63f787a2a1f700bc0188336a1e700a487950f982420cda87bc67b0dea1d6a454cff90a4122263888f5f111222a287ac6db0dce1482879c027066d43c601783369d47107475150ef836a072a876c26903c543ae17c8b1f1642171457950e995660be4593436b923e0dac47c50e78bd20f4c75150e5854202b4168505586ca41541b050e3825203b2870c23b06c5437e058806aa1bb1f0c3e650db8d4a199a86cc0430299) (ReplayFast.packedGroup 6 0x3cfc23b80bf25da4ba49628b6325d62aca977c687242a0ce42eb86d124b622ec32f86e50bba092c14181e505de0c440668f3f006a4bbc7ae5277a4b622ec19c86870da248543b6865f0dca175c2ee8757005600bc018840524ee4b7497692f18506079489a8310a5df1d5c1ba882b0f66257c53b809d00ad4bb637286d1049609a4021921d061e3cfc05f92e921fa4bac5b18b1505f249ea975c111249e20a64148374a5d31b94368830f16de2d44927927aa1fb092c1349133243a2a6c23d847715662a845558aa704160bcc2ef8117014a43f296ec65f0dca175c2ee86d1050209f490e92dca5cf003407352778062496c19c927725c7278490a925b11760ce4125875712be175c2ee8b6f15e24b8c0f292e5964e0bcc48752e396de1b942eb85dd0da20bbc187837521da20ac53b87b325c30274959c03900ad49de32f9215080a00c492d88bb06721a1c2eb85dd04961d5c13e81e505de278408b895f16de2d3c107908981464acc1ba4f5d92be2dba4f0c95f16c522ee2eb85d9117642247ae83390d0e1b4490a89e12112197c37288bb23020c4495d828301663fa493b52bb8bae177488d50898bae1a1c368921513c222ec8c086e506720c4432f85dd04fa42240f252778dca1b441888af915f62c3c54c82f524f5460609485469177176c2eb86870da248544f0929f0672197c37285dd005600bc01888bb23020a0413e806703ca0034911c0e706214606215842f0062175c2ee9167161e460487692baa3032bec57c86e50da20c3c57982f324f522ee4f0842b084210bc20280310bb6175c34386d1242a4a7c19c865d0dca1774228848324ee0c440f2916716022c0c9118af307662c3c12588bb0bbe07448c083cca2cf00bc8b3527793c214f421092db24ed4b7e053809915194a7e21383d893c34a7c4f052dd8622079294fc5d70bb60f64015802f085206c494f52db823a032c0734a1da5b2049478d828093c30ce490a8a1d25b62c1c58086e50da2278418892dd016e04940d852dd8bb2175c313929e93c3175c2ee89e125b62be457d82f505e62a6457992cfa59e079296dc6d70caa45540d5878d25af0e9c3c149e193c2499496b49e18bb2175c3138af913c22c3a96bc5d90bae189c96b89e109de2aca4f0c5d70bb21ca44f052d789de2a82927d24f15460bcc54d524f85ea0bdc58b4a1d86721a1c36892150eda197c140924f25b22c0457c8b070bae17643138b0f25ae1ca423b8a010796287296cc125016206c296bc5d90bae4b5631392b4a5a72c3c968c6b516094b3e01681db01d9493e343865f242a09f419c86d10dca175c2ee831103ca00a401681b1249d4b365b485c516d50ce619c90f18bb2175c11390f10c594b2e0578041259311dc033527b8bae176493d891aa2030ccc8808336a58f08341038b10a1fb43f40e852c5882e104c5c14fa9836a3ea2931d26312614a6e414929a86731a1c90a865f203e0ce2961cb0f14ba2a645828af5160e028402f8207022a3ef2960c5d70bb60f6a95fc09d014a29ba95ec7a50f421ec489bc7c3226d4aee2eb85d9161e29745828b0108aa4a8649f928b927a183449d501f825606c405b80b105010ce634386d1242a1db432f92a1203e09f414182230672049c19b4a4788f60f6a19cc6e50bae176c368831525160ce40978121148e11ec1eb4a478dae1b8c29185d725762aa45598a97154e2ab454d85050bbe291c3088a44a577257c5c584ef1755493e9278a98a03f071419385d70bb2257c80f52b9815a4ade15082d6a03f24c4496892f0dda19ac38591a1203d4ad65878b050d6a2bda959c82d0f454ac65b786b516814abe05281110f8e1f243d3882d082e4a6a956c7a70f8e0382955c30524494a8634392150da21db492c92a0a553088c19b52a7974617145d552598cbe17642ed841f07fe45bc1418281043e02ec915925900654a96020808ca5473c140fc52a1a53e4a642de895f17654a7e4af8b0ea53b4a642e2895f17552ca65948b4f04062cf2594c211040e2ca294dc37516dd4a664af8ba2a52f2ea45838b0b0b722c125d4cba9172e16ec5d04ba98b8a16f45d45295955a171455552938fa203d2948cab315561ad454f528f9552141454b528d8052009c19c528b805e00c419c528997361ad45a54a478bae17645218617148d4a1e55484ef17014a1608f92838312069a940c54b1595499609280ec93c7033407549e193c6182c4f0495fa4ca257a93fc925079624b24e9c9d50796274a8cec66b233949be20487a0a4d3109492552258bae17749125233801a019a90ad2330e4e175c2ec921524d210ac93790890c5949f625083fca4f724643068916a4f3177c58052778dae1b8c2935275959e2cf418e8b62a4e7042c07a5271825e0ce2937c76b06fa175c90a9269085648cc87185db07b249945598b8b24db13c45d8526b8ade24aa934d2330e4e175c2ec86270a6a49945d552678e4e496e2eb85d90c4d4966090921f8dae1b8c2905215a4661c9c1be85d70bb21a1c92c921f242a3fa40d8802f005a0494316876b0bae176c1ec925b24ce2e1455684f1174d499e3948b5f0b7e2d6292dcbb1174616fc5d552598ed6496c92c52658bae1764931c6110c2e286a930c07f095d497e2ec85dd03f1496e92d925d973616dc5d0525b8b7a170c5d7525996122c142da8b0aa487))) (q (q (ReplayFast.packedGroup 6 0x92c291873f0e82048411189e115d211dc23780bb046a00cc45d82ef080a3dfc8558a9d14ae081c04e8fcaa157278407087c70f6642ac02fc09d00bd42ae53584ef14e12ba629187410dca1b441258ae905de0c5413489e1145e4a5407087c70f664b8480fca6f0b8a29c2574c2231129148e37286d1062208d423d80630a46243a417c6870da248543b6805d06724b6c4178ae90e821b9436890e3061e176476d8b518bae176493a8b5112592ba632f86d70da21d149208305050611dc5d4482f8dca175c2ec86d10e7e1cf490c80ed061e076c4174a4f8d0e1b4490a83390dae293c80f8ae901ce48648554ae98d0e4854368876d067201745278ae90dca175c2ed83110e8243fc1ec842517512ba657482349eff2bc47bf8ab2a33b13040195089843e17742ec81f9244a092c84450ff8cbe43fc5748280a1ff407c32e86e50bb217743688269043a4aec24183111dc249640fc8741236e43fc8ce9286a36f1764497519da20a43fc2fa85bb167544165d585bb1765407e32f828315d3018479f4a4f8bae176c1ed805d0d0e1b4490a83390eda19743718a4f220a1b4436b919d15d242ac3728311203e1d0492c8ba895d31b943688ae901d6039c197830e95d31b942eb86d1062a2ba493f8b6516360be45534ae98bae2ba28cec65f0dca175c2ec86d10e7e4864073831124a609f42f98f8b085a24449288916a20b08d490d856aa15703ac073830502521d1280fc65d0dc6407c2b5508984d20c7a80fc6550cba1b94368921b046a0c443a08ba9098a12cc7e3c0491e7d3dfe088824b01864a6a5a8c60b125d2ba691b8911122e0f2c5c54aa5a46e4a9a527c6870da248542c3876c9463025c8824a2f95d217145734a1d8be6243a11ac65f046920be315842d175120ae26a91da8fe30eb43f887f98ff227d41c7897e8ff30e447e347f1954a2dc42778b768d674b3493b8b590b8a2d72291c2690bb217742f982230e7e07e429145f3a49e2c545a882f91541148e1da8269249e092c7e7852315662a9c54e8aa11536177c0da82230e82073416b89e10fce1fa414387f30f4245fc0528aa924b22aaa291c6d10dca0c5436b852322de00bc018842b06621d12291d24f03423d7417c8b150e8243aa26bc4d709da0bd49588b6889db2cfc5b186b516b1135e08880e10f8e4abc3d38341812e2a3218fc6e50da20bbc18883270e7e1d044158b2913c20ed41a0831f16862b8c05180c325590ed6202916f23250c7e4f08341063e13bc5744341a1122a7a18fc0c31051017634386d1242a0ce432f86e500ba48b480f8a1d062108d614192bb0501017634386d1242a197c3b685d70bb601741418235148e2c0211ac05d15e6092c90a86870da2197c19c827d050602cc2918b0f041a293c57d87850eda1b942e785d90bba177c20987f904461d0416b8b07050e28bc1778315065e074489a81f90fce1fc41b28ad115ea1edc3f9882f036a07bc8bf868f0be62c0c92c8b050d6628c479f80670196114455b83cd063e001426b83b509da46dc1a0823494630a1c32a865f006a010453f82bf013601d40ab83ac945f2bec51782f924822a62517c5d713a91fe65878af30bbe2bec37285d70da22be418782f313a9148e5798afb0e4e175c2ec873f1f161cf457c8405085a2c1c179820b160a046c1958817097e1e9a02ed21506721c9c2eb85d900ba09a457b8523161e1cfc929822115f20bbc972862b041e0cac202842d102e2c1405387a68a47148c580805d04d22bdc90a86870da20ce43b685d70bba092c3ab8211145e1fe40f2803122de4b423fccaf915f61c9c17792e50656204c3fc8374945f48943a08305145b2c1c2778a988a4701741348af70bae176c1ec8429084a4b4a02ed2150d0e0ce432f85d70bb2176c125828125764b9402e83050e7e1d0454c8b0f160e3b6c20c84ef16020f642128b05097a4b0a02ec2ef0d0e197c90a82810582297436883390f0a1b5c32e86e30dca175c2ec824b06222be402e8b070e8a18247c58423085210b45818b01160a120c22a85b925d203bc2828523145e28c4516868f233a3dfa02ec7270bae176c39e929f02522c3c58080e704260334568803921561ec4963805d160a114494e52e58dca1b44972831115f20434974d2db156d4b96182874125c72a6408a8b06a58f1154050805ea58b0bd408980e0a53b10ac8b85277a5d602fc79f5193a58a2e2c2078ba29f9f4b1c7e78b269f570be48774f5d96de2c5c5518b65165a2da496392c50222177c0da80a51f55278608c8111155922ee32f85d90bba4a8a415cb6f16822d4456e8aa316ca084405192250222030c20982ef25590ce634392150cbe092c3ab83391176496c93b929d25c609f44f081171eba257c5a78af1041e028c9728acf25d20dd441587f910161f841659193034a0a1c54a815725df02a4976c04101114ba617782f51daa2aca972c5d9063a3b6c59e52e38dca485419c86d1253a09a4187925b13c2257c9728b6ea53b49dc92d83390d0e485432f8283050208749715277a42a197c34392e924ee0a0c10e8280a4ef1a1c90a92e9005a00a4368876d24ee496c45d913308ee151c94e52e98bae1a1c36892150672197c37285dd25ba4ba401380b325e14ba6343921506724b742ed85d70da21db493b83d924b622ec125875725de09a40219133243a) (ReplayFast.packedGroup 6 0x1ffe34a87fea70f0b849c353858d464e128efc69123bd1fc608987f0a67311dc99c50fd813643f2867c413219d46de20e91b69037043c40d4fab84023eaa896c095225945fe103917ea323082c8c848c386e223e22eac57711850ede2ea83b6a6f702cc9bd533b86f24cea999c44326654ab608e92aca71b1c8c85c50ef840243ba747c64d1d1d37063358dc0846b193411a4079812a01e2876c21d21d9441e04d9106a207029c8814fbb82123eea7e0c2171f81223e3a6888e90df088c4374b5180822d429c5c1252269481620e9204a54b02a49525389884e492a8b9c72122e5419e38390669e4306dc7904f1d883a3c728e0c39123823cb29c3c22f07220d129c2c72123e94e0e89d805102a94e060b0816518b94d36173934ca107077c833847b234516ae2d59082a23f3e3c465875c8c73132c3be46338c6618e488f537f88823baa0a8c22302a14df63538602a6f7087413482d8a6f308943184309824e03b41848306a64f0f5499383d8a6ef02d403553758d5a40a2850c1e12142078a9b9c03100560b629b8c2070bbe06d40e6536f8dfe17aa19cc0ad011a0ce4800536d8ca212ba9b5c22321a60cda9b4c0e701da003401981db00c94d9e0599334a6cb02b481453638cb619942595361817206c29afc7af00b14d7605a847722654d6e325865b04f94d661dd83d4a6af0704124534b8ade4d2a9aac0b91fd14d4e057808c863f089418f535180a2013c333534f8172133a9a6c2e500314d2e2be8958a69302bc2664023836e008a9a3c8bd028e00629a2c679086e15e422d4fb1823e3ec282bc75520ad4d0e17282e71ec14d0641480ad20054cfe21a845a9e773cec35d42bd883e0ff215ac2bd0cb60ad299ec6950529483633f920ca6773c4438286530ed94ce63a9847900863dec0225331a66211fa99bd06109094cd60218064a3cb1b9c8f2533380c208f402948b3846222ca998c68900ca11f2997c1850acd3c1e2558ea325fe3c1c35284aea65b0f5497f83bb09514cae2a5894aa65300b429f43fb87f6451c1ff513b81b644ea02cc03700b1484e016921280b3025402c53278d0217aa992c2630ccd4c8e00481cca6434514033531f825210ac019531d884200ca928c10b24a14c6e1569028a59302d496453198e721ccc8c652fb807202847de92faa62f10b43418630850b0bdc195427b84f6194c1425315885e151a989c4a109994c4625883eaa61f060c8c5530d801a0192985c12f066d4c2621483d8a60f108c1ff520783c2481c0f2530588f6019a981c0b100cd3c5e0708f1703494c060588064a5ff0ee420e83d4898f11cc26352fd884e14fa97dc0a108aa016297cc03900b14bde3918aa4a5eb10241f352f3844e00ca978c12d25db02ac0d752eb84320cc2972c03725a7025403b52d1a31a03fa961c42107f54ac60698100a55f01040548066a55b032c0c980fea547010c773529d819a152294dc1bb05d93c3e78780e6860f3c4c07342fd860e0bf437451378f5e44da948c45900b14a1e01392778056151a928c1591ef1493e0748f0f9e1e3c4a916c71f0e3a0ffa90ac629046e434a8fdc2270c59476e0b29272a36f0ee475183fb228f1a9430050ff86063be2022c045008e199a87ec49102d201da10ac21523f543ae0b6828d00e9433e1d985f507d142ae0c89028a11309bc1694f7f88ea2b027aec123219d3b4e47388eb0b5223d25a8c0a900c92ba6058803295b712742518666958310ac2674aa58d521e0a527c4ab087a12a48b286ad25d928ce1d381f491770df48a34865946615cc2c08938905f1294253866690530a6c15286669037141407a47f181860bdc07047ad802202322a4c12901cd135e0158ed2876b08040da81ce8673012c14d808c863f02ec40d4305807601d202ec68704961b442ee85d90dca197c90a876d06721e1402e8a4f001a02fc18f84d7076a033406583650b0e152429183050fe24a8c3d68a6514c20c7452c47ad8f5a2ad456b831d15b51eb604e87ad02ae05640ae83ad15811fc6527800d063e175c2ed83db00ce02d449292511259148e13e82830166019a1dac687242a293c006831f09ae0ce436886e5076a1d0418844d78cbe175c2ee823500ce00a405981e504f90ed618f8a4f0d0e1b4490a876d0cba1b8c1da80d30ad6161a1dac05d063e293c37186e501ba0ed489980b517510ed6527831f017e017434386d1242a0ce43c2876d0bae176c1258757046a0bbc1da83d9084a148a1dac6e30dca03742c38147027e1fc218fca4f017e017434386d1242a0ce43c2876d0bb21774125875708a220bc18f83b50e7e1d0426b821f244a07e4177882908ee11bc92c9105215646dc54e85f5155120a63ab8687242a1b443b6833900ba293c4178785063e0ed405f873f0e82135c91282ef0496148a359c5e510ca221a291c9e1252a20a496644d78cbe1b943688283062a11dc55281a1252a43ac96643b581a6003432f86e50bb21774368824b062208d423d806308ee135c13e92a3076a1cf43599294876b17cc37286d10622092c1da8f5d21fa48dc93b8b6289af1b9436883110bae0c5c9298b50863f02fc00686d70caa1974371865f0dca175c2ee86d104960d9406e8523050209f423d84771176422418f81e524a600c401681ff0e8a0ed429f80fb0a2a0eb42549291056e024426b452388a2)) (q (ReplayFast.packedGroup 6 0x50e2285c50b11a5525e32d8280a92b0f441e2539fa73a4e7c2b145fb8d2e17ea87bc36f21ed22ae1b688aaa92719ac42c549187264312a47c06704f55236a0294071ea5522e26d87530ed61d94858813aa913051409d54878e461ba2a42c7530e463bac09d865d089a3ba244fcf8d113d520e17f86e8a903136c3a98521031e5146a288890a8ff1aac837547d87f21c9435291f4a8f71b6c3c14f4b9e962212a24c0b122d54f5e2d48f34a377160c3b65121914e427e7aa909e8c8b1d2432246cd89a64f5c3a68ea52891191632286cd114e3e3c46991ba8c8b1914890511f833a0664024808c9157447c455405b806e025402d4f758ea21aac7ba5479a6a23ba29ebc8b127ad452e015914a9def1d443558ef6a8ef158c36c8782a89b51341b353e9874a05149f45449a8922292a3ac72305a951ce21e8482a023404407a5471874e2a92a2fc37928bd51be9a8941aa8db4f4c8fa52779fd204b493b546b86f64162911c379241a22ec382837926760b8c3b683a50ca6488a813c4bb0b26409ca2d5469825a06ba886d315085e4432a2dc56f28b5519e35185fe9d371c348848e9aa17b1a1c02e90bca8cb109c1ee48638af6218aa31c72325ad518633f85ee90c712dc2c988631109517e1d193a6a8bb1c8c28e4ec39d862212831cac10856418aa2dc5931e69516630490caa36b18248da52d78d564b5aa2bc1b704fd51562208484a8a714b474d90b7a87e13ca27dc1df0faa13ec85b54519ea6513e32e86e8a89b08ec1c44f5385ca3d4aa25d34d0dd1512632286c90689511e35a8e66a88b1c7c887436386ce0d8c1718388879b177c1e65443828a0d8aa20c6ad095d50fe30483c70bd150f638e85fea8771b5436d8744a8731a8442c54378d561e0aa1ac66504fd1e7e387879e912707b444945f98d1e184438585f8a8671a042f4543181860382a17cf1301d550b622385669faf005400b8fd6a67f12e499f4ee9a276052a358c4471ee115d61e586f90ba210dc2ba866f1102213442c8ee90d62116aa15c0df09ed50a688493d6a84f136c3744e9b8dde3a6a9ebc6ef27ad509635684470ccd508e0218152a8430f6423e44f98faa0f1c27c44fb878e037c27d541f8d5a12a227cc6ef0bd60c4c30480df09f13a6e3868e9aa83b029404e8e1308e62f5aa0dd13b02a55066017910d805a18c227cd10d09f1505e25c86b6a34b1a4c30b866b079612e46e091a50d6d155e40f85570c86229aa0ac1df280a0044291541381de149a848c805108e0a4c35c81eb21214e561729394a8231a8c3908600a81f1d34433886d114e3e3c322834ca81b109c1ea540b9b6230f40bd8ce6a72b08e49ca540983d61802a01c7d5280617aaa03c011002a052a626c169189950168339095280710a41ea4a358cde19ac51a5401887a12129ffc01502a94ff689d8154a16f1c1c85b50c98e1e43229fdc02d004e0b429fccd6f1a3a05c466a53f78cfa21629fac22305a130ce619817b19b94e06670817b186d30be6178cd902f63622631cc3919c605ec6d64c0998c634140b48c0898c705940b08c6299fb33f46be8cd702f630b267ed38119fa05a46034bf59902326c0bd8bf4a7e708ec171837706c941361bb904ca7e3387c0b28cf28e5b07b439653ef87464fb61208362a7d7091c7a783649d5f1c1c75753e986ce196c33287830db215aa868c3a321a14f9e38f8520a7cb011403353e38a46010c14153e1816601aa9efc64b0cb211fa911d22306c94f7634a86b8a7b7188c9dcc71d0c0131866308d8702c2340a757c6810bd23abc2f551b5a36a17a29d5d3ab27720f527a4c0111e914f661d093a68bdb17ac2f6841d07721a041ea53d78e1a14b439753d5825203a29e9c3f700314f460188542a79f19642b553cd816a4cd29d7c21d275d21064208898a7970adc15a86ad20194f2611282d8a7274e4c2b153c7a27605329e2d2ff0bd2108c8f9510da21a1caa9e1c0bb05b14f061e184e4a77f3c347dc8526a77b0ba47548366a3e747cc31785e8a7734eac018842927714eee76b81f6a77307842f5472d8e161a3c30885f9205a1cb29dbcf4d09094ed63a584d511494ece2f58ea10bdd4ec615f93af815a0b629d6c2471e9e0d9a757c1d91d5d4eae2f791f303c13dc63568f70a75309041d08366a4473aa475d5119808601a275dc2e32446033475d91190621488e17191ab03c600b410f9222a09308e482453a784823c428f3c14523cd474e8e98103023a0c42339c6730de617929d2c4410acd3d4e37382e71ea615aa9d1c5650ace4e86271939f889a00629cec4e10896158a9cdc689090d4e662208f36a72f4404187539583aa070a9c9c6e30ccd466e11d827c9fe33aa48c3480383da200c9c84e91845a3fc2361c5ad02661dec3bc86410c7e1b0c748511b8d12468c88d82809d53003c009814c8ffb003c11c85228d6719ac30586b327210dc61b8822d05863aa47f887fd119540ee81d8f26a18b466c7c690c4a723182c7c0538f86521c3c39652598c9a496284bc42f212d429e3aa90a69f071d547c153838cc24e0a854c68121514b7632692dca367164c8d951298bae44a23edc4230fb53ac62cd8eb09ffb1d547fe51c18e2a4702841c707210543ae01d90ea919f032c4674f3d8d3a3cf28acc22722b115562d08554a1cf1a0487351218c764482435c5ad10d5) (q (ReplayFast.packedGroup 6 0x8fc7a354b985ba1bec45254ab825a00cc210948d885612aa3acc6bf0eb1519e007801302a5514e04384471d960fcc76654258e361e0a7d4c2011f51505601b8074a81f09b49b353bd8dd244ec2ae8152a36b02b416b5125820603f438f918ca1d7109c0568150866b0cd47c0505b8482416a85ec4d90b4a3cca339c67310fe414285bc06916a24ddc02384aea0a710dc42c46c3872e1b0a809c3a523d10f3620983cca00f09149de4f478ea65092750c09921d5179e37c85e68bf71c442fd4e9b8dea401a5d2c74f217928d63368a34913b1d547a346cd8de2414a296c0290c61139e88f80ad03390f3e390946686770f3c19d86ef0e1e1c9c170874d066624a4269852d0a7a3a8448743cf879e139c36244f98aee24aa273c3cf0afa0f3c2b6833b0e1e0b843a6889d088252b429a892912661c148dd868506d23a6c273892f125a1a8c2ec84d30ea64e742b1856722e61b9c27193510716006436681d9064e13e244ed26b079d17b601185ec8e5f06f40fe43cf86760f3c26989288c6b0db448743cf879e0cec393872f0c6a0ccc29e853516b6212e194890e8c6b1cbc19d87270a7a24a43c78535174a18ec32186350e1e1c143b39013216e212c433889d112e46d449585831249404e2e8892c8e5f1d3438782e10dde229445885350e5e0ca4809912513b5404e3a6870f05c21bbc452940f0f52215429a84f3078e22c439586090e4e1e3c38290131259503e3a6870f05c21bbc29a9108a80b1a8c39080230c014496377870f05c21d3445288b1224a53628dccf55112d4496381867f0a6a1bbc45294d4a14b20e442294529b83160449246c58af624922ffceeb1d5a0efa19dc33b079f1d5ca55433b867624cc1e786ef0e1e1c9c29a890f06521cbc45b8847295e249425e8dc10cde1e7c496892f0e061b1449394e30cfe538219dc5ff079e52b419d893309b61c3c3828535214a23e4a4286710b061d9c49284bd1b821e7c496892f0d46503ca5f50a58e0a1c9ca318901205a24bc35190a48bff0f3ca56833b0e461c3c29a84db0ea61c9c3c7870511760174343837d0dd2160c4928dc1125a17fca4650c7918e213499f46c58d4a1b122ffd415280a52e432d83f70bfd21ce0438ecc8f3f1a3c30891b88aaf21cc2e344fb9f1a3f521e7c92b0e1e1bbc26a856f0aae0f3c38786ef09aa15bc2ab8535295a1c8c3a882e10e9a24cc471910928c624b448087030cfe42dc34a902d1096219c44e892f299e516c351892529ae249a1e7c6ef0e1e1d34170908f295a1c9c471892d0cda518c3ac8901118e23141c686951156211c41c91bd0f3e243c47c83690d06419c27d90c7079e0f4489254e38d2612ec35b54d787f2535aa70c609206d139e37784e7221140b638786110bf240b47794f0d8ea21c8c37485271e1a537e091918d01f942de33f87030a6a1bbc41c8845216d53761e38609201d46e68dc8ef2a9b726d41618998a9b31c3c3978329238627522abc38f0aad535e77f947d037a181a7eac2e11fa953563d488b110aa42de85b8ef2a213174488491c2a1bb030486e54d384620d12366c6ef0d9940ee392903a940f165450346c58d8a47223b7c76f0f19534611c81f48ab33a947aa8558a87f163ca1653f789761aea8e2c6910d6d26c633789b0a35b1a749fb51a7896e471222fc6b7287e117a863d095235a469a2acd0c70ab1533e3378437236b12f48da86b6a71f1bc49c747fd83aa1ff2453c2e10e9a15bc2ca84d5114d470e37691c2945312ec25e8a28a99b028c7bc54c58e9e5312a65c3ab0335532629885c68d8b0fe42ff46c38d8a3a9c36154c79f1e23644118f5709b2169c3be863f0ab147062ca8f9ea0770fe42934f2d8b3e12ec2e3426b845e09aa319c2e1072218cc3ad8f2d207509ae34891c084b7096c135866691671a7c45951c78476471aa29c6ef28a50f3ea0a9067079e08e497f9384a07718cc81d4f2d917e19047648f2ca97b18440f687fea14b1d4ca5e90a4a98b1ab485e50a58bb24292a61c1df20ce11ec13d50378e4a40daa07c7530bb242949a882e702953e56170834c8aaf0b843a58133281e155c7ca54c181aa04126e0c6ef07963702a04c6a30e425022a5fcf530e0e3bc2a47c66d0eb146ae1718315019a46aa847c5d1211e4142a14c3f307893a861948b5b28510f3e84a9415280a419c0ef823d079e3a847638029291d40de2f492ff206d52f62ff82e51ea60fdc76550a589b64292a5dc4410b0646ec3698562a973419ca02909503be3a840088029044a523aa5bc013029501f6014807d2031472626d91c91d3d3a6e2e98e9aa96b463408254b389b615aca59813a8bff1c9426d85270a3a17fc07c93149d37184474d4fb5911e3ed47c054b38882163a92ac12102013e5692a834c914f3e5489088d30c76229a273c4e71b8146f6117836f21ee3e341a24dc18c2e46f46e054b18e9a08bc9fb54af8882160c77553f7886a4fda8e4c72507f247248ab8526a95b1c9c3c645f983da17e2a55c7270f1d503e1c782e10266503aa54c70506f242d2a53c6ad28dd52969a88152a2431d2c3ba88d32242234274dc6ef09a63a6aa29c4d328a5528e0219302a3771a148dd54a1a6a2052a795c8a710ce154227bc4f71e561542a4fc0870d5a3dc433282baa93b056c7bc549ba0de1964775549986de227c3b054398872) (ReplayFast.packedGroup 6 0x1040498088902f4a1458083272b560c645b88aa716360bdc37286d10626044c10285d70bb226d44ea89d705422a2404b87a71f52205c125832b279218345c555af8bae176420295791f162e2aabcc4052af21034ad6d53b17014a1618c8b71063a2b0c05b9284ab571b94368952d06224aea316c4050c5a464aad3c31d06322b0c5b8811f031203f2969c18b1f2543f602091f89df3010478c487d822203823f5d52b0496015a3dfca8900aa055c2ec85dd2b4e3be40c7818515862e2458080c1154e21f43dd87eb166207f414387be90fb00dc2ec85db21fa4b4c5c1848b092a0af45c047eb8fd60c7443e8b54a1ff0f045c04ef9817e3fda43ed0ff16ca21f477c8b1b05de095487747bf82ae2a2404a94150f7e20342ec85dd03f23b6cace81ff16362d0c12882caab4f195432f95a7057e567415d55a986422b0aad3ca8916e2568c05f80551fee2dc436b86550f0624d4aab95a5872226e2ad1c5d90bba0a1c14881fd1661568604b80a31509566eacd815902b629ea55fc321157d567e5b18319167956762ec85dd042e07e2ac6d58d15f14ea637293a8ab372adc0b68a7eab3317742ed8049019a0062a99c35307054f26a9993c8ab2f17642ee821b03f1565603a95938f6e1f7c0d2559195762b3c2fa8ac4ab1f182c339558da48a2bd2ac5c26d05a5562632a865d0951561e1e084a8ab0b00bc0188330ab0704ac198802922d55606ac08b8caafb55f458152478bae176c9235581974617d459a557f82563c6aabecaf50bea2c3aabdc45107b555e62098419170955de58d83b516613e7e0938f9eaaeb04bc3a08336aae717642ee91feaae30ff45c0556f9702177c58e556d8bbe55ae59084ef153555a6535956794e213bc52b55658e82558e0979561866e00c42a353a9aaae4ea2aafc223278555763a08332aab70c0c9205559a4f22c3aaabc13d02823cfaaaad4ad144d43c639f90f0aa6f54dc5a450218bae17642169020aaa7062c76e5551871a27d2aa7c0b922d55536217862d844a18b2a95c5d70bba54aaaa5ca6b08ae2e0aaa4caf7049e2beaaa3ca6716ca11545b44a7d956a29f40b08ad0aa8b086c0fb554395aa2b641288a5aaa8310bc316553f96962c8c1288a72aa7b082c1078b1288e709fc1c243d788e60f5aa9dc5d90bb614541ff55399622177c59841a7823e069a93cd27915e54b369668afaa47f2abc91f8b5eaa6f2a7c2778b42aa6b1b5c37186e50dba1b440c481851ffd54ce2eb85d92a6300ac014862a935f272c16189aeaa5f164450c552d8bae1774133952b843a078a944d289176154a659185df170d549e24283daaa4b122c0474fc781a63f1aa91ca9516fe0a3c5a75521a50e547e21584ccaa3b10b431650b58e0242d2a8dc0b727e93e862158fa0a89b270416189a4a6db51341b04fb38c964db2214c429265922be38485950ade1bbc29a9041115d3e7e18183308dd71bac7d94641888e19022bcc6a9087a12ca2abc5730aae3d543cc8f9f0d7e15e279ec4351e79533e34e94ceaa33108421584a8aa2f3dc4a848872a77f36c42fa8d9ea7474e7476593a29ec70e344e445fb8db64efa192c71103da3d8c1cd88d511a6222c40783250bf5545637f9514a7b74f6c341862300464dbaa8ac6230bd9472e79f87530e021ba427091cb0031544e2dc8d8aaa231aa4a87d4250a7954363b5878ea9fb1a1c3b654f19122196483751c989b6111ca7891c89fdf1d2c8d986c728711a6e0ea94fc85271a6c14945798af23fbaa63c15b18d5190635484b28ab3169c26c94c70ab20d3446886410ef9542e21e9440aa13107c1ff544b8e021d4c32e844d2895513e3a9944f0ad55146380875309b61c8ca28464589a61c4c322504389aa410aa49c449010612ca7eac5d12925118e05a917488bb118c31b845c8c5b17642eb862c90ff3a6c43f85e69fa70e448ef4293871a3f540f68fd30525541e11081e2aa0b011478c50798ed241e435c550388960f127c1c3771f05509e3a99426aa030664024819ca4c3130c9304a3f948228faa7fc701061e0c2418a54fd83b218c678486070c621802a7dc5bd1cad534e22084e48bdb1c8435183cf0bda18027c6cf8d29a553e619d89eea9ef0cec4f346cb9e0a07ea30ec33b13d1178e1e4861d0bc50d2e099834b0d96154aa7ac35b048d3e0e7c193f2a82f1a4ca0b54f3837209227c1cf83209953c635283f92076063425954178c2e505a820cf6d20812286a2d84cb89962282a77c3f3095153b6731816718f553ae0a7913304760a021a4c3970691129633284a5057d4d1682888c51072231c42684d50796417c9a285b909e5504e269852b09e5431e3f68816864b0c941ef9412910b19ac2c083cb218e3a6a424c66b0ade0f2c21b8885097a2122453c715114d4cf6161933c9d6f13542bb8f28918312ec8cb88c11d6d186e30d8806a9d3163c7554f178186044478b51f587ea47d2319c7150c6518c621182210c61476633691968e0b11042b547018e021c143c750f78d4a47627c1c35b1f064f8c0ea8f50913f227c87b54e787e6149a7d9c70b0cda18447d945ab897616aa450c69d0b521dd231cc5a70c722282490c33b1241539635484a8a017012480554e188420ffaa6cc71f0e89155637b8554a7fb4d449fe52f3885a4bcaa6bc44710e553562cd87131eed533e3848774a97f))))) (q (q (q (ReplayFast.packedGroup 6 0x17413f935d170e1ee62be891c8f53017c06f85d70bba56ac5a187a903ce0c5c1258e8f16620b2c143828d20522a223d4c05f01be56ac5aa86e50da20c44395c3530caa197c2ec8edb16620c745618fc705720ea229bc05f16aa044c40a87c50656038429a80c1170a455c56140c580be2d5452885cf0fc61f9440585e31636031c17780c4818f017c5aa80df2b562d0c10781130bae17642ee85db24a6079c18b81e51716092c5988031229e0b2c5c0828d07fa128454440c580be2d5406f85cf14a2178c58d95ab1686083c3f188150fc21f0c08980e10656030406380c50e1e1bbc3d28ac3114a14dcabc88b10e55178e3f188150fc21fa43e1811304160bdc070832b000e031c062870f0dde1e940e581cf0f5219dc43d85e2896f05ac5c4405f8bae24b42ec892f00be3b843058b8a87db09fc1bf4201854242aa040c05d0b1d01d6125955e80bf017c4ea8b4280df1dac1c2405f80be55fc580405f80be2a2403a8a6b006e01bc3f49573166206bc0408b830f5e04443f58b1b00b208043d287bb096e059c1f68b70896f12dc03b43ed82ae42340ad8ac3204a2b8a03ac05f1512088c03787e92ae62cc40d780810bae177487680b3163608041f6826d281e0b445718287007645ac580811102b61e943dd807487db17742eb90ed1636088cab98b3100de1fa43e180df0dca1b445b2831505f23eac12591f900862b8c06180e1021222545614337818621f202fc06f0fd255cc59881af0f860fb458d83371602044402f80411e7e02fc77c8b6508170be4070405faae62cc403787e9035e0fb419b8b010f5e19743268a6b0906102c125805d00be552c2c78b86881702b411182d887db088c03787af0bae177491281e321da0bbc1258a6b226e4acc0848ae31f8e2b0a19bc22300de1fa4ab98b31066e43945b89113030e56a219bcb31163608040da812b0446092c7d181ca835f2e0c2eb85dd014e026c0508b43151229ac77c90ed21fa2d9458d824b1f5502062028ee480df55cc3e680df16620204561810921e2102c3d0806f170602847768a6a80df0cdc59880811586042487887cd08161e8404980c1035e0a1c04987cd107a10ac20f842d170a2e045c5881b0a0a17d40ab806f07da5494544433796620204561810921e21f3420587a10126037c19b8a6b1dda1ee45c14eed8dca175c2ee80a7013602945a18a891602088c8768ef902563bb23dcc7cd0102102c5618b310fea20f40d7842b083e10b45c28b81171614143a1d17f0bea00241f541af96620204561810921e21f3420587a101821b5c37286dd0bb21b440d78b85243e0f045c0881b0642055c5b8908d1686028c89e41af96620204561810921e21f3420587a1035e04bc7dd815706422dc484695b71685102e56185d90bb61014772840b0e862e2c2068b8107fa0ffc25084ff17122a240bd8fba8e87089c3a1951c8817101436b86e50dba1764368840b17090cde59880811586042487887b9066d102e205921f21fd1ee63dc802b01261e8477280af01722a24580816128293b962eb85d92b5e2e0a19bc0811586042406087cd066e055c5c4816522790cde07a81afab4e2e22040c7b902423b945b8954f01022d0c0d78fc314d60cdc54481930542022400680fc9f8702045a182230242037c37285d70bba43b44378eec866f1ee4aa7808116860cdc202812125522cc404a941502ae040c29c8b85022a56ca19bc1af04463f0a0d7c5d90bb600ac05680bb01662a245c18a6b00f2122c247957081033b945b881211662195432f85d90bb60b0410183370572064cadc81af0056020405580af07fa2c045c18b81022249ba0d7c1211dca2dc432f865505820cdc15c81932b722cc410185d70bb206bc58081110f421014abc95bb23f506be0908ee516e2197c32a82c1066e0ae40c981aeab73024cadbc0a3035e2c0219bcee516e20cdc049809f014602645358b01151201040c48088866f2cc41018ee516e2048419b95b92b7656dc3d055bbaaf21cfc5c555b99dca2dc42eb85d92b721e84202957923f747ec5c555b9824256de088928316010cde0908029066e2cc439f8b8b2af23ea408a87411709553e7728b7102422cc42eb85d9050e553c5a18203051a2a240c980fd001a02240158093015602bc5808b8302221e84ad7c41523262e143a191faaa9f0a1c1118b310bb222d4ad7957505ae2e2c5c28093022a3ea2772cee51686553c4eacb830bae176435a89d51715553e5988ee51686080c09085d91dc22e2cabc954f0f42024c051809916022a240c381aeaa9f0444aa78b009dcb0e2c36b86551dca1e0c49a55b3a1e21e82772c2230716048459885d9116a56bc5c583312aea081c5c281150f42024c7728b832abe56cc8268b812b6b17d41c889eeab67107c0194ee5814a028404d8b0114d62a240c38ee4ab63063481450f1840e43c45c555a789fe17642ed85030a122e14a708b80a11b055c8468a89015a0a848558ae302b244f676e8b00a11b05ec5c44fa9840e1e824eac73f0c4d1efe54481570f7e505489e80e0902f2a9cace8b310dca17643688327060a56ac0f68b1b06260bdc48c43059f52205c102831d06322b0c5b880cb119e569c0ab8193031e2c045448ae3022e275484683049f5356bc4ebc31d1585205e18e8ac32b5e205a4eac097013a2a2453581930542) (ReplayFast.packedGroup 6 0x3c2a3f2c30b24a512b62ee85db008200640c3c6e30dca061c0c180dc887700042ec84ad09163c74925842508751f3e8b3924a8f870e4449a47b9821243723d3ca6d092a29d2256c7b9095914de32a865d095d12b60009269000212b429b8000895b01b432a865d0bae17643d384ad0f862e523dcc06d0002195432e85d70bb20f7c3dc853724d212b45d187c3928e182c4a247bf8bae17647c547b98cba0f7c32a806d096a12b449347a9816251a23d3c6550cba17642578f1c87af175c2ed842507ad1e965d78b910a122b2a21dc43b1742123c5c9472ba4421cac280850315891cae5c785091591183e069921a8a9b1cf431345378bae176c98444b783f22ce221dc491092a2e3202bd12b00ad106e210953a87c315f42b78a4a876f09fc1c4431788ee163a0e8c0cb1e7d06be2eb85d925150316973806480731dac3c5400788ee4dda000c001000e2e1c5c485b5170500060038b871712000405c85b7160100060008aa7007204a40038b87171216dc0d88b008073001c5c38b890b662e12003cb8900022a9c0038039253a06ba01cc0070dae1b8c37286d1289e031437286d10dae1b8ca278ae3000e2e240008aa70072074421581290a7e151c27f83171602057c3a08b55022e000455392db0b122b0c3c287cf0b2a24d218bc12926c107460038b8900022a9c0d7cb850b762c0406fc12526c1031e2ec85db2a1103162c3847714d5001e5c18b8900022a9c36b86e30dca1b442de85b916022e1494e944f000d017e0c392ec800f197432691830b12161c006805d090641fc0324001800e0002010c1850355001e02f8b5501be083c1058b432b562c6a000c0211706017c5aa811300022b0c06080c514d6031c07087c7000e1fb40d740c780be2d542eb85dd05de0bdc17a8b1b16ca09cc0f340c580022b0c06080211706017c5aa81130bae028400380e105de0bdc58d8317063a2cc2003c05f16aa044c3e387a723260c74acb8b30800300845c1805f16aa044c06f80c5018e1f1c0e887a10fd2000458d82f70fe2038457180bf000e072c90d8a6b04a2205c5a1400180422e0c0e880c500be2d5408987a10f5e031c3e380df0bae17742ed95ab16860f8417780e1017e0004061801915c6010c53580570496541c1db43e180be037cad58b4324a60ede35a8b8a83a3017c5aa8093014e026c05080a516862a245358b01250a01040c38b31053e0222063c02117061fb406381af814e026c0d78b4315122cc40e3c217034f0a7c74b40c780422e0c062805f16aa044c3d340c5880a105420495ad1709008602f8b550226037c37285d90da203140108ae30186031c177831301c256ac3e087c70f922d0c3db8819034e2a2404c87a706561c9c76d8b311d422b0c92d95791715069e057805f16aa031c06f86e50da20c4c2ec8edb16620c6418e8b711586064c0e381a71601071e0108ae30186017c5aa80c705de037c37286d10626044c07087c30fc256ac1db40c780422b8c061805f16aa044c06380e10f861f840e38b0103a20ede5a180a3034a057c5c441d180be037cad5802115c6030c5aa8113018e03843e488190f8e1fb4062832b24ce56745c586172aed071e02f8b55038e4a14ace8b30838f12dc58d802115c6030c02f8b550226031c07087c70f662d0c0e38a6b04a20c120e3cb43096e2c6c05c802115c6030c02f8b550226031c07087c910321f1c3e080c5096a19542eb85d903a223dc48c891726ee2d440328537038e11dc544803526721e445c38099122a10ec3d3854d09d60f841db841a83a312dc58d802115c6030c02f8b550226031c07087c910321f1c3f680c50bb2092c0e890ef1662246429b9597171514de02f8b550226183419544b78172017c5aa85d70bba079418b802d16620c7418c8ac325062dc2182c039013e015a063c02115c6017c5aa80c50226037c36b86e30dca1b742eb85d90bba176c36882f705ea2c6c5b295ab03ca494c0f38273168600c45c5824b14d6027c95987b10f4a453cabc8b8124fa3ffa010c05f16aa175c2ee8021160202e406382ef05ee2c6c8a981e4818f017c06f86e50da20c1418980c716aa205c58d8a6b0cbe19345a1827f04a223da182c0211602031c535830500be2d5406281130bae17642ee84b724a6079c5c5824b226e1e8448c860f122d12de0108b01018e29ac182805f16aa044c29b8a89096e06145b895a30f7d12de02f86e501be1b4418895ab00422c045aa872b15860c6c25b472b8172069a29bc05f0dca037c36883112b5600845808b550226060c7e38b891586569c86e817d096f1cac5b840c780422c0405c805f01be1b9436880c706264014188430580be2d5404f809516862a24942818316620a7c8f540c780422c0405c935d170e4cd402e87b88043017c5aa811301be0084051809d012e2d0c5358a892b56503c7e385f317122b0cad3816521b9008602f8b55018a175c2ee802105de0bdc17a8b1b16ca079c18b827304962cc453580c700ae00d479f80d313ad031e3d887b5101a031a062c5d70bb207fc1098b8b085a18aa010c05f16aa044c06281a5096e2dc40ab85d90bba14dc3d888090f5200847e08b31060a0a1c9b28a8902d22e223e2c24b05a5008602f80df0dca1b441898b1b16aa044c5a187c500424f34535402184a2015c89b800300421e823e2c65f0c9a)) (q (ReplayFast.packedGroup 6 0x2aa42ef85f50a12290a09acacb175e05943d240e189e2000201fcacf164e2ecc5598b6f172a059428482f921b900f636b86e30c1e149c326854d281e1b443b68001243a19742b1813100823cfc0e380931efa023409e92d7126a00f401f80e124da2aca070c0010bea2aa42788b90807f000454e84f1167100f62ee854d0bae43b400083c70bb227bc01e803f269654a201fc5d907c22ec201ec5d70bb2290c52483910e2a0b842ac400380823cfc2a681c713aa17742eb90ed01261b5c37285d90fa600f47be808d050e0a84456803f00ea038400192d716222c7458c95b51269038605f80010cba1b8c2ec8ab515722aec5629591259206d41d9917f13de15a409a87f480eb17642ed82bc8007000401f85df0082024c01e808d0a9a3df479f81c70dae1b8c37285d70bb21b440e880fb289e4b5c063893500062ac454e80751551000e0208f7d0dae024c04692d7126a1b9436886e3289e00042ef81571e7e02fc0e385d70bb2000c17c8ef916da2cb45b380759f5a17d45244003803600742eb80e10f821f1c3eb87ed076a073c56b8b3b00063eb409b403f8a9a0104049803d011a0a843e98f3f017e071c4ea85dd0bae43b400d8acf167a2c9c5bf81d115661fdc07087c70fda43bc03a959e807b1f4c0208f3f017e15340e389d50bba175c876801b003e007404980010dae19542e7848b09421f643e28b95159e2cf45788b2714a60ecc0e889f702be06d4559878316fe24d43b887730fee03843e087c710761f5c3c887ed07ce00fc01e8edf076a141c2d388590bc204e41a187aa8fef2acc2ee85d721da2c9c17c896310de2dba3e2c5dd0a9a175c87689d500823cfc05f87d3091612843ec80930fee057c3e247f7838e000436b86550cbe1b942ec8ad715aa2ad457290cf036a27dc2fa88430f060d9c56f89ef0fee24d41ca917e8f8b17742a685d721da27540208f3f017e1f4c24584a10fb21b9436886d70dc6513c0e3809300020f1c32a865f0bb2275c4fb878306ce1f1449a898f2a72177cab795b51631263e2eb8595131d27de0c982a10111275e00085d70bb22ae4ac892c90bbe4a0452447c5810e17742a685d721da27540208f3f017e1f4c24584a10fb21b9436886d70dc6513c0e381a10036195432f878303320d9c49a81d113ae2aa45998b1d0f8a1fb43e380e10fe20be45ab886f16cd1f1600087c526e1275e0208f3f017e15340e385dd0bae43b400d801f00020ecc4eb8a9d13ee1f0441d859b07cd27de0e385dd0bae43b458880411e7e02fc07087f105f22cac4378b2c93af00041d985d90bea433c4f7883d026a0e4458c41358002175c2ec81b50bbe1e4c09a8a488fb31b9436886d70dc6513c2a681c70126000432f85d70bb22cec5928aed159a2e4c5d981b50fb20ecc2ef85f5219e264c524883d03261e4c1b3813513ed275621687be8fb3055c0ae808905422dea3e9c7d302b2059457647d38a9a010479f80bf259227540e3801b003e024c00087d3011a122c25087d916762ccc1d98509102f205c07a47d98dc61b9407780dd017e153404987d924e61cac18e931f04462d842848b568fb3153400f87d1107e1f642db8b928fb303bc00083b307ce433c284872b176610ac3df47d38a9a010479f80bf0dc61b9407780dd259227540e382870542291c3e987d90fee275c56b4a47817e15340e3809324e613fc0638a4706420c745b98b531036088c0938fa116ed291e05f8b2f16660c6c40d8b2b166e088c98f47d98a9a0a8414380411e32071c3e987cd0fee1f644eb8b2f165a0cfc2b7813893af17742eb90ed003a024c190831d16322d4c0da82232042049c0f7803316fe107c2fa8b7293ab15340e3809316722bac0ac87a5011a0a841908b788f4b03bc00d801f0002122c25087a5172203d41d988178fa220fc1f3454d8146205cad080a5168e2d342db92cb1695069e2eb85d90a9900060009389034d24760568200922b55cc59443d78f421ebc97c41a7834e00041eb924717510f5e000926907ad22962eb85d90c5521f61088209041e2c9c9558b6290f7089c74a43d78002175c2ed864d07ae1974a9343d7834e00041eb925690333e9c4b0481781460274531480d88ae0162404c11716b91f3e5478a9109d629e21a0c0a506811e8e32a865d09524a9221dcb2b157e2d4a20ec0ab03610b460c58782834f00043e7843b0002175c2ed8a7f261249a495a9389160e2c142eb85db034e028452e8a470b7e2c220d3c1a7038e2bd405688090bba176c1688a5d008200640658ab706420c7457e8af9054245a2168cb0505a22be457a92db24890b46587841715e6083457a880d0f461fdc02a81b50cbe088c785841d160645fc96082871f3e468c168480da7122c1c08792e890132c3c58284171532202452e80a1256a2034089811515f243ac583480d834e2bcc587820d0bae176c3d087af101a2b44abd92f8901b071c57a80ad1f8e2adc190820115f9202e57e81c715ea0c8455b4809a55e2c1423d9389161216fc58341a7961e069c57c821324d22c1420b85d70bba176c9c48b0702364ad4876952b14ba092c1ed80a108a23f2a0d3cb0f24d22c142eb85dd043e489495581e305de0c0454c9389160e045440481a708f64aba0d3c24b082e197c3268a5d0502028489b8fa9034e2bd2404cb07153213ac58447eb844e) (ReplayFast.packedGroup 6 0x2af404f8b490a0a00041d98095150a000c57b80930dae19540c39599024a2b640d480c902ae062c07080bf1699061e04f8001078e54da09cc13501ea487c0638003012617644ea81392b3a061c55b8b072afa2c0c282894e830f3b7411186d72abe0b5c02e92d70f1504e609a80f5007e0254001959d0dae27543688745243e031cac68187039e04e4a9581cd80ba1e3a09cc6d70da21d142eb85d9027a2b245679591026e04e209ec6d70da21d140e6813c839f567454392d30875073600083c70bae0c745998b3d2a7214143948a44830f56744ea8125243e56ac063818700022b242778a96830f1b4436b8745027a00042eb956b09de14d4559928f0bbe291209ecb5d063a2cda09ac03f013e0254050800301262c145638a8d168e071c59a8135063a2d6209ac1c7166a2b1caa9813481eb00fc07a80a100062c1404f91e3168d03d60498fe901e904de00083c70bbe54e4917831d157103d601f809f012a000c53f8af7007a000c4ea81c72afa2c3c5818ab70856024c00083c70dae1b8c2eb85d91616149c2848a4324f2054410e95ab02523e8201fc0f5007e29b40018a5d0dae1b8c2ec85db027a148409b842107fa061c52a809923c6298a0c3c00314ba17742ed81870106006209eca750dae1b9436e85d90da2031c1e08a6f084216e45384137800629740928093036103d601f8a6d0006297404986d70dc603d4a34852081eb1b5c37286dd0bb21b447b483c0807f296400086d70dc60f7c1d9803f14ae030453a85090a4e03d409b813d14aa05ec24a80e0827b142400083b30006297404991eb201a122c070817d14d20ab4530831d1dba299209bc0f50a1200041d986d70dc61b943688a5b289e05c40708593131903d6284800107660f7c0018a5d0dae19540ab80e10f4e29540c580bf8f06167c49a403f94b203d400083b314b200fc537809b14aa566452d80c914ea12340b880e0807f00fc52a809914c629d44ea8a7714aa0f7c36b86550cba1b8c2eb85d9092a149c2598a390c1628ea01fc00314ba049400083b314b2024c36b86552b32296c064803f01c229d42cf81a905a224d201fd59914b605c453a4003803e000404e80970a9a000c95f8a5513aa071c53b8a61007a29b41d985f5007e296405f8a5b0192056409b83eb096249ca09bc03d14da03d62848a74817f000401e8a6d0766566452b8a7502ca14249888fba807f0274001809714aa3f1c001809d0a9a025c52a81c714c24afc4ea8a77007a29b42fa80010dae1b8c32f86e50bae176452d803f023a02fc533836513de0cfc5348193255a147453a8fa102be08744c985df14bd02fe001809d0a9a025c52a81c714c24afc4ea8a77007a29b42fa80010bae1764a968a5f0bbe286a01fc09d0006296c2a6809714aa071c53092bf13aa29dc01e8a6d0bea024c36b86550cbe1b942ec803f2a5a02fc4fb8a6906ce27bc3c187c2817f000c04e854d012e29540e38a6114be06d400092bf13aa29dc52b80c3007a29b42fa83b3003e003401a80bf14d205740058795106a1f7486783eb026e169453a40bf8002275453b8a5f0bbe295c37285d70da2064c8118a7514ca0c4c0af82f712dd00fe52d81c714c2275453b865f0dca1b445338365007e003405f8a690326408c53a95ab061e17cc0af88de817f176419f815d13de23842fa808300ea29b201fc1c714c2275453b85d913ee29a419f815d13de238479f85f501f6031c53640038a9a029404980010bae17642ee90ed00060d0477c8b1f0082071c5b48b35007e177c5d180bf027a03d44fb8b7506322d648ac8ba8827b17742eb90ed163e48745558fab04964d9a07ac0a500062b1c2a680010bba175c8768b1f007e177c5d18341038e2cd40208f3f01261b8c37280dd01ea04d61908b7481eb089436b86e30bb2176c15087a3260e3bd40948520817f029400180010bba15342eb90ed163e00fc2ef8ba30682071c59a80411e7e02fc77c801b0bb21fb43e380f5158e0c7445a8b5881eb04d45b4403f814a17742a685d721da000c58f8341038e2cd40208f3f017e3be45b4801b007e2dd407a87ed0f8e0c84563813583a2102c55540f5836a00740e6824b23f100fe2a6803f044602942ee85d721da000c58f8341038e2cd40da80411e7e02fc00d801d01261b8c37282a113ee439485580890f462b1c06e824b02ae3c2c0e68ba108421f9c5cb87cb0a0603d201fc003014a15341a081c7166a3be45b485dd0bae43b458f86e50bb21b445ac830f05e6277c18c81ed16ea0a844db40038a9a567404b8003026a00fc54580010a9a275454a85dd0bae43b454085df003e007454185f5027a073c310888d0fd2557c1259370839f088c2ee85d721da1b94368872710de440209eca8f152a1b5c2eb85d90da21d1454381398e52293209ac09700061534049842b026a29ecace8a8302a20c745434135885604d40008097000600fc54583b30a9a275454a85dd0bae43b454085df0126048c0a88033150e085c54185f5027220dc1e68451245104e600f801d0fde20cc1da83290c4104d6001803f0caa197425940e18036007c40b403f812e000c20f916f152616dc5484003800600f6250807480071534001940f26ba000490e86e30c1e010479f80bf038e27542ee85d721da006c36b85d90a4e00f401f813501c22a5c5588a9b153a))) (q (q (ReplayFast.packedGroup 6 0x4e2524c0430295291e10f8330948b3c4c9ea4305813e080c7de830494871d543a9814e8c731a7c31c45e19486178470984551c09178622c85e094872f5c5ea845317a1113e140823d0476052a028c051089d28ee3a8948694731b8c36c86df0da652d2201c4e109b6100a50dc6ab0d4607da4fbc42b1f21277e37c934493af1d2c82141878ada061a168c20d05a126deab680008bf71b9c2fd49958cd6505a31cc7130c71253e379894e932713bc00047c18ae21f021cfc75520b504f61cf813c914b10b4452498f887a4982252c6ad0949030e06192c480a71124029498d89ba50a24b8c095282925be380907292c71c0482b430f8e020c3a18ac70106290c4638083108f3f1c0475d470b8e161e7a4a7c747211d200e347880292271c048e948c1a4963bf245ac72521ed22b63a491ac91571c048d548958dee22aa446c74b2871220e051941c90e31bc486445758e9615d2383c707280521be3a99392908b19749c148438cde4cfa002c17b021203042848005252520fe4be897106de259a41bc6fd0ed920ce0b3817919bd20665e48da308aa365a40bc73d201d203e2df8da48d3340247e68698901720e4a0947f7905246d20e3c0d323a240a20dac1b5038d0c4e38083128feb121c24284252691152e2a584571271178e089809d0bc63c521f3c8c3121d00163de883f00ee00141f347ef812a1e5a3f6d37700ce09c402247e78c520c7a3eec6ad0e4a0fe43038873292607cc7b08ff901f6149a3ecc7350e7644ea3ebc40f082e39b209cc12902710c8e422880f0e1e0ca49c783230c1250223e9c0491f6d1f3e147828d1bbd1f166288c47051631a23e0c4bd201216447b6887129911eb6008801502a51eae05791408f4f1a2411e806104fd1e96373942900311e8e09091250e020cc23cac89521f21c0489244fd831e4092029c243010a014a27ac4fd0d7e13d23c9c09d24a11e46325865b05051dce61582911aa11dc661e828d1ab91d5e33284828e570b0c74847298dee523a382c66d292119d61c690c48c43059c0bc8cd4852708c4149403d807a31bc638848d18d917d621c8f2f28b5178622b8e028b9f125489645a5993632ec2e28cbe8b1b0aec79182b48ad3472474f43b5876a121a2acc2531b71153626c851d8cda46ca1a5cf890c8e0d2a0b6c17502da3392283cc3b02e23002258cd4705f235ca256cd2121aa336a21dc6f50cda3ada1a1c66d0685102e344827e87c33fb46d743b5887a13321cbc723221d0d0e2cc88c0868339d474084ef19790c5e38586111de5015e01b809500ae5052168c5df26460f320f7c0af03dd0806057841f262507be20f84a10991073e057841f09421eb41fe41c7a32244bc3f841a9939604f61cb89b88273438c380830681ef1d3c3aa83828103097c82540718cea220a01fc58f0e0a162201ec03d1ce6123c735403d892a1244734400b8006002c55b803f012600041e3865d0c9a00f4563809b14f64abc5a8847f0362049407b403d8006002c55b803f007a11dc04090de807b000c0058ab701263fa40058acb000213a4564400b8016024c7f4803f007a04e49bb847716a206a40498065001a01c400585d70bba487c8c180c7036200bc01681e324be22943e7813d01322cfa0d4c03f007a04e49bb8477012601940068071001600042eb85dd21da2754ace8fe9243e460c063813d16be13c455041398016024c7f48138830f19743718563269504e601e813900020174005818726962e9c27780df155d061e371865d0ac504e602e803f062e00f2038c00b012645aa01ec00b007e024c038916b007901c60498001078e1974371864d08fe437c957913300ba15a44328b9b01362a4201ec00b007e024c32e86e3007a437c899805d0ad6163201ec00b012606c403885dd007e175c876803d001603dc096802f0dca1b4418986d70dc61b742ec852107821cac0d593fb27520dfc2f9891281ef1b94371805d00c2162479f80dd027e06aa038c03d001600fc04986d70caa197437286dd0bb21b4403880bf095a448c0d48f69025a03dcac341358dae1b8c37286d101eb513c2c44071a5be2a1404d8b46807b002c96c803e801700fc00186e30dca175c2ee813901ea000c09c8ad1019204d43ab803f0cba1b8c005800d259215a40388af7013229fc01e800d25922c2458186d70dc62c2c2938509265501c6371865d001a4b242b48b0900020f1c2eb85dd21da2754aac88188017000c568803f0126175c2ee80bf14fe026401d8af721da2754579959d0016031c20f921f02a25632005c00100062c0c1d98b0f003a2bd4abe81b500161e4c41a87f5219e01c40f74139807e486c0008003007e061c582935d02722c220c3c0030126071a09ac003012604d40c38b05038f026c0538a7f15ee08044054187807e04d4001800126ba2c2490d8139819a13c454c4135807e000c0498001078e175c32685dd0da204d409c80bf14fe026457b90ed13aa55640c3805d26ee11dc3b6886f05b2085cac6418795a2566c2eb8197132904e609a8003007e024c32e86e3001a0194964805d161215a49a54135800600fc37186e50bae177407acb050136029c53f8af7038e02fc8768ef901ba03d400181c715ea024c37286d1061e088c19092b715f903d6920958c817f17742ed909c807f00fc04f80f5026a487c0638139168a) (ReplayFast.packedGroup 6 0x329e6538e1f0b7a384a653c5c30b6e3852627c0a900652c460b68b109753441c8818c4e970f2ea45c38bf2994b0874111831297ef30ac66a817b1add1886310816119e12ede04e8097176d2eee6558bbb17ee173c6534c9f993e328418c8ca499c30b94173934d27a60f121dac3b5099d2f463278661090929a6534899e95cb0b0c4e342cb841e0b2c0868ae492ef04445e8497392e625f44bb867912f1280e25e8a02859742b41654cbd813230d2501ca030ce627f2643c1f91db60c52642c75102021dfc8c64c6d8222069255bc251156d2ed604c809f1769311e3a0878e987b4b5c04649c3934e0b0c4e14c1b88262d9a60ac16902c2346a600d34d003206dc18a4bdf82d205846444bd1822a04246704077ab2601da5e7c10b0232321a5d4c16102ce32125cac5dd0c9a1b94850831297271d445c5d31902012e260578b44970f058c5fc4b85997216dc65d4b83851e56525c0c0b5099d2dfe091810096f7063c7b24b77819205c48b04b7594d6272a341c68316e71bfc2f44b718d0e4c0c13f4b698b3654ba5b3c7970f9614fc27f8fba96cb04b497e441d825a10725b0c7f30f752d5e3a8874f0f152d562c9859f14312d4e20792fa9693193432e8482968f2d1c5a48211040637525a4cb471b92081c6f94b47840a084c1078dd08f93480451c437382464c72142c20b05090cfea18833f0f9220b41b94a559be238c435a8e38915f1354457495789aa296a440c36b121d21a66638d2102c2307235cc3991371179e2f3817302ba05bc60045e7895a056c0ac8c0a82db141c0b6815902be30522f2c4950009172e48f88e3026624aa283c5cb02da141a2e5cc19198205ec694452f89e2344222ec4bd124910e635494ee852b15c4857425992ae235443485e705fe071444482e504b2541c78488f911021a443a686db0daa08bc338892d0ba23f5414a8439296224ac8dd8924852b249c8a3892f0c16179212cc7c312ae234c434871511ae1e744688ea51eaa217c46a8847100a1fec34885e705fe071444482e505ce0774906856d08ba160c47c822f157a24ac0988f4d09aa228452a8595124e154412c82c7058624042e586ad12523b3c1ef91d50a5d0966493867108a2096435c8055225a182414a8eaf00a6240222ec67f108e213447c86910ce24e1c49284bd235e1aec304825308ba42824abc8691fa622222f3c8690e2a22240ef8fd311aa234446b88810f3a24b4434876f117615b437086db0dca1b9c17e85e70b0619ac0e285e50dca1b6c16d86e10daa182430587450a523cb44ab8b472132008c8a34b478ba22d1c4a149578ba2255c5a3c6f92769179e49281c50bcd252e2ca894a90d321a45a1c785126921a64348930921724942b8892a90d30cec444445d878e117235ec63b22411a8614383a88cf719ec116874708721a8435e885910d2231c79986bf21351af636386bd1e511f0e17187c3123d24164938929068624ca3e1cb430db61f0c1c692d712011a664848903120a241c34c890a968b10942674b4391120e3c471488985c6247a3bdc1532a06006231bd3a9073d116e3378847109a116ca6e86b68c2b223c4f945f79e9a3cda2e5c8e30872249c31f84330c6e1f747b88873125e12d41ef83910a82294c566888911aa1e742e581190c2a184c4238f7901461aea2eac5d70d06199a2d6c68f0e2e182c35b91d70bed15de2d6839d0aee13542ea90c311a222fc3bd8f6d21992cf6380948296771a9c5d24b35819a4362598c21d04ce0b62597c1c10dd11fce1098113229d0aee024804f05751d0e3f9883b0e852cae23d9132898f10942634b25815e04bc97944c9817610b42644b1d8182476a58dc12d0a7d2c66380905c94eb008c10d8a7482db056c0b64b11983634740b08cc29617004c0068248960314aca6a859b1d892b563568ad495af003c56b41f9837e07e257ec0ef1fc205640b08c2095eb365422c8bc695db0f0455883fe95cb044c08b8c8080fb406403e8031099d2b8e0568032957f44ec55f4adfaa02054a56cc19f033202ac0194ad7801a0bb256ac0872031290655893ab07aa2902568c8d510ed2b3e37c88a6959b3b1443b4ac58376079a561d13b0dd22afe81f8152957b08bc7ca49cf8d2a1a4c34789ce8ab32f7c2ac824f04aa2f622acc559179d179637c85e495770e6c4804ab984aa2ade2ef89a6948306ec2f744f5878e13d251ec5a10b3a28f251bca41146d2ad66ba8d4b05ee324a558c015002e0bb24c3c59f0b2a168c4c34aa9999e05846114a3f80624ca251bca37147d2a9e1558ff50ccd2a76a83830e8c671bdc1b686329537157c0a64a9985ca078a54bc1c10ccd2a5626d8a3a9527112ca254a8b8e364b5a544d4ff0e0200b410f830706212a1e0138330950b3b0c7e2484f9c4638ec18c8dd88df7213c22d46458df60b7c3224a83805e41d2299c221044e0c4a297c5c70b96028c299852f1ef119e633c91b120112a0618081e094f708dca684a798446087c13d4a75861e29c617281f484c702d4131804526411dd638485950ee918ee31f863b1e5529ae1cd95a494d30b0c4dd4a658bae1bfc3744a5b94a6165481e4a598d064dba52bc12925f929562b7886a8c871c545298f570b2a1d242b784d50aa218fc321877d29722342529c59511ae21da528c2c327b929363a59052948b1ccc5224a4b8e66)) (q (ReplayFast.packedGroup 6 0x222416d85750462240c48489070cf224322baca35068a20847c788cb0ebe25644a0857512c1277e26b853d1fd21d4439981390f0a163c39c8783190a1cf40eb8683147e1d0413a82671e562ddc2238865194213cc0ea8d5911db24cc4768cd127e123b647288ed13be23aa6acc26709e62f1c0848157146650445a38cc89a9b38bc18e8de4999320e46024b7789ae14f47f48bc70ea21ccc09c87850b1e1ce4642824b1e2a1f5c7ca8d7316ee13c46d14ca19106481c00993c096272c4c23e4b9384de3f7a106cca11b7e36d41068df280af2fac02b8c7496cb048c5c94b5399322f246bd8da31a4e365c0898b5291072cf45ea44f39992368a0ebca3f0a7a1e1439c87330e821cf426b87510a522d9452b8427203214fc083812303ae29649939205002a005c21f83bd079e17dc8b182d703ee15ac3c1858914b248145a383cf0f0a092c9a583a902ae13cc44188391a3237ac18e8e369073184c7bc44f3993235346bd8d27036a35620ebc3c70ea23cac1dd844107b242540eb934b07063d347cb80dd09a2243c49987290dee231441c84f2a033109ca3283d514b20eec79550059e0251ba50fc933125a563c4974887a84a2a948ae84888b5b4014443889b20320d1c7c788cb0ebe28942d68a1ea03327bc2d689eca00b3a943cc83470ebe27ca800c64b0cb6195459e827e9fdb1e3c1c187331fc33f843728655289e3f8e1a994249fc31d443748e3906ae4f3ca124fd785ee243a7e8c6e91e561e9c9a64fcd8bb61974691495d9d8a25727e3c22515c5212e42589309f5b3eb41c14fc5887a4aba4aec933123e243c86289008c33176c2ec865d07fe3f0a309c6190c2625727e1c6a9232a53927dec59712553eb69a183128f9f1f3c3e24fa7887a4e6a7d1c4bd11c930a6145828f1851155e49589330aae24927cfc06100c64cc27cacccb11c53e4608b8f1e9f1312f44ff41f9842e07e27bec64d0cbe0a0a7b4d13b06a652927b1c64d0cbe0a026d3cee312012f3699880668a9734ac6d88bcd1b4e152c6d74f2f8ca24212796c64b292d320e1d2819c8213320c08448dd91ba238414988ee9e5709848364c858246321278ccda71b5e16d46d84f158f021d440cb83a7011a08f48004f0b8d12121277ed34d06253be625688e29ddb4ac40ce49ab9dc226aa772c66b0dda46848e14ee186762672572cae5135536de9f781f48d730e3c35c4ca39b6e37b417b8ca29007272450f89f31ec62894118880284ef09dc9924edf8ca250d2762c66d0cd6287a656c9ef0c1627b2648c0312956062c5524c8f8826103473447ef8222045c3f74c8b8222045c65644b18962322c64782f319213b0e09192b0984f0bdc71749b18cda19c44d84ab5956a3f8c0bf8fd1184d3aee37b91149d6f4aec10e826720721ba2757c21d27620b4a750cbeb0b6e2fb26e9c26705a510262048dd29b77403c2178c0e97ab481c89c8dba933f1f044cf4bc797aa2f1a74bc16302c2319a084c109190204346474e95a2ba4f0a4d9c61713653a1e0ff81fb168d348e1ff94e4994336fc6504cdd8bb24b525bbcd23178a366466e8b771b2d2f560518bd4978f2f54053809f178d374e0528f789b8f358c6b7817d19a936f600893fe9b2731d42db8c7699a333446654c05980a3a1c2db8e8492d30d64374496792d20b0c4b34d45a822482c7784cd18d6a2c46588815902be346a588ccd102ca3512576c16d16222bb46a9c6b5199530162de85c31d192c4e21583b4957312ac2108d3e94c7000413d8a6316822d3c55c8b1297ef364c35a8d8a93f330145fb49bb937e26ec3e089c68faf12ec25e89f8881310243eb4cf99b7a082c1098dc686430c847128d0719db0c746ed4321864233e418c8cec86430c6c1908dd290d30c6c1908d52895b21a4256403b807601da748c0dd1e7d30962ed8fd695db305461249978ea20adca08877f15d925b616482c5132d0dc64b3896d12fa0dc44b44e298152010461e91229997332c0ac815f1a25339e66a86b519cd33266b686b51b5d307e60f816119912ffe0b48bfe981f18bc313822128c120ce60788331a0d34fe35484af095611141ff4ccb9a7e05946654ba9892a38a22f3c0a3175112b625685e7183205e46604c9d993a3252736c82905a5334e18c8cd2997b32f45d44cc39986057c67a4e6b82b2058c0b28d3a9aa34bdc39191731aa1320e0888c829aa33c742934c05980a35440b48cf49c731d443bf8e23869e1ba265ec0a7197936fe1088209041e32c46df4e0fa40e005c0db83fa9c130ab40fa4e05806e058478a95950fc20b0c9244e019c0238242038e0e9c03104c2068e00994332c46504ac5958a079c6ddc5dd0dd132c60ff9209168d328610582131b75327664686b519391fbe65086b5196101e63f787b700f136f66de820d1c6d352610b8032896312c417a82f71a91301e62a8163180d18863108c049c0714143dc4c059aa230126efc5bd0b8a386a6ecc3f52709042608981110212335a350d2e500f2055c3504dd58e7a1e3a434c5e710d2059c0b18bfe9ba31e2c3c78dc98e362a925eacdc9013a02945ea4dc9978602846b44d5d9ec23b325dbcbb7185602545e14981897a12ec4c04c359aba30d20e9c1d3062536e620687429ae7325464c85b5193535764198d8a9aa305840b28c529a8f2b0498e85790999320e08b810b1905) (q (ReplayFast.packedGroup 6 0x280e326865d090d247648e831093bf12ec493491d95320c32482c3530709240ea2685e11271232647c82c3120120e61488dcc8aaf155c494859112550dce16188f881ff513c2c5403d807a14f2023c751227651bc1d2814c807b0dcc02380630ea21e1451f803d0252295c89a931f14961b8c32e803f1f3d00f61b9804700c628fc3c287390e661d0439e803d0ea2240c354843d1b920e2ca8c853f024620e407f847711924b7406392b70af1232621e86891eb244ec3339005149208e49d140ff8d521d4421e9129147e018c7f392b701fd20e63548751087a44a40308839112b1b943718e90907310f441c8f5922c6257207fca3f0d1201843a892dd227603fc186914904fa3c044ef82390dd22ac400c40ff8d1209dc07f90491e991ace9a6831081ff079489c8277002e004ca6986e8808f14f426b8ac10e7a0dcc95780670022011c07f86a3079e12bc96140ff8e7a0dcc26b806700225034341800d255e44cc7f48ac10f0a538425580ff0246065c35940ff81fe04040cb40ff81fe1aca41cc311061a1b9413b437386e604a429e84d7147e00f44649425263a14fc2158a6112051ace471850702da2c446658c1f1452170c2ef8a291406182c7c443738a7a1d0451f84d7007a1d441b9842b1582547c29f86b305ae485484c95ab23451ace01e84d706e62b043448281047208f413d81c5147e14f4464951f087a3d8c79b875122c650943c287390e661cf4359946f227642ac0a580190c824e8c1fa856d21ce287a359cac10d120a0411c823d1192547c21e8f631e6e1d448b194250f0a1cf445e934b07521a24140823904f6071421e8f631e6e1d448b1838b146650443a19095120224bc499892d0dea1aca3a1c91f1202243c44a893286e714f401e84d7147e2324a1287850ea20dcc34487430882120c9c4842722c6199c11e8239117a42ac78389048e870dcc29e87850b121d0a1b9c4d70a7a00f451f88c9284a1e1439c87330e821cf441c8c8506e621ba41cc4d70b1e14f451f88c9284a20e49ce8905088e480c530856729c20644668483989ae163c29e8a3f11925094432891d120a29842108839228e3d04797827b095e383c0ea8e0890732324a128a6108421a0c7f4810929c234fc95b827b178e13cc707896f190e1eb45a381d710722dda530c4ab29ca4adc797491d884e4cb448248c98d560b5c79647439e1610f448243e1861a12c41f08916807b00f42ec85450e8601749c4865d0dc6135c51f88c902524a74073931f007e00345e648c9807a017432a86d70f06311c2ec85450e8609cc2ed94e10cba1b8c3728313119210ac8b6853f0966048c05f953301b92326136805d0dc61b447f6934b0b124a222a2c73d0a891d0e01e805d0caa1b5c3c18c47147e135c00085d90bb653849c4865d0dc619341b4824b0a5221bc2288487090615b42c4803f096a10aca8f853f0c82041c091891d0322497c855800b16520a1c499866d0ebe23243ce9275082648ec7e587970b8e1674536874314c121be32a865d0cbe1934560858f29ca21bc43287d7173509d63c0877f2a661c0413a4cd18d460f3ca08917325864c6c2574c9d993a13cc2788d9b1aca1ad46ca4cc3884e4d62650c16518fd31be754814f06ee07925b2d01327462d941c18b8b85ca0c4a5bbce850b7a3a325b2d013274607541c14545885e15143174afd825e4f44aba4aed91c628d60b68afd1999075e5888d530cf100f63a884d70a7a1cf439987390f0a075c89d8fe9007a09cc1328279226609d432c87810d52547c4ef86e916ca0d5c52486ab223d277e1de8f9f0aeb15742c443bd884e0ef499342758ea21e0c33384411ed100f629e81d70e721ccc2ba90b925ae00f435587510d123bdc9fe403d8a7a1ccc2ba92d703ae1aac3c187390ea244ec85c8a4b147e1cf480c868304ea277c13794a0800b39a4686803d1ce631bc73a840d0009277e29e87850e823b7c2c79533029e158c37383128aeb1d4429e81d709ae1ce4399913b02621e1439e83690aea1a244a086a9154a10f47ac9351071642ac79586670af2296411c920500322c4c1fa856d277a0b6c2d6cec50b5915d651f84d70a7a0b5c39c87330ea2075c89d873d158225043548aa5203242ac34184af240615d24acd39d1b7909d613a8f2b110615849fe49418a7a240e3c2890491d307d41fd45759dbe4f0444141d789ae075c7f488e90d561e0435492a503364204952853d09ae3fa40cd84ad0f0a15d2474c53d0ea223a426b81d70ea209e4022853d0f0a1ccc3a089032172241c033490d81461022483c26504f2199c0228273087e04e477e83829207543c26b81d704ca1d4413c86671206011429e8fe90e7a09b43c2890725de2424486843d0ae9243626b806692132bb4283490784f23c547e2819688133de42048c8f1d09240e2348ac083af14f43a881d711d3048c5c541d783ae1e0426b86ab0d523fa40cc808f1df115d647388e9068623ca0ebca3f0a7a1e1426b875103ae15d4560951f0d123e9c84c843d05ae3cac33387a7047223b645e85888aeb14f40eb87850aea1a2423e84830882162233cccc302ca056469745758a7a1ce43998783190a1cf40eb8683147e1e143a084d70ea204e47f489df120a15d416b829d0542504455c45758b1e3b7c2b3886509e623b4432838b06d247741d383830626) (ReplayFast.packedGroup 6 0x1aac5d243c19b4632542788d9486e313143eb8b9917d60d8e65c8e2f0bc63712153cdc5184e32e2123d44d0ae229a20f4c9cd020f1f3c3e288391bf903a61b18384819f35040ac8d1680d30bfc81c403d80d204a457e89410d5201a409485431362135c01e87510a5203b407380c50e02005406880cf07723bc4a7084a90cba04e4525877f0dd5036e9a58674810b03a4927800d00ca280a034c41b12821aa401e875100d204c4083842b010a15b42a184d7147e14f46ea8c47099e3dfc3998739284a11bca19838b01b601bc48e81e928f217cc4e889992932276a06dc43d0d521d4485c835906b640a477f83c109650216034841b1282021406d89410d52041c20d8069010a14f4a12842b09ae133c21e8733007a150c6238dd5163628fc4ac8f5d02621d4425994e107f60a9c2fe868107160e1448e8881048e318416cc57d1265091e47088f3113e236a042c1070856106c0348f5d007a135c29f853d163618a439990b920520212083c41b00d22504354803d0ea2150c26b8107136214f46ea802f0e661ce4a128247026e012481482ad28223f347744247a172155c8148fe681b701240a7814b01b63aaa083c94109ae106c03481070a861e3a083c6a90e7a1ccc39c9425020e256409b90ab055a5044a7084a9088e211209bd203108a12ba083c6a9217240a490184af0ca219742248046810b2404471837313f101a620d89410d5200f43a8854309ae01a421584cf1baa311c3c78a3f28d214fc39c94250246041c23784752866091c25081370752021444a8aa6826f0f3c16c87511ee6022480181fb001e2e54ac681e306e22c4433c813713850dc61b8897a848f01a421584d7099e150c3c7810708ea45bc4a086a9284a10f420d87510af2031c33382470752014c11f88ec848f091c2c4410780d210ac29f8123020e00f426b8a3f12821aa42a1878f284a1ce4399841b28d2311c6ea84cf0ea250b42c284a107c20ea404282ab112a2b6c3408385269624744408d871c9e340c0b288e287c30f3ca1682d90d521e3ca1284510ea23dcc04492ef03f60044006804b168e2304272934b140650cc71c8963158a0f84487893311c6230c6518b1117ba34d44b6861307ad16164a080690856106ca16853f0246135c2a1946926962bb2034c41b2102135c2a1841b12821aa401e8dd5188e1e3c51f87330e72509416c8069136200bc2c2858f087a3f9c2548619055a0aaca08899721ce0e1448e461992821aa401e841b0a86375426b878f0e661ce4a128069136200bc1d48585947e1aa47b98557087a3f9c25480890022003c47445578d521d442c286192406400c3a185ed0d1501a64a086a90a8600f426b8a3f05b2106ca348dd50ea2155c41f8069077120fea16886509e6075c41f89728aaf106c4a086a90ea23dcc2ab83b925de3f9a2abcf7312821aa42a1878f284a1ce43998a3f188e375401e886f079e40cca088557230e36da437c94109ae150c20d87430bb6538443747438d521d4455c900301121944008951929c23f0a375d1730dd5155e1c4834f0aad15162a28d8b19be05bc692454599ce151435a8bf702de34aa2a2cd6302de347220dc545025244d420d45458a86106c4a086a9007a1d442a2853d1ba21ccc39c8191074a0e9c2c4858f240615742238143244e11d464345458a86250420d86a9007a1d44650838b0efe24140c883a5074e15142158a3f09ae14f462384cf0e7215e406387431d564e7437394e1062254544ae4743a69651bc53687428a8b00f465083a71282151460b841b0a860e940c8838b0d521d441dc9203095e2194328865d16ee1c043a14ca1aa222502642c6a903220e94257844902a52dde354875126a23b0c55c819d0e42011a20dc41b128200f42a24a61935a15cca26454596a201a49aa80b514c101a65a886a9095e3f9c2248068883725043548543083604a44d8854515fb10ac29f49b18a7e5464223843d0b0915164a0841b190a1aa43a883b9128250b40948543007a1d4407680e725b6219438080d1019e065c0cc8ef1010e1dfc2a282d30ceb4a2409c45e18c1623f22abc751062650141e0441b8a86250420d8dd1074e0e941c5803d188e15b401f83850dce0c443a1441b8a8632144a0803d285a106c2158a3f09ae14f46ea8c471ba24d2c29f84cf0e720e2c1d283a702460e140cb80830e862474188943307a24d322a1c7850a79106e3a889410d520ee429485570246040420d854320661baa20dc7512632135c20d886e877311f48bd843d084e23041dc84a88aaf321401e894103320e941c28197010e1dfc041942d0d5214a44d8855715fa19d4188934d26863284254455790ca00f44d8838505a6250435485290e7a1d04279867506220c349a18023095224948db85e116ee1ad42ab4ca187ea1bae499892f1b821bac4984c91832e020c44a8c878dd24d5c3334c859282305e58d84d70a7a1ccc6484a61a66a01940068a6096ef11f44328b7693b3274419d89d8982b30546508c16921b24346534c3d9a9a344260fc47d2712109c89d8a9902a651549ce9060979b1e147f083848eaf194c3ab4b7fa71228a2594cc3d032d2a6623e801108864cda536c681123929865bf8196928f1a3c349894694af498c6024a339bf235840b28cee8ceb24cc48789010cea247a310c6211b8d28a6326865d08fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eb40a9940d006a0f043f781a50fc21f8c3d78815048e0004944929114dd091e3748abf05de1f0c1958e2480f72dfc03c942300f503063a78865173d01ee54c8bd1283501e63aa90b080b710ac02d826100f60d4c02d842b0e721ccc03c8029099e10f406083f30a1e127c12387510f0a54cc48281db1fa21b94189424786a61e2c3a7876916d20ed4925946e818310ac01484cf0af2173a03cc05b0e7a432c399873900f6063c1a9838b00f210ac098815709fe0da406084cf1702024c2f3850f093e126c97f86a1074e1e141239533120a0bbc83381090b5a32643dc8ce28b5b1d442d682db0dd229cc5658e0515211a861a9878b0e9e1da4a37805d172a0dfa2f3c05b00f60d4c0c787330a4e1b7c37184df0bce1aa4a4981528bcf1ccc39c878b0ed20d4ca5383aa818314ec21584c3087a351c98e80c080f701e402d842b25ee06747df878701f2145c28885470e7a432c46d84cf170200a4049807b0bcb1d54476407b95aa07ec39e8e870f0e122c0ab8247020e01ec2f28c99179230e46bd8daf1b3a25c4089914f0f75179663681a5022e32ba03dc7df0fc61edc03d8c5b17f631f43f98c72848f21943a7824700ba22ec561407980b610ac03c82618a8e4a1c3c6878f005a2a0c39187650ed215e41f9850f0fb609845b483b484c31aa43a888c124964c9c51d826100d101e602d87bd031e0d4c21584ff00f21e142f284cf0bce44fc4ae93348bcf11440ab84ff26961f322f2c48b098602d44328e1f1ada2f5c6798c5119521a8475a8b1c80f31ccc39c805b0f7a0d4c215878b0e9e1da403c8029099e173c24f946f16d2492c50145cf885600a4267843d01833b341d5407980b61ef43c587690e9e1cf4399853b0e72063c08483530856055c060849f263a024c26192ff00f251bc57b85b71695030639e87330a761ce429386e3018202d45b240c189160304084842b0bce173c82285e50b6e01e22e7c48b08a22edc2e747bd891610ac97b819d1f7e1e1c07c85170a22151c39e90cb11b6133c0148ad503f62e040ab87bd11d123b61ab95570dd123a66f78dfd063237323dec5e7193e1ef46158bc31ae2357c6b38b6125c91ef608885b70f79236e06984c3087a00cc2598ecd0cae19543748357103a08a417f929a8f9b2f5c6798c51195201647d78fba8f7b38346f88e21042610347bc40799be233d47108cab1c0e084c60d405baa421cf42628451085645b40ab84ff11b635fc9358c99179230e46bd8d6d1b5e044c02d8fbb19c6063c28a8d8f1b3a23b4147840d00f1016e3e687d10f5e1ef402d82c312e1236ea908733098a1144a8f8093085645b48ae815724d6236c7df88e925ae45cc5d048e98b9e23a4503cb55140d29c649a859f124d23a671a8bf11cc631ec08b80371705173e5eb8e1f18a2173c70548dba4d6548439984c5096a14a41c58353031e236c29386e309be054c02788e90f0a09d613a86891209281e5038a0e91d324d4493859f1699236e1a987ad2a421ccc39e8739098a10ac8ae850f07fa01d447483a71476236c538941091d30d4c3d683fd0f161d3c3428f690d4e0eaa2f2cc51195233cc70f8e0b1c021792070c9df169903066b88c8d19aa03046b78d6711d214242f380e1246a0ecc6b24bbb9bde37f418d8cf2877350048b2864f07712ede5dd8bb70b6e314a5dbd12d17b22efc5ed8bd3081a17925dac43d27be12a25d0c1fb16ef041c4804b69a79a01745b2c74f2276010c99a837b02a52d36566893488e70c2c09c89630c9e198c2394b478cea019258dc66503863d82588c6e10dca04e257ecf0b22f603a222bc4571d062fc422a8e788fdf1fbc64542cf859e36b257acba1169a1ad45d9480d9c62379c18e8d128a9711f440692a10a9527fe89192ef255e2d4421e94c49033396ca238dfe901b203440c486f93fe34f222bc45717ce114c5f6445788ae1164739480d90de2bd2052c80d014a028c70a480d9ade029c6d242cf987620345e542cd859e0b340194aed8d5a4d8c6ae81bf05712036576803712e244ac948880d1ce5252e4a58b6912a5252e5b4894a95db026c04a8bec958b029404b8c76957333d468986b51a352a9e08b810b19f529f61868259062129b601181fd05ca0c3a4ffcd2d0d6a350a3c3c7650e721e1a4fec9fd0ae248f24fec9fd0c1627fa51fd52305861782506c26521ad276e79c86ba8cd719ac33889a68bc317844d341e983d230f24e8c9d1019f033c0af8165199927466938ce302e236b24e6c0af2051270e9199182936310bc8f98626932f02e4a8f497b885e3b1a4b9d34d070d23b64768dac92db0e141c182730625257613983132a651bd650689e70dea40d24accc15281525065539002923b51946618f2b22f923ce4328b6520260e122f3c5e7176d23a6474840d1acd23b66ce8495187123a66b78d67185632342f28cd491c3057c0ad8c7e897312e449348db86b21d4455f46798cf24fe2461c22324e121be22b8453178921169a68314907f494c50e4839a1324e247d347cf85d200623e2c04306ae052a3a1c05d227510ee47988eb0876239a375c061112a19d2345c1bd03e919d634482650ccd186636886e50dc63ffa309d59b14f9179e0518bb48bc71a2414045858d1208e413f45578bce32f22a1c6ab011d14fe68c8e65063638da272c2a11d65106e13693e087c3) (ReplayFast.packedGroup 6 0x11ca20ec7390252438c073830b002a4c9c5018a4b0c9e1984243440988560a9e3a781290a8e1c7c09c8109a712280a02bc4ab0a2a065a025c0050096015c08482a7083a12ac28a819e854f012c0848b5700ae0ee4096807b000a062c0c484ab0842143c28992ff0a8e3ffc1a782a70f161e04257934307050a9e0c58b5700f606247ff834f0f0a205c297840906fd0986153826088131da42048fe9005244e2297d3431ee20eaa204c27f1dbe196c2574109a6aa012a02bc04b083a04240258997025a07a4002813b02ae3fa401492870e660fb450392d722e61e0c3c281fb0cb645949a5810701d21f5c125805687db49ac05e43558f862cf417382e50bd64edca3287d71ca213c465941098096265c09681e9000a04ec0ab84ff03120d543c587230f020b5408443bba53e481426e852682134d2c1c1838505de425413087d708fa0424785435580960d543c2927686ab00141c5813b06350c8682292ff0a4d02f67418e1f0d6a3a32025c0050096066407c81e901f6144428b80bd027601ec1908087010601fc97b8dd121963cfc3c6874f0ed21ba429c881d006608a417f929b03760d547b08adb090a0d4622e926b125624d42ca8e82864314a4028820d048e45943c141e98e7a4c52025c0bd000a04ec0ab84ff0326012c9a5878b0f1e375439192d70f020b5429c853b07060e14177909503d201fc865803303b60c4c11482e503f907a602882610fae1a240f4426199721ee468841e980a21fd423e810987764a7a025c07b017a064c002813b02ae1d3c3b4804b010e020c03f889502121c8c3c082d50f0a07a41dc832106fe0d44130910d13621f5434d947c84c3432c1304351884e4cb2190c3b900f60c84217910d265a41948f980231eb50c861dc90cb123a09862f48a57193907a63a7842b09422b6c0f485470a4e00b426e8ff90d164a7c0dc90971199042644a87690e9e01ec084878d0a721cf429d8733006607fc13083b9178e44441a783510dd220bc822926b08123272130cadb06a20eaa025c74f03260e2c09d805106361c8c3c08785250e2ca4007800d009601349db86670fae098218dc52901c109860008b9b09e22aaa106c9251256218c49340bd800a04ec0cd807b017a1da40cb80f90a2e144428a80fb04c21e14943820d0a8e4c54a8f8427206617a452b854a84c31d3c03d8ff70dd20d3c1c5852907562bb4070ca0724d6038205ec005033601ec1c5813b06d21e2c3c78dd50ea21c8c96b81970f020b5429c853b0a22145407d8383070a0f3c7fb909514762cf416d8889103a3b7c11484b3006602f48ca868904fe08ac1a28821126624ac4808ec51fde249a106c0f90a2a52342a341e98856133c34283b480a302bca8f4005800a01240c6819100a21c8c55292d722e61e0c714808d0c96196401480af0fea07ec3eb832080a300140c687870f1a1e2c29c873d0e661d3c3b481e90a7201240c6820d009e2d4412380870772432c028404f8e9e0dec027405183061d3c0c68049032209842f29045102e1b140284261a53a1eb40a9940d2276327494485b715e9091e9358a0713be3a0a106c74f009202bca8f84cf16d21284589852724960ef47fc81b915b507a609f84db1d5a3bac9ce9227273e1ba429383fd0cb2016e0df860080a32eec48082c30bc214fa002c0051fd200ac03d812d030a151c3998051027e050c26d8eeb29124dfc9ce949b244e4e7c332944b0f16509c0dd8b7106fd0146002812d1fd200ac2a38733005245449aa81850302014455292d70f0a45cca12934b03f645940f44051800a04b47f4802b0a8e1ccc39e935516ae00a403d9151030a06043c5876900b61b94373835701b251bc2938c1f02a6196c97f800f16e6220c13f8f23056a014486589030ade2e8202dd35500b6030625585371fb1016e0c29355030201465038ab914aa0c6c40c4005a53a0014775865d0cca19449ce937f2912050c09f8051250e44cc03d878d152a4d3494d83ec80a300147568eeb0cba1964332939d09b6050c09f87530e7214e439e87330dd2006416d81bf0c020ae41df8527031e526c26d893512020c944974005800a00d6391871f0f19001601a807b00b62d5c00284ab0a1e14dc89d86e9227e0144642878c80a312ac1fc850f07e614ec5ab84ab0e7a063c084855702ae0ee405e940d263a32740ff8051201e3322028c78b11e654cc48286a925122cf476f84ae800b00d45ab818f06a600143c6878f0f021da43d68f690bb21b8c293842107f9001601a8b5706a60304002913f008644644b6804f8e86054a002c0c10a761cf429c805b006a2d5c0c7810906a6155c0ab80bd0f5a1f5ca0683c1009e143c01981ff180a2e14647800516ce14ba027c3530f5a063c293803307fa0d4c2ec913b02a6013c37482db0f5a01441c5813106d22afc59e888904520d1c2fe81f11f1e19a43b483ab119623cc3af8932833b32c410640c180b600d45ab835316fe44eca11805b006a2d5c1a98c1e806b016c7df80c1095600d2060c517033900d601a807b8eca1ce43c740359f7e016c2ab8157006a067407c80d30a2217942a3931502a6109c021847d0fae03041e087ef034a1f8c03d92990dd21f0c55f407b9ca632cc71287f31cb900d602d855702ae1c9c29c873d0a760674069851100f617940a98043017a00cc3eb81ff0182)) (q (ReplayFast.packedGroup 6 0x4bdc354938d06a60d3c71c82a7265a3a1c060850f25e22d4c4e8853e856300d40d4878506a10a9e29d85152b124492123c0c1268612ba114c53b03d200d4002814f24d6172c437420d8642075c64e41fb91ea23ac2ca88e511ea23ac47786910e223d2a0eec1a90a5208320d4d37f000a06ac01a83b90351055638f807b0f1644ec7f18154835306a401a8bd10a722a645bf871f000a01ec9e380350a7607a40e9878b00f62f4429c8a99000a0c6c04890d107463e5c57e41d388fa0e141c18f0b212a10fc94f41a9806a1e14123413d92ea25f44bc84d50a3904264c185951309036e0d4813d072627d205fc2a71bfd00d603d871f0a72001401a80b522da3ab405f8b6920e2033e97b878a817f14ec0f48539006a45b48658ead170201ec91a9433016a00140d580db0dca197c32a80bf062609cc7778f0916a2003415c81090f164d2c2bc8b0917621454067923882130da41bc80fd0c26259c46e40bf81b614e401a916d1d5a02fc1c4934b04e62d7c5578fd7164502fe06d86550cbe1b9429c803522da3ab45c08469000a06ac25a852913fe1e1402e837f06ce0e2c25985150c2602fa06dc539006a2e0423c916d08d202d4084878b0ea21aa406d41098a7200d48b68ead000a27fc08440db808a2d1a01ac53b03d214e400280db03a600d432685d70dca4e245018313076a13140148ead18de2e5201ac1d301b601ec29d81e90e3e14e4002803506f207740a78ead098900d60e9807b000a290c38f913b0f1600d40a78ea9029a4d2c1a990b9009245cc0fe8b7683bb290c3b48379280e053c26d8441167a4c9c24341d38e3e14e40e9864d0dba4e2450183b5098a02bc11441d3800a06ac06d807b0a72077426784c5015e3ab408481fb0f15042600281ab00f604240e941dd800a06ac03d81dd0f1646fc0fdd34b03f6274447141fb8ea2041a0eec005035601ec29d81e90e3e1da401a810903a63fd47d084870776077446641098e9e041e29d912481b7001403d853b03d214e407b80db0212133c2628029015e3ab4865814f1d523d241a983d525ee481c3c588cd06f60ac432a8001100224040fd8a3f020e13c454f42b1800a3ab40a7835325ee1e2c3b48ea90a7607a4865807b0e3e44ec7b0839f03f60e02084c0db01ee01ec38f8005021244ec158805100923ab40a642b181b61c7c158878b070654cca4d92f722e64d2c8ae90b917410ac608480db000a01ec29d81e90ed20ac4756843d2196053c7548f49090e0d4c1cf929f27760e069358b7685631da408480db00f614ec0f4871f000a457401a814f1d5201e41bd8f4503c20ef424340db81ee00140d5807b0a7614e406d838907060e0426784c5015e3a3c75682b0870308ec084868906362b6c028431ba37e042429d82b1a24a074e07d88e281b703dc002876901b63fd402880af09462b040849003073e20e41bf40db8f0a00140d580f700f612d438f853b01b6131475681d30453197432a82290c31036e3c280f7000a06ac03d853b096a042406d8ead03a7074c471912509590a9e6268d6283a714ec294838b017e449407dd26b146902fe47588f50b2a02fa06dc035140e0ac49358dad1a82398c0ae88e2817f23d456680778ade23aa002c005025e55843a08004806b3ab49bf84c4800b00d4002813b22a202fc3c7853b0e3e1cf403b92db01ce0034068878b0ea24b5c0cb80db0f56149a03bc0bf0f1e00d403b92af0e721c7c01a80770082074c05f8b7f01f61d44714843d087253948ee86a90a1e241c4b98a3a80ef074c05f803522a2001409d815709fe066c02b81970aae145c28a8b570f16375496b83cf0f020e9474382a710ca02f427987ef0fae3a1473d8c75081a125476c8076854f145c5bf89070709074e05f878f006a10ac8b68b8108d202fc8a880050a761c7c07d875123ba1aa455282a70942010462781930dd6149c1c086e703a63fe2153c6a9032e08a628a84b281f71e2c05fc03522a2001405f840925b602a40cb40bf817e1d943b4874f006a454400280fb0e464b5c11492af1c522dfc21e94e523ba1aa433a85150a1e3242114c0fb0f0a001401a9151017e1d940cb80f90a2a07a42a383cf084e36ec9318c051e3103ee002803522a202fc3b2813b0f1a1cf418d92af16fe08a401a82a7255e2dfc29c853b0e3e1d3c002813b0a2a143c0cc86e916a2091c07d843d1f3d0a9e1be8b50845308a45da824684531c7c29d8539255e11ac62780a900821d3c7778b51054e0ef411494c5208e2074374431b817e00d48a880050276066c02b82b187160c6a153c0410152313c9528b511dde0ac411440fb869e0dfc1398063264e0054019920b045102fe01a9151006a48d42158b8108d245b44c687650ed21d3c00282a701f2145c288851501f6151c3c284730336010405f8019165e2b6a239c1930a5e12cc32a86e8854f00d405a8409000a0a9c0cb44098252438c1be80c4854f10ac8b684a3170211a43a786eb16a1012e2e18ba2806b012c09481e9054e001409d803510ca102494484730f1d14fe553890c806b012c09481e90812001409d80350a7e1d3c09c453fa4d64a22153c409009604a423e84272496151c15384738e3e11ca204c04b000a10ac204934f158202bc96d81968a5f0d3c57694ca8813012c204842b0252151c38f810908e704a487180e701a2) (ReplayFast.packedGroup 6 0x483c21e878b0efe0fb416990b9070901de63180771a2e058463d453f8cda3cec8614515800a10ac8b8920f0a22145c09185150a7e1d3c2c286e9231a15e42fd45ad85a639b476645798a221d3c28b86e9087a14542bc8685295e21cc169825d06fa0dec56d9355157e066a2c2c6fd0a8d15e614b854585a60dec1f683aa8a7f0014215920f019e0014215920f22e210f428a829705a61e2c1f6c7510f022e4a14bc2a11d9901d60ba8c3080df027404b8bb8800b001403786d10dca1b8c32a86d727121daca86878b188e01d42c494b320de2f342c7929d12ba2d2203ac0052a1a14ec29c876b0f1601bc368864d0dae1954371865f0bba176c8b783ed0b12163c3c18bcd2a663b2c13f81db0066130c03a8f03052d14be44885888a3b2384578406f800a01bc3b58dd48a0f0ba4172837e89e7193c3308482894329acaa88b7488fb127c54b87a482db05b42838aa902ca2ffa1f5c59310550ef63b5858e86a3409c473406f80de543400242978a4e136c2c440258f42009441388350766456c1f5406f8e3e00143b5873900de06ac2c785891fd21e2c26d8441237e2f340c281810d12354483f41c1887a5392037c06f0e7200143b5871f0b1e16243a984db284e0d448df8bcd00f244ec77b8383212a2cf417287a702964d341de81c120de400423d92a51f7e1dea0e0c71f04ea063c13283bb0ead01be9aa806e827b04f45868ad302ee2bfa037c539000a45bc39c876b0e3e163c2c4847508de1d4c26d85e907da01e489d81c128f2052c32d829706a2221c03788830f4d0d4601c8004852f1dac13a803883831c7c002876b0b12136c1f687390ea644ec03c94270b1e11bc22084750a7245bc0a1829706a21e949a681c1037609fc8bc4297800a1dac2c483ed02861c7c26d87390ea644ec03c858f08ea11bc2f494270a7245bc25a915d00a2220c14b8fbf0ef60b942c29178852f1dac2c481430262136c2c784410ada0da41c5803904ea54cc1d3822b19c20b6c4e782970cda1d7c46388bf108e3b2435b834d19590a5e16d89c91d8a1bd451289f30c2a1c5c0f6874d052d0fb6002876b01f716248df858e817b00041e3916d14061312025c479017900d647385a31291001607d865d1dd603ec01a878d000a06ac2ec85d70c4e0fb497b952119ba4a24931804a87db03ec01a80050356238c83886550cba11f4a8c854702460fb223ec5d72a422dfc66e87d724b903ee07d8035000a11ce26d878d00f6521471c949a88d71c8c3a894de81f711cc01a80fb085e4c54016862f22e611cc07d8035085e4c54016862f0d46048c391875108d600140d5807b0f1e1da47b483eda4d6274207dc46b01f63ef41f644798b2e168c4ad4473806a1e3207dc46b000a00d4a90842b0a8e048c94381ab0f1a01ec3c787510e464bdc35487691ed2250407d446b800a238a22fc18b2a691116a298e9e887730246174439a0fa29b220ec2171e8110362b7895682db04c40b6428582260a12204c5a314790f5e3388a5087ab02c44e143bd888a10e21dcc111179d0e4e21f94948703087c54041c7831a071a1a8c44513190d2e337845e86431a54848431b86b22272176c70320f10ac63769108854f02741eb41fb8b2e0d2a0ebc72528d906a63809480827b04f40af816b15c104f65be815d15dd03460b4816b18d1032e02d8c6302d6059468440bd91d6165447a407782ca05a4609405ba9da36b201ac741006a016c5ab871f027214ec0f49289253a3dec935405b80b6131475680050a721c7c01a853b03d24d545c084cf015e432c03b88650f161d4427f929d00f6122c96d830715962bac5848a31152101de94e874f02721e147fb80cb0c2607ea02dc03526aa01ec29d81e9253a1c7c29c800500b602d491a916d081250cc75690cb25b6039c588878b269603444e88a3b24722ec202dc0350a7607a429c841c809f057c0b48c20806b016c01a871f0a7600140f4807b16ae01dc02180bd2232013c114934b227e3aa49448ffa809f010c027805d09b606a205ec71f16fe4dfc9e34077806a2d5c03d853b03d2001402d87a90e3e14e41b4813b00ee1e2c0eb886509e621bc05e815f027a4bdc15386e709be143c0608fc325de435c5068f61055a09cc0e142a7a5ee4a2471c92890d52462c123838283af01dc3c5803516ae001402d8b7f03ae462c7f341d7806a2dfc03b8b5700f614ec0f4800500b61ea4892912302762424054c8e711d6164c21d407780b600d400280770a1e02a4002805b0f5201dc28887850a7607a401a813b054d01de02d8035000a01dc28a81d7015312ac0548a4f255d075e03b87850a7607a40028035027601ec0eb8af5041b261c49a41d796ae041a03bc005006a1e1429d81e900b61ea409d871f0a72075c1068077207607ea03bc20d027601da0ebc00500b61ea438f85270ed21e1429d81e9006a04ec5ab8b7f054e238c0eb85070a8a4bbc155882e854f448c4848077940e01dc05e41a98dd244ec3e2405b800a06a402d822989b61c7c9ce85632896159432e87530a7614e40f4807b0f1644ec03c8d450bfe3c3202dc2290dfa06a475684db0ea61c7c29d8539000a07a42b1939d0cb21974a2586e9227601e42fd82ed00b60efa114c13b0351077603c814e835306a401a871f0a7614e400281e900f62d5c0ee90cb04520ac4432878b2512))) (q (q (ReplayFast.packedGroup 6 0x42670a8de70516396a083c2110412080c6d940e185ee09444cd40d18676248a067c00108b2114c53740c18b2a15bc26a86bc8147028c04e8bd881531974913889080f7002c565810d01924042034c4d509ed015e63d815b1a81012e1968032804b003ca5b4005800a012c012878f00ba09d2012c0a90f0a001402580570a7202a4060841b0bae17647c591e309fe1d043b580251d5a01a458489fd161d01a60258057000a14e405480c10bae17647c587410ed613fc8f1841b004a3ab402e82d30a6e0a84034808700f500962ec85db07fa1f5c00083c723262e8c5cd8b5914de2c145c68213022e11640018024818300041e3865d0c9a1dac23f40a98096175c00285d90a723e2c02b8001078e54b432e80a90836163c775886517622e6c53995291f4902a600083c70cba19345a4847f281e14ba03dc5c3000229cc5d78b7908aa0422034c5d70bb22e8c4fe8b9a80af012c002805700d201743c2827480d3001405d842b0096483c02b815125ee00041e3952d0dca19343c7853b13ee01a407d83b504da0314189838880d354cc94e8ca480af0014215920f009602ec25a8001078e195432e865f0bae193416089350d221e2c02e85cf05a619ac6a4876b0d760ed444c8b511d320afc1c591de809702a402b874f0776001427f804b0e461e1435492f702721dac03d876923c64a1c13a81d32a0a2e4c1d182a1053a033c7568b3106fa518c661946f095604b47ad955d278a11ac28a854b1f460342025c78d00ae1bf429d871f0a7202a43a783bb000a012c3568069015a0a6c14f808716621da49a08107105e149c37384df163501a635680c10956091c25783f9059a07e41bf834f0949012e00280690836015c29d80a904523ab41dd8dd303d22334a3280e10096115c49240e18a7600141dd80570e9e478c114871f027201a420d8dd303d21d04466815728ca11741e086c517d62e745cc836280d308a403440cf887a20a4a8540a9800a478c11480a903a61e3439186ab0f06518c03d847302aa23c41a888ea8153015c3c2871f00ae1d3c29d81390a7208a400283bb00d2106c3b481e90e8202a4125826714b20f743eb80cf09b6158c166865906721b1408940a98a760eec02b800523c608a438f874f00d2106c0f487690dfa14e41698287042a0de4070821d275e0bfc59e94270a22137c82290a1001e054c75c816d0151038602b8215000a0eec114871f0e9e14ec09c806908361d040f487690dfa14a418986e70a0e0b9c9cf80e10dce1f0c3eb83551cb103861c580e0842b14ec02b800504521c7c3a7806903d21bf429c82151f3a3adc822900e842b015c114853b00d207a429c88cd07ba015c38f83bb04521d3c09c806906fe522c067c7d7140e3a0c73984f1197501a629d853900ae0eec002868503d201a4136826714b2033a034c53b00ae07a4342871f0a721d3c1dd8005059e233410e937b00d22a6410a81d91ff2299210ac3bb000a015c29d81e90e9e14e434282cf119a4dec8b293af04c24dfc38f86fd23c60dfc12082151d6e3abc2888f6907160e840b688eb11ea190c46f42cf819e47e4a828011253e4f7a130cdd305a6296413680ce84531dac02b41dd9fe620a20e9d0d32296151a096c005085e25ec9bc90970e4a17bc2878eb681a309842db880c819f127c24240a99da6260416784571d42364c02cc059225625c202bc0a9019e015c05483bb000a1e2c3c081d30f161c8c03d812d0956143c068410982d604220e9cfc90542422202bc0a91ba2001402b92b9044602a404382d32296374c86985470e3e1e2c3a891dd07da04e47d64057800a478c05483bb0956015c2899533025b1c043c587810ea2091a07bc4430119034607b8e23070502a61dd800503a602a426d80d104de099c136807b0f161e3c6ea85eb0e463f84a598229280e163c2af929f090503460028389070a09d438f896281531e2c39187510f1e04e46ea8c4700f64d2c2c4800503a604b41dd83690a5202a420d837102aa1e0c3558dd305a63acc67c8a590196016c06894650a2207745a9415589ca41c428a40a98f161e3c03d8589000a074c09683bb07d60554a1284e50a2a02a21f5c6ab2b1645921b8c2c106e21a34349869507d650944b5829d28210dc6432898106e105563c785390f161d441dd8005281e2a640aa412d825a3e4a28ac46b02d90fae347869313110dc629f898b07d6264213ac629250e3e142a341d384ea074c2c780050836055c1dd90d31ba6452c16991550a8e1c7c03d878b188e37548be875128ca04e428a80ad011a2b8c479804903fe2d4c3eb8b9d06e1145600290d32296151c38f878b0ea204e40e98dd305a6375403d917d28ca311c1dd878b0496163c20d88f30fae044a149c4bd097628aa089ccf91c5e31d45f58dc51d0a39c465c80950826044c17b92bc84eb518c3c541d3877600143c58dd528c60b4c136827522ca51d40e94275800a1e2ca3182d304ba01ec6ea8dd322fa1d4416083690ada162407d84410a4a09d45c991730d1a145425d8a0913ce0a4c4de45158a7e200a24fc43f28410eee002842b241e45c421e85150af21a142a292f70b9e1d3c18f89f7043a23343b5878d0e3e0eec243826d2a0a127c2d645458e9e151414cc2990546199a2e7c629298a434a2c2c29f05ad15e6002842b241e033c002842b22e2) (ReplayFast.packedGroup 6 0x3f0490f8fcf018e1d5c7e5881c905f4d7436b86e30cbe193436883b7060209fc5e6878a903320643dd800110571f84404c5c110112076ab380009037000c57b809f14b9206694b86d70cbe1b94368813500ba1dac1b2873f093e1f143f787e2902f00042eb927e902b1764499866d128e1aec44d879923b10ede32f864d244a0eda407c4e9101313c4556480380024acc9638ae69003407c52e47f394fe2a342e28a8e8fdf00041e3864d0bba087c85047e38cbe1b94326831504fa2202053c003160a029c57b47e1974e264c55747578eae0002339c67312591f6e188883e8fab17cc3728311121d1f46599881b166d07267be8001078e197432684830bae551c58b893b1222072447d411995f604645b547cd873a238a3e2cb6b13262a8a3d7c7af2a7a082458a411b82362024583440f8002103c2088b968f7b278497147bb945a00023dcc5130b151ede5d78b9b0b7a2c223d4c6e50bae17742c7805d0ed62a7203dc22100f514ce37285d70bba0174a83921900f70c3c77d400b801600042ec85db174e2c245758b2316be2b2c208820b228603240ac87d100f6206c27f93071721118e23b8462870f197c372864d13aa229429982210f520e1a08dc11b02322be23d7d53d167d1ea632e85dd0bb605249a34381860209fa168c7e9104e0b42139c27307010bfe13b82fe8f4f130c8ce479b829e44c47884787a8921b942eb85dd062609cc90981e28ef753dc5054249a9e62e2c12446e18dc20364a5247779e5a09ec797879b03c91d966ba831d1aa91d7e23b84c48eaf101c2088b8e81c3115407047438bb21d4c22390da8d7b0334524446d800a00f2147c28f08d9141e38f8506888b11140c2814123ee0d7c36d88a88aeb1d0446145078aea1482222d1a9088906f6059808127c903b60de945681d703b407580272619111629085070dce429a054c0a9297e111231bcba51e020eaa147c28b051d0ee66eb8df5051a317a13cce450d7a18da087c3b9021d099613282790ccd1cc600c8ff929cd141e36786d30a4110666728d7d063a356a20bc5b91ad5043e4bb8507021e320220ac41508323a042098e6e882b105420b4717a17e3c8415a43bf9e3a03dc241802b077d03dea3980f70905105e20784171ced1c460118f211001106620884191ce91bd66698cd6851f0a3c62046eba48203b48719231285d1a6e02e869a8d9b0864791447d84723fe209fc6a925ee3a7c223818f032212bc1cb813f0f0a52bc831413f9d5a4bdc74f81910d52111c257818f072e12cc0a1813f0152136c3a8878f29d21ce423a846f08fa2a5235ec5bb0b72360a350d1f728cd1a6e11d86871e5a3cbc33345059c961414682446d9b96312a040c0b3010211b2346c029150d19d6a989217036119ae08f918e8cd32a2c3c746618b263a0a2f0c6850bc1195e54193608c9f12ec5804643828a14ba31bce470b8a3622317c2c30a7d18a63548751088e199c11e8239117a37647654625874a477436d946a8a131b3446943d38dfe18941e945018a02142468044278dfe189434184270e89189e344846b05010f5e30883d68c3b05147a791e68c331a9ca1e4615858626fa309c6171dc917fe19d8a00872b08c41ca877683e708fc0f9431fa1a60c7a2fccecb117917ae090918e870f09fc1c345e99c8639042818cfe86470b7419143d78bf221041eb45e791a6234484f89d68bc310f431b40718df201c22e1d5310c563bd421684aa8b5b3b2c88e457b807e15922bcc37b21c1152e1bd94fc8a8b3e3c46590c28a5f160c9d245138dc61b5c289452d8e8229f228aceed0335144e3729227289d143e7138d0b063a3782148c28f0522373a0b8c6570cc212ba0b7cd1f02e233620adc16f02b636421cdc41b1a4205f4660435586aa16cc1cd4507877225dc64b40c3a0d2030a23fc25308fd13de00083c7169113ce372952b062912960179126893f4f0caaf82250e8912264b78dbd0d6511fe25e847e890b1b4436b874488ff029c1078fca82df056c0b740db81b629ac4bf439b8736387a239c4a926ea12aa235cb5708d9115e22b815d298d115e69d81671845056e0ad8e6b199e05ac6634453817645d220dc17102ee336a1f6c7350e760484968415b82ba0564685403b82b600ea114c229142a16645074339867245ba1f5cbdf17f90f9e05a9377209645120b7cd2902de33921eecc37051a355a1cdce1b0b8235ba1aace1f1c3216ec6b64065a672019214ec35505390d46480839b06a10f06220844709890eee39b87310dd10dc605a913286c700ac296435586aa16ec2d98d8e86ab397c2db8d8c86a30e6447a4339884a107c1e242ff8cce0114a7941f383e60ae20e9c2190d15054e0e9815285ef051474942bf8f1624d415f868504cd0b3e295853514250afe494859b0d8a14ac744412d897a15ec5804113825a044a14ecd911cc217047314275aa6245d2133c8370f19098630e8a1280970cbc025424787ce24ca108c91f11f20dbc49941538422054c2dd85bd1cf908466d48dad0b72368a0e9c21103a508a62cf859b1409085611c801882a73a0c2e28e88825b054c09641d383a6203c6d542118b6616dc2da8da083a717042e18e7e82ab0754a7f4097a1a6406a01dc0970075054e2d985b71b0904b66c485c11c95044e7248d870b76393a068c0d112c90436279848928dd)) (q (ReplayFast.packedGroup 6 0x1ac005873f014e4b6403d40a78f0e01ee27b87a880d71cfc005925300f6499400083c7145201ac042865f0c9a09fc00083c714522d2c5af8b23173629cc0708aae810b203c000406b801602c4899806b016a3dec02e8865247d01ee36b86e30da21dac1c181ab0bca00fa032c001162e177c5b7400b810a01ec372806501d60c3c00580a7025208744fb85d70bba43b432680c9106e1cf489a8001078e464c32e864d090e3dec4328b0917622d7c5cd8a7315d6045c1098455054d03ae05390e30015032600580a700f6021403281290dca175c2ee90e3061e43b410e952b13ee017427b858e816b00042eb89d2814f01ec04280652b561f52042c065001600041e386e5102e029c5148a03085602d403d808506220c3c0949368810b175c2ee80c9010a4b3c0f34085814e00041e38817140603240058129145202d4032864d0dae197c36e827d0109032605380c9038a01943268837126615f407540c980ca01ec50e40a7902e0194005865f0dca01ec0538311253a0d9494e85d7026a1e142c1892d1256247c5678934814f002c871807b0bba019432f864d102e029c23b82810bae079c2f98001078e1b44005873d033a206c00085d701920f2448b40a780ca002c39386e5014e0bbc03d83110e7a13b407f887d04262d3a053c56d0bae177405381c503ce0174075c5d70bb2287a053c001078e01ec368800b0e7a06748c9864d00ca029c40b865f04fa03ac2f980c881d703ac27b40ff80020f1c8c980a7256a3e4427640c98e4e48dc5b18f91161d02f6127825314bd019600580ff085612d4064800500020f1c32a85d70bb202f408c8a030986046c02e8785125a24bc03288f9126a252c33b860b0d2e466208dc00b000a00f43c54119801603fc21585d90e7a046400085d717022494496892f08b2182c53b4119819217642ed800b000a53840008b091722000c20387410e7a2d7c5d88213022e3de40ab9081159605945d740ff819200041e380f59452205a071d3e90b15031e08880c68193002c002803d0071031e08b8aa080f71d04005c0c7090a002c06480f500f62294071924280f71b94016807a81c7032400580c7090a03d429980e281eb032400580c7090a03d489a802d114a490a07ac0c9018e12143f2800b06d2566432a865f0c9a17642b6876b01ea12d445289d508c6086c13f82b9126623e449789010d1e18ba07ac76b0192002c071c001078e1974326921d0906163a064c0c70192121437287da8193002c06384850002032441587ba81931dac2c78589252e11dc1c3400b818e121406480e3114a086c110800b00020f1c3268029085a0ed401680c501ea1eec404800081eb03243f0400b9ef6092c02e934b16be2bac0058b2316724b6c0da8aae81c7490c064c0c7090a197c372864d01ea0d9406488a513aa118c10d82210502046406386e5090a229411080e2819303d406384850c1203243df842301fe4f2440080010496046c5838b0516064b1c1d987b1106214ac25d92f48237092c400800310061ed4416823505de3df40e292cd0ada175c339837481ff031c36886d7019203d407f86e50dba175c2ee90ed061e1baa064c40f0cbe1b9407a80ff018e046c24285d70c9a177496680c905022004a83830f0f5e06945828af908fe2bda0d2c40f145e1e4c76a81fe819303d496680c70cbe1b941b284850bae1774064950701c70c3c44040c9818e03d405380ff0236121432f864d04fa494c17781d10406032457c820f15ed0326517822124a601742ec85dd0bb64b6c2c781ff00c2018c06481590032069407187df1db63bd43e587d0840708141018b3e83a3029c20780c702361c9c0e88f1f15f107462078a2f24a207fc0e88041293a1fca0ffcac70b8a2b2207fc0c70236121400083c70cbe1b942eb864d0bb203d418892530be603fc45289d508c607fc13a827d08a21eec47b89172a860f24153956881ff031c24286e50622494c3dd80c701fd03d637286d10dc61b5c3b580f481ff1c9c0009295145e09cc2778b5d0fe2461414240c7818e049c89a80fe84a32bccaac9549134d03fe07f80c72ab6193441b873f1ef64aac00085d726962c8c14b8bb081ff170406392ab0bae03fc1288f7d0e7e557c53188150e7e4aac2eb85d9125a24bc47c860b049e2c9a128c0ff024e0c0c3b5901b076d04660008b6b15ba04645338b1716822cb42088251060903fe36b86e30dca1b4423b800700ba03fa2e0c5c1018e4aac00083c70bae1cfcaac892c8b831cfc06392ab0002175c9538273052f177c49642739642171458f40c78f760a5c3de929710321934063883705b21f82063c73f04e64f3402e80c685a300041e386d70dc61b742eb86d1043e0c045ea427380020f1c32e864d090e205a063c0030bba02d4307940f04e64f34899921f0496114406387570b8200042eb89150f4226dc16889610afa2c8a2e0cbb10b822eaa14bc7bb0e7e0a5c02e876b0fde1f1240ac0010bae299c58b8ab716dd1f1637283150bae1f14496890f136e43a214bc00310324a5c25a87bd0dae1b4440e882f0176088c3c5849f05ae496416086d70caa19743c18297102920be3de92971032000c40e935d0cbe1934140873f0fde1b9418a824716d616ec5b6481d8e7e4d7436b86550bb2177436885890b1e1144417952d0f16127c3c1824b09fa) (q (ReplayFast.packedGroup 6 0x17da1e4c00115290ede00094a4876b000454442638002098a1cfc00114950e6e0008a44872b00043d1438780021e521bac0010fb10dae00087f686ab00043f6431b80024c3a184c001073d096e000825a860f000451d4139800204e2182c001284d0c0e00094fe85fb000489242d180024ef215cc0011eb10a9e000942e852f00049a8427380023dd212ac0011ded09460009098849f00047a3423580024e62111c001061108860008962808b0004022420f80022b6a105c00110510826000924e840b000489d420380020c1a0ffc00105f907de0008f0e83e7000490041ed800246320f3c0012315078e0008fc883bb00048a241d180020c6a0e6c001200507260008f1281cb000407241c780023c020dac0010ccd06be00086e8834f16a42658f34834b07b46ee419d8c12185c2f689ec830f00043a8877f12d105ce358911d038e12aa0b7d09503be1cfc18641358022005c22588bc825f059c67b412998aa310c18e8c0a823703244984119a1f6407208bc3eb17e903fe7598001015a077207ac0f5270205a40b28c1081eb31e46d540ed81da07da075c399136903a6223944081c73f4c48f40e18c2a268a06fc16f02be0594662407b82b601ec1cd8e6b198d033e0b5839a80eb01d4067817702d605fc60c40cf80ea115c6948173187501d606780df00ea348206fc15f02d23072067c4571b21032619d891e818f111c75f82e90f4903167a78f530705030e000855d00f102f61c78922816b09c49f040ab8d3e0e52053c52906a90216a60891280f7057c20d406b8b3a421a02ec6a703e5002e36a8a40800f0b8c8e54003a24218f431d4001800201ac001800b0c9a1b44067876d000a457a000c06b000e061c8b3921300ba1b14035800300020f1c32a85d91452280c8b68fb126022d4490f8fb6800f001c001807b176201ac8f180cf00d6175c2ee805d242645440f180a680f7069c00340658b2e417a003c00300d600041e380651452037c0034065800601ac00080f51762001c1ea8a7300ca115406f8b9a80d7002c4af800300020f1c0558a2900d610ac042800b2302002c000908b00f613c455940ab8d8a0212053c00300020f1ca9480a6810b01ac005928721160214019842b00061eda042c0030bb21774097812316be2b2c18e84b680f7002caa04065835e002c49f40078fc2000e001800701be033c02e8003000e031c05a807b00161b5c32a86e50bae177490981ab0f1a078c16a808520ee0dac187806480f702ac003c00700d703d400585d70bb2498c8828b0e800f000c00586d70dc614f48c0842125b6149a001c003000e01ec035805d2a561b94abf80ab062603843b5807a80d70174a95865f0dca4d9cabf876b06ca01aa03dc0030da206ac2898588800f000c2eb80c7019e01740618007018a298c40a80bd0dca017403d40c380ba002c37285d70bba02c48b5831103ce17cc055927b169e2dbc593824f01fd01ee062831501fd001e05580038006001c061807b019e0174a9584f3019203862f980658016175c2ec89171232246c47b80650c1a03a2064c05d09e603ac2ba929680f7000c03d80070ed6030c00586d70caa032448287830f11030e005954d13aa4a5a003c0030bae177487680e101ea1b9418a800b00020f1c2ec807b26ce001c31680e30be6245c48c891b0c1a030a071c65f0dca0d94005822324e2220496640e1800602cc2eb85dd21da002c36b86e504da1dac3c48389070a0c4c85c93f48007197c2eb864d01ea031c0018281103603140708a63102a02f44d380e3017a00045938ab314ee43a4104811107924af207fc5d7134e002c2ec88f711fe23f430690e8800703d40638003018a01ee02e80ce800703d400186e5018e0c4407085f30cbe193413e800b000e49ec5d985bd1745000e06380f50016000c0e680c48007031c07a800b0cbe1b94326827d01c20c545a8800300f6257c5b78ab315e214748748f1680f7010c03d40f58016496a063c00b2a19030e5b78b0f16c62c9c5598af10006031c10580c281d70174aaf40e9964e095453b40bb817610ac0a840c980020f1c32f86e5071203a465280c91729038e00585d70bb2269c30589b281c3197c326827d00020f1c2eb8250818b1b942eb85dd018a079a067c00b0f1d0326111800b0dae1b8c37286dd0da243e48728ffe818b1fbc18840b5824a02c4062408589ee002c00083c70bae1764aa392a116dd01ee005865f244a4a34773406b8dca0c5400585f313b1002e005808526aa021400591e300d6021400587410cbe1b942eb864d0bba45440d592130502078c18781c921c601ea042c085090a002c055c5d70bb219d2042c00b00020f1c32e864d22d641fc40b407b80d6002c32f86e508be0d7c3f1406b801601ec9aa806a80f701ac005808522a213dc05a800b22a213dc2ec85db000a538432a865d0dc6197c7f491e3242602ac2b1925f0a6e0ae434c807b019e24f43eb9580816b1b443b587b90355021639e806b80161b5c368806b017202148b58744814f197c2eb864d04fe54fc4d34085801601ac90988a480d701ac36b86d1010a1d14abf800a810b01ac00591670f7d01ae36b86d100d61d14aad806b0dae1b443a282d10016029c0429288814f197c372864d0ed651240d5878b04fe13dc071838480f72d2c59c828d152101ae00083c701ea) (ReplayFast.packedGroup 6 0x2e0e4800b28c64bdc1c58785120201f47ad90cb03d618243ff88f880fb2404498892f07ae23e2005c19d0d52002c05c92030b0e002c05c86a92406072403e9173074e0b4c01e819d0f0a054c0c481a5037e27ec25e81c19c260dfc70a41bf85a6242c6798e1f0a0638620d2d44d034a26ea0c5c5b90b7e387a05cc00b00fa45cc01e818b02a601f48b9818b0106002c0e483a5074e1c8401e819d0d521d443b587670ec609e444080b90dce0c0c2c394f30e8502e60d7833505ca47d2005c07d033a070405781c90f0a067403e81c121e602e40158a8322e60e941d387210ea206fc1b18703081e065c124876b0ea219fc35482970e061c8420382d10e86002c101841684931d440e48785033a01f40e081bf06c619fc35480b90e422a0c381840f032e0a5c87991730eda011c3a886a9052e45cc1d283a704921d0a053c0a71c32386c2db8d6a837f07243c2819d00fa070405c802922e60e9c1d28721007a1aa43a88601079e008c34581f5093617f40df87670ed214cc44081128383133c8ba85d680fb067435481c1074e021c2418f8700f9120e04383a7293e4dcc69f437f8b6638420e0c1c9033a07043c284831f320b52124cb0b06fe039c124448383921e141d2811a838307243b181c085ab249449889290f8224aa0e0c19d0382111c2c341c18d5207243c281c105aa046a0e0c19d03921aa41c6876703810e3675185a683831aa43a881b50db207243c281c120264474098814329e617bc194c90124c6130a0e0c19d0b0d069657280e10586267ca26419d83921aa43a8843d131e1a140da819d0e461c840d283290b06070482584831202130421e83a7010e1784a8b87ad0336067c9098fb086530724342819d0d9e1db41b487510e420694354843d036a263c480904b090d06960e48545033a0a1c1698723007a1c843bf81a5071a0ca4321902d1352284450b82c322150ca64ce83d713dd06960e487850d5215140ce82870d0a1d4421e81b50e421cbc391803d050e0b4c0d282cf1bf5069614380e1058614c40d289a8833b0724a3886a905aa1e1428e854f05860724a3882d30d520b542a28785033a0ccc440837f121e0ca46f6419d954a0e2ca5e867128e21aa416a870f0e0253e42ef88b706760674779454f8d520b547708545839213ee3c28930890f0724342843d0f0a518c043950b1d9a00f420f8ea3181e121c313876b24c60b3c726441792de09221e9c5bd082d0dbe27d875c866b1c049a681ae864337e46fb85bb1ac10c4e34482390369072649986a90f1e50941c5871b0626072496b890105b211bc379866d05c2183c108836907a608c434a85d125ae1d343549051118e22fc44588591d924e44771892f02620c841608335125650fc3448458866b414446385d1149a153c492894f0d121c64824947d12510726354878f284a0e2c38d92d706261d4419a843d131e2404170866d218a24b44878681036a0dbc11e823903910dbe8de88f8866b151419a869512010cd648082e10cda1d34862892d124a243c2bf836f11f24f6c84a892f0c120cd22a2c63f05c22404492857f086e24aca1f836f026223e444788210cda4314496890f108e222c9ed90950c121adc7c08f8888fb1a240da823d08f90f4e862890e86df08bc1b7854506890c4e237891e83930f4c37f90670096077c1e88019269a072418946278d0247ca237c3a51ba1091612281c283833a8c23781c08be724cc2f9890e8c47366463881611a1d0a5661a8e97106504ce0998295104a2af230ac41f22d9145e49a892b0d86247a029d21728750116022805282b334140ac8d8883a30de47f88687209a07449f941bd837a145c840460f9f1a1d6a306c55d0299182e35583a3284a1e3a26bc00509ad07b6a1681ec80bf047c02f45ff81a606048354015802a48b22fbc205284517ce1b6891e891f17cc62e8e31091e38aa2f9c5f318ae123462c45f389222ea22f5ce3305ea32fa2f4c5c51c6517962de85bb1c59027604e80951875177e11682c3064117763528f5b036a3b5c345440d8e0252a4853838b0819176e51a835318c1176631a8932817b0e7405e41ed9f3615920dec1ed1f7102d634481dd050502060de80810169175e20f83ce8ba72f2c5e0815d17c917060f681048b4f12cc5c484a88afb1c7c182440d826210320fdc57303f515d60c293f289ef413c27b80908a171c4c7ed85a709b2142a176c1c505d914de325867f0ed218c418a4215847a0852238cc290ee5119623884650369056e03d903100e9033e10c93ca80f7056c067807a8a671c049cb4529a9f2288a293cf6129de006228ec9b90676271a289c3f9208e147c2558651004e0732282c623206d140638f8ff9044113de02681b489e717fc4f244ed867624c2265d13512dd0876014821d29d5130e48f8fb5125d12de2f485010a0912161ff864088ff501c09a43358ba608c419a400180021b8223bc0010c6d02060008080837b00040de426580020992235c0010cd5118e00085ea88bf00043134459800218a222bc00108d50fb600083ec88ab0004a5f43bb80020eea0aac00102a90f9e00083e6821b0004086444b800247b217fc00105fd108600094a08533000414c4079800201e220dc001172510460009478881f00048c740478002011a13bc00104ed101e000946e87d700043e443d58002))))) (q (q (q (ReplayFast.packedGroup 6 0x43843aa831b016208ec9518717209a010ca51905905d606ac480890f288647dc00c83d50e2217fc9c5824d0a8a1a8c37386db22a2459c90988a908020e4c89c424d8db602c48a8916b242622a489c894b07a2143c1a2829117fa13bc63841e5877e00b43c541659d7e4d1c2ae939c805b3cb4153877f0059051e8149015139a00ac691402d877e00b43c74117806e2492016c23b04f6471c7968f2f077e178c15383db06ca0e943aa802d14f209341ba81ab0b1e045a016cf2d054e0e940d591c71e5a0efc11d85e304f63dbc01182a7074a3cbc1ed8365005a4ee43aa83bb0c0e09f42c78737040a045e471814710ca0534024807681572fd45ef8bf302ca045a016cf2d047609ec8e383bf0bc60a9c1ed83a5005a163c3aa8701035604e43a2827502a500b679682a7074a06ac796823b04f6471c79783bf0bc60a9c1ed823b06ca163c15383a51ede051c4328ff103ca238c014802d205202aa1edc3a506b20bac171913927d600b407e907b11c6163c43289d0854f51ec82c4147838a4fac0a38ebf0eaa163c9ce856300321b4c36c81d5054e136c1ed8951129a21fc4fd43db8c3a238c2ce84db0b1e4e741ed88e3147203cc68b8c8909e2343a214c4291b1a544c6c84421a3ee4e7400c440f819a1af422743eba6e6228a0cec52b0e261654767850b10ba18fc8dc413f8d521c8c3a8813f033909ae135891e878b060c0d5438f9bc237fc1468c6a869713841e24133871e04ca0e7c1cf06950f9e22c800a8463290c21040b3816608c2022c29700890f2e36f847c877f1d5434d427d8dbe09f2057c663015d0e6e36c90b8831b063480543878c4a11ba1aac11528610d2e95283be867b13542f342d1a42e170a060c74b01810b063aa840e84fb1b4c1f5426384c60f9a12fc73907350936090838681ab03f408184df01aa0c1a119d34d066a05547fc4217842e16120a8c42f02a108c61f3835504be07720f8d2af16a21a24234825f041e082c95241e1863e1f9c22982512421025604a811126be3ea20adcb87192504ee013815a81573c0c03b404d809a15aa019c2cd046e1a242f1827d00c6076c019406d8ea21c0482693f3052e011a02ac221075900de01b84510b1e00dc4998037124e12e422884c50e8e10d4349866f110a160474d8b99118e213442388591086118435b86bb049a0f1c304878f125a1a0c47c4037924e12e401b805500da4694055892d086a1a4c906856d08b621d429a85c70b42238c80980c8815711448138587241a255202ac0550f1900de01b892700da1c0c8d2892c80db015449840378ed600dc25c8451098a175a01bc4b9124e01541b4803708a2164c49584c508da16642d081531252238c2a78396806f24c449a80370b5216bc2d8892b1252238ca4480c8806f24c449a8709086a1a4c33794cf05a2235416080ab109a214c42382870932125c4ca91c500da0f7c49686090c22187c33f88cd069624bc01b937d00ba201c0f8811b04962c640f04055924e1a4c25c84510dfa177c02a876d0f0a131409d89350466469c1ef823112163a0a119c8530bc108c633782310c12538c44c8e990a8108c61b486fd086a19bc11889290e263cf416880ab0c3224ba055c8c91202152c055891e84631c7c00291cc827716642cf85a1140e254c47193a30e3e04eca44800509b6054c8bb852080ab15b449384350d2612e402a892d0f0a24d4538845b0bc101563c2856d0bbe249c21a8693097224d45388055123e0f2c1178231046617942e8833d15a10f2e3a4856d0cde0f2a2f2c935086a19bc48f80ab045e08cc2f085d1886a19bc426884708c246bc30d824880ab1d242e884350d2619bc2f0884d108e3f5402a846104920dec12688f880ab179447c84350d26214c4238055051224022f2c66f0bca1c542a082d111aa09344268ec08bbf1e145388451097213142ef45e5915a178646a85408bbf1d9c2ebc6c51d05169e1c8891e8a9f06040c494f0881b0b8c20645458d520ae2091c37d0d0e048c0e682351f05001e7b580068a3f0de49ec43e5924e0f9449740dd81ba006228ec74b0be9144e2b78896843b08ec9f18ff1043a07921fcc43d0611067674f8ead0ec61d9c20840a38d461d4439283f9014622d428f819d0a25130e25e870a83f310e476d823704fa3c140fc853289831c0484a81df2766089413d4449847a11240da44839ec253121e5c5d107961bec3244055908e213433784610d76015416090c0868b17ac72541d1890635e46bb85b91af9073632d87811e21048e380904d074a0742051c3f90245027e0518d6f013e2f2a057c65b0ca602bc0e642e185c20d12259c685084214ba22bc45703ba054a254cddf1c21126e24d88690ec9126e37a8cda890f377c70a44838bca17a47184429885239842e28e5a885316eca7d4417859e03d21ebc44103690f4e6b783d31ad10dfe2988e1a827304e4188436382ca30c2168c69113b50aa614c83b0810308dc13e828305460202124c69327ed07a62c98f32837f136c3a9871f14c9036606c87cf02950696619816902ca3032091c1a52076048c86593150e7a432a0d2d0cb03d2144426f86d321963d6c3528fe5034a12a485184290ca23d840db85ef283106967f2819d8dbe1b4c8658f5b0d4a5064541843d0d0212cc0da82a90bb902e656f819880fb385c70e85b91c41) (ReplayFast.packedGroup 6 0x4cf4480413f8782054a097c59d0b46285208dc003126101a627d800380d2000c19d891f2026028c4959027124d028e1c3800a800724d4051892b0b2a000a051c069014603240a294890ed64faa051c727023624d4034814512521c9c29e80a3124e18743b5942c8147134c2cd85310e92533c09788d280d301a4a56813f11c624ac2cb94ad00d21c8c39386f105de0ccc4258143217224043968399125e028c191892710a216aa0a1c14f0b9634c209fd4af0182045a034c069295a00f439388e305de0ccc49485310b3a38ca034c72700d1024e0498cd7185a05e46ba412f8e4e0bbc199884b16b621c2060c13f1d5a1d8c1e4406985de212a001c7090de222bc29a80c10ade0bc4001863f00d1049e3a7868507ad047633883690ff6211c17682568203172c69d40ffa4461e3205fc37d14f902ee009800d040a22f205ac1230f19017e35590b30f210056380805f1f6212ac0b880b5023e11ac00a8100816b12ac1f987010a3203e40f9851b03020cd45749343016902be5ab83bd01761c7c0578587016747341f980b281771e140e440b5895e196c7f540b389b63a7c0a18334815f1e3409c871f0dce0b9417385870b5a00441f981730e610296172939503aa0c3c10c853281430a3c1dc409f80f6238a04ec291071d026e83e81c2813302fc04c817f02d630aa04ccc5302ce35ba049cc0702c204ba033c8c90c410146471804185a623244fc401d83ba0dc200dc16d0921002600d8d7d001230ec04c8d6f00820a8c18c8d908037002461d80991ade006c58680b3001230ec04c8d6f0036024c356875f098e366405d801c8083002461d80991ade006c58680b2801301040048201277d0106020801b161a07c2020c051003601040f580091ade019c6c8809b0f56180c16289c48137014400d804101262c3415580a480cf35bc1458051003601040f5800900ce1eac30189c480cf35bc1c581eb00120adc11b824100ce4ee416489aa80cf0b244d440518036128c91a80510ebe366400ec0b51b55006e033878d179602846d2809f0036002404e8067003a5044057920f084a36640288dab098a1a24586809b016b13a46d640af893a2c34251825b1b621e3c466926280cf2f2c04e80a11b4a006c100809f161a019c38d878501fe12742518aa50392096c20d82a1015e02d48a5919481ff1c6c262868901fe4b5c8a64067979602740508da50036027c586878b0d0e019c133809b093a531425181c7094211dc6c8409b898a4534233820a80cf1a1c586825d06f6083c8ae92b90612364200fc71d0c0900765e5809d013e024c10b401b9796027400d80a11b4a127474a809e8037027c1698bcb0142369404e809f161a0a7c152829b0416356c7c38bcb01423694586845108ca11d46cc8dad003610ac2748daa80372f2c04e80a11b4a08046cf83b30012027c6d8920f0916433c41e8827079a4ebc6a740098012006c6b7809f01322d4461d4009801230ec04c8d6f0037007c58681e08013026c04f806725de002410d82271ab635f418e831919ca064c6c84009961a026c04f801f00ce4a94251849d04ca362413b8d4f00821eac6cf92ef02ae092c2168093189e049c08e8ce500122c943f58dab1c06326a004c09b013e007c03392a509462c3424e827704ca4bbc125842d189e0474672848b1a9e01043d58d9f1b12049c004801b003a35f4195831d0e4e356c98b8a7b041d019e04d809f0082024c586815104a2019a0a8c01f0136027c216916c814b0774033409b803e2c3404d8689014a083c908409b961a007c04d80a5846e0bca04dc4c9093a128c0f78225085a1754240829f063d007e5868da5014a026c0508bcb003e0a7c1508d5b1b22072c0a883191af90546052809b054a09b4138826905360104049815108ae148a0e5c09b1b4a02845a88bca803f36940508bcb014a08947984009803e0074408881310761fa40e590ef036600246ad83e90be25512179c22501260b5a093c2f905e6326c0938d7c823b362400d8093032656c4090811d1b2234a4258833f19350a0632d864b07020a0204dcac51b4a026c61d4491832e238a17dc70105f606ba246c5c50b7a1ad47454487890e35ba23ec2050c1a088220cc1d1045228dc6f4831d1a2908a6114841888df01d4471446984620d6c22d4461875a41541ad80cd08b70a5c54d81b482731ccc09c4345a50e4a741a24459805e43ec26541398e8204e2193c5350ade1bbc38485950182135445782db20820c9c18888552855000e37887090e92165426a87750a121b1c364800288a70334359444fa49a429443342b18b2e35020e2c6170dda3bcc158861311620b6c0e2885728560c520d3c56f034e1b0428e44198832171440644458fba177221ac037127110be0738314882f1ab4022440193963d7c43b89c50e2a3c9c34e89bd0b3616544df856913810f6e25a85a50b7a16e464b43bf882e238a1c9c07711c50a461488c490516314a1a2c311062a087c025930a8637425443d90668613169c49a42a7957624d213ed3ed04824f2a09fd1cf027d09d618486ad046109365de84ef17c10396248848d18c9033e01480ce804307948a8824d0356062401093f3074a08ec1b286d50eaa1b6c07293eb088a09d47a1890f0256252c1a2852b125109d612681ab074a1e2a095c12b148d0086010824d83ca)) (q (ReplayFast.packedGroup 6 0x234c42f852b0a1a3b3c2e683e302163de2074c76f01b724d40159013123e1e1427640c7814a0702060c12525b64e2c56c40b386fa459c8aa82cd2afe049453e40a5831638642da8e1a805700ac043c015022d00ae471802b002a1a142c18441014a02cc0d594af010e14f420481930f020a72043c0b30a7a160c02281ab014a110434288e3005614bc0c9829d02621e0404340b3802a11042c187850ace04c44718069121e29c49bf8086814b160c3428b19008900d62d0803480bb156c549402f817606d41188243047e22f2015c02b0ff20114380802f0f0a0054a5d84c511c61f0c22e83c9059e14f4494859d1cfd00ae00a802f07164fac8fb81ab1ea2059401587851ede4054022822108b20b8c3918345014900ae3e6802f002a52ec9f5838b23ee3d440b2878d03560524262874f052600ac110850105c622ac9d3904d010a04e439a802305a626bc1148e10805f00bc02e80b2814b3d941df405d805e03040d5838b275a017400a876b0ed2158ca4d827314720292060c02f00ba0e2c00a87f90ed6159ca3b949b03563d9435580a58a7a40541df405d805e0e2c052805c8167238c1ce9554814b4eb42af81ab0cb20f043c6815320de14f202ec65907161fe4837876b078206ac01e8152808b01a4487402f8f0a1fe41bc878511c60e74015c06913b9005602e876b014a1e34034890f0dfa017401592db002a160c22380b3288a011489a80cd005e009c54184730182501c0a5922d07fe012435281368183017400a802b008a111c89a85cf0b06009c89980c1150611cc97f802f0aba1bf43a78ebf05c611f491680170f3e0eec80740c18d0e0794207404580564b6c00a81ab014a011447140b380561d3c1cf402b805601a44878a7d2ac601a44878a7d0e8200ae02e8015014a15b4034874f0056049c4878a7d065a0e54a2284b512522c0449a402b814a1e340158e9f09b6017400a81ab014a160c223874f0dfa1c7c2be93e70176473497f80c7031a0eb407480db085100ae09386fd0056017400a81ab014a01a4223874f121e238c53e80850e6a02ec022804908fa052a022d3eb075a01ea015c0e9002a02941d88351002a06ac2144015814a01a4223874f121e0304093812d02a202cc0bc802b005201fc0228f71095e12841d58429002a02c405b8f2d02fd01160bc807f004e1d3c034805d121e049c0a880b3018202942c184470cae14541d586ad0ece06c422a8045226a22f20d8c05d0b0602940608179004e01fc3a78069121e049c0a880b3025a195c28a83ab0d5a111c1c5876708aa011412788bd045604c42ae818105b624a4444834d1f1e2364a6a89348303112c188417980ba1d3c034890f024e0544059812d018202942c1844702f2195c2678a83168a107ca6b834b075614543b3820f01064d342fc8013037210ba0bcc069121e054409680c1014a111c7b884a1075610a40d88125085245ac53e40b38e3e02ca0a8c127025a01a4487874f028f1d04097c39f14f904b63b5805c824f02943c640c180d2243c1bc861c814b01742c18069088e1d3c06086a90f0a049c487800b01461a1ca62837d089202941f388bd071a04c48338328824f01a448787850d52030402e8583088e1c04093837928be048c9f5812d08b20e34607900f0f3e005c0a38484825b1aa402e84470e9e1c848b980bb0ece11a2093c05d08fe1c040d580c10f0a14f43548583088e1d3c47182cf024e1a1ca62837d089206d43fe934d042a22f427180d31de2051c07a41278f0a1aa4060805d0b0642dc2c182cf0a7a13cc13084bd0b3a39fc5f78f870ed6386c47c82531c950176096805c810f05e445d8929126a247c47c87cd0e261de411788d11d4a0d241a6836905b605443c6405d9d5a01a402e8179121d017609793a300d2243c9ce8ead088e060435894d7010e1ab4a8b823f083e049c8b8805c8303158c37383ab11760b4c3c684a111921d3c6fe8dff0b6e06046b1813909ae3fa2097cead00d2238c09781c301b60ebc48788bb05a623246ff41c38d5a111ca62856309c6159c3a7814b032612cc0248fb31f0e0eb415d41938ace158c2718230830337f42d98dfa82ff24a44648dfb19e2140c6ff41518e9e05420bcc78d0e9e0de4171815182720afa096cead00d21e147558f990a7a1b4c0a881ab025a0e8c2a5817385a605c646480a682a3243c45d800a825b3aac27186d90dce1b4c75687850a7a111c2b386a90e9e06ac0a582310966054c02486870ed22a0c32081130406107c44085370fa5039672a80e518ce1254729411d80d20de4487411b87224e1c7538876815316542c98a270016282a034c11b025a1b14034893502a202a40b98ead1252535446a87fb0d221bf434291bb02e20da42a583f911f22404464872b045a0474496417380d224d40a880a9022e05cc9bf892882e7045c493806914e224d40a880a90dfa1c4ca6a88d511a6211c42f81710a9623e4338824929c63b3c464860907be18641f2417182a21bf48dd836900d224d448f83090c8904b6034893502a202a40968927022e4dfc3278928825b01a449a815101523ab449494d511a21c4c2cd87491d562eb426894b881531bf43a787670b06249408b812d088e24a438f84db0afa3a7c2b480bb05b624bc1928901015209d20a8d26b00d224d4495859505ba150438a833c8287) (q (ReplayFast.packedGroup 6 0x4304abf846301710006004800100d2243c8fe80be8003011404380330002540403e8021002a147c3d684530171021e0008021002a020e0a78081a09a0112000c687005601f441b802100aa00543a78001029e0d64040829708c2122402240818012008403e801500022dec343802b106e1d3c0408033050e1c9c12582a31e5a0acc0418b3500d2238c2ab8cfd059627e2000c687005601f441b874f010200cc01080550dfa002400a83a1031e000415186ad1e5a0abc2fb80830e661062000c021002a0e84343802b00fa1d3c37e840700020edc36c80cd03020112019c03300fb0df40224033808a005401081ab030a1a84343802b078a484c8b382370a3e16348f18f1b024a05bc188800128761a9c7c54021802a01a448788bb0b0e00ac03e8069121e02cc1be91670d0e0084860803325b20cbc05f40218012008403e81ab00d2243c015921322ce015437e874f0756021c05f8735065e118c56c4087a426459c06081aa804301f40d5837b0af20e84010407d80d201f2041c6870e9e1d7c356826280fb243c04180bf25b601649f98083017e4b6c45d80150b0e0df402a86870e9e0eac04081db00f9020e45d80150b0e00249f9802b06fa1bf43a78735065a118c03ec055003601641d582b3257208dc22f406fa2962b8a02cc199013d01563c2802b9262000c487802b001224c4001890f059e02d402a8059001224a426c874b0e1a000c48788bb0ada0df40e2892c80b31e3445d837d0e021a1c3a79067212a077c84194c307a208949d98237047a434c39082031089015600a892080434554010400980120112008cea9029a034c45440098d0e00543a7870111760df4004805500de1e3438f8011035e161c1da84df09ba01647fc8f4d233e0dac99982a90f3501be02a800906fa22ec3808687002a1d3c0918723060e053c00884df09ba01647fc8587076a467c9998f4d06d5015600488bb0db60b9c17282e300aa01bc03e94370bf645cc00a814f03561a1c2c381cf08dd01f600482e306fa22ec343874f07520964040406fa5ee120c1d440558d0e0024171874f0dce1b6c02a87f900fa4d0c173806f042a06d41be8233002a053c45d85fb094e4ccc2c3407d802a053c106810080df002417383f30bf501661be88bb002a1d3c36c84df09ba004400c80610b0d00263a7868700b2020c0da8239047a3fe4004837d0e021e34837830705ce01bc9099077031243d42a48a7c80df021c34380590e9e020c0da8239047a3fe438080090f1a0c1c17388bb012a01bc964852680df01640418ba500de1a1c3a781b5047208f47fc80090f1a1c8c3808307002a101c043809505fe0b9c0eb92a5032e03e445d875f174a4a94343874f036a08f4380890104061a1c1be81f911760c3487d811921e60c6c98292630a8e01f41a0848d0ee102561be825904f5021e34380590e9e020c0da8ba50e0200243c6872306fa485412d936b04060c32041c08300b200241be878d0d520f843c080871e5a4d6c95281db033e066c08f916715d1021e354915503364a94056805e810701bc02c800911760df43808687002a1d3c3d6878d0d520f8439186a30bee3cb4260914b229a0f64086858680df002405a405980120164391878c80b322ec00a806f002a1d3c1be8087117500261be88bb002a1d3c38f801100b200240418087846610fc2c3408391760054037c4430b0d01669f981410a0100c619686cd14f606d2008c017001e08ca004c71f06fa22ec343874f0012531402c873f0e7a29d47ad93951d7a00440418449047a00c40ef90830e0d00c61688031003d016600494c50e3e0df4380874f219610e49ca8059025e1d1202cc785001253141d584a10e3e22ec00a8741065a0cbc75e80590f4e161a02cc7410e3e0df445d874f015e10a4030957f1e5a09ec1e581fe805722ec00a8586801322ec00a80090b0d007e7c5862b03b64d6a004c02b0e3e0df43808087003e2cec00480590e8a14e429d803280b31d3c90b81f714f90026015801f16761d3c1be871f1176012c22887850d0e1d0439f832f044647fc019840522ce02543af8425083e4304105829906120a1c0ab82ef0496005450380590012378202ccbf900b22ef2004c28709fe399c07480db00de0022074c111022a363206dc2070f2e4af46dc824d17d102561be832f0066459c2028b3b0e9e1c7c45d804b23fe088c39f874108a21e1434380db21820c2410582991cba362c6598ddb18ce02545f140db88f6018421883ef0465007e3a7837d0e3e012c3c2870105de1a1c125801509420eac06d852d003e07f43578407036a0f2c11e8233017e07fc0748e3b1cae32cc6ed8d391b860d548978faa81d30df445d914d067209ea025c2e502a9007e06d871f010e0df4343874f14fa1cfc19681f50c02007c1fb83f1240a08cc025806123de3cb206dc71f06fa1c04343874f073e4b6c0fb8223094a434ca6c8e251a0e41248178cec80571c7c3c280150fae12ec4f3802b010f22ec1be874f298605bc841921503ed00ae4a18949159e251200ac015005652bc08b402b925203a437e80872376160c08d80db0b361c4c7bb88d5108e00ac0ab801500d2047448789e711762674338824905920b1c085411b810e160c08d8045117623e208dc0e90dfa46ec1b480db0b36046a085c4bb0b361c4c7bb88d70f3a) (ReplayFast.packedGroup 6 0x1d4c1028ebf0e7e01f4225830509c200640db83fb00820bdc7499029076219042668152808300041d1878a800b1d4c39a873b0d1a001474982050082014403e841d00ea112a028cebf0841010600080051d260bdc3468edd204a1cd43a9873b040a3afc39f804104824a8c13d88e3048e01448fb901704fa033c00c8e9d0b1a18641fa900c80a31d4c03e844b00ea0ab421d404185ee3b747499025205201041ad92a303ca0142020c2f71d2640a476e90250e6a1d4c39d82051d7e47dc00c84e108960d74951827b00ce238a002d3eb00021a343c590131dba561475f87350e761d042ae8187204a2a94a128f6f099a022c325809723360104002407d86b24faa03ac6e709c613847b58245003101c6448852515623b2a01ac07100ea01ec0ab807d006a1c0404280d50e464bdc01385430f0500d6000813d00ea055c0f380350ba601c403e909305de01ec46780bd1b2234ec65a83370f8e1ecc970824b042100d6038807d02ae01ec03f8035010a3a7c23c407180e202040b581771a3d02066c0815f1a6500d603f8034809b3c9404884db009901fe03a8157010201fc355813b011d01fe3c1872300fd020697b807f8b3a24a203ec0010bb2091c870891e806b055c01a40719c7e34dc0ae8d8880d30f0c9d0405580020842022d1d9205601aa01dc001071100de2ed80ca805715cca4788c7108e214c336859309763ca414486c71119008601b8936802b000416c400b800200fa004c0010f1500164b380328007048417e40018006000447c4003800600243c289290e3e00843a78069126a243c00a800b000a051a00ac11d0819002e00186710f0a24d434880210b2a01a44878009000224a438f800b0dfa00ac342874f123e08bc0d38927087a0c2413588a701c60da437c88d5106e24b44028445125e224c48084171ee24b2475e849f03b21562005c0030f0a238c01084d50ade00540058044802b24d4435891e8017000c004878512521c7c0108379081a24d2001c009125224c4001890f0042002c471803b002a0de402a40158006243c00a836900ab0c9c49a403b805624c4001890f0076032200ac0150a2d002e02a89310006243c01580010f1a002c01d94f680ab24c4813802080771c8c3808685002a1d3c1bc82e301fe073411090a71ffa51d426f845a80570084492867d00e201f401d802b00fe0154261852880ff0024494402b808a01f4015403b924a011401d807d0056034203ec92500762d0a038c07d124a00ec0048785142a2494022807d0f0a00ec380807f00e2288203fc67f0a0901c625e8571086e0054424807128b2281a03ec925008a00ec004802b01a224a400080550a6a218c3bd84bd00162a142cb88e280ab000425e89f10266238ca31800b01520b4c57284c51c2900ae177802a807713548e08f5711ae16542a0403387a6121c2dd84a880570054487858701fd0026015893529aa23447aa8713002a24ac004926b033a2284580851307be249c25a8abb0866507a015c7851262032400a84ff0f0a0b543428931001201a448787c30e0224ac1c5800106f24cec8fb83610ada04c40154009802a0024495402b889e1e7a004c009006613fc00a802b124a0b548048f5714a62d0a019c00111f201a4487822f045a247c444890106f2405a015c00111f201a448784d9001213fc38c802b1eae1e7442d886100660da41bc826b126a00f4004801524d614ac3b58e5e80671c643428069121e1c0426c859100021db42b6924d0aa242f42958ecf0a1a01ac0988433124e17242e383df01de238c0d084b5097e0654a0f8f1716a201fc27a80f680571a14034890f0e021d2c41188b914a624d401e802b06d21db43c2856d12620b3c0e290271de60cec18b892d124e182448f892f07f217b2015c069121e0b8448f83790f0a0b3c71e40098012166c389802114a63d5c289863f0efa235440284330c8e15bc9eb892710c23b3c1ef850d217614ac00088f9159a3ac425a80f1283e00ec0a14021802a24aa004c0151256002449a859109fe0004034890f00420e941d1837911c6021407982d3119233d2010c591002a172c1d384ff00021e1416988c9126200f41bf4009802a49ac00484d90b22154c4368f8f0002247c55e88f880130084004890080430e8c49a400980020a1c16988c90b2213fc2958e1b007a24d2000c015001200ac37e8055004204c400080330a9615b403e89011252020c38c80810762064449a863929aa2c0432788d3096a250c42f8ed10955020604080328107000402a82a680fb01540048015129500ce02a80010012008401989e9026226fc4598a14806701540008015004204c4019807d138222cc50c407d806600544f540338002015425080210262011445d856d09b2296c9268f5711ae000402a840110da3e3c010813100aa223c4fa4001804200ac37e80150e9e00040198083074201f439a85f680fb000403e837d0d1a561411b86872456025413f80872035025603e800110f2021e03e8021002a00cc04183a128ce0614000802b0e9e1dac1ba81530906129203ec03301060e84000802100561bf434380150e9e1cd420385f700f9020e0198001004200ac37e8687002a1d3c0a790710a960dd40a68469008601f615190c08067008400a808300fa0004010802b0dfa002434380150e9e1cd41ba80812846)))) (q (q (ReplayFast.packedGroup 6 0x192c12f809f06be1b2c8ab86e70126256403b8d510426001c209849b03463e4200fce290061005e39187830d56196c97b8021002e054c8a684c50bc601ac30a945c802f45cc010872325ee1e0c03a8037011600e400191cd003e005c1fe82bd084e09e401191f7013d005e8b987230f0601d401092f7006e00e48e6801f0006022c96d86ab01a6196432d801700461bfc85481bf253601c48f884a504f210a40e8803511c60bd407540238e46473403a80030042034c3c186590cb64bdc8b9911b0c2a09e404f835f00a647c200fc65b0e02420c0118423003d01ae37384df09b64164a1140358b4a0f6c65b85bb192900c601880ad1e59008601a804520de196432580010336518c952806b0fea008201ac03511c5008622e84c500420114a4d890b0cc210d203bc43b00df33f417a80aa80d7021c022406399d60a3460540618dee00aa006c00d0111017e0338221007501767b7807713a24bbc9b281e480af15cc7aa87990eb207a2022c0451251013e0278d27187205d46d6404f809e015a028c3690e02055c3aa93f305c606ac028803924d6274402e802521a203549fd85c103560c1c288817080bb010449a8577125501461b480510082168c0ab87cd222e124c43b405180820da400a93f311f21d8449a88c528a2217c0358928808b00240208051008a238a028c001124e0d0c020404b9a9633a40b08c3e809304c4042403180be3cb2017c59d23c1002e005901506cd009638d80748047000c3a240198aea4132009c17b06c5002e120904e800f069431140038ea61cd439d80030e82002c00c80090046017405d832d065e009400981ff0ad6001c1cb84fd284a51fc3c88f3126b5001e0018735003200243a0873b0016008c01b800b0ea61cd439d80030e7e1d0400c80090046017405d802f08c6043c197832d004a004c22582e50ad607fc003868904aa00c4024935d00863cc4524847b00c610540ab8001011a00cc08389291202533429583dc80931cfc004801900061d4c39a832f065a1d0439d800b0046017405d80250026112c344856b026207fc003856d212a1e44141827b284a104411580a9071647bc1e382db111224a4496834d0df2202c40f40138ea613842ae80370096085412a80132666018403785e2804b1d4c39a873b00061d0400580190012008c02e80bb05f6136c270855d006e118c10a8689036a1e0402c4023865e1d4c0fb805105f60ddc26d846300461d4c2b08049272a0094000809102a6131483e86a3062501269ce93a300260124471807701ea13ac05540518ea64e7402593a300260bf422685670092238c00a8076800f0b8c003402f80060cbc073401980061cd400c805d00161d4c39d8741006e0024028955f08ea00bc05094f50f0206d2017c05d0ea6019c02a832111924b5c355802e80a30024028809b05a6232401940a1844215749d6405180ce015413c403f81be056469b401980161d040048019013605ca011c13f0acd006602a80670225004e3a981ad0669002e0d580130016196c332823d04720024a1281851179002e00986650cb6000c3a987350e761d0439f80190012404c0008091284a019c02a80bb03a606a40c292552772002c20180a08033004c00187350cca158c99791e50dce1d4c033830303724e8a009c00300464e749d1800f002600fc2b3932f028a060c9c5805100ce015460083eb056a0062028c023007e000c197932f2892002478d828128ed00fe39d873500061d4c197832d00464e8c8c4830508c64e7400783350e821cfc22384410ac2002404883c100a207548b3803e80a3546c06380e114d201e43eb857f1a2239f42818e8280471cd4001832f00a21874196805d015e1d4c011844b03fe15ac172916b030606142c680b103ea09ec02a8018815f02dc00480a981220b5a011c73f0e761cd4001832f00a21b9c3a9805d0176460c18a84db08c618743a080090002024401194110806459c196832f15d200dc2f18055014312dc494405186023c6ca24803708160284033400380a2000c050d0130011000600081c8813f00042f9409b8002182a04ac001018902460008668811700042834087800203ea042c0010af5020e000824681030004530407f80024db203ec001296501e600089ac80eb00043c7406780020e12020c001126500e60008588806f00042c740058002162a001c73b0ea6014400280370006238c0d5800106a60e240b680410b1e08d43c080388083159ca16844d0d1a022a01bc00100a2001439a873b275a01e4346803720520e6c3c5403780020014028868d1dba4eb439a873b2b0a1d4c03c84db07da030c3a088e306d200dc07a80410f15014600083830009010655284cd0b7e0a52002d583000900fe9d1856503da159c37383cf0cca026a002c001007e00142f98741022500feac180010012163c39d8735000a17cc3a0803f000211043a98279094a11d40e486a9154a00bc1d4403f800200142f9873b0e6a1d4c3a0873f007e136c27089292b0a4bac23183fb096d00fe00080050be6002439d87350ea61d042258c2515ae0cc401f81c922ba09e201fc00101b200fa00cc0a1120100169f580010e7600643c5868d000a087c3a9873f0aba112c30581bb2072025c9038b2b0eed006639d8e930e6a1d4c1028ebf08423a4c002812b2b0a1a3439d87410e6a) (ReplayFast.packedGroup 5 0x50b4020892b00ca2492008c00f00061e0411d8011074a01d4143802d06ca4bbc02182b904760e940128755003a3ecc901804700da1bfc10e4011801e002c00183a511c61e0414386e705d20d641a782eb223a00441b9400f8016000c1d288e30f020b0c143800f05c60d641a793eb003e01e44d089990aaa269200fd3eb05d60ba44718011805a0f54977890b000a013a007c011007a000c005800f0f021d541b9823b005a0d9400e8457003d004600183a50016003c03a8781004a1d541b9823b005a0d94021801d004200440a68739040900862be82350e72007e01b8152801f0e943c08353001e11b44718287010e00540278fdd02a5003e14388e305860da400f803b0042003a00fc8e306ee010408b890f124e08d42aa892a80070094552800300160a1c01391e9003e0dcc49388e30f06192c8b98aa500e60a1c00a84bb0b4231dc04e805b0ebe45740764027804a1e0c552800b05860a1c0138079134a2684336802b0d7e1bdc8d994db06d20732013c025154a4134011c90f124e0104030892a8027516c493400f80f226944d1854d1341000e00991f708da003c0018287004a2a94471901319064d4c00bc03902a5004e012800300261e0c552828711c6404ca80911f26a600a44938a1b097604242c9892a8027000c64188e28007002c14380170026000c8b981fc800701d439384ad02ae0b0c01281b323ee06dc236900700060e5c0498023209a278c1cc804b02b60a1486391908047017c4d180150aba00ba009c0170016008c03180130139008e238816302ce0a2c6014017850e00940ab807b154a4052005c02302ae06ac005802302ae0a1c01287550cf227e49779015139a2a941a9835900ea28cc0168083027200ca005c02302ae0a1c3aa81ab00161e0403a800d0066029c01b8475002e00e2006c7390379002e0ab8099001a4bdc005808f0daa009c06a400d82060414013800c8047010447186950146404c1d2802309f200c41d29013004a42d401c836908da029429f4031a09a13e4493892911f224ac2cc867a8047404c051926b121e19b439488c7108e0924493402180a24faa00fd0150099004e0be8012802f53d422087550369001e39192f70f06196c3558075002e14e400f80072aca45cc32586cb004212ec427401fa29a13148b685e2800f45cc39187830d56192c32d92f7003e001c47186cb002e3efcab2802101ca123c25d83191bc6379c24a8c4480434bdc4934007802e559439192f70f06007c00381570d56196c325802122e6413436591570d72126c28781690251001e0ab8075002e1cf4ab2872325ee1e0c00f875122e6008439386ab0cb6)) (q (ReplayFast.packedGroup 4 0x243c48f800511c601041b68ebb117e3db476481fb12550016487809f123e01140039463000a2402003c041123e243c3198934800b010437b801506dd000e001809b1201000e143800305a6001c9f980970016455411d914b21a601d4471800f0f020064002836504de078c00640058daa0ba41a782eb1e9e03541ea800512160172007d3f321c201fc007846d1f8e50ea006c75500360034081808702a5003e03f84ad05d603f2005c28700060b4c00393f322aa452c8698075074a438403f809708da50ec7e3819a800f000c143800b014645341d2901322aa434c169802509ce003c36a8357000e0b02007c23b06be11b400b400b80060a1c8aa90d305a601d49b2800b0f020d647818011001e00668a582d3229a0ae48b8400f82a6003c01e4011806e08d401c400f804249ac01c83928017000c143915526ca0b4c005802500ea434c3aa904d04122a948a68dd308da3c0c04b88e3052a03d448785c51569002e001828721a601d43aa802505a6413410493651e06025c8aa82d3154a001c8a6803d04f2238c037890e8007000c00581ab0146404c00c80228017000c00590130355002e005828700f219b400181a1058602044d2800f0146268425d859300ae3d9a007c1ab0007002c14388c9001e000c1d288e30f020ae40088353006e) (q (ReplayFast.packedGroup 3 0x9547648da68003002400180410cda24ac8cb88bf1eda004c0008006801700240018045000a1c0408b8001000e00dca424007829e002a002c0070009002e0058007007249ac47185cb056224aa005c00b0ad6136c022400b801606ac22386590ca204d43a988e300b205b40f384e509ee0ab40068095001e4344004400f889a1994328800500ce09fc9ca830b00d20372006c03f27d6430402a400b8016035c042400b80fa0412003c00300110016020890f000a238c48f800700160db433686f7008a0b7c03e8131017a40d2005c90f123e0db475d88bf1d92001447187051202011426d82df28fe0e2c0248346800f) (ReplayFast.packedGroup 1 0x1438080410cda0024001891f008a002c03a8001237e15f409882db0f86227c8cb88f9117e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32240 : (runProg 6 (evenMask 217) (s32240,get4 s32240 0) p32240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h91 h96 h106 h111 h112 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3997 u14 14) u32 32) u78 78) u96 96)
  have u66 := (R (R (R (R Z3998 u14 14) u32 32) u78 78) u96 96)
  have u3 := (R (R (R (R Z3999 u14 14) u32 32) u78 78) u96 96)
  have u67 := (R (R (R (R Z4000 u14 14) u32 32) u78 78) u96 96)
  have u27 := (R (R (R (R (R Z4800 u14 14) u32 32) u78 78) u91 91) u96 96)
  have u42 := (R (R (R (R (R Z4828 u14 14) u32 32) u78 78) u96 96) u106 106)
  have u48 := (R (R (R (R (R Z4831 u14 14) u32 32) u78 78) u96 96) u112 112)
  have u56 := (R (R (R (R (R Z4834 u14 14) u32 32) u78 78) u96 96) u120 120)
  have good : Claims4 f s32240 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z5595 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u67 67),Z6902,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2661,Z7660,Z2661,Z2661⟩⟩,⟨⟨Z317,Z3780,Z317,Z317⟩,⟨Z1126,Z6046,Z1126,Z1126⟩,⟨Z1972,Z7038,Z1972,Z1972⟩,⟨(R u117 Z2785 117),Z7835,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R (R (R Z4771 u14 14) u32 32) u78 78) u96 96),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨Z1325,Z6318,Z1325,Z1325⟩,⟨Z2194,Z7252,Z2194,Z2194⟩,(R u121 Z2976 121)⟩,⟨⟨Z732,Z4991,Z732,Z732⟩,⟨(R Z1548 u96 96),Z6602,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u42 Z2365 42),Z7444,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z6928,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2690,(R Z7685 u111 111),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z347 4),Z3830,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1163,Z6126,Z1163,Z1163⟩,⟨Z2010,Z7107,Z2010,Z2010⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z580 68),(R (R Z4818 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1358 27),Z6382,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2238 u111 111),Z7298,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 Z3036 121)⟩,⟨⟨Z758,(R (R Z5116 u32 32) u96 96),Z758,Z758⟩,⟨Z1593,(R Z6662 u111 111),Z1593,Z1593⟩,⟨(R u48 Z2410 48),Z7474,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3647,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1064 117),Z5795,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),Z6961,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2729 53),Z7749,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3874,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z6198,Z1182,Z1182⟩,⟨Z2057,Z7173,Z2057,Z2057⟩,(R u57 Z2920 57)⟩,⟨⟨Z639,(R (R Z4847 u14 14) u78 78),Z639,Z639⟩,⟨Z1455,Z6454,Z1455,Z1455⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z7392 u111 111),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z854 65),(R (R Z5239 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z6776 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2467 48),(R Z7528 u111 111),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3412⟩⟩,⟨⟨⟨Z264,Z3722,Z264,Z264⟩,⟨Z1107,Z5978,Z1107,Z1107⟩,⟨Z1948,Z6997,Z1948,Z1948⟩,⟨(R u117 Z2749 117),(R Z7788 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z4737 u14 14) u78 78),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6260,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u121 Z2126 121),Z7197,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z710,(R (R Z4892 u14 14) u78 78),Z710,Z710⟩,⟨Z1496,(R Z6522 u111 111),Z1496,Z1496⟩,⟨Z2339,Z7424,Z2339,Z2339⟩,Z3183⟩,⟨⟨(R Z911 u66 66),Z5405,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1768,Z6848,Z1768,Z1768⟩,⟨Z2580,(R Z7602 u111 111),Z2580,Z2580⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3547,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R (R Z5603 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z6907,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z7665,Z2666,Z2666⟩⟩,⟨⟨(R Z328 u67 67),Z3787,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨Z1132,Z6070,Z1132,Z1132⟩,⟨Z1976,(R Z7050 u111 111),Z1976,Z1976⟩,⟨(R u117 Z2789 117),(R Z7843 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4776 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1330,Z6334,Z1330,Z1330⟩,⟨Z2207,Z7261,Z2207,Z2207⟩,(R u57 Z3000 57)⟩,⟨⟨Z737,Z5007,Z737,Z737⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6618 u111 111),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z7450 u111 111),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3601,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1018,Z5657,Z1018,Z1018⟩,⟨(R u68 Z1860 68),Z6933,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2714 u120 120),Z7712,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1167,Z6142,Z1167,Z1167⟩,⟨(R Z2024 u111 111),Z7114,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z587 68),(R (R (R (R Z4829 u14 14) u32 32) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1398 27),Z6402,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2242,(R Z7304 u111 111),Z2242,Z2242⟩,Z3072⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5122 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6678 u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2415,Z7479,Z2415,Z2415⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3671,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1070,Z5823,Z1070,Z1070⟩,⟨(R u117 Z1913 117),(R Z6968 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2736 53),Z7759,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1198 56),Z6214,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2079 u120 120),Z7180,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u57 Z2927 57)⟩,⟨⟨Z645,(R (R Z4858 u14 14) u78 78),Z645,Z645⟩,⟨Z1471,Z6474,Z1471,Z1471⟩,⟨Z2295,Z7401,Z2295,Z2295⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z882,(R (R Z5245 u32 32) u96 96),Z882,Z882⟩,⟨(R u42 Z1726 42),Z6789,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R u48 Z2477 48) u64 64),Z7567,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3738,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1114,Z5994,Z1114,Z1114⟩,⟨Z1954,Z7005,Z1954,Z1954⟩,⟨Z2753,Z7797,Z2753,Z2753⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z4742 u14 14) u78 78),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u121 Z1279 121),Z6274,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2147 42),Z7206,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u121 Z2945 121)⟩,⟨⟨Z714,(R (R Z4924 u32 32) u96 96),Z714,Z714⟩,⟨Z1500,Z6546,Z1500,Z1500⟩,⟨Z2346,Z7428,Z2346,Z2346⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z916 u66 66),(R (R Z5512 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1788 u3 3),Z6864,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2607,(R Z7624 u111 111),Z2607,Z2607⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3581,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z5620 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),Z6912,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 Z2671 56),Z7673,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z333 u67 67),Z3803,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨Z1146,Z6086,Z1146,Z1146⟩,⟨Z1986,Z7072,Z1986,Z1986⟩,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u4 Z557 4),(R (R Z4787 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z6350,Z1337,Z1337⟩,⟨Z2219,Z7279,Z2219,Z2219⟩,(R u57 Z3010 57)⟩,⟨⟨Z745,Z5034,Z745,Z745⟩,⟨(R u27 Z1566 27),Z6638,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u48 Z2402 48),(R Z7458 u111 111),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3317⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3620,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),Z5679,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,Z6937,Z1865,Z1865⟩,⟨(R Z2718 u120 120),(R Z7720 u111 111),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3859,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1174,(R Z6158 u111 111),Z1174,Z1174⟩,⟨(R Z2028 u111 111),Z7126,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u56 Z2865 56)⟩,⟨⟨Z599,(R (R (R (R Z4835 u14 14) u32 32) u78 78) u96 96),Z599,Z599⟩,⟨(R (R Z1441 u91 91) u96 96),Z6418,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2248 48),(R Z7350 u111 111),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u128 Z3083 128)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5136,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6694,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2421,(R Z7486 u111 111),Z2421,Z2421⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3683,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1088,Z5923,Z1088,Z1088⟩,⟨Z1924,Z6978,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z7770,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),Z6234,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,Z7186,Z2083,Z2083⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z649 u78 78),(R (R Z4874 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1475,Z6494,Z1475,Z1475⟩,⟨Z2316,Z7411,Z2316,Z2316⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z890 u2 2),(R (R Z5327 u32 32) u96 96),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨Z1744,Z6821,Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7576,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3427⟩⟩,⟨⟨⟨Z291,Z3758,Z291,Z291⟩,⟨Z1118,Z6010,Z1118,Z1118⟩,⟨Z1962,(R Z7013 u111 111),Z1962,Z1962⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7804,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4748 u14 14) u78 78),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1291,Z6286,Z1291,Z1291⟩,⟨(R u42 Z2154 42),Z7229,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u57 Z2950 57)⟩,⟨⟨Z718,(R (R Z4966 u32 32) u96 96),Z718,Z718⟩,⟨Z1518,Z6570,Z1518,Z1518⟩,⟨(R u48 Z2350 48),Z7432,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3230⟩,⟨⟨Z950,(R (R Z5518 u32 32) u96 96),Z950,Z950⟩,⟨Z1799,(R Z6878 u111 111),Z1799,Z1799⟩,⟨Z2613,(R Z7640 u111 111),Z2613,Z2613⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3586,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u68 Z1004 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6917,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 Z2678 56),Z7678,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u4 Z340 4),Z3826,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1157,Z6110,Z1157,Z1157⟩,⟨Z2001,Z7078,Z2001,Z2001⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z564 4),(R (R Z4794 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u27 Z1346 27),Z6366,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2230,Z7288,Z2230,Z2230⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z754 u111 111),(R (R Z5075 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u27 Z1570 27),Z6657,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u48 Z2406 48),(R Z7465 u111 111),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3641,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1056 117),Z5719,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z6942,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z7730 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3863,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1178,Z6178,Z1178,Z1178⟩,⟨(R u56 Z2033 56),Z7159,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z622 u14 14),(R (R Z4841 u14 14) u78 78),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1446 u96 96),Z6434,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2276,Z7364,Z2276,Z2276⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z843 65),(R (R Z5222 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z6722,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2459 48),(R Z7509 u111 111),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3384⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3710,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1099,Z5962,Z1099,Z1099⟩,⟨Z1942,Z6986,Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z7783,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6246,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z7192,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2937 121)⟩,⟨⟨Z706,(R (R Z4881 u14 14) u78 78),Z706,Z706⟩,⟨Z1485,Z6510,Z1485,Z1485⟩,⟨Z2321,Z7419,Z2321,Z2321⟩,(R Z3179 u64 64)⟩,⟨⟨Z899,(R (R Z5349 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z6826 u111 111),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7591,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3443⟩⟩,⟨⟨⟨(R Z304 u3 3),Z3763,(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1122,Z6030,Z1122,Z1122⟩,⟨Z1966,(R Z7028 u111 111),Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R Z7812 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z526,(R (R (R (R Z4755 u14 14) u32 32) u78 78) u96 96),Z526,Z526⟩,⟨Z1305,Z6306,Z1305,Z1305⟩,⟨(R u42 Z2160 42),Z7242,(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨Z722,(R (R Z4983 u32 32) u96 96),Z722,Z722⟩,⟨Z1533,Z6586,Z1533,Z1533⟩,⟨Z2356,Z7439,Z2356,Z2356⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z5587 u32 32) u96 96),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1808,Z6892,Z1808,Z1808⟩,⟨Z2635,(R Z7649 u111 111),Z2635,Z2635⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3539,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R (R Z5596 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u67 67),Z6904,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2662,Z7661,Z2662,Z2662⟩⟩,⟨⟨Z322,Z3782,Z322,Z322⟩,⟨Z1127,Z6050,Z1127,Z1127⟩,⟨Z1973,Z7042,Z1973,Z1973⟩,⟨(R u117 Z2786 117),(R Z7837 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z4772 u14 14) u78 78),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨Z1326,Z6322,Z1326,Z1326⟩,⟨Z2196,Z7253,Z2196,Z2196⟩,(R u121 Z2977 121)⟩,⟨⟨Z733,Z4994,Z733,Z733⟩,⟨(R (R Z1549 u78 78) u96 96),Z6606,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2382,Z7447,Z2382,Z2382⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R Z6929 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z7691,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),Z3833,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1164,Z6130,Z1164,Z1164⟩,⟨Z2013,Z7108,Z2013,Z2013⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z581 68),(R (R Z4825 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1363 27),Z6386,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2239,Z7299,Z2239,Z2239⟩,(R u121 Z3037 121)⟩,⟨⟨(R u48 Z767 48),(R (R Z5118 u32 32) u96 96),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1594,Z6666,Z1594,Z1594⟩,⟨(R u48 Z2411 48),Z7475,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3649,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1065 117),Z5802,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1907 117),Z6962,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2731 53),(R Z7751 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1186 56),Z6202,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2060,Z7176,Z2060,Z2060⟩,(R u57 Z2921 57)⟩,⟨⟨Z640,(R (R Z4851 u14 14) u78 78),Z640,Z640⟩,⟨Z1459,Z6462,Z1459,Z1459⟩,⟨(R Z2292 u106 106),Z7393,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3098⟩,⟨⟨Z859,(R (R Z5241 u32 32) u96 96),Z859,Z859⟩,⟨(R u65 Z1703 65),Z6781,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2469 48),Z7533,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3413⟩⟩,⟨⟨⟨Z270,Z3733,Z270,Z270⟩,⟨Z1108,Z5982,Z1108,Z1108⟩,⟨Z1950,(R Z6998 u111 111),Z1950,Z1950⟩,⟨(R u117 Z2750 117),(R Z7791 u111 111),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z469,(R (R (R (R Z4738 u14 14) u32 32) u78 78) u96 96),Z469,Z469⟩,⟨(R u121 Z1268 121),Z6262,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z7198,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z711,(R (R Z4895 u14 14) u78 78),Z711,Z711⟩,⟨Z1497,Z6526,Z1497,Z1497⟩,⟨(R Z2342 u111 111),Z7425,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z913 u66 66),Z5409,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1770,Z6850,Z1770,Z1770⟩,⟨Z2581,Z7612,Z2581,Z2581⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3548,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u4 Z984 4),(R (R Z5605 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z6908,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u56 Z2667 56),Z7669,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z329 u67 67),Z3789,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨Z1134,Z6074,Z1134,Z1134⟩,⟨Z1977,Z7068,Z1977,Z1977⟩,⟨(R Z2805 u120 120),(R Z7846 u111 111),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4779 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,(R Z6338 u111 111),Z1331,Z1331⟩,⟨Z2210,(R Z7262 u111 111),Z2210,Z2210⟩,(R u57 Z3001 57)⟩,⟨⟨Z739,Z5010,Z739,Z739⟩,⟨Z1553,Z6622,Z1553,Z1553⟩,⟨(R (R Z2398 u78 78) u112 112),Z7455,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3602,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1023,Z5662,Z1023,Z1023⟩,⟨(R u68 Z1862 68),Z6934,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2715 u120 120),(R Z7715 u111 111),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3841,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1169,Z6146,Z1169,Z1169⟩,⟨(R Z2025 u111 111),(R Z7115 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4830 u14 14) u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),Z6406,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 (R u42 Z2243 42) 48),Z7305,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5124 u32 32) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6682,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2416,(R Z7480 u111 111),Z2416,Z2416⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3674,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1076,Z5830,Z1076,Z1076⟩,⟨(R u117 Z1914 117),Z6972,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2737 117),(R Z7760 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),Z6218,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7182,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z646 u78 78),(R (R Z4868 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1472,Z6478,Z1472,Z1472⟩,⟨Z2299,Z7402,Z2299,Z2299⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z885 u2 2),(R (R Z5246 u32 32) u96 96),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u42 Z1729 42),(R Z6790 u111 111),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7568,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3739,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1115,Z5998,Z1115,Z1115⟩,⟨Z1957,(R Z7006 u111 111),Z1957,Z1957⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7800 u111 111),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z4743 u14 14) u78 78),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u121 Z1280 121),Z6278,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2149 42),Z7218,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u57 Z2947 57)⟩,⟨⟨Z715,Z4926,Z715,Z715⟩,⟨Z1505,Z6550,Z1505,Z1505⟩,⟨(R Z2347 u111 111),Z7429,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u128 Z3200 128)⟩,⟨⟨Z917,(R (R Z5513 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1789 u3 3),Z6870,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2608,Z7628,Z2608,Z2608⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z5622 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),Z6913,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 Z2672 56),Z7674,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z334,Z3806,Z334,Z334⟩,⟨Z1151,(R Z6090 u111 111),Z1151,Z1151⟩,⟨Z1990,Z7073,Z1990,Z1990⟩,(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u4 Z560 4),(R (R Z4790 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,Z6354,Z1338,Z1338⟩,⟨Z2223,(R Z7280 u111 111),Z2223,Z2223⟩,(R u57 Z3011 57)⟩,⟨⟨Z748,Z5042,Z748,Z748⟩,⟨Z1567,(R Z6642 u111 111),Z1567,Z1567⟩,⟨(R u48 Z2403 48),Z7459,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3621,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u53 Z1043 53),Z5685,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,Z6938,Z1871,Z1871⟩,⟨(R u53 Z2721 53),(R Z7724 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1175,Z6162,Z1175,Z1175⟩,⟨(R Z2029 u111 111),Z7139,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u56 Z2871 56)⟩,⟨⟨Z615,(R (R (R (R Z4836 u14 14) u32 32) u78 78) u96 96),Z615,Z615⟩,⟨(R (R Z1442 u91 91) u96 96),Z6422,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u48 Z2249 48),Z7353,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u128 Z3084 128)⟩,⟨⟨Z811,Z5184,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z6702 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2455 48),Z7499,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3376⟩⟩,⟨⟨⟨Z225,Z3684,Z225,Z225⟩,⟨Z1090,Z5947,Z1090,Z1090⟩,⟨Z1935,(R Z6979 u111 111),Z1935,Z1935⟩,⟨(R u117 Z2741 117),Z7776,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z6236,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7189,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z650 u78 78),(R (R Z4875 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1476,Z6498,Z1476,Z1476⟩,⟨Z2318,Z7412,Z2318,Z2318⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z892,(R (R Z5340 u32 32) u96 96),Z892,Z892⟩,⟨Z1750,Z6822,Z1750,Z1750⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7582,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3428⟩⟩,⟨⟨⟨Z301,Z3759,Z301,Z301⟩,⟨Z1119,Z6014,Z1119,Z1119⟩,⟨Z1963,Z7018,Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z7805 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4749 u14 14) u78 78),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1299,Z6294,Z1299,Z1299⟩,⟨(R u42 Z2157 42),Z7234,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u57 Z2951 57)⟩,⟨⟨Z719,(R (R Z4979 u32 32) u96 96),Z719,Z719⟩,⟨(R (R Z1521 u14 14) u32 32),Z6574,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u48 Z2351 48),Z7434,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3231⟩,⟨⟨Z956,(R (R Z5519 u32 32) u96 96),Z956,Z956⟩,⟨Z1802,Z6884,Z1802,Z1802⟩,⟨Z2622,Z7641,Z2622,Z2622⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3589,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1839,Z6920,Z1839,Z1839⟩,⟨(R u56 Z2679 56),(R Z7679 u111 111),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u4 Z341 4),Z3827,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1158,Z6114,Z1158,Z1158⟩,⟨Z2004,(R Z7079 u111 111),Z2004,Z2004⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z566 4),(R (R Z4796 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1347 27),Z6370,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2235,(R Z7290 u111 111),Z2235,Z2235⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z755 u111 111),Z5076,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u27 Z1571 27),Z6658,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u48 Z2407 48),Z7466,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3642,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1058 117),Z5720,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z6943 u111 111),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2726 53),Z7735,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3866,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1179,Z6182,Z1179,Z1179⟩,⟨(R u56 (R u48 Z2038 48) 56),(R Z7160 u111 111),(R u56 (R u48 Z2038 48) 56),(R u56 (R u48 Z2038 48) 56)⟩,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z623 u14 14),(R (R Z4843 u14 14) u78 78),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1447,(R Z6438 u111 111),Z1447,Z1447⟩,⟨Z2278,(R Z7367 u111 111),Z2278,Z2278⟩,(R u128 Z3091 128)⟩,⟨⟨(R u65 Z845 65),(R (R Z5235 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z6736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2461 48),Z7510,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3385⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3713,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1103,Z5966,Z1103,Z1103⟩,⟨Z1945,Z6988,Z1945,Z1945⟩,⟨(R u117 Z2745 117),(R Z7784 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4733 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z6250,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z7193,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2938 121)⟩,⟨⟨Z707,(R (R Z4882 u14 14) u78 78),Z707,Z707⟩,⟨Z1487,Z6513,Z1487,Z1487⟩,⟨Z2326,(R Z7420 u111 111),Z2326,Z2326⟩,(R Z3180 u64 64)⟩,⟨⟨Z901,(R (R Z5350 u32 32) u96 96),Z901,Z901⟩,⟨(R (R Z1763 u66 66) u106 106),Z6827,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7599,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3445⟩⟩,⟨⟨⟨(R Z306 u3 3),Z3775,(R Z306 u3 3),(R Z306 u3 3)⟩,⟨Z1123,Z6034,Z1123,Z1123⟩,⟨Z1968,(R Z7031 u111 111),Z1968,Z1968⟩,⟨(R u53 Z2762 53),Z7819,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z532,(R (R Z4756 u14 14) u78 78),Z532,Z532⟩,⟨Z1315,Z6310,Z1315,Z1315⟩,⟨(R u42 Z2161 42),Z7244,(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z723,(R (R Z4985 u32 32) u96 96),Z723,Z723⟩,⟨Z1535,(R Z6590 u111 111),Z1535,Z1535⟩,⟨(R u48 (R u42 Z2359 42) 48),Z7440,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z5589 u32 32) u96 96),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨(R Z1813 u67 67),Z6897,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2639,Z7655,Z2639,Z2639⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R (R Z5599 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z6905,Z1818,Z1818⟩,⟨Z2663,Z7663,Z2663,Z2663⟩⟩,⟨⟨Z323,Z3784,Z323,Z323⟩,⟨Z1128,Z6054,Z1128,Z1128⟩,⟨Z1974,Z7044,Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z7838,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z4773 u14 14) u78 78),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1328,Z6326,Z1328,Z1328⟩,⟨Z2198,(R Z7254 u111 111),Z2198,Z2198⟩,(R u121 Z2979 121)⟩,⟨⟨Z734,Z5001,Z734,Z734⟩,⟨(R (R Z1550 u78 78) u96 96),Z6610,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7448,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3596,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5645 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z6930,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z7699,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1165,Z6134,Z1165,Z1165⟩,⟨Z2016,Z7109,Z2016,Z2016⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4826 u14 14) u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1367 27),(R Z6390 u111 111),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2240 u111 111),Z7301,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5119 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1595,Z6673,Z1595,Z1595⟩,⟨Z2412,(R Z7476 u111 111),Z2412,Z2412⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3651,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1067 117),Z5804,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),Z6965,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2732 53),Z7754,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3876,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 Z1192 56),Z6206,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7178,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u57 Z2922 57)⟩,⟨⟨Z641,(R (R Z4853 u14 14) u78 78),Z641,Z641⟩,⟨Z1469,Z6466,Z1469,Z1469⟩,⟨(R Z2293 u112 112),(R Z7395 u111 111),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3102⟩,⟨⟨Z864,(R (R Z5242 u32 32) u96 96),Z864,Z864⟩,⟨Z1706,Z6785,Z1706,Z1706⟩,⟨(R u48 Z2472 48),Z7553,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3735,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1110,Z5986,Z1110,Z1110⟩,⟨Z1951,Z7002,Z1951,Z1951⟩,⟨(R u117 Z2751 117),Z7792,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4739 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u121 Z1270 121),Z6266,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),(R Z7199 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2943 121)⟩,⟨⟨Z712,(R (R Z4902 u14 14) u78 78),Z712,Z712⟩,⟨Z1498,Z6538,Z1498,Z1498⟩,⟨(R Z2344 u111 111),Z7426,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z914 u66 66),(R (R Z5509 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1782,(R Z6853 u111 111),Z1782,Z1782⟩,⟨Z2582,Z7619,Z2582,Z2582⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z5606 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z6909,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,(R Z7670 u111 111),Z2668,Z2668⟩⟩,⟨⟨(R Z330 u67 67),Z3794,(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1135,Z6078,Z1135,Z1135⟩,⟨Z1982,Z7070,Z1982,Z1982⟩,⟨Z2806,(R Z7849 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4782 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,(R Z6340 u111 111),Z1335,Z1335⟩,⟨Z2212,Z7266,Z2212,Z2212⟩,(R u57 Z3002 57)⟩,⟨⟨Z742,Z5021,Z742,Z742⟩,⟨(R u27 Z1564 27),Z6630,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7456,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3603,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1027 53),Z5674,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1863 68),Z6935,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,Z7718,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z366 68),Z3854,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1172,Z6150,Z1172,Z1172⟩,⟨Z2026,Z7122,Z2026,Z2026⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4832 u14 14) u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1435,Z6410,Z1435,Z1435⟩,⟨(R u42 Z2245 42),Z7339,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5125 u32 32) u96 96),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6689 u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2417,(R Z7483 u111 111),Z2417,Z2417⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3675,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1079,Z5854,Z1079,Z1079⟩,⟨(R u117 Z1917 117),Z6973,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2738 117),Z7761,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R Z6222 u111 111),Z1209,Z1209⟩,⟨(R (R Z2081 u112 112) u120 120),Z7184,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z647 u78 78),(R (R Z4870 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1473,(R Z6482 u111 111),Z1473,Z1473⟩,⟨Z2302,Z7407,Z2302,Z2302⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z887 u2 2),Z5247,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1735 u2 2),Z6791,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R (R u48 Z2479 48) u64 64),Z7574,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3424⟩⟩,⟨⟨⟨Z281,Z3741,Z281,Z281⟩,⟨Z1116,Z6002,Z1116,Z1116⟩,⟨Z1959,Z7009,Z1959,Z1959⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7801,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z4745 u14 14) u78 78),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R Z1282 u91 91),(R Z6282 u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2150 42),Z7221,(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u57 Z2948 57)⟩,⟨⟨Z716,(R (R Z4939 u32 32) u96 96),Z716,Z716⟩,⟨Z1507,(R Z6558 u111 111),Z1507,Z1507⟩,⟨Z2348,Z7430,Z2348,Z2348⟩,Z3209⟩,⟨⟨(R u27 Z935 27),(R (R Z5515 u32 32) u96 96),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1790 u3 3),(R Z6871 u111 111),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2610,Z7633,Z2610,Z2610⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3583,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5624 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R Z6914 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 Z2673 56),(R Z7675 u111 111),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u4 Z335 4),Z3808,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,Z6094,Z1153,Z1153⟩,⟨Z1995,Z7076,Z1995,Z1995⟩,(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨(R u4 Z561 4),(R (R Z4791 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,Z6358,Z1339,Z1339⟩,⟨Z2224,(R Z7284 u111 111),Z2224,Z2224⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z752,Z5045,Z752,Z752⟩,⟨Z1568,Z6646,Z1568,Z1568⟩,⟨(R u48 Z2404 48),Z7462,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3323⟩⟩,⟨⟨⟨Z175,Z3633,Z175,Z175⟩,⟨Z1044,Z5696,Z1044,Z1044⟩,⟨(R u53 Z1874 53),Z6940,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),(R Z7727 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1176,Z6170,Z1176,Z1176⟩,⟨Z2030,(R Z7142 u111 111),Z2030,Z2030⟩,(R u56 Z2878 56)⟩,⟨⟨Z619,(R (R (R (R Z4837 u14 14) u32 32) u78 78) u96 96),Z619,Z619⟩,⟨(R (R Z1443 u91 91) u96 96),Z6426,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u48 (R u42 Z2254 42) 48),Z7358,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z5195 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z6716,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2456 48),Z7501,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3378⟩⟩,⟨⟨⟨Z228,Z3707,Z228,Z228⟩,⟨Z1093,Z5954,Z1093,Z1093⟩,⟨Z1937,Z6983,Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R Z7779 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6238,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7190,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2934 121)⟩,⟨⟨Z651,(R (R Z4877 u14 14) u78 78),Z651,Z651⟩,⟨Z1478,Z6502,Z1478,Z1478⟩,⟨Z2319,Z7414,Z2319,Z2319⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z895,(R (R Z5346 u32 32) u96 96),Z895,Z895⟩,⟨(R (R Z1760 u66 66) u106 106),Z6823,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7586,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3430⟩⟩,⟨⟨⟨(R Z302 u3 3),Z3761,(R Z302 u3 3),(R Z302 u3 3)⟩,⟨Z1120,(R Z6018 u111 111),Z1120,Z1120⟩,⟨Z1964,Z7023,Z1964,Z1964⟩,⟨(R u53 Z2759 53),Z7806,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4750 u14 14) u78 78),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1300,Z6298,Z1300,Z1300⟩,⟨(R u42 Z2158 42),(R Z7235 u111 111),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z720,(R (R Z4980 u32 32) u96 96),Z720,Z720⟩,⟨(R (R Z1526 u14 14) u32 32),Z6578,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u42 Z2353 42),Z7435,(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z5520 u32 32) u96 96),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1803,Z6886,Z1803,Z1803⟩,⟨Z2623,Z7643,Z2623,Z2623⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3591,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z6923,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z7680,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z345 4),Z3828,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1160,Z6118,Z1160,Z1160⟩,⟨Z2007,Z7080,Z2007,Z2007⟩,(R u53 Z2820 53)⟩,⟨⟨(R u68 Z574 68),(R (R Z4797 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1349 27),Z6374,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2236 u111 111),Z7295,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3027 121)⟩,⟨⟨(R Z756 u111 111),(R (R Z5102 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u27 Z1572 27),Z6659,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u48 Z2408 48),Z7470,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3644,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1059 117),Z5724,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z6944,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),Z7736,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z384,Z3868,Z384,Z384⟩,⟨Z1180,Z6186,Z1180,Z1180⟩,⟨(R u56 (R u48 Z2044 48) 56),Z7161,(R u56 (R u48 Z2044 48) 56),(R u56 (R u48 Z2044 48) 56)⟩,(R u57 Z2916 57)⟩,⟨⟨Z637,(R (R Z4844 u14 14) u78 78),Z637,Z637⟩,⟨Z1449,Z6442,Z1449,Z1449⟩,⟨(R (R Z2289 u106 106) u112 112),Z7384,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z849 65),(R (R Z5236 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z6739,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2463 48),Z7518,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3386⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3718,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1104,Z5970,Z1104,Z1104⟩,⟨Z1946,(R Z6989 u111 111),Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z7785,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z436,(R (R Z4734 u14 14) u78 78),Z436,Z436⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6254,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u121 Z2123 121),Z7194,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z708,(R (R Z4889 u14 14) u78 78),Z708,Z708⟩,⟨Z1490,Z6514,Z1490,Z1490⟩,⟨Z2328,Z7421,Z2328,Z2328⟩,(R Z3181 u64 64)⟩,⟨⟨Z905,(R (R Z5351 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1764 u66 66) u106 106),Z6844,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7600,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3446⟩⟩,⟨⟨⟨Z315,Z3776,Z315,Z315⟩,⟨Z1124,Z6038,Z1124,Z1124⟩,⟨Z1970,Z7032,Z1970,Z1970⟩,⟨(R u53 Z2763 53),Z7833,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z4763 u14 14) u78 78),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1316,Z6314,Z1316,Z1316⟩,⟨(R u42 Z2162 42),(R Z7245 u111 111),(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u121 Z2973 121)⟩,⟨⟨Z724,(R (R Z4989 u32 32) u96 96),Z724,Z724⟩,⟨Z1544,(R Z6592 u111 111),Z1544,Z1544⟩,⟨(R u48 (R u42 Z2360 42) 48),(R Z7441 u111 111),(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,Z3237⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R Z5592 u32 32) u96 96),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1814 u67 67),(R Z6898 u111 111),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2658,Z7656,Z2658,Z2658⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5600 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z6906,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z7664 u111 111),Z2665,Z2665⟩⟩,⟨⟨Z327,Z3786,Z327,Z327⟩,⟨Z1129,Z6058,Z1129,Z1129⟩,⟨Z1975,Z7048,Z1975,Z1975⟩,⟨(R u117 Z2788 117),(R Z7840 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z546,(R (R Z4775 u14 14) u78 78),Z546,Z546⟩,⟨Z1329,Z6330,Z1329,Z1329⟩,⟨Z2200,Z7259,Z2200,Z2200⟩,(R u121 Z2981 121)⟩,⟨⟨Z736,Z5004,Z736,Z736⟩,⟨(R Z1551 u78 78),Z6614,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7449,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3599,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z6932,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2713 u120 120),(R Z7702 u111 111),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1166,Z6138,Z1166,Z1166⟩,⟨Z2022,Z7111,Z2022,Z2022⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z586 68),(R (R (R (R Z4827 u14 14) u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1394,Z6394,Z1394,Z1394⟩,⟨(R Z2241 u111 111),Z7303,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3052⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5121 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1599,Z6674,Z1599,Z1599⟩,⟨Z2413,Z7477,Z2413,Z2413⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3652,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1069 117),Z5808,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1911 117),Z6967,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2735 53),(R Z7756 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3877,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1195 56),Z6210,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2078 u112 112),Z7179,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2926 57)⟩,⟨⟨Z644,(R (R Z4854 u14 14) u78 78),Z644,Z644⟩,⟨Z1470,Z6470,Z1470,Z1470⟩,⟨(R (R Z2294 u106 106) u112 112),Z7400,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z871,(R (R Z5244 u32 32) u96 96),Z871,Z871⟩,⟨Z1712,Z6787,Z1712,Z1712⟩,⟨(R (R u48 Z2475 48) u64 64),Z7562,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3737,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1113,Z5990,Z1113,Z1113⟩,⟨Z1952,Z7003,Z1952,Z1952⟩,⟨(R u117 Z2752 117),(R Z7794 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z4740 u14 14) u78 78),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u121 Z1271 121),Z6270,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2141 42),Z7200,(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u121 Z2944 121)⟩,⟨⟨Z713,(R (R Z4908 u32 32) u96 96),Z713,Z713⟩,⟨Z1499,Z6542,Z1499,Z1499⟩,⟨(R Z2345 u111 111),Z7427,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z915 u66 66),(R (R Z5510 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1787 u3 3),(R Z6860 u111 111),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2585,(R Z7620 u111 111),Z2585,Z2585⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z5607 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z6911,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2669,Z7671,Z2669,Z2669⟩⟩,⟨⟨(R Z332 u67 67),Z3799,(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1137,Z6082,Z1137,Z1137⟩,⟨Z1984,Z7071,Z1984,Z1984⟩,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z4786 u14 14) u32 32) u78 78) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,Z6342,Z1336,Z1336⟩,⟨Z2217,(R Z7269 u111 111),Z2217,Z2217⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z743,Z5030,Z743,Z743⟩,⟨(R u27 Z1565 27),Z6634,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z7457,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3613,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1032 53),Z5675,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),Z6936,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2717 u120 120),Z7719,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3858,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1173,Z6154,Z1173,Z1173⟩,⟨(R Z2027 u111 111),Z7124,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4833 u14 14) u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1436,Z6414,Z1436,Z1436⟩,⟨(R u48 Z2247 48),(R Z7340 u111 111),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5126 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1603 u96 96),(R Z6690 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2418,Z7484,Z2418,Z2418⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3677,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1087,Z5895,Z1087,Z1087⟩,⟨Z1919,Z6976,Z1919,Z1919⟩,⟨(R u117 Z2739 117),(R Z7763 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1211,Z6226,Z1211,Z1211⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7185 u111 111),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z648 u78 78),(R (R Z4871 u14 14) u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1474,Z6486,Z1474,Z1474⟩,⟨Z2313,(R Z7408 u111 111),Z2313,Z2313⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z888 u2 2),Z5263,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1741,(R Z6803 u111 111),Z1741,Z1741⟩,⟨Z2507,(R Z7575 u111 111),Z2507,Z2507⟩,Z3425⟩⟩,⟨⟨⟨Z289,Z3756,Z289,Z289⟩,⟨Z1117,Z6006,Z1117,Z1117⟩,⟨Z1961,Z7010,Z1961,Z1961⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7803,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z493,(R (R Z4746 u14 14) u78 78),Z493,Z493⟩,⟨Z1288,(R Z6284 u111 111),Z1288,Z1288⟩,⟨(R u42 Z2151 42),Z7228,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z717,Z4946,Z717,Z717⟩,⟨Z1509,Z6562,Z1509,Z1509⟩,⟨(R u48 (R u42 Z2349 42) 48),(R Z7431 u111 111),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,Z3211⟩,⟨⟨(R Z940 u3 3),(R (R Z5516 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1793,(R Z6875 u111 111),Z1793,Z1793⟩,⟨Z2611,Z7639,Z2611,Z2611⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),Z6915,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2677 56),Z7676,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u4 Z339 4),Z3823,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1155,Z6102,Z1155,Z1155⟩,⟨Z1998,Z7077,Z1998,Z1998⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z563 4),(R (R Z4793 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z6362,Z1340,Z1340⟩,⟨Z2225,(R Z7287 u111 111),Z2225,Z2225⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z753 u111 111),(R (R Z5060 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1569,Z6654,Z1569,Z1569⟩,⟨(R u48 Z2405 48),Z7464,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3639,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1053 117),Z5717,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z6941,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z7728,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3862,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1177,Z6174,Z1177,Z1177⟩,⟨(R u48 Z2032 48),Z7158,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z621 u14 14),(R (R Z4838 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6430,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u42 Z2256 42),(R Z7359 u111 111),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z840 65),Z5202,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,Z6719,Z1680,Z1680⟩,⟨(R u48 Z2458 48),Z7502,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3382⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3708,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1098,Z5958,Z1098,Z1098⟩,⟨Z1939,Z6985,Z1939,Z1939⟩,⟨(R u117 Z2743 117),Z7782,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6242,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z7191,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u121 Z2936 121)⟩,⟨⟨Z705,(R (R Z4878 u14 14) u78 78),Z705,Z705⟩,⟨Z1479,Z6506,Z1479,Z1479⟩,⟨Z2320,Z7418,Z2320,Z2320⟩,Z3158⟩,⟨⟨Z897,(R (R Z5347 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1761 u66 66),Z6825,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7588,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3441⟩⟩,⟨⟨⟨(R Z303 u3 3),Z3762,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1121,Z6022,Z1121,Z1121⟩,⟨Z1965,(R Z7024 u111 111),Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z7810,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z523,(R (R Z4752 u14 14) u78 78),Z523,Z523⟩,⟨Z1302,Z6302,Z1302,Z1302⟩,⟨(R u42 Z2159 42),Z7239,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u57 Z2953 57)⟩,⟨⟨Z721,(R (R Z4982 u32 32) u96 96),Z721,Z721⟩,⟨Z1531,Z6582,Z1531,Z1531⟩,⟨(R u42 Z2354 42),Z7438,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z966 u67 67),Z5572,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1805,Z6889,Z1805,Z1805⟩,⟨Z2634,Z7647,Z2634,Z2634⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3593,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z6924,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2684 56),(R Z7682 u111 111),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u4 Z346 4),Z3829,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1161,Z6122,Z1161,Z1161⟩,⟨Z2009,Z7095,Z2009,Z2009⟩,(R u53 Z2821 53)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z4813 u14 14) u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1355 27),Z6378,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2237 u111 111),Z7297,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z757 u111 111),(R (R Z5115 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1573,Z6660,Z1573,Z1573⟩,⟨(R u48 Z2409 48),(R Z7471 u111 111),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3645,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1062 117),Z5731,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z6950,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R Z7738 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨Z1181,Z6190,Z1181,Z1181⟩,⟨(R u56 (R u48 Z2050 48) 56),(R Z7164 u111 111),(R u56 (R u48 Z2050 48) 56),(R u56 (R u48 Z2050 48) 56)⟩,(R u57 Z2917 57)⟩,⟨⟨Z638,(R (R Z4846 u14 14) u78 78),Z638,Z638⟩,⟨Z1450,Z6450,Z1450,Z1450⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7385 u111 111),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z851 65),(R (R Z5238 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z6752,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2465 48),Z7520,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3719,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1105,Z5974,Z1105,Z1105⟩,⟨Z1947,Z6992,Z1947,Z1947⟩,⟨(R u117 Z2748 117),Z7787,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,(R (R Z4735 u14 14) u78 78),Z440,Z440⟩,⟨(R u57 Z1242 57),Z6258,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z7196,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z709,(R (R Z4891 u14 14) u78 78),Z709,Z709⟩,⟨Z1495,Z6518,Z1495,Z1495⟩,⟨Z2330,Z7423,Z2330,Z2330⟩,(R Z3182 u64 64)⟩,⟨⟨Z908,Z5403,Z908,Z908⟩,⟨Z1765,(R Z6845 u111 111),Z1765,Z1765⟩,⟨Z2576,Z7601,Z2576,Z2576⟩,Z3469⟩⟩,⟨⟨⟨Z316,Z3778,Z316,Z316⟩,⟨Z1125,Z6042,Z1125,Z1125⟩,⟨Z1971,(R Z7034 u111 111),Z1971,Z1971⟩,⟨(R u117 Z2784 117),(R Z7834 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4765 u14 14) u78 78),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1319,Z6316,Z1319,Z1319⟩,⟨Z2189,Z7250,Z2189,Z2189⟩,(R u121 Z2974 121)⟩,⟨⟨Z725,(R (R Z4990 u32 32) u96 96),Z725,Z725⟩,⟨(R (R Z1547 u78 78) u96 96),Z6594,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u48 Z2362 48),Z7442,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u128 Z3244 128)⟩,⟨⟨Z970,(R (R Z5593 u32 32) u96 96),Z970,Z970⟩,⟨(R Z1815 u67 67),Z6901,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2660,(R Z7657 u111 111),Z2660,Z2660⟩,Z3536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32240 ok32240)
