import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s39435 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506485) (lf 846759197344481302) (lf 286725)) (node (lf 1368103) (lf 954857684640038940) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 9150548929844295155764) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563297027211302) (lf 792716006044074006) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1384601) (lf 3473761) (lf 1044949469739221018) (lf 1384601)) (node (lf 103915460059277) (lf 1080981565829988380) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 9298239979323086733370) (lf 14027399367) (lf 14027399367)) (node (lf 16980484325) (lf 1022424879901212728) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 123154228576284) (lf 7969930289725995352120) (lf 1204243)) (node (lf 3959857203) (lf 1135019264605519902) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 9150548943038434689100) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566549) (lf 6125039685380314759180) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 14362402902) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772813353) (lf 9150539918246993887276) (lf 31339772813353) (lf 31339772813353)) (node (lf 9150562459341049888920) (lf 9372081021903331885156) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178765) (lf 7969714093854136991758) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3506491) (lf 6936714444521079078934) (lf 1204359)) (node (lf 3288670247) (lf 1035926877187244060) (lf 3288670247) (lf 3288670247)) (node (lf 124258103099587) (lf 7896044233139708969014) (lf 124258103099587) (lf 124258103099587)) (node (lf 108807751488355205487591464) (lf 124807320944666) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 8560081971703559094304) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 1144050653250650140) (lf 34637904994343) (lf 34637904994343)) (node (lf 12248998395249496195084) (lf 126457662455886) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 972881979761164350) (lf 8523735087) (lf 8523735087))) (node (node (lf 83418980840616371656237060) (lf 125353386082334) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 31339638464533) (lf 1026938369496236062) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 9371900865823608832078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121032761) (lf 7674638245168773726220) (lf 8121032761) (lf 8121032761))) (node (node (lf 17044242358287) (lf 17046741118) (lf 17044242358287) (lf 17044242358287)) (node (lf 1116994424628740248) (lf 113261375242286) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 2089185) (lf 1022413881831981068) (lf 2089185) (lf 2089185)) (node (lf 3326229) (lf 7010438369321756573716) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3490125) (lf 7969930271034297679894) (lf 1351813)) (node (lf 12416589993) (lf 1080966172666970140) (lf 12416589993) (lf 12416589993)) (node (lf 8412670172895966150788) (lf 9371900852629469298742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8855486620552901755048) (lf 972865487086747680) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81605370723237347941498886) (lf 3219847) (lf 7969885240535582031904) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 12080021534) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920481182758551566) (lf 131955757547606) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 6493893502061884063756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 819738705199775878) (lf 12080701492) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996881045) (lf 1117024657037197342) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384919) (lf 8412724220483030745172) (lf 14564384919) (lf 14564384919)) (node (lf 2089087) (lf 6936642382528994508814) (lf 2089087) (lf 2089087))) (node (node (lf 10625473221738958618640) (lf 1117010363385823237) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 104466222637226) (lf 9371900848231422787630) (lf 104466222637226) (lf 104466222637226)) (node (lf 1843409) (lf 1022413881966198798) (lf 1843409) (lf 1843409)) (node (lf 3473695) (lf 6936696429023057936404) (lf 3473695) (lf 3473695)))) (node (node (node (lf 335897) (lf 3539285) (lf 855780690384781338) (lf 335897)) (node (lf 6862972516324592599178) (lf 1026932871938015260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859755) (lf 1022421580158320678) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 139647037456389) (lf 7010591501604692099110) (lf 3288473613)) (node (lf 11216124826914660876304) (lf 14227767326) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 136354877866086) (lf 62127843418129) (lf 62127843418129)) (node (lf 958563) (lf 675616911664529420) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 12483354682) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 116559775957036) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441764553) (lf 9372062999808240975958) (lf 119311441764553) (lf 119311441764553)) (node (lf 14167666970339759226976) (lf 792711602964217870) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 12013854883) (lf 1144046255808168048) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021037) (lf 116560312827956) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 1022418280415428628) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 936831191234068502) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1116987273641295900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 8855464075059188760628) (lf 140200551866551) (lf 140200551866551)) (node (lf 1071984270166999238) (lf 1022425977131155478) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1138699) (lf 3424613) (lf 7010501426313609642016) (lf 1138699)) (node (lf 130304812916909) (lf 1117015860944044060) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 116561923440716) (lf 14564270277) (lf 14564270277)) (node (lf 16980484269) (lf 1022435875017654328) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 125353386082332) (lf 7674728344649111994430) (lf 10134659219)) (node (lf 12148170915) (lf 1035941170838618142) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 8486529206778466173004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852433461) (lf 7010483400919983849484) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477269) (lf 15301910628) (lf 33537319477269) (lf 33537319477269)) (node (lf 94300641405253634983526424) (lf 9298276000423524368428) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843405) (lf 9298276037806919712880) (lf 1843405) (lf 1843405)) (node (lf 3293453) (lf 8560027918612425900046) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195205) (lf 7010555464011580047382) (lf 1335435)) (node (lf 3825541157) (lf 837769590141796380) (lf 3825541157) (lf 3825541157)) (node (lf 55530505183301) (lf 113261912113206) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803303) (lf 118753900298266) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835723) (lf 3506539) (lf 7969822190140798730272) (lf 112711552835723)) (node (lf 91277957943850287122169894) (lf 1080958476085461022) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432133) (lf 139651802185806) (lf 14027432133) (lf 14027432133)) (node (lf 16175194319) (lf 1022431477776384068) (lf 16175194319) (lf 16175194319))) (node (node (lf 810731505810817156) (lf 139647037456414) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593337364) (lf 1144031961552699422) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 8855446074954330406990) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712007896) (lf 7010591487311040937996) (lf 16712007896) (lf 16712007896))) (node (node (lf 10551816850933027127318) (lf 1008918475643289676) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 34638710399003) (lf 131953073193006) (lf 34638710399003) (lf 34638710399003)) (node (lf 1761487) (lf 1022424876948422668) (lf 1761487) (lf 1761487)) (node (lf 3277079) (lf 792714901499101204) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3457359) (lf 828750296124751898) (lf 319495)) (node (lf 3154485291) (lf 13825064988) (lf 3154485291) (lf 3154485291)) (node (lf 56630687899719) (lf 8486529194683838267446) (lf 56630687899719) (lf 56630687899719)) (node (lf 909421) (lf 1022413883442593828) (lf 909421) (lf 909421))) (node (node (lf 113811198697611) (lf 3441021) (lf 6936723459416915230756) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 918834384642424862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 125359358771296) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191877809) (lf 5534689831825006821388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870385950048390) (lf 1008905281503756340) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846776247694688404) (lf 8855220876281263800364) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 9150621005030519259220) (lf 1777753) (lf 1777753)) (node (lf 17114718399) (lf 5903633721598635327502) (lf 17114718399) (lf 17114718399))) (node (node (lf 10805772432) (lf 1026943869403299936) (lf 10805772432) (lf 10805772432)) (node (lf 33539064504365) (lf 8855473078959908634670) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101206689) (lf 1022424877082640398) (lf 15101206689) (lf 15101206689)) (node (lf 3211553) (lf 7969714097152671875092) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1106053) (lf 3473751) (lf 846777889042399258) (lf 1106053)) (node (lf 33538393350181) (lf 1008919572671741980) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646665) (lf 8265060181606887161914) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 1022435873809694758) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 98964972404764) (lf 7010609516003201613862) (lf 5436219409)) (node (lf 132503030849705) (lf 15435874334) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298487312) (lf 138554572243056) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 7010438364923710062604) (lf 974899) (lf 974899))) (node (node (lf 10805780629) (lf 1026922978548154426) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091735) (lf 126455380754476) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 8855473106447699329120) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326211) (lf 882783596853805070) (lf 3326211) (lf 3326211))) (node (node (lf 55528894341157) (lf 245788) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150198964) (lf 126455917625396) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 1022425976996937748) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 7010609506107596963860) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 6493974572352735019030) (lf 286739)) (node (lf 127005875364007) (lf 1080959575597105180) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019321196298414) (lf 9150620987438333214772) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454243941) (lf 1022435872735952918) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3359079) (lf 7010510433512864399392) (lf 9597722763)) (node (lf 130304812884109) (lf 1080989262411497500) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 126457528238156) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 1022424880169648188) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 139647037456412) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 963886874261880862) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 9150621000632472748108) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 7969714092754625363980) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478020867438799962124) (lf 15436144742) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 101717107974297) (lf 100067235512366) (lf 101717107974297) (lf 101717107974297)) (node (lf 2072781) (lf 124807858315334) (lf 2072781) (lf 2072781)) (node (lf 3244303) (lf 7010609502809062080526) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3162439) (lf 7674674279463350894614) (lf 1597603)) (node (lf 7046897705) (lf 1026920777309929500) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 131953610063926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915945) (lf 1022408385615937568) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828891447050372) (lf 3391859) (lf 7969840204539308245024) (lf 918828891447050372)) (node (lf 105015240155307) (lf 918829986595848222) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432077) (lf 126458065109076) (lf 14027432077) (lf 14027432077)) (node (lf 16040911023) (lf 1022435875957178438) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087250813060) (lf 11543830572) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973740197) (lf 1144037459110920222) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 9150621001731984375886) (lf 48934106587207) (lf 48934106587207)) (node (lf 136904768684216) (lf 7969849200743446724620) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1318945) (lf 1008919575289135182) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 7600977388355065577518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010866382) (lf 1022435872064864268) (lf 139653010866382) (lf 139653010866382)) (node (lf 3244315) (lf 891794094777647124) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3244369) (lf 891800691847462938) (lf 1368199)) (node (lf 11611234467) (lf 15301640220) (lf 11611234467) (lf 11611234467)) (node (lf 98531217821732469624815622) (lf 112162668904506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 1022424878559035428) (lf 811051) (lf 811051))) (node (node (lf 927837190414786694) (lf 3359103) (lf 7231916400593078714404) (lf 927837190414786694)) (node (lf 8781505959783715618958) (lf 12482723870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 138553498501216) (lf 13893165199) (lf 13893165199)) (node (lf 132506789224625) (lf 6493920523659648335884) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 12214902838) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 9297969755648862617644) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348761) (lf 9372062998708729348180) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523849825) (lf 6936651389728249266190) (lf 8523849825) (lf 8523849825))) (node (node (lf 123156108083344) (lf 1035953267681312868) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860077) (lf 7822239241346715402292) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709622460577) (lf 1022435872199081998) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195173) (lf 7231862348601457147924) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646727) (lf 3211609) (lf 972880879511109658) (lf 1646727)) (node (lf 90671650296583557193433100) (lf 963886874261880860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028807) (lf 8855364999165921312826) (lf 7047028807) (lf 7047028807)) (node (lf 7315693613) (lf 1022421580829409328) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 229381) (lf 8560226090190170095654) (lf 14026940559)) (node (lf 797232803100295312) (lf 17046683678) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178595533) (lf 139654889193596) (lf 132505178595533) (lf 132505178595533)) (node (lf 111830139851395718072385586) (lf 828739301008424972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563942553) (lf 13690830853) (lf 14563942553) (lf 14563942553)) (node (lf 100617327796375) (lf 139649520484396) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493337) (lf 9372081019704308629600) (lf 123709622493337) (lf 123709622493337)) (node (lf 3547567) (lf 6125039686479826386958) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414894044227608580) (lf 123151745007644) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040484) (lf 1022435872601735188) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178801) (lf 8560136008302017871892) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 7231844335302459260950) (lf 1204357)) (node (lf 8486322024707362447494) (lf 918833285130780700) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019321196298414) (lf 9372062981116543303732) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 66528037642343) (lf 124805710135322) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3539303) (lf 6936768493214165762080) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1135033558256893980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 139651667968076) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1044959920737026108) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 1105950) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 1117009263874179102) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 9298276018015710412876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986798647) (lf 7010510422517748121612) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121435) (lf 16912449541) (lf 34636831121435) (lf 34636831121435)) (node (lf 136901614280873) (lf 102266258800686) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980287693) (lf 124803965206540) (lf 16980287693) (lf 16980287693)) (node (lf 3195157) (lf 7969930266636251168782) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3342663) (lf 7969849206241004863510) (lf 303109)) (node (lf 15637749927) (lf 1144014369366392860) (lf 15637749927) (lf 15637749927)) (node (lf 125908377247941) (lf 9371864823832450269238) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803273) (lf 1022421579755667488) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43433863553039) (lf 3539315) (lf 7674701306558673305632) (lf 43433863553039)) (node (lf 105015240155279) (lf 1116988373152940062) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062963875027648652) (lf 139652204838996) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974385) (lf 1044959922616074328) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 11678048302) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 1144039658134208542) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 8486466160781729382484) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072701) (lf 666610811921399822) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 1008922873824018516) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399648939) (lf 8265069182209072152622) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288929) (lf 124804099424270) (lf 6510288929) (lf 6510288929)) (node (lf 3522845) (lf 6051252713483388846100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 598021) (lf 3391829) (lf 855774093314916378) (lf 598021)) (node (lf 12550791339) (lf 16912449564) (lf 12550791339) (lf 12550791339)) (node (lf 118211393151171) (lf 123157785346106) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941731) (lf 1044959919126413348) (lf 1941731) (lf 1941731))) (node (node (lf 2214731791) (lf 3473791) (lf 7010609514903689986084) (lf 2214731791)) (node (lf 62125695688721) (lf 1080966172666970142) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412365) (lf 136354743648356) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 7231790286609372577804) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893717) (lf 1144014369836744758) (lf 5972893717) (lf 5972893717)) (node (lf 34638307581975) (lf 8264979109117012951084) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 9150611998930776129622) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8389599345) (lf 7674521152677973508110) (lf 8389599345) (lf 8389599345))) (node (node (lf 11208532131) (lf 1144039658738401380) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 8855274923874838855732) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876195) (lf 1022405086275698708) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 6936768486617095995412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3342681) (lf 972881979022753818) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 1080980466318344220) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973352521) (lf 8855401027962940342330) (lf 5973352521) (lf 5973352521)) (node (lf 16175177957) (lf 936845487771353136) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 113258623778844) (lf 7674692312553558081592) (lf 11879587985)) (node (lf 1080961229026295952) (lf 1008918473160097822) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579145) (lf 7896161338824648720460) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131109) (lf 936825693675929612) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224882845061103626) (lf 14227767301) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 828762948696850582) (lf 8855364991469339918380) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136904298930329) (lf 9298240002412830916708) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227913) (lf 7010483402019495477262) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 139646432690204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 8265096207105371308084) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892455) (lf 1022407285433204758) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 720658405899059222) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 855766396733440022) (lf 548869)) (node (lf 56628540153895) (lf 1008900880973791260) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216672799) (lf 9298167918430513791028) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407277777095) (lf 1022418280549646358) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646745) (lf 3514795) (lf 6493992592248802672672) (lf 1646745)) (node (lf 103915728511141) (lf 1026943867054456860) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 9372026955618059157562) (lf 14564270279) (lf 14564270279)) (node (lf 15906676941) (lf 1022425979412856888) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 123151744991239) (lf 7231979464182001549372) (lf 1543675923)) (node (lf 3959873587) (lf 1144026463994478622) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 9371909871923351961676) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566517) (lf 6493974566855176880140) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 15033475168) (lf 33537051025429) (lf 33537051025429)) (node (lf 31339772813337) (lf 9150548925446248644652) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187843141784) (lf 9298240003512342544486) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3195149) (lf 6125057700878335901710) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3522875) (lf 7305658333195195957270) (lf 1335431)) (node (lf 3825541159) (lf 1080962874132037660) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 124807723647002) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 6936804522011184791584) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 1144052852273938460) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386380) (lf 131955220676686) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 1022435875420307518) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516071190675) (lf 126452897726494) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 1080981565829988382) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486509076) (lf 8855401038958056620110) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8120901689) (lf 7969786150348663422988) (lf 8120901689) (lf 8120901689))) (node (node (lf 34636696870935) (lf 17046683655) (lf 34636696870935) (lf 34636696870935)) (node (lf 1116994424628641944) (lf 116559910174766) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101255887) (lf 1022418279878557708) (lf 15101255887) (lf 15101255887)) (node (lf 3162391) (lf 7969669061156398088212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3359055) (lf 8560226081394077073430) (lf 1613957)) (node (lf 15637815465) (lf 1116994970222805020) (lf 15637815465) (lf 15637815465)) (node (lf 8412670172896167501956) (lf 8486466144289054965814) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9150634525732254580904) (lf 1022435873407041568) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044590043142) (lf 3375485) (lf 7969930276531855818784) (lf 81605370723245044590043142)) (node (lf 105015105872015) (lf 918833285130780702) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758518798) (lf 136353804124246) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7583965233) (lf 7010402336126691033100) (lf 7583965233) (lf 7583965233))) (node (node (lf 963853893275631750) (lf 918833288956182580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163571364) (lf 1135039055815114782) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441649815) (lf 9371954912317672259668) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800687) (lf 7010429358823966933006) (lf 8523800687) (lf 8523800687))) (node (node (lf 87046200935750735069642768) (lf 1117010364392734806) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103366643826858) (lf 8855401021365870575662) (lf 103366643826858) (lf 103366643826858)) (node (lf 1843361) (lf 1022418280012775438) (lf 1843361) (lf 1843361)) (node (lf 3490079) (lf 7010483405318030360596) (lf 3490079) (lf 3490079)))) (node (node (node (lf 598041) (lf 3359063) (lf 936845484885409818) (lf 598041)) (node (lf 1417261) (lf 1080976068271767580) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857723248810) (lf 1022424878693253158) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957261) (lf 9059942428) (lf 7231952430489609371686) (lf 5435957261)) (node (lf 97318524526761) (lf 14362001438) (lf 97318524526761) (lf 97318524526761)) (node (lf 101553901350691461298487368) (lf 138553901154406) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 958547) (lf 5903633720499123699724) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 918836587491065914) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 117659287601196) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043093) (lf 8486529217773582450784) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162371) (lf 828740400520052750) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 95660598870044) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 117659824472116) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 1022420479438716948) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375405) (lf 7010591491709087449108) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 155659) (lf 3473719) (lf 972859988789903382) (lf 155659)) (node (lf 88859811120682653817520134) (lf 819750793317302300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 9150611980239078457396) (lf 140200551866543) (lf 140200551866543)) (node (lf 1071984270166999206) (lf 1022431474689376278) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1006739467) (lf 3457381) (lf 7674584212968361459744) (lf 1006739467)) (node (lf 130304007577741) (lf 1135030259721961500) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 15906480301) (lf 972878682836893752) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 126452897726492) (lf 7969930293024530235454) (lf 12013707411)) (node (lf 12148170899) (lf 1080977167783411742) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 9298185946023162839116) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523817079) (lf 7231844329804901122060) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537319477261) (lf 15301640199) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511308765289750265880) (lf 9372080991117006307372) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2072801) (lf 9372063014101892137072) (lf 2072801) (lf 2072801)) (node (lf 3326221) (lf 7969741115451901263886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3227973) (lf 7674638250666331865110) (lf 1597579)) (node (lf 7046766629) (lf 12214255644) (lf 7046766629) (lf 7046766629)) (node (lf 55531042054213) (lf 116560447045686) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404873) (lf 124809065988122) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3285391) (lf 7010609512704666730528) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 1135001672419213342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 117661971955796) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 1022435875822960708) (lf 16175194287) (lf 16175194287))) (node (node (lf 954846693886673028) (lf 810742499986800684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025196665124454420) (lf 1026943867054456862) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295802005) (lf 8855464089352839921742) (lf 14295802005) (lf 14295802005)) (node (lf 16712007864) (lf 7231970430594467725324) (lf 16712007864) (lf 16712007864))) (node (node (lf 10551816850933027127310) (lf 1008918473160097799) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178124558541550665770) (lf 136351119769646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2089175) (lf 1022425976460066828) (lf 2089175) (lf 2089175)) (node (lf 3293463) (lf 828743699054936084) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3490127) (lf 846764694902669338) (lf 581639)) (node (lf 3959791659) (lf 14227767324) (lf 3959791659) (lf 3959791659)) (node (lf 56630687948871) (lf 9150611981338590085174) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 1022418281489170468) (lf 893027) (lf 893027))) (node (node (lf 783705509597364358) (lf 3473789) (lf 7010510435711887654948) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 1008906378532012062) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 126458870415456) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856721) (lf 666609712409772044) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 1008905281637974068) (lf 1253401) (lf 1253401)) (node (lf 846777897163456660) (lf 6862999537914772619308) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332287348821) (lf 9371981933915436531796) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114710206) (lf 6124994650483552600078) (lf 17114710206) (lf 17114710206))) (node (node (lf 123156108083344) (lf 1080987064797626464) (lf 123156108083344) (lf 123156108083344)) (node (lf 33539064504349) (lf 9298276001523035996206) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101272273) (lf 1022425976594284558) (lf 15101272273) (lf 15101272273)) (node (lf 3244321) (lf 8560009907512451268628) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187975) (lf 3490135) (lf 855785088431357978) (lf 1187975)) (node (lf 26941055082509) (lf 1026933971449659420) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 8855355991966666555450) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 1044959919260631078) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 98959536390151) (lf 7231979452087373643814) (lf 9731956877)) (node (lf 132503030849681) (lf 16107044894) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461298454544) (lf 139654083887216) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 720652908340920332) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 1116994971229945914) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 131952938975276) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 9150666047623862812768) (lf 136903762043081) (lf 136903762043081)) (node (lf 3416479) (lf 891790796242763790) (lf 3416479) (lf 3416479))) (node (node (lf 88253503491431971867082756) (lf 112155286552604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 138551150198956) (lf 131953475846196) (lf 138551150198956) (lf 138551150198956)) (node (lf 130307766132933) (lf 936830092997951508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457327) (lf 7231970434992514236436) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548899) (lf 3227961) (lf 6789122477532624715798) (lf 548899)) (node (lf 6715398561535624495238) (lf 1116988373152940060) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139650796044470) (lf 9371981916323250487348) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500755045) (lf 1044959918186889238) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3408231) (lf 7674593220167616217120) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1117018059967332380) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 131955086458956) (lf 5302231115) (lf 5302231115)) (node (lf 8523751535) (lf 1022425979681292348) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004465171) (lf 95666571690014) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824099) (lf 1008922871206674462) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 9371981929517390020684) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 8560009903114404757516) (lf 8523800663) (lf 8523800663))) (node (node (lf 10478020867438799912972) (lf 16107217008) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 136901614297269) (lf 7896026214343152943150) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101239501) (lf 1022395190134030348) (lf 15101239501) (lf 15101239501)) (node (lf 3260687) (lf 7674692289463813898254) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7010609507207108591638) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1035927976698888220) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 136351656640566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803301) (lf 1022413883174158368) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918828891648401540) (lf 3424627) (lf 8560136014899087638560) (lf 918828891648401540)) (node (lf 97318524510351) (lf 1026916379263352862) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 131955623329876) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 1044959921408114758) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237015) (lf 1008900883457245228) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1080989262411497502) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 9298276019115222040654) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 7969930265536739541004) (lf 1024123) (lf 1024123))) (node (node (lf 18144022470681) (lf 1144027564110495822) (lf 18144022470681) (lf 18144022470681)) (node (lf 94905178124557991190806554) (lf 8265060175009817395246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 1044959917515800588) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 936830091722440724) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3260753) (lf 936836688792256538) (lf 1630343)) (node (lf 12550774955) (lf 15435874332) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821735768226848774) (lf 113262180548666) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 1022425978070679588) (lf 614443) (lf 614443))) (node (node (lf 927837190347636870) (lf 3383707) (lf 7674638258362913259556) (lf 927837190347636870)) (node (lf 8781505959233624260750) (lf 918836583665713182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714383) (lf 139653010145376) (lf 16040714383) (lf 16040714383)) (node (lf 1085498367919587536) (lf 6789068428839538032652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972893719) (lf 12214919222) (lf 5972893719) (lf 5972893719)) (node (lf 31339772698647) (lf 100067101294636) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769429) (lf 9372081013107238862932) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523817073) (lf 7010438366023221690382) (lf 8523817073) (lf 8523817073))) (node (node (lf 123156108083344) (lf 1117018059967332357) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860061) (lf 9150404814656219037748) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859683) (lf 1044959917650018318) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 7674584206371291693076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3227993) (lf 1044938474622779418) (lf 1187973)) (node (lf 90673421238059478307651620) (lf 1008922871206674460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 8265096210403906191418) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 1022424879364341808) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 1089564) (lf 7969849220534656024624) (lf 10805715085)) (node (lf 1080961229026328744) (lf 927853678659469342) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595529) (lf 8412643151291691417676) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 846753699786342412) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 13691297868) (lf 14564139161) (lf 14564139161)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 9150621013826612281444) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 6493974567954688507918) (lf 3383707) (lf 3383707))) (node (node (lf 99517413531813) (lf 125351036698652) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148527) (lf 8855355988668131672116) (lf 34638576148527) (lf 34638576148527)) (node (lf 8707908163813707907236) (lf 1044959918052671508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211569) (lf 7969849205141493235732) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 7305631311597431685142) (lf 1335429)) (node (lf 8486322024707295297670) (lf 954862082686615580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 9372080995515052818484) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 124806381305882) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 24740957921293) (lf 3178857) (lf 7010555469509138186272) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1117024657037197340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 116562057658446) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 1022424880303865918) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980732527781374738436) (lf 112159246352414) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 1135023662652096542) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544182333624451366932) (lf 9372062994310682837068) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986667575) (lf 7231871351402665394188) (lf 7986667575) (lf 7986667575))) (node (node (lf 18144022421519) (lf 16912523388) (lf 18144022421519) (lf 18144022421519)) (node (lf 136901614280857) (lf 8855274920576303972398) (lf 136901614280857) (lf 136901614280857)) (node (lf 138553499222220) (lf 1022405085738827788) (lf 138553499222220) (lf 138553499222220)) (node (lf 3227925) (lf 675621309711040532) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3375437) (lf 8560145016600784257046) (lf 565253)) (node (lf 11879653541) (lf 12482723868) (lf 11879653541) (lf 11879653541)) (node (lf 7822338331541218279556) (lf 9371873831031705026614) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803241) (lf 1022424878290599968) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43433863667727) (lf 3252619) (lf 7969849211738563002400) (lf 43433863667727)) (node (lf 131404458762415) (lf 1135002771930857502) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 7584194609) (lf 639588114645499916) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517438318590189256710) (lf 1008901982968873006) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447589) (lf 1080990361923141662) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713690646) (lf 8855401042256591503444) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14020088513050675347516) (lf 5903624714399380570126) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528793617) (lf 1026937272199315540) (lf 53328528793617) (lf 53328528793617)) (node (lf 105015911276715) (lf 8855364992568851546158) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510223393) (lf 1022405085873045518) (lf 6510223393) (lf 6510223393)) (node (lf 3359007) (lf 6125039689778361270292) (lf 3359007) (lf 3359007)))) (node (node (node (lf 204817) (lf 3424597) (lf 828753594659684378) (lf 204817)) (node (lf 11745452171) (lf 17046683676) (lf 11745452171) (lf 11745452171)) (node (lf 127007486173379) (lf 125356808634426) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941675) (lf 1022413883576811558) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3506559) (lf 7674692301558441803812) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 1135009369000722462) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 138553766936676) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 7674512144379207122956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825475609) (lf 1144014369970962486) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 9297996777246626889772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 9371972927815693402198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389599329) (lf 7969669057857863204878) (lf 8389599329) (lf 8389599329))) (node (node (lf 11476967587) (lf 1117019159478976517) (lf 11476967587) (lf 11476967587)) (node (lf 68723570745373) (lf 9297996781644673400884) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892579) (lf 1022407285298987028) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 7674638249566820237332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1253521) (lf 3318163) (lf 1044939574134423578) (lf 1253521)) (node (lf 103915728511147) (lf 1117009263874179100) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047094345) (lf 8855446063959214129210) (lf 7047094345) (lf 7047094345)) (node (lf 16980517101) (lf 1022435874480783408) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 113258757996572) (lf 8560136028093227171896) (lf 14027071633)) (node (lf 1080961228892078224) (lf 1026932871938015262) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353741) (lf 8855392030659290234956) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131093) (lf 972854491231764492) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236565) (lf 14228168788) (lf 18143888236565) (lf 18143888236565)) (node (lf 855785096552431766) (lf 9371873825534146887724) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9150593986187843240136) (lf 9372026978707803340900) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3260681) (lf 7231844330904412749838) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 819749693805658140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705583) (lf 8412670159695316156468) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 1022408384944848918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 747680004065935382) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 882787994900316182) (lf 90119)) (node (lf 56628540203047) (lf 1035922479140667420) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216607263) (lf 9371954894725486215220) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 1022420479572934678) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646761) (lf 3375461) (lf 6789140497428692369440) (lf 1646761)) (node (lf 97318390243469) (lf 1035951066443415580) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 9298276008120105762874) (lf 15638012103) (lf 15638012103)) (node (lf 15906676909) (lf 1022431476971077688) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 123154362794012) (lf 7969930291925018607676) (lf 1812111379)) (node (lf 12282405043) (lf 1008919572671741982) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906966728) (lf 8412724216084984234060) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 6789122472035066576908) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025421) (lf 15033171975) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279136309) (lf 9298167914032467279916) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187708924056) (lf 9298276032309361573990) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3244301) (lf 7305649321597894688782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3350935) (lf 7674593214670058078230) (lf 1597575)) (node (lf 7046766631) (lf 1116991671687872540) (lf 7046766631) (lf 7046766631)) (node (lf 42336097181763) (lf 9297996782744185028662) (lf 42336097181763) (lf 42336097181763)) (node (lf 132506789404901) (lf 124807857881114) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81000834017453136398098436) (lf 3391851) (lf 7010591498306157215776) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 11543085086) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124496039062568972) (lf 136353267253326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 1044959920871243838) (lf 16175194343) (lf 16175194343))) (node (node (lf 117110136283283) (lf 136348502523934) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 1117010363385823262) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368581) (lf 9371909873022863589454) (lf 14564368581) (lf 14564368581)) (node (lf 66527500640313) (lf 8560081960708442816524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636696870927) (lf 17046757502) (lf 34636696870927) (lf 34636696870927)) (node (lf 1116994424494424216) (lf 123156980039726) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114603735) (lf 1022420478901846028) (lf 17114603735) (lf 17114603735)) (node (lf 3211543) (lf 720657306387431444) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3408207) (lf 747685501624123418) (lf 122887)) (node (lf 15637881001) (lf 1144016568389681180) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 9150548930943806783542) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 1044959918857977888) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 96216999387275) (lf 3391869) (lf 8560226086891635212320) (lf 96216999387275)) (node (lf 131403384938639) (lf 1144013269854748702) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920480632667160590) (lf 138552827412566) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507192074449) (lf 7305550241306580729868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 954862085975212084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163571348) (lf 1144046255204073502) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14430036119) (lf 9150611997831264501844) (lf 14430036119) (lf 14430036119)) (node (lf 8523800639) (lf 7674512145478718750734) (lf 8523800639) (lf 8523800639))) (node (node (lf 10625756950164884619280) (lf 1144031962157006934) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 104466155454634) (lf 8855446057362144362542) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272273) (lf 1022420479036063758) (lf 15101272273) (lf 15101272273)) (node (lf 3522847) (lf 7231844334202947633172) (lf 3522847) (lf 3522847)))) (node (node (node (lf 598057) (lf 3408215) (lf 972874282441244698) (lf 598057)) (node (lf 26941055131685) (lf 1117004865827602460) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489772093574) (lf 139650460008506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 1022425978204897318) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 95666437472284) (lf 7674674288259443916838) (lf 3288604689)) (node (lf 97318524526737) (lf 15033171998) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553310987325458780586000) (lf 139653412798566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 6124994649384040972300) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 954865384510095418) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 123156845821996) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764505) (lf 8855464099248444571744) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195139) (lf 846754799297970190) (lf 3195139) (lf 3195139))) (node (node (lf 55528357437477) (lf 100059182252060) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916332548268) (lf 123157382692916) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280644) (lf 1022421578950361108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440941) (lf 7674674278363839266836) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286731) (lf 3522871) (lf 1044917583901573142) (lf 286731)) (node (lf 88859811120685952419553286) (lf 11677319196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551833775) (lf 9371972909123995729972) (lf 140200551833775) (lf 140200551833775)) (node (lf 1071983720075411622) (lf 936831194120192022) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812045835) (lf 3506533) (lf 6494001599448057430048) (lf 1812045835)) (node (lf 103915460010125) (lf 1144037459110920220) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 123158993305676) (lf 14564335817) (lf 14564335817)) (node (lf 9298240007367613317292) (lf 1044959920468590648) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12013723795) (lf 138547525812252) (lf 8560226103384309628990) (lf 12013723795)) (node (lf 12550856883) (lf 1117005965339246622) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 9371972922318135263308) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147479) (lf 7305631306099873546252) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 15301927012) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289616048152) (lf 6715425586424339398702) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1745101) (lf 9372081028500401651824) (lf 1745101) (lf 1745101)) (node (lf 3162383) (lf 7010555459613533536270) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3293509) (lf 7969786155846221561878) (lf 1335443)) (node (lf 3825606697) (lf 918834384642424860) (lf 3825606697) (lf 3825606697)) (node (lf 55531042086981) (lf 123157516910646) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789404841) (lf 127558583386138) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918813498284261508) (lf 3482023) (lf 7231970441589584003104) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 810743593928343582) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 123159530176596) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1044959921273897028) (lf 17114718439) (lf 17114718439))) (node (node (lf 7822230218758660702340) (lf 11543085061) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593222676) (lf 1035951066443415582) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118761551593620) (lf 9150611994532729618510) (lf 118761551593620) (lf 118761551593620)) (node (lf 16711876792) (lf 7674692288364302270476) (lf 16711876792) (lf 16711876792))) (node (node (lf 10551816850933027094542) (lf 1008918475777507404) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 94905178124558541550665754) (lf 138550143057966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089167) (lf 1022431474018287628) (lf 2089167) (lf 2089167)) (node (lf 3326231) (lf 846758097832853524) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1171591) (lf 3539279) (lf 855771894291628058) (lf 1171591)) (node (lf 3959808043) (lf 14362001436) (lf 3959808043) (lf 3959808043)) (node (lf 98530627489893313900199942) (lf 9371972910223507357750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 1022420480512458788) (lf 893003) (lf 893003))) (node (node (lf 927820697673220230) (lf 3506557) (lf 7231871364596804927524) (lf 927820697673220230)) (node (lf 8781442908838841073806) (lf 1116992771199516702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730831) (lf 131956428636256) (lf 16040730831) (lf 16040730831)) (node (lf 132507057856689) (lf 5903624713299868942348) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 1499191) (lf 98967589650476) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523849849) (lf 6493929531958414721038) (lf 8523849849) (lf 8523849849))) (node (node (lf 15033704600) (lf 1144037459715145824) (lf 15033704600) (lf 15033704600)) (node (lf 68723570860085) (lf 9372062977818008420398) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272225) (lf 1022431474152505358) (lf 15101272225) (lf 15101272225)) (node (lf 3277089) (lf 6493992585651732906004) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253511) (lf 3539287) (lf 855787287454646298) (lf 1253511)) (node (lf 33538393350157) (lf 1035941170838618140) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416071) (lf 9371864826031473524794) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 1022418282294476848) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 100064618266652) (lf 7674701309857208188966) (lf 10805715087)) (node (lf 132503030833321) (lf 16643981342) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461164236816) (lf 138555109113976) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811059) (lf 747674506507796492) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 1135009369605242938) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841255) (lf 136350985551916) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043033) (lf 9298240000213807661152) (lf 136903762043033) (lf 136903762043033)) (node (lf 3449251) (lf 936826793187557390) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 113254932398108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 136351522422836) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 128108474179749) (lf 1022431474555158548) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506479) (lf 7674692292762348781588) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 6936696430122569564182) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 819754091852234780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650796044462) (lf 9150666023434607001652) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731273498697) (lf 124805307432986) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476787339) (lf 3424615) (lf 7969741125347505913888) (lf 11476787339)) (node (lf 8707709976289488486564) (lf 1080990361923141660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 136353133035596) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1022431477239513148) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190509587) (lf 98965106622494) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824083) (lf 1026937269984591902) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 9150666036628746534988) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800631) (lf 6493992581253686394892) (lf 8523800631) (lf 8523800631))) (node (node (lf 18144022454295) (lf 16107233392) (lf 18144022454295) (lf 18144022454295)) (node (lf 136901614297257) (lf 8264961095818015064110) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980386005) (lf 1022398488668962828) (lf 16980386005) (lf 16980386005)) (node (lf 3293455) (lf 7969849201842958352398) (lf 3293455) (lf 3293455)))) (node (node (node (lf 106501) (lf 3260743) (lf 7674692293861860409366) (lf 106501)) (node (lf 11879653543) (lf 1080963973643681820) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943860034904068) (lf 138550679928886) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136904835899593) (lf 1022418281220735008) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3473779) (lf 7231979448788838760480) (lf 1171471)) (node (lf 105015240155303) (lf 1035923578652311582) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758931085) (lf 136353669906516) (lf 13758931085) (lf 13758931085)) (node (lf 17114718383) (lf 1022435876628267088) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836387863) (lf 1026915281966759980) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995749) (lf 1117018059967332382) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 9372062995410194464846) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 8560226075896518934540) (lf 1040507) (lf 1040507))) (node (node (lf 18144022470673) (lf 963886877550231636) (lf 18144022470673) (lf 18144022470673)) (node (lf 105016045559987) (lf 8855355985369596788782) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288977) (lf 1022398488803180558) (lf 6510288977) (lf 6510288977)) (node (lf 3391773) (lf 972858889278275604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 139271) (lf 3342673) (lf 972865486348091418) (lf 139271)) (node (lf 11611234443) (lf 16107044892) (lf 11611234443) (lf 11611234443)) (node (lf 118211393167559) (lf 116560715481146) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 1022431475628900388) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1187857) (lf 3408255) (lf 6936804524210208047140) (lf 1187857)) (node (lf 1450033) (lf 1008908577555300382) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 126459138850916) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919587504) (lf 6936642381429482881036) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 954863185621057590) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680295) (lf 8264961094718503436332) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 8855446079352376918102) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817057) (lf 7231799294908138962958) (lf 8523817057) (lf 8523817057))) (node (node (lf 1335331) (lf 1117018059967332359) (lf 1335331) (lf 1335331)) (node (lf 33538661785629) (lf 102266661453876) (lf 33538661785629) (lf 33538661785629)) (node (lf 827491) (lf 1022399588717477908) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 6789149498030877360148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3277145) (lf 882809985133166618) (lf 1253509)) (node (lf 90673421238059478307651596) (lf 1026937269984591900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 9371900854828492554298) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 1022425978875985968) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 1105948) (lf 7969930285327948841008) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 954875276826345502) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353743) (lf 8855365009061525962828) (lf 132506252353743) (lf 132506252353743)) (node (lf 1851570) (lf 855760899175301132) (lf 1851570) (lf 1851570))) (node (node (lf 32437673631771) (lf 13825064965) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096552530086) (lf 8855355984270085161004) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136903762026649) (lf 9298194966416557129828) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178761) (lf 6789122473134578204686) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 126450682544156) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148511) (lf 9371864822732938641460) (lf 34638576148511) (lf 34638576148511)) (node (lf 1044961022799544484) (lf 124804636295190) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244337) (lf 7969930269934786052116) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 7674566193072293806102) (lf 1597573)) (node (lf 1384489) (lf 1008905279020367900) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 102266795671606) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 124806918242330) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3211625) (lf 7674638256163890004000) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1135039055815114780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 123159127523406) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 1022425979815510078) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 113258757996574) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 1144030862041055262) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486623764) (lf 9372081008709192351820) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 6936768482219049484300) (lf 2039929) (lf 2039929))) (node (node (lf 34636831121431) (lf 16912539772) (lf 34636831121431) (lf 34636831121431)) (node (lf 833265998702641304) (lf 9297996778346138517550) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843415) (lf 1022407284762116108) (lf 1843415) (lf 1843415)) (node (lf 3277077) (lf 5903633724897170210836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3440973) (lf 7674728322658879438870) (lf 1155205)) (node (lf 12416524453) (lf 918836583665713180) (lf 12416524453) (lf 12416524453)) (node (lf 8412634141899923931268) (lf 8412670160794827784246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 1022425977802244128) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 8560145022098342395936) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 819754091852234782) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 125358687682646) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584161873) (lf 5903597691702104670220) (lf 7584161873) (lf 7584161873))) (node (node (lf 84023517546404981246148614) (lf 12080021509) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 1117019159478976542) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 9150548947436481200212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980484285) (lf 6124985643284297842702) (lf 16980484285) (lf 16980484285))) (node (node (lf 53328528777241) (lf 1117009264881107028) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844221098) (lf 9298086850338686091310) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1585320401054597152) (lf 1022407284896333838) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408159) (lf 6493974571253223391252) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335889) (lf 3473749) (lf 855775192826560538) (lf 335889)) (node (lf 12550758563) (lf 927853678659469340) (lf 12550758563) (lf 12550758563)) (node (lf 127008023109831) (lf 126456320278586) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 1022418281623388198) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3539327) (lf 7674701308757696561188) (lf 5435957263)) (node (lf 11216124826914795126800) (lf 13690830878) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 139653278580836) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085497268139327664) (lf 7969660049559096819724) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 12482723845) (lf 5972959257) (lf 5972959257)) (node (lf 93696104730989123407855638) (lf 112161729380396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297449857048) (lf 8855473100950141190230) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389533793) (lf 720654007852548110) (lf 8389533793) (lf 8389533793))) (node (node (lf 12013838499) (lf 1117019159478976519) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665325) (lf 112162266251316) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 1022408384810631188) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 7969786154746709934100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1384593) (lf 3375457) (lf 936856480001851418) (lf 1384593)) (node (lf 97318390292621) (lf 1008923970718318620) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 9298167921729048674362) (lf 7047159881) (lf 7047159881)) (node (lf 16175177933) (lf 1044959919931719728) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 116557158711324) (lf 7674701319752812838968) (lf 14027202705)) (node (lf 1466419) (lf 1080976068271767582) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9150539935839179931724) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121131061) (lf 1044912086343434252) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 14228185172) (lf 18143888236557) (lf 18143888236557)) (node (lf 855784546461073558) (lf 7896161321232462676012) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8265118743802991411352) (lf 9298276031209849946212) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3293449) (lf 7305631307199385174030) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 11543085084) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705567) (lf 8855392017465150701620) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798918) (lf 792716004433461270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 792716001010728982) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 891795194289274902) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1080958476085461020) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 8486529193584326639668) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407143297191) (lf 1022424877619511318) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 6936714450018637217824) (lf 7379454317793767374980)) (node (lf 103915728511117) (lf 1080987063388209180) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 113263388508236) (lf 14027399365) (lf 14027399365)) (node (lf 16980484301) (lf 972878681226281016) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 125353251864604) (lf 8560226102284798001212) (lf 1812127763)) (node (lf 12550840499) (lf 1026933971449659422) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 9371954907919625748556) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564533) (lf 6936696424625011425292) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888187405) (lf 15033491552) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511025036863824265240) (lf 9371954890327439704108) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843413) (lf 9372063008604333998182) (lf 1843413) (lf 1843413)) (node (lf 3260685) (lf 7674584203072756809742) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3547567) (lf 6936768487716607623190) (lf 1204363)) (node (lf 3288670245) (lf 1135006070465789980) (lf 3288670245) (lf 3288670245)) (node (lf 55530236715075) (lf 112162400469046) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 124808529051674) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95117487743115) (lf 3457387) (lf 7674674284960909033504) (lf 95117487743115)) (node (lf 34637770711055) (lf 918828887084204062) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531337228) (lf 138552290541646) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114734831) (lf 1022425980218163268) (lf 17114734831) (lf 17114734831))) (node (node (lf 117110136316053) (lf 139646903238686) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 1135024762163740702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368533) (lf 8412724217184495861838) (lf 14564368533) (lf 14564368533)) (node (lf 136904835801273) (lf 6936804511016068513804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636696838159) (lf 954875280114745420) (lf 34636696838159) (lf 34636696838159)) (node (lf 1531963) (lf 125356003328046) (lf 1531963) (lf 1531963)) (node (lf 17114603727) (lf 1022421578413490188) (lf 17114603727) (lf 17114603727)) (node (lf 3227927) (lf 747678904554307604) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3440975) (lf 792721498568917018) (lf 188423)) (node (lf 1400875) (lf 13690830876) (lf 1400875) (lf 1400875)) (node (lf 47834058006599) (lf 9371954895824997842998) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052578913616040) (lf 1022408385884373028) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 113811198713999) (lf 3416479) (lf 6789149506826970382372) (lf 113811198713999)) (node (lf 131404458745999) (lf 12214255646) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448519) (lf 139652339056726) (lf 14027448519) (lf 14027448519)) (node (lf 132507192074417) (lf 7674485122781442850828) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386017198214) (lf 954862082686615559) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 828761849185206420) (lf 1144052852273938462) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118761685827734) (lf 8855473099850629562452) (lf 118761685827734) (lf 118761685827734)) (node (lf 14093884496544902529086) (lf 675618011176157198) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 1026943869269082208) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1548349) (lf 9371954891426951331886) (lf 1548349) (lf 1548349)) (node (lf 15101272225) (lf 1022421578547707918) (lf 15101272225) (lf 15101272225)) (node (lf 3178785) (lf 7674566191972782178324) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 1044931877552914458) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 1144026463994478620) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 7600977394952135344186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 1022431475763118118) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 95666571690012) (lf 8560118003799113007142) (lf 5436088337)) (node (lf 132503030849709) (lf 15301640222) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 136355548954736) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 6936651388628737638412) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 1008908580038639674) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091751) (lf 125355869110316) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 9371972933313251541088) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293443) (lf 855761998686928910) (lf 3293443) (lf 3293443))) (node (node (lf 55528894308389) (lf 102258473943068) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135011022429913260) (lf 125356405981236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 1022424877485293588) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457325) (lf 8560117993903508357140) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 6125039690877872898070) (lf 548875)) (node (lf 127005875314855) (lf 927837185984806940) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015844192430) (lf 8855473082258443518004) (lf 105015844192430) (lf 105015844192430)) (node (lf 1908841) (lf 972859989528608790) (lf 1908841) (lf 1908841))) (node (node (lf 1812062219) (lf 3539301) (lf 6789149504627947126816) (lf 1812062219)) (node (lf 130303739076749) (lf 1035953265466703900) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 125358016593996) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 1022421581634715708) (lf 1957999) (lf 1957999))) (node (node (lf 97866602414227) (lf 139646903238684) (lf 97866602414227) (lf 97866602414227)) (node (lf 12282388643) (lf 1135020364117164062) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 8855473095452583051340) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8121147447) (lf 7674566187574735667212) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478020867438799962132) (lf 15436128358) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101717107974313) (lf 8855247898978539700270) (lf 101717107974313) (lf 101717107974313)) (node (lf 2072789) (lf 9372081032898448162936) (lf 2072789) (lf 2072789)) (node (lf 3211535) (lf 7969786151448175050766) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3342661) (lf 8560081966206000955414) (lf 1597587)) (node (lf 7046832169) (lf 927841584031383580) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 125356540198966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835915977) (lf 1022407286104293408) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7674692299359418548256) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 11677319198) (lf 97318524510375) (lf 97318524510375)) (node (lf 15906513101) (lf 125358553464916) (lf 15906513101) (lf 15906513101)) (node (lf 16040911055) (lf 1022431477910601798) (lf 16040911055) (lf 16040911055))) (node (node (lf 954862087049461892) (lf 11543814188) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447603) (lf 1080987063388209182) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 9371972923417646891086) (lf 1761367) (lf 1761367)) (node (lf 136904768684216) (lf 7969840193544191967244) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 10551816850382935736334) (lf 1026932874152804428) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558541550600218) (lf 139649654702126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114521807) (lf 972854491970469900) (lf 17114521807) (lf 17114521807)) (node (lf 3195163) (lf 855765297221812244) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3211601) (lf 882793492458504218) (lf 1237127)) (node (lf 11745468587) (lf 15033171996) (lf 11745468587) (lf 11745468587)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 1022421580024102948) (lf 892971) (lf 892971))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 6936768495413189017636) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 1135007169977434142) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027448463) (lf 136354475212896) (lf 14027448463) (lf 14027448463)) (node (lf 132507057660081) (lf 6124985642184786214924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 1144013270325116980) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 8264952087519248678956) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 9298276022413756923988) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523849841) (lf 6789077437138304417806) (lf 8523849841) (lf 8523849841))) (node (node (lf 15033704592) (lf 1035953267547095140) (lf 15033704592) (lf 15033704592)) (node (lf 33539064438813) (lf 6863008549512073887796) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101206689) (lf 972855591482097678) (lf 15101206689) (lf 15101206689)) (node (lf 3178789) (lf 6936714443421567451156) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384583) (lf 3178841) (lf 936852081955274778) (lf 1384583)) (node (lf 33538124849165) (lf 1080977167783411740) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286983) (lf 8265069188806141919290) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 1022420481317765168) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 102263507337244) (lf 7969849215037097885734) (lf 11879456911)) (node (lf 132503030833297) (lf 16912449566) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573325) (lf 139654620758136) (lf 123709085573325) (lf 123709085573325)) (node (lf 679987) (lf 792710503452590092) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 105015642841239) (lf 138550008840236) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930389) (lf 9372026976508780085344) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 972855590743392270) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414891845003001860) (lf 117653515780124) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138551150149804) (lf 138550545711156) (lf 138551150149804) (lf 138551150149804)) (node (lf 1062977070778040516) (lf 972858890016981012) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522863) (lf 7969840197942238478356) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 7010483406417541988374) (lf 1138821)) (node (lf 8486322021408760414342) (lf 12080021532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 139650796011694) (lf 9298239976024551850036) (lf 139650796011694) (lf 139650796011694)) (node (lf 57731273498665) (lf 124805575901210) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 93468018966667) (lf 3457383) (lf 6789194540624220913696) (lf 93468018966667)) (node (lf 8707655931444491223180) (lf 1117019159478976540) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 138552156323916) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584210991) (lf 1022435875286089788) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 1089566) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1080980466318344222) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135043605) (lf 9372026965513663807564) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 6936714439023520940044) (lf 7986798679) (lf 7986798679))) (node (node (lf 18144022454287) (lf 16644087928) (lf 18144022454287) (lf 18144022454287)) (node (lf 136901614297241) (lf 9150404811357684154414) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980385997) (lf 1022399588180606988) (lf 16980385997) (lf 16980385997)) (node (lf 3178773) (lf 7674728318260832927758) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3293511) (lf 7674701301061115166742) (lf 172037)) (node (lf 12416524455) (lf 1116992771199516700) (lf 12416524455) (lf 12416524455)) (node (lf 125908377182403) (lf 139650191573046) (lf 125908377182403) (lf 125908377182403)) (node (lf 136904835899561) (lf 1022420480244023328) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 25840603766799) (lf 3506547) (lf 7305766425083811184672) (lf 25840603766799)) (node (lf 97318524477583) (lf 1080959575597105182) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480269) (lf 138552693194836) (lf 15906480269) (lf 15906480269)) (node (lf 16040714415) (lf 1044959922079203408) (lf 16040714415) (lf 16040714415))) (node (node (lf 47832447049751) (lf 11678031918) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995733) (lf 1135032458745249822) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788998) (lf 8412679184486756958292) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007675) (lf 5534689832924518449166) (lf 1007675) (lf 1007675))) (node (node (lf 53328528793629) (lf 1008922873689800788) (lf 53328528793629) (lf 53328528793629)) (node (lf 105016045559979) (lf 9371864819434403758126) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287299617) (lf 1022399588314824718) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 1044916484389945364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 598023) (lf 3375445) (lf 1044923081459761178) (lf 598023)) (node (lf 11745452195) (lf 16643981340) (lf 11745452195) (lf 11745452195)) (node (lf 127008023060679) (lf 117660227125306) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 1022435873675477028) (lf 1958125) (lf 1958125))) (node (node (lf 1140973581) (lf 3441023) (lf 7674674287159932289060) (lf 1140973581)) (node (lf 62125695688749) (lf 1026922976333217822) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 131956697071716) (lf 1712209) (lf 1712209)) (node (lf 8892402629997261095088) (lf 7010429357724455305228) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 1035927978913873974) (lf 3825410069) (lf 3825410069)) (node (lf 30239992635415) (lf 102266124582956) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 8486529212276024311894) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523751521) (lf 7305586271203111387150) (lf 8523751521) (lf 8523751521))) (node (node (lf 2617548835) (lf 1144039658604183652) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 8264979113515059462196) (lf 68723570810925) (lf 68723570810925)) (node (lf 843875) (lf 124804502077460) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 7010510426915794632724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3293529) (lf 936853181466918938) (lf 1384581)) (node (lf 90673421238057828838834188) (lf 1035944469373550620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 8265105217603160948794) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 1022431476434206768) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 112159112134684) (lf 8560226095687728234544) (lf 14026940557)) (node (lf 1080961229026328720) (lf 963882476215304222) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178595473) (lf 9371873843126332932172) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389599349) (lf 891789696731136012) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404098780955983101962) (lf 13825515598) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855785096552530070) (lf 9371864818334892130348) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 136904298930377) (lf 9371981942711529554020) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211529) (lf 6936696425724523053070) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 138546786844700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705591) (lf 9371873829932193398836) (lf 69823216705591) (lf 69823216705591)) (node (lf 1062975421309026468) (lf 1022405086409916438) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3260721) (lf 8560226080294565445652) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 7969714098252183502870) (lf 1138823)) (node (lf 2751782949) (lf 1026919677798285340) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 7600896327959819272246) (lf 13356277955) (lf 13356277955)) (node (lf 108807751456828358694338600) (lf 124807186710554) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 80999653353768227677749252) (lf 3309929) (lf 7969786161343779700768) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1135043453861691420) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386436) (lf 125358150811726) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 1022431477373730878) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840616371454885892) (lf 123154362794014) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538930286613) (lf 1008923970718318622) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 8855392031758801862734) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121032793) (lf 7231916387398939181068) (lf 8121032793) (lf 8121032793))) (node (node (lf 34636831121423) (lf 17046683653) (lf 34636831121423) (lf 34636831121423)) (node (lf 1116994424628740264) (lf 112161863598126) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1843407) (lf 1022408384273760268) (lf 1843407) (lf 1843407)) (node (lf 3293461) (lf 6789077440436839301140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3457357) (lf 7969876227838769135638) (lf 1220741)) (node (lf 15637749925) (lf 1008908577555300380) (lf 15637749925) (lf 15637749925)) (node (lf 8412670170696942895236) (lf 8486457137089800208438) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063144) (lf 1022431475360464928) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 81605370651179753903570950) (lf 3187075) (lf 7674737335355692335136) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 837768490630152222) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920481182758551622) (lf 126458199326806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584161841) (lf 6124958620587021942796) (lf 7584161841) (lf 7584161841))) (node (node (lf 84023517546408279848181766) (lf 12080685108) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973625493) (lf 1135033558256893982) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384967) (lf 9371909876321398472788) (lf 14564384967) (lf 14564384967)) (node (lf 16980476092) (lf 6493920524759159963662) (lf 16980476092) (lf 16980476092))) (node (node (lf 53328528777233) (lf 1144030862511161428) (lf 53328528777233) (lf 53328528777233)) (node (lf 104466222637234) (lf 8855392014166615818286) (lf 104466222637234) (lf 104466222637234)) (node (lf 1843417) (lf 1022408384407977998) (lf 1843417) (lf 1843417)) (node (lf 3440927) (lf 6789122476433113088020) (lf 3440927) (lf 3440927)))) (node (node (node (lf 598033) (lf 3490133) (lf 846773490995822618) (lf 598033)) (node (lf 12550758539) (lf 1008918473160097820) (lf 12550758539) (lf 12550758539)) (node (lf 7896134315035445444742) (lf 131953878499386) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 1022420480646676518) (lf 1958059) (lf 1958059))) (node (node (lf 2214731789) (lf 3244417) (lf 7231916401692590342182) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 13825064990) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 131956831289446) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 8559955859918876213260) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 12483338298) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730988573316399126) (lf 113261241024556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509781) (lf 9298276023513268551766) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121098337) (lf 747675606019424270) (lf 8121098337) (lf 8121098337))) (node (node (lf 11476983971) (lf 1144040758250029158) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021045) (lf 113261777895476) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 1022413882368851988) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 8560081965106489327636) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646737) (lf 3440993) (lf 972891874627551258) (lf 1646737)) (node (lf 95119232770189) (lf 1035945568885194780) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 9371954898024021098554) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 1022420481854636088) (lf 16175177901) (lf 16175177901))) (node (node (lf 7674638256168252850316) (lf 116557292929052) (lf 7969849224932702535736) (lf 7674638256168252850316)) (node (lf 3691421747) (lf 1117004865827602462) (lf 3691421747) (lf 3691421747)) (node (lf 132505178579089) (lf 9371900864724097204300) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566565) (lf 6051252709085342334988) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 14362386518) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 9150593986187843240088) (lf 9372063007504822370404) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326217) (lf 7674566188674247294990) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855876) (lf 918828887084204060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 34638307647519) (lf 8855401024664405458996) (lf 34638307647519) (lf 34638307647519)) (node (lf 108203214782563847118798886) (lf 1022413882503069718) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 828744798566563862) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p39435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c46988ad110a229c2f286550932125c6d652978b9e074a94ac737049a0fcc1d545cd8b9a4622949c30d22c20dd2948c07500e60722947c3271117222c45687fea51b0c34203928b87de0ef2944c03d00820b9c1278296a50f09cc942c889117a1f92941c65f0db14a063f5881ea26b44d4378527f807e010493ec30507260d1a93dc5d103a549e60f48e4ca493087c7354f89a492019a7c2c2b305720f127c1cf831f1217ec7c2527780ce492405252758d5213d4369527385ce0fba938c6ab04b2101c16950e780e601dc17850e38d4e1d2a863c0410086431c87385e321c549be352860aa4d717649354895912a22f4423526d861a0dd2935c6330bdd49a63a88982a4cf22b444552658ade14b2931c40318391de645d877900cd4986275920da41a019a92fcaaf07f62b4290cc067243207aa92ec889117a232292dc165010d496615a8214a44f48a4913872ca4af21bc3d1c8bf0f4549562bc8086a4a71f2c0e2522782de489a928c69b0e3247b444983571163231c45886f0a49f493c5ab83cd1699493e1e883d717a948d60e192350f4d492e925811b10e21e664608798a49b10b46465237a46e071a925c4750ab949269158776a48f1f2c0e35245820604ea921c1670281460e16f838b10261fd23c1d1830f0549062bc923f8a06021a91ec3fb1759202645e8808a4771c1c459c8bd11661bc2439c8bb10e548e63e3878d917e1e3291bc873246b22ec3e5523388260b2a918cc6307ee30d2917d1f9103d46b638b8537235a17f2916c84f245723043c1522982e2489e07c8086a44b1234394522381f6021a910c7112439487e2118518a43b1cec3f78746a437019c0f692198fa21dda403d11d100d485e2ae877b80ce1dec43a5215867a0fa2906d20d0ef1484e23c815d0b6e1574908c4ed241f21cc906c8bb10a1482e17780868fa722ec3e949d793ae2764043520981e2021a903c173010d471e12583d1075d219e17386ab059d1f0611381ea8f7f1ad48e3453b8f82130c2da85bb0a7606b443388bd0f7d1f064238849117a22b443387c10a7616e40d652058d5a1d2a8f7c71b23dd480e45e8866a403220c42551ff82e609048fec0fd010d208e4138822a3f7202c8fcc8ad112d46a639b83f7235147de39b830307ea0eaa8fac50b118547ce04282faa3e3230c421c8d3108546be2eb91aea3df04dc1af51ed889617f28f5c67b0e7d47a633b809d2259479e12083a4a3cb027421684a4a3c713c426a51e18916021a8efc7cd23bb1dec03348139176204a452c8a5118e211240bc87b102d1dce3b987e2a3b719f436951d9914e19528ebc67f2395231609b80bb03591dae3b588c4a3ab096433151c9a392219a8e9c25f0785474603f80830395473e354916aa323019c8c8838c8aff152c29c457b8af6020c2bf42f784860bc2179c2f700fa0bca8e6c67f07dd472e3548662a39322f446b46018bae18028e3c40b0e954716206874aa38708e411985f0a383176c2ef821491471dcc4518654a37f195446188d3114546f630885fea37746cc46b51b98bba177c01951b7919620fe456883ea36b1a2c8b5519b83c20c3410d47efa33623423b8c7710fdd46ce45e8894a363093415443a1874219528d7c44b0c0146b644b88ad10d146ae07a82f8a3530c0c1d551a7849a0c0c1d951a58a2214da8d1c8d111a620ea8d0c1730749467e06880ed01de467684d9029032a41828cdc8d311851fae45687eaa3331fac45688d8a32f084c3588216a32b014410986b12295464e1c58067232320543bdc8ab0ef5463e20f8460a31b010411981d903f5462e1b4839ca31303e40e9518780a208d415a8212815700f414380aaa30b1e648c1c8c10f91460606f81c0a2ff042c37a517d860e0ef28bdc30506ed45e601f8305062204a285fc46f08f242fa8bbc03f02d6021a8b1c605090a458a303c5db0c0e198a8bac1d903f145ce2e28506a2e317642ee843ca2df42dc23890bca2db08d41198294a2d7094c331516380a2458a8b4c051046e021a8b3c40f0d6a104a8b2c24f0d16198a8b1c2170062118a8b0c16f0391457e24084c70a1945760298485010d431635f86c32189456e14382faa2b30a348a8515786920e728aad151015a1a2c14a515381e607228a8c03d0155453e3f987d191821f428a4c0512291452e119914aa29b05bc0e8514b80a2076410b5147856a451a8a4c2170036021a8a3c051046a0862418c8bf10611ef640d88c70f7945163b988c30e75450e1fc80bb0355450612983c2a27f07a41ea876ca27b1a0439f513b8e6a1c542018746a273123c04351378e021cd438985110c97192c39d88c30ee6206445783ab0ca21bc2325c64b0c9e1bc41d59135916622f440e51338e6a0ff4891911f0e8d1db62168705013a17542f488890eda1f9441e9131a236194c252512f80f615f23b7c8410caa1dbc454450b91a62062282c50500fe142a896c4d92257124c251511b8cee446a88bc5d50e0e19c488b5129860e0d22893c5d90bdd44963d388bb0f21448e39a83fd02ea0f3c12583aea2431224394511f91aa4476463881aa237027413b511986020eaa88bc1e90bd10e8646388a4873f0e84040839ea22b0c341898216a227234c46851118ede236a0e7c09d032107360e6807b039d443e249844b097d18fe03d808105f518f631e80850c7d) (ReplayFast.packedGroup 6 0x342065c04d0195033602680cc815f00f405740b3807a02ca096c03f025905060278140826300fc09845f18bb217c22fac5d90be9182e2ed860a8c13176c30441f7808207da0ffc04103fd07ee02081fa83fb01040fe443d808610f221dc043087511060218440887f010c21f44438086110a2f9c5d90be517de2ec85f680470104011526b8cf249aa944c67f2511470602891c0a2e3010c8b848a5914a19523b1c76300294afe07492be96774af41028b3aa57f11b49304b3b967604dc6ae52bd978604dc55b52bb9752081466f52b98196025433150f18d7e1b0c87852b799d22eb416b8b6ea56b118c2ee86f49dc73b8c7ce81811ff14ace37a810f22214ac633086f4a54b4a9485785b521614a962dd85b9220944463309110a497056401d924aa223025c8dc484b8e6a1a7c26087472222212a951c24f01e203dc166914b052d416e0268051059908462ed821120b54a4e2ec85f10e5608f486551998d4202ec89d919905594a363198728a4ab19c40f48272a4431a743888746a43b177c33081fb052d46a62ea85d71ae9452624984d9098145162ba872ca1d70bbc45350c9872e43222f7d1210bdd43862b1872ca1b305c40e945778aee495286ac16702ca1cb2865c7290e5605cc1ce50c9872a021a827c63b072a1caa011c06f004607ea810c04f00a20df280ccf5d1d7a060479d4f7b9ef640640d0904e9f9f2bbc66881b714b13e0e35484f10db123462b98728914f1aa427b86d890371aa431c84f30da517fe2eb869d0e3208142ff481982ae464a3b9c773103112662ed905a80d3266c399804324d612649448069131224fc497866d0dfe49fc4a8881b12be092c1e888d121c6268445391a891a30c0c944892f07a2092c021926b13121bfc336873307e2451240dd27f12a2010c93589890dfe19b439992a1078e1cec46188d311a2206c12c83070789206e3df89a1122e44ec34c898f0bb6206a78bd29f1f5901a624c92890d56266c399804324d600fc01e804106321c0c4c4892f0cda0f5c0f4806907ce257c7e78f170602092c7c188d310320ec40c088f29f07175444287e30bce09cc30782d50da901a624c80690f7e2682034c31909324a244cd892f07ae010c935898903d23e0c4a8806907de010486c8403122d01a603a831900ee1264021926b13124a2449781e91f060e744a88073003201a40208079028240842ed8e4b1bf245241a98e46a04312644cd8319008649ac4c49289125e07a47c1801900ea01a40a08077073a25441eb8073008201e440d914907de4354810835321913e0e12c9289251922463ff87e7915a1f9a40dc6ab0c52182c15a92aa8933266c399804324d600fc020881b0bb61bcc24c8891131224dc4af898f127e19b437f927f06920d1c4a883c706fe0fcc18182050e321cec1ad88091191224624c899b008649ac3818733131224dc4af866d079a1cec46188d3103244641f883fb254912660348077103647042ed8073007a010449b898f093224fc93f92a107ba2544178892f040a396c6cf826b1c8d126640d85db131e24dc0348077238201d401f8041063212644a8839d040a39746ee83211c8d1266034807710364704039889125264a9c4d0893711e64a8c24c48919336010c93589890dfe206c2ed898f2442224244bc1811c29206e4cd804324d600fc034801b008201dc7c190e10e8248744c4893712be24fc2ea86a1049a0fec93f821312a2104482d87150606263c10290eb2196178c2ff8893112e231c456881b101646a41ad83c706fe0d2a90ed0e10e66010c9358989126e24fc33686ff0d4249fc9508951078e1c54200921ca54300fc0209128a1c34384950803f0082268449f86a721c60c1c1a492af876e198a948d0471f7a060478150e1a4fe24fa7c1c069003601dc7c1821320b64a4403a831900ee0e74034801b042600fc020893712a2263c2008205255e43847eb832121954abe3a08416a55b170c0e852919f064a44950c9a12533103c8715119849a4462948c06900ee006c7c1821320b60c644cd804324d601044c48937134225444c786a7040a45ac49783d703d20fbc8644fbba08a3c040c08fbaa0b718a49374fd5a0b63f540bd908e9f074a447c1528b84f6198a7c1c04324d626244cd831900e601dc94c82f1255622441f3803f007a010449783d703d2421c78b8fcf030e23ca448c07300ee0bc433685d50e060c6418692a7134224bc1eb81e9126e263c35082490e223e0c1f8928b0cbe1b5430785e7110a222446988bd11221f942ff82a104e53e0e33687331f0513d635484f50db13e0e4c78711126e1a8403b8069003608542ea8073002e032c48b8f830c1e179c95088849f07263c034801d008201e436a86a912ee118405d8f82a55718a4954c6a50da94a9e20490e2a54b438c4d05299933619b438187332532438c4d08937254a257c1e6824d06020fec8a252a5861a094c1e252a3880a245a424c8ad1091488649b869d07e219b4399803d0082094c204829b13420f1c91052a191a623443a3529fa53a3c1c0c0904aa53b05ec0c38ef29e1700fc01e80431f8a3c2c0c0904ea5330fc44cd866d0e061ccc94d9298a4971454925529b861a1bd294cc95f126e0f341268301228b0eac453d1451031126601f803d1bca369c0c38e38892f19bc38385d50e6e093418083ab1032)) (q (ReplayFast.packedGroup 6 0x4e061878214a6ff0e4c396537d849e0a629bdc24f059d4de61278662a6ef07a419353758176112c26253738ade1ca29b8c42d0bd14dbe0fa834896eb19cc33a914116e9348e0d581a9026e4af405d8d22a6db1d6c673536b836e29529b4c85911a94d9e95883c2a69f1c0c33a934ea6cb02440194bfd8e061c045fe52f78e064bda9b1d13b26c21a845dd53618d3e44ea9afc6730e754d7609b854d0a714d6e2a68518a6b304dc225853c9abb1c6438d8d5ca6af05840a05355860e0f0a9a9c1f50be14d4638c82050bfe47ee8fd835aa69f0f5c39d4d8b860e0efa6b7c7510eb6362a641c3f5190535ae6b5875b0e9a35ba6b5cd8b0ea235aa9a6c25f07814d2e12583d123ed0aae05d86a3055540e60ca819920714d260a4810d077d477e8ef81c0a68f02140408584a29302ec3519148a68b21ac29c5343826e1c6c2bfc5110afd4d0618183aca67f059c0a34c8181e612e25eccbd9182e0f2c6404bd987b20f4c5ec533d90061bc299dc23704314ce603e808103954cde32b874aa6674ccc54353358d6a1d2a999ca9d0eb62a6a998c07f03a14cbe0b783a2a65b01ec287532b82ea0eb2994c16302814c9e3cc8774a64b07d434285f6a64701ec2c2532184960eba98fc6b70cc54c762888518a6370c1c37a520d8786096420b44e7a41a139a98cc09501a54c5e129917ca62b024c8a853138f6e0642985d1c90a71217693385e48a6f1c14288851910ba215c93388530bca14dc30784450c11470e8e1930b04254c460ee81f6a61f045c1ec85210e76233642f88cca61b03c4167530b83b217c2984c41f08bd4c1e337854b0e0a14442168519093e4c1641f885ca60705d492c486b90d622a2980c6ad0c1a182411c8646a5ff096c06282cea5fb08e410952fb878e1cfa97cc1e104254bde1ec873aa5eb10bc4128066a5e7120c2428728a5e3456c26a46358ed621922f7c6350bdd4bbe39a83fd06021d1c45888d4a5db0f1c39d52eb8d02449a974c72b25cf124439652e582120502971d2db0e514b860b28140a5bf00bc23052dd82e6161296dc2450c814b66120839ca5af1ddc3f0820684af0b3c1688257042d4b563fc8776a5a705ac09452d184b20ef2967c30107594b36828853520a94b2e8bf8128a5931ddc3fc82dea58f184c90ec66f24394b160fa8342a58719d439d52bf885a152c28887050a31073e0db81cea5731794951c519253b217c44644398d0610e4893527789b222ea92cc24d07a61cec8fa83aea4a303c406852458d0e1cfa920c2430c8148863bb87f905c1487621685e4a42719b439d51ed908e480c29b51d981de03428e3c41f08c546b60ad9192a34f175c928519980964afa8c5c03524ed192e399864aa2b7013495c515585ca4a8a88cc5d92439443e2eb91ac91a7140492048c7807a4552460c3ff233117be2ec85ee917f039c90948bd8e2e47b23b6c6770ed922ee34d910e91731cd491048b783124a7245ac737223122be0239244915b014492c48ab8e6e471a3e0c0390f8122860b2918a910f0fcc8d3488381ea456a1d7c737075d17962ea85e4823300dc08c45fd8bae17f20f6c03903d907be01c81ee83d700e40f54431807610c2217c03b085d10ce01d8432814700d4051409f806a027a050c0350141029601a80a4827b011c09e413b808e04ea09fc047027d04e60238138823b00dc08e40bd808a02f2060c045018102fe02280be81870114061420980920822105c0490415081e0248206824300dc0904435807610d20f8c03903e10836024820c823f00dc08f411b806e046a227c04b089d11460258450889b012c22644538096114a3dac8c70f692166463885890c7231c443477d91a61df2429c8d310c5201646988048f77234c3dd47df91561f7a3eac8ab0fa91e1e45587868fef22ac3fb479391561e4a41ac8ab10a520ae4558834904f22ec41547dd91761f723d3c8bb0f4d1e6e45d879a901b209c4064803904e200a3e2c8270f891ee641387b890d7220c435485f9106217a420c88310811f0e44187c28f6f220c3db4889915a47623fec8bd0ff9216e45e885a905f22f44444825904a20ba44fc825114121e6412887890ab209442a4839904a20e243dc87b113d1fe643d87f88fc321ec3f047d790f61f5a3b2c8c10ec920a646088288f5f23043d74763917e1d8a3ecc8bf0fb11bc645c86f0915322dc378477f916a1bc23bec8af0de11956454865480cf1dfc03347778efa019a3bac77700cd1da63ba8066802b1da400a47678ece00523b2c76500294b06216866f0e0a129404c829b03c617a28dec6910bae46f21d5c73707550ece39b83b2875b1cdc1d643b18e6e0ec239dc7330e751d1e39a87468bcf17542f345e98baa17a289fc677227d43ae33f90eaa487013c921526f8bb649ba7c1c67d1f05219e1278866a33701448cd5195846646528cbc051232d02ae07a80aaa38717648e1518f80a6463a8bac23322e9458e11c916284270144109421580a2085210bc051042d086e028821a88c7014c231446780a6119a230c05308c1117e029845e88cb014c232421980a208620fcc04103f144560289114816300f405840ad807a02b2210c5dd084104be01f812e825700fc0954129807e04a2067c04d019d034e02680d28c1b176c3064143809e050a0a2c04f028905260278148828f013c0a340d1809a) (q (ReplayFast.packedGroup 6 0x4f6e319850ea7b3018c02c80570f461d8c09e81d7069a085c84853cd898e42dc23593cca7af107c5fe8627087d4f56263916ea7a71a14331827f0be14f262b284c7278f42dc23591738a4a42d28a7c74d0eaa33422b4c75515c9159622c8173214a059c80b84690aca42e42b490b508ee11ac85e90b708ca1814848837b06a6453c2ba8571240a30cc61b87551859453e8a7807b22e61714286517389f618a42bd514f80f645ca2b4c4590aca42e40b68fc302e6429403d8469261245bc2b485070a1215c435c86d12676426c8448321229d15a622c93d10acb11a42368473216e4c2485a445982da3f0c0b9807b08d215942b493c708b2141c85c846d08e642dc85a841f08754f1e9e490b5278e4f4625490b8a78f11b49e353cd895242d29e5c75b19e1116623493cf08b242e49e6908926764f2a22cc46908da11cc22c90b6a79f11a485e916f08ee116622c843b21694f36234850f0d72429419086d12136453c9e5d0b5279311ac9e3c53f216d453e23484430876178401582e104c609ac0578f0885c3017c03281f1229e0b829e2c08b01814f0e02f806504da0b6a9e0c52702554efe23990b908ea42ec2e5846b216e11a429f84c7277e1434282807b0b1a15f29dfc46b216e11a423990b9098e11d485d853f08ca172c23b90bd277a18a403d857b0b1a141a9dec46908ee11d423590bd217642dc29f84650c52160a3d8c10702ee04ec3d387b0a77711a425d846d08f242dc85d841f0a7e117a9dcc09101d603329dbc6f306f14ed604980f701594ece11d81faa75f08f40fc53a781f245329b1c19b029e4af408387910f4e04ea8f0c04323c14cee2f68442a6632fbc5b783c918c544d689a88b4a61f05ac19e83a4a57b023c05f4fd1806e00ec01c8fd089d3088410644e389c6017c27451c788f23ada69dc16b0691348e7588e690bf63ae268fc0ef0572456a67dc369028d188e3bb887b0c4533d61b4816507452ffe381930e97fb11fc8e34bf383ae07aa5dfc28503f12ed66f983231cb12de61e78a1696eb2dd41e483cb13f92dd65ab83d514752d2615c80ef05e12cee1ec89fc856b0d9c15a933a94230fe412691430f7a0eba460c22d244121863a88ce88f730c1c9b3457f9182162c66688c10afe163c2c88b3b26d6295450883c707c2324c6608cb317d62dac38481170a96144404e851d03261ee44304a11967644f49d18c9319662fac5b5913f19ad15fe460858b0afe16a4666858b0b2233ac28281cd26d62954508873d07c2324c5a4929b18622dd412c86630d1e44ec46c883f194647a45b54b49969238fa5bacc31082e100c5a490b894234dac52a8b3b19264e8c5f58a11215e2d2626c8ca2950305b40984a1187aa2daa46dc253078123160b893310af923062bf92bd0b86161c2c4859f0b3a33ac6748a551182330465987130e02144446d8c31061a4be45a4818b02fe0f6c1e388c491b71c4c6518c93092619cc20193b3026e236446b88d511b620fc901876b0f8614f4508818b02fe128c25e81ae9183230418692f915020f1c6608713169332cc5d4870117861fbc5084a818786474c12980d314aa2a047bb8ca301762ea2540c3db16d5230661888c1078e4ecc46a876b14221c046594a118e7619cc64948c198622954460825907860c1c18a8149025e284480a8fc1026e34ea508c3d917d523161e191d304a6034c0588b79169202ec75d48c198624d8c46d87c311aa1dac2018d23118a28445408bfd0e76193c3398bb519f633d45f9811711812a061838b7523a61cec06987011eee2efc05d8d1e942330c41ec83db030606145088307062a2ffc0a4812f026e3e72508c3c323a6094c06980b116f22d2405d8ebc918b29bc54088c514214af695e938da71a33a297cc30d274d4af62bf8cea918302ec202936105fe230446b88db0ffa1f0c1948353035947c63a88a9c9abb152c08b85110a392f2607980b2978710145ddc6a10e8d2e3e0d08f7896770f7c183873f0cb60f0a43ec117065115fe2bf858b0b1e16442d685ab199a32cc649939b194633049b5854b09b230c42de887d275d15fe2d0857e91770c341bb457f999a4dac674939b0b5616b43ad92f90afe1634660939b186204dc90287bf0e96197c1e28307062a05249da83ff14222eec5da8b8f179219cc26c92f723e222ea2bfc5ab273630c49028d5d0e661efc3a5865f078a0bf41838bfd16760ffc5df8bc3257a2f24288857f0bae21aa59dd39b0e96197c1e2831502920c1c6188b3b1a7604dc9dac1cd202d34ee5408d3b022e2ffa97ccc310b5616b41f887490816328c6608ce7175204dc38d80bb0d4614ec222844b19be176c304860d0dea18c497c53b399d64d84651535f8e024d7a961c3db25854ec6288935ca5871c049614b3ba40a30c418a83130f7e04bc0a4821b1f422cec7eb53af999a32cc9a18cc0a7370c34204939b27394eb61868409077d4dc63379370a7571e1c3ce53a980f60be29d3c40704b20f129d2c1170a414e8e34483e10e7d21f6429887ca7430924155539f87264e0a638c13706b931ae63884d918d54e76204874aa737197c1e25399881e1d2a9cbc3df0e7d4e561fe8c5ea7271a2439f539183c64e3e21185f6a71b1d44666538b80f604aa9c4c1e90e0e179a9c3c6e90e8d4e161e688b4a7070c141a25337a66e1cfa8e2c6b52389) (ReplayFast.packedGroup 6 0x119431885c50b05018e22d90bb08d238e485e916f08f611dc85c90b501ee12b420f843d00c613249e980b280c7107c21d93090abe141a02bc45b2176116423480a300ae42f48b7847b08ee42e485a841f087614fc2be84ef08bd015e0518057211211a403190b52676106c20f90b708da4f42031c057211208fc051804105aa11642358473216e42e48ae80f11ef2018c21286030c0a424416882a3174610ac5d3442580c6116c85d80a300ae422411f8459008211ac85b915d08e642e4255805308d2190446984f72779018e22d90bb0146015c844823f08b2010423590b722ba11cc85c80f11ef212ac39390a50e3a018c02f80651c721bd40ee84250c4e138c3c8879510261fe41c682db0632098c0fb44e388b642ec02f8469278a12ec29f8464895711ac85b845b2176116423480a50b01109614f82a32122181410a441b8bda10fa051c45b2176028c85e847722e50756081811a814b116c29f90ba8147116c85d93c700ae422411f8459008245742898e3903aa159485a8473217203c47bc80a50dea0c14051829f0546084c84840a38632028c7e180572112018c19a90ab031a4f0c090879b0fe9075602b9089047e38e49df90b50bda1bd4089c1dd03f5029602b90891c72077437a40a388b642ec29384591c7201668bf812a80af4134135806509c607540528fc30ae208e484881d70ec60c640f587d7083612ac85a84732172116c85d805f00b2015c04680a3084a10a429387670202044a3b1c45b21761164213c5270261106e25590b509c609ac0ea80a51f8615c411c909103ae01943c287810fa61f040f68319084e116402c80570252040420d87628957138c13581d5014a3f0c2b882392122075c22d90bb0a52116402f806508d204ac098802f063210ec82681eb092a02343e984aa8ae300fc22d90bb08b211a48ae8087216e008423590b50a5204aa052c0a503024132255c7850145029627181d504d6116c85d845900c6017c23480a50956003400881d7013e42443c2805104721e6c8f08119216a0c8440890a50e4e1612255c0a509c60754135845b2176116423485710642429412287270b0a204485a84ab23c1204622d90bb0f1311cc2e590b88ae3018c02f806503d61f5c3cf878909fb0464005809e8957017c0328469009a00947bc843f011617849ec40a584d6144c25580a5216e11ac2b290b48957018c02f800d002212aa052c1d509c61164029826b09fa478485a8469010e006422d90bb00c602943ce811b0206405c2a18142814b017c03287870faa029421481ec89fb018c0328239048a424485281d7064204849ea81ea89c7116c85d90bd08ee42d4292916f217a11dc85a841f03c611a427141d583c611a40ea90bd22de11dc85a841f0aca138e21f843b0d0617c20eac1d5277e42d20eac1d50837023482641d588b642ec29281d486cb0d9437a41d583aa09ac22d90bb08b2018c02f806508d210fc221802f083e125485b80a308da1e1485c881309fa161438e8727214a0e3418c8321025a3f0a0eac07d04d6017c03285e10aca106c24a80a30f0a1e2c3e9885503da0754008801303ae42442b885b309fa42e49dd86c309c515c622d90bb08b211a471c85711022405a20dc56508d210ec20f90b7083611b47bc80f12171106e23485e10aca10ec20d8031005e01f404c82d508b642ec22c8e39016a03fc9e490170226075c84885c51023161431386f506e2085a089c26b08b642ec22c806300be016402b806508d207b43e787d10fa61d8c4088785013e04ac7e181130b96161438e8727071a42929ecc09f03da1f5c3c453c98bc209ac22d90bb00ca4f240f687cf0a4a116402c805708d210ec017841b02561d8c0818fc2a7930b5404c80b501fe01f422d90bb03aa004400981d7212215942e2857188b642ec22c806300ca11a42be85850a5e1c74393862727b2429410b880f069a0e2a2b2c45b0a4a42ea255c09f2756046a22dc47908de42e485b845b01e23de42b284c70ae1116e9f1901708ea42d423790b7083e014c23c90b908fa42f422c84691c72478411c823f048a090c8489089214a426c0eb83532792125425684ab1e1209ac9ee8f7909961184301845b0cc54f7602f80650546022c9f08206a793107c9e4843c8ae311f485e8475216a11bc85b841f08d210f42f690890bc211e485c806508c215c42fc860501ee03f48488f092136075c15193dca7c711a423c90b908de42dc23a90b5083e4f7a9eec26b04124f740f653e1814648ac3ed53df898e151422f53cd8e46333a22cc459217611d485a846f216e11e485c847d217a01ec23484c7083e12a42b8843ca793131c2b8c4610c4a14222b2c475216a11e49e8445b812a033222cc06508d2059c0b9816d202e42947e184590aca4f2485c846d08e611ec85b90b5217a2ff422d86050bf242441a993cd0ae210fc2f085ed21120c840eb81ef04164f763ec87cea79b4f2485c847b217a11cc85a846d216e116423493cd27ba4f5c2bd53dd88b24f2485c8473216a11b485b8bfd08f642f4302909102ce405c0b68fc3020605cc852808100c6019423485130aea191c2f085ed21120c840eb811d03de4f563eb879ea79b11649e490b908e642d423690b717fa11ec85e86290a4a15ea9e4c56527924f5422c807b08d2131c85b846b216a4f3422185c50af6)))) (q (q (ReplayFast.packedGroup 6 0x177421f91718b3245c2a37c2e307c617642ef807d03f61a24a309465289e16ec2dc8eb5283237b4a35946d82f6389aa35c5d9142e294419085e31d0a1c9c75b54698b763aa2a33c5bb1d6d51962dd8e54a8c717642ee8525087d5186039807d01ee03f488c545f9c7e16d4721545d8bb6177429f8462884f511c213545b8b7216ec75a5459a456027aa27d44f14ad515e34e8496a8ab12a4a29c4870879513e17183e1289d514617682450da9513e63081cd15da51360ba81b71c29512e1a98df6a89339646f983211d19511e039807503a551162ec85db15372a4c54d8611152d29de0b5813094eb17642ed8a7914ee184453a5443a84e286aa20c48701ee12b4287543f91aa44741d654178bb2176c038806f0c810b8e66782e3282d50f63308297223201f4040823f03a63912a1dce4b0bc63a02a1cca850c222a1aa11d42302de01cc0e9543581ee17b2929c77924a54b5696a82daa84b3adc3618e7c85c750941719434a86f061c6f95435949e2b940ba83fd1c4150be0b98087048250e2a15c5db19962e9461683fb040a3982213d42321b21cb2171c2e30b5250941f185d30bb2176c2c78cc917ca332c5728cbb195a1c1c38886990a224bba171d4350bb6109c2ee84610d120f8c2c89437285e109c330868928560b8ca1cc23d052d50be2ec865d0cc2176c2ef81fb052e22b4173915f0e56432c4c3942ea86f50d421383e30cba1984344803d050e416ca1986d9286e02b404882cd28725074040872b072e432aa1cc427010e45a4a1554378cba19842ec85db00fa03ac32082cd0e560d9c86554358e820f8420a543381ee141a213c74107c20f8c03880790106021497492f3244a2284a1987290ad6109c2d8865d0de6135420a810f019246e2a19c3e3010a4ba445085d90bbe07ec91292f300fe1a243a083e10cba198439385472866135420a82b9019216440568296a8671d042d854318c721b4a912c48f244950be2ec85df06ce0e540fd942f05ca260c864542f8cba198414b82cd007a03ac864542d847a07eaa15c72d0e561a241f1866100fa0204121823f0c760a5c5278be5199a109ca158ddf0bda1b0c6f6542b822e50a62c78caca84f38d471783211bb150961f08c58a847506c8a6542185ce1b52a0bc3e118b2293c667941702ea508459885d90bb6177459585910b5616b42c78af92242119c589842d1d4d508659885db165a16ac2d68b1f08962c128ccc4bd2331507e122839ca83b17642ed808301021902a0dc07d01f203cc88c54198a4e2a02a0bccd30bb6177466585ab0b5a32ec2338c9d08963892a0ac48f0da2504e07e850c8ef71dec2ab54118d0a449aa07c41f087d503611b8216a81707640fb540981ea454297ec60d25fa1822a03c5f7047e449a5d8c4df09ba2ec29e8c6f927a1501607a80fd0971320607d8c80a8071b3c3648662a80303e486c53ff885a4faa0ffc23d03fd4ff607e86d2a7f71a9431486d2a7f312d429653f7a5a614b236ec67b272d1b6e36e86570db54fd633e84fb0da522f62eb88bca7e705940a352478ef2491a9f8c21506e94fbe07082db013e48ac3f953ed8c4a1a9436953eb8bca127c9f4c84111194486221848b22414f9e11f81fea7cb122c22153e385fe1df29f0d2d30e591b9633c86330be20cfc39846df8b5a141229cc6e50dbe1b8c404920306ba14e49eec37f0a921cb29edc3050de94f6612583aaa7af076410953d38f8606a29e8c61d0bc94f3e0b893c981f607429e3c39322f54d4e3429352a78717fc1028899101a0d7a9dfd30924864ef61b786f4a77718ec9d4c069010d4cee153820683d70c840f55309821a1bd291bc09101d6454405693b901961adc8b2521b81da07228b9c515020604728b7c6570971457e3068640a17b12dc33150b5862609741e14ba782320e1c40b879e97071f5c4164b818bf608225bec7d9040e209614f80ca902700d407187689023037c01a804702061dd43cc87d28d9705bc07691e08d8b1b2c36286628fa7061c08d47c1820a05ec08d406580ca018402e92370aad106e245867d08351eb62e586d88f4320e43d647958a2a1074217478982220c8428a852d068e2fea3c0c0810b051d9e247848d0ec7021404186318e520e8a30dc0fd0a1d181603d85828bdb12c428745eb81024ea22b8c1390022081a2b2c2f90482090c39844ef890a1192271c4e30aa6153c5be44e39702152c5c144c9904a1e82259c0390c36184490d44ab810a01f4286445b8e4e191222cc4710ef110961828374814b12cc33140a3845200e4023815123b9018e0ac81030a6a04f202bc45b217616fc02b909b00c603f485c8473216a11b485b845b21761164234853f0a4a15f2031c0572136018c85a847708d611cc85e90b721721b448af8063102242d2031c057213611640218063217211b423d90b7217a090c8ae406388b642ec22c84690a4a172c25484430afa161428785070c664f3a02bc45b2176116423480571e12018c05190b708da11ac85c90b501ee12b429285cb08864f6c2c240a388b642ec29f80a50146116c85d845908d215f45fe87892169029605180571e12018c01e845b2176116423480a50b024f5c31890b522ba11cc07b90b8883717ac21e40a388b642ec05190b908e645ca051c4c708b642ec29f80571e12018c22c803d01ee457422d90bb08d2) (q (ReplayFast.packedGroup 6 0x375a170c1bd0e3a17642ed936b05c2123421394878c8602042c78584a8fb132c230546f8bc638eaa17c14f0275109ea3e936b05c21234a37868907c651840de871d0cba5064a3185990a1e1b54143828305da50bc8d08426a85f19842ec8e3b1c8a38bc39085e3131a2624a178e34a8fb4dac170848d28de06f438e83e30bb2177c2ee8689087e1614540808102e607ec2138e450e4238d2213c65d084e37cca24875f17d6285c36a8187050e36ca213c65d084e1b5414387210bb250ec6f0947d1b4551ee02580471c110b869b581bd0e3a0f8c1708083010a123c8b8c3a5289d0b8634483e326d651840de871d0cba0b84a3b91710b32513ca28850ea2e345c438e944f261e14b2a3bc68907c6518433085d90bb65214321824328e2166404082970a5a34e6056842b804e04a2170d46f037a1c741f185d90bb61774131843f1a72154c7218eab007651dc31e94850c86091411c82430d72395c040821d1d1239a473d813102b601240728df124420c8421582e0a8ef154c38e83e30bb2177c75c842728ee07ec72b85e328f60a1c6d8944f261e37c4a3ec18714a151ee32e86890da951de32e868928ed34e6a3783e326d606f469c947d290e522432e868928f552262dc8e44a90f51f41f18081026251bca42824517c216e4a13547d87c6020409881bd1be251f475c9485048a395c744832117c151f632e86890c1e51ee213947785da1b5269cc5dd0bb210fc38e85db0bbe07ec3218d391d56395c75c85e3195d34e62ed85d90e3a190c2a7944f074a0594a358caa9a6f17642ed8d390c2634daa37c68907c64daca3081bd0e3a17642ed942321b2074c04180810c86513aa35c5db0bba151ca2fc4c708c1513ea2f871f0e423a229b5c1bd0e3a0f8c32e85d90bb61a249b59423288e506c86c81d30106020432186d3289e517e74687231d71513e2ed944f0ebe337aa27c5d90c26186466b536b837a1c742ec85db0d1206fca27863d28be39143af936aa8bf1c742ed85d90c7a109ca33544f8cba17642ed86d30db20bb42488642884f109c2ec85db26d7337c3098cd6896717642ed8a950c262a42213c5d90bb6186430e8cd485c74dac57541bd87c61a24171944f28de109c25981bd244a12440dfd45b28bd06f61f184b3290a1a24a27946f084e0b8c33085d90bb651c40de8077007a262432082970b22163c368897312f610b4a3f41bda8e20f8c25994850d12513ca37842705c651dc3969419037a285ca13947b0c7606fc52a947f28ca51f45258599148e137ca358deca8fb1a241f184b305c6513ca37842728e251dc39681bd28f618ec52a81bf0bb22944a3e88c0a8f70f8c50b85d914a21c1c1f08a3b06021cdc47a85db14a615242e980870aea15b45258a4d0e2e14443be88570a3210b4460c591148d06f61f1944f0d120b8ca378427096651c4a3b872d28325214a3d81bd290e52244609426a91325045f09145010d521e34482e328de0f8ca278427096651c4a3b872d283206f4a3d94850c76090c0df948702f623045f08beb0b322f7426f8e26a90f509c7198e3f0d862faaa42c5d90bbe08fc0fd48c18bb2176c0c3817b11825214320823f28ca0c842dd8e84a90b19742ec85df0c761b640fd828728ca0c846d148c18bb2177c0df863b03f638741908e16837f19842ec85db290906f633085d90bb6098c6ec8de11bce16ec0df81bd007637b4a2e8de9009611ac46094858c8249042f6823f052d51ee1f1944f0d120b8ca378427096651c4a3b872d2832098ca3d8dd91bc2379c2dd81bf037a00ec6f6945d1bd2012c23594850a1e230635c86d11182377aa42c4b11b2a520e0be8dd6a8f7513c34483e305c651bc21384b328e251dc39685490c1e176408b8be70e0a51ec2b68be30a2216445ee92b98cde10b495c547b822e250433080870c7608fc1218beb052e17b4a3d8e330d8638faa3fd4691c7551f626f842d1d5151de3939477004201b44a088f5025214b44c5811712f951de2ec85df048a07ec2ed92db0e4e198486491770a5a262ca3b8a51149651e42dc8eab0b7610b475a8a470da212c414b5477848a177c2ec81fb28ee045ca3c947b836e2b02a3cce3b0a2a390aa3bc2450bbe176c10b865d0cc230ac65890f11c62390c10285b5174638fc17382cd052e51d626793b8a1e306dc570498b9bb216e46f844b38d120f8ca27946f084e0b8c32e86610bb2176c131872b0e5251dc042806f00ee087411b8241047a5144a38942f0bda51d4a32946928ce178c4c58cd719aa29440de81bf0966075c8788e5aa8ef0f8ca27872928321cac344946f084e0b8c1f083c70cba17648659479244a51c4a3b947b28fa1b54173947f219224fc2c8858f12e625eca40c117085a379aa3fc72b06fe1bcc4b08941204224e4180870707e222d440e87fd0652045c2c7897ca8fb513ca3783e30d120b8c2138729283251e491285910a1d51ee47a88f3219151e686585d90bbe07ec394865d0da651e4244857328ea5194a3494670bc62f9c5288caf022e16ec6f654798e561764a38947528ca51a4a3385e328ef26344c490c8a8eb17647178e3f28ea38eaa37c3e30cba17642ed85df0d1201fc03e8073283651840fd947128de38bc71f8e3b28e61904a3ace450bc61af466b547385de1b62a37c07f28e21a241f1946105c651bca3454718bb2) (ReplayFast.packedGroup 6 0x156aaa9c6790be1300639283211801554606681470b460742aa7c26303f95536045954caa770a9ca9d554d81ae0282aa5c27f0cc5552600981ecaa8f008400c816d091a021a3c1c783014155162418086a9fb023ca7e554382fa00d407391df829e477a956c16925594f7e24093deaa831c7c2ae553f8b860732a5dc0f7297554f626780f1019954ee2fd820caa7305ec0ca81c2aa6f171c0e6551d811a5472a9ac4ff08790a761a6871d07110a4e149865b053954ce0bd905e8f4304f43d08450aa6312ec066552fa24a04e2a96c02722a154ae245843eaa531214231552783ee50440fd55258d7a13b2a91c4b5015916060b98727092216023e3c7c7038154860799150aa3f107c23f843aaa3b038c24d80a0aa3702340505235829e065491a813aaa3309140435517902e1eaaa8ac6330cf21b52a89c48308bd54463e481c696832d043a68b4281d7024407580ac86c30d8437a4929847e4572493c929124e021a22cc04b08b1543e00c8021010d543600b801f010d542e19886f489fb48ac27e51df808e06548ef5509a61253caa83c33103f554161228642aa070cf496947c182aa1f02a80c0930cc553fe24681670a8215f208dc037038e1f243e587990ef2001c08d540b8466502aa7ec4bd017d53ee0d082a301794af60d092bca9f34c240a154d1806e5342a7bc41d0bf6113aa39c67f28e553d6075915085670acc15e86628c9f14d409d4279820a0c8408c427184e2193c13c54f382ce15040a154f18fc2082a9e0c16d278153be268845ea25f01fc89741ef843e075c0f7482b848a08f42f8444d8ac614b2001c82b23ba000c226525381ca494a89cc0fd227153b604780bc916f22dc765817f1da906f634481bd0e7d532ea65818b02fe3662a75c295053603d405654e98cc217642ef94d7015a01f407a81fb0529224e29a8e1290c7218c449516da2da22b41bb8216a9cf33243088ccaa87350e4541536381b24d8aa72ce2b0b6e389aa6bc66129ad538e1c9942ca9c3013c02893b6a9bf0ff456054dd8b6e3a22a6dd4bd1c9639fc1918de0a9b303646e654d785364ecc14c4a75884614542968a749a8f149ca604d459bb205647214d15829a040c09c4c0b8c323352604c5db181235142168d150c223442604c61d0c26343c2168d46980f17642ed8c071816186460454b9a96a3ab42398eb6a49352e49248e58a9ab0c8c5f954d382ba05546f854d1a3ba1e7408d54cf81d6533604880caa997387c0be8da4a993037ca63c08d013d4ece2ec85df276553160b685270b09530e07480db1b9953060b08109025530560b481d29823305460854bf86a62f42a5ed4bd1bc60c746ed54bd863e0c8472654bb896202b269dc39f1a760e8aa5cc22b044a391aa5bc03b00723942a5ac47b08ee3aa290cc1d7243152cea59818902fe375aa59cde302f6387a544c0df01ce36b2542ca85151152c63bc87750f0a13f63cc84fc9a7b14ac25a84409a6f34dc69e54af806e00ec6f354ad81de0ae417c54a1a94236940c38de2a9430624a5054ab803e01ac05654a9867e50b2a53d4870255529675b85b71d71528e02480451b7d52860c58d94a93f527c73e82211cd5527e11782251cb55176241945ca93b37c42db8deca93738ec0bd8e22a8db51b471f54998da24b6aa4bcde90a6a3752a4ac17b2497041492554938d724b6aa48c07d00f60e92a47c083010a0e92259c5d9096552360b181c8a83701cca0d4d4d9bca145474d4d4982d204c20c7c3ad031e1edc4104d458bb2176c6a68d450c223522a45c13b24ae155aa22c61119c112cea2284b30c3a2942547c6190c3a2a3a60ac6111829522643c855ca84705f4a115457948e292c2168a5097c32f845f3842d17b935960b08d64a87b1e3405e542381be02340ca809f0f071e0c0e147c78f8e1e8c09c4d65821204a26b1c5c10db1125e2df872c85c31b0c72441bd8b160f8c2ec85db0d1206f438e82e1092e358c6b294231c6a3914a1e864309221c8c721543d892e359434483e3037a0b846b194231c8a01dc03e8081048650f4a2b81310252009ca40c58d0159515e24b868907c606f41708d631aca508c7229485284e2f92a23c46d0ee9508e38e85d90bb6177ca23941b03a6020c040816903f6190ca248be49acb0b840de85d90bb6332c3098cc89ac7125c17081bd0e3a0f8c32e85d90bb61a24a11942d1c5e46847228d651ac618742f18d691c761b4c24394709acb125c34483e3284606f438e91a11c8a0b846b251a18bb2176c122864301060e926b2c71d0cba17646b2871f28a24684721542d8bb2177ca164a858bb2176c5428613150545c66b28d630c3a35a26b2c6130c3235922f6c50b0ff5125e24b82e1037a1c741f1865d0bb2176c3448a4f1992332c309936b1b660a1c36a8ccd284a51842f68083010a12348b8536b82fa38b224bc2e1037a1c741f083e3078e19742ec85db0d12183c31e936b0c86123c24586d9050e0b9c25c84970e960fc46648be5199631646469457174951de7428e810936368a24bc5d90bb633245f28ccb18b2334c6468ba50d320fec24b536ba6d61a2433083e3290a090c14b8081010a06f438e85db0bb218f4170865d28e21b64a3b84b1149e33245f28cad026252046465487804e02b2a15cc592856334a9b5c5db0bb206f438e8491290d109e70e8e170642))) (q (ReplayFast.packedGroup 6 0x9342d58cbb0a221534386965317ca293c0ba83d324b20ebc33a866d103a2d94664885b243e4c92b29c3cd0602192ab28c40918b1593e3ac874d19a659368718cccac97135c26056498cf2449ab23c67f052d591633f8298abab0c04b04536f8d564de2188c30f062146561739194a58b0c14aea92c526de00bc1c8812aac871a24ac351bf89261a8c8df56419b5258fe5c195bd0db12036406886c8ca30c0c9d885110ca221926b3c3350de9341e03f843a980b341c6b38a8d227e30127f7c17b1fdd576e020803f0691567e0b0959e8d5f117435792fca58320fc93385d50cde576c960563da7ca110c24386d296572be42168b2a8c0308143004ff3a1fe29dc7f946518e6e447432856358d4258d2b1dc5d9253558e63559164ac6f05d482656358d3e2ee28eac6ab23a9564e3559592ac6708d417856318d6a4592b17c3f121c558b674593e2ac57090c36956298bda5632b13c1751421582eb0583c48ca319444585625890e110ab11c175209558860c68eeaa7c71c3c9f1561f8d5a18229bcc689037a4de2b0ec48908851dbe3b7955cac371a042fb5619808601042fb53d18df610b495193d0a5bb523c96e55dd8a225772b0bcf07215e126c856561583b20a5ab09c17b20c958463558416ac1f540405855ff86061c04aff560d88fa5552b05c25307dd582638087332c0f1444af046518ca21bb41d555ff8a2257fab02d4c1278d580e1c9872eac030f141e0830707dd10c62f1843098e31c6c63855ff8e36192aafec17b0a3957ee02880530c191f7e10387df0f5148b691684e48f07023406f817d0f0557e634185f2abc3175caf055f780f6521aafad17f025d57ce26d955cabe319c42f255ef8a3257b642f88a8abd7175c34d888886230c44019535b8a224d6aaf4d55d108220029e8c42d27a1579e0be88b69fd742b40c38feaabcb009c09555e381ce48d2ad8c63f2b75465612795b126f6465414a55e18e2e22caaefc6ad0c1557762a6851cabb7091c44455d9891210eaaebc041007a0a4aaead32526a6574e245843a9a1719a43328d0a84eb027433b8274aba3020403d82f0ab9f124c25255cd9f86060478455cb8cee2222ae4c24105e1571e0c19048ab8b094c18383dd07854c5e1ee9316ab8701f403d83a2ab83102c6c4c2590781360e6c48d790c26360a6c2c61d1b0956fea8080acab7b03d405955bb84820e8a21fc489087d56e6313860aa5a3101c9684f1d9e3a4262ad7d5a92b5e10ea906d20d077d417e82381851e053c7678e817d20bd4bc632f866125e156de07c81c8ab6b090c17d55b38c3235daad8c29901d60b229bdc29901d64deaa03d4070c8a449aad7d5a9010a122c0fb85f0ab5b19ac13a55ab87460d1aad4c5f7280e07daad3d1f90c01569633f86d8ab471fac40555a181a602541e1559f8212050aacec2d50db5566e33686ff0bcd56660208077007e01d48ab834aab2f094c14a47e38cde17540f4824907aa228c3f1911aab2b184c2ff5593849e19fc3315591890a117a8e7c67f239d563e18683c2a47f02c404983c08a03140491f51fb8e3208148fd86110bfd563618083cb26554f6618083c927b1562e383881f103a499c3fe85e70e420c9aa15c4112855046e0aa811a94eb152453a53bb8c724eeaac4d45d0de9000e0258002974f055c5d3535d8e364d7295ac0532569467e026919ea63b1c0498e46058342181291ac107246954ee112953aa9f7023ca7d5539829e54e2a74c65929d120460a78810a7871c649e153b18e364ec288cc659223155de1819588885f11f4217550782ae55da403c04f100d09e60ab8278a9fb0374a7e54f788ee53da327c1530c9d535610f94d4a847053ca1154518cfe51423e9c1550fa51b2e12286ca8f2b11bc3ca517382a645ca5c0c225170107ae11481ea88b7091422d48618eae21825bcc3c916f12cee1eb8b3a9adf1d746b7428581ea0a12a7fc4cf24a10496092852ca9eb08f4a8354d78b8a53fa5f9c21f17e5506e32c941aa8c31964a3053d18cca4f42a64c65929ad50f60be94c8884b0e4c21248bd8d3622f29f6c67927d94f1606b93c4977f08ec5df4cfb82ca33ea457c14d115d22b611a88ac910f1cdc44348838482220a3f8c0db05be50f43f853d7812253d2119c23327ad503e23f940ea8c71224a31519583b246528c7c47f231d45d60209174ab13092c1fb83aaaacb0c2cab2537d85ce4df2ac3c3e30e7d481e1209206850b08ec14282faab0b08ec0fb518786ce461aac1c16b00b12e0e07b80b2886b11dc2f180ad22a212541318435170607b2ac0c481098e1192abfc04702a61de2abed12703f107b611285e303ae07b2abdc6a905f10b1612d82c50cc555e635b84d4904f057c3bc442f82be1c942ae40098076209c3bc8009085d55de1908120a79f17449e755758582198aab9c19729d9551e0b69547025555c632b865f052955be07e82faaadb09ac4fe556b8fee1f32ab4c73f0b3544e61219138aacf05b402c5565861200caab1c4cf01e2141a911c67d0cc5201e0b1922286bf0c0c1af880707555586159955f81de456aaaec493093d54be24084608c0b4af4083952e85a301fc30242c985a2197c1644d6d8ea635b251fc3d1147d4b4618692d0aab717742ec843ea21f112c309910e83ab05340ea55598a8a050aaabc16506d20502aaad1dd10ea) (q (ReplayFast.packedGroup 6 0x1be637c866f0bcd487e33d92faa3934ec48e493609a9321743a987550e7e19ec2c58ccc90bb352442e512b813a19dc895411da64e047227ac67b09e93c9e2c594289c53162c2c78bf89a931d546a483c70e1e0c0c2c78a4b195a167c64d943f15c135266a4885d878e1d348a78a5910ba167c653485d8e9a1c3c181943f15dd1dfe3bf871f10b935262c58755035d13c635484f0977b1a7c3a3486381d21dd242cc6fb060658ea28fc6a10a3d201679390a302fa41a2315c24f059914de98988208a3f1a7c5de44578c561a9422b86088767175421695ee86bb0b5c9d043298a3e30b40d7cd4907e21bec38783b3035e21645728537078e0f7c5278be5070a0bfc08b83290ff620141ae8137243d14de0d7913d19920ecc6a4885908162e943878e29197615342c88c8d10c619bc2168ccb0d5a14da714c5ab10b3334c39a81af0766147c37d871d0a26293c3a98ccd0cf64e5c5f2839f070a0bfc08b8859078e0ca43fd91131c5215ec65d85110a9a3a1c9f14e298b5232749b08ae490b306bc1d98cd30ea6333433d939717ca293c89e8cc90b224e8c7148c8c835f453c66983b31a92102c5d28ae507e21bec2d685ab193a32ec05d85110a9a04dc9d8886510da21643e281ad035e57f4527515584a60bc2714d13f16c90ece527939122aa31641818d4907e22b942d581751c52207494283b30d125952714c3030e6e1c3c37d871d0a2615ec65d85110a9a38a44595587849a0f3c04e82d707561dccad65391a2aa31646a483f119a2293c1e995ff243f16ac65d515598b2352428f8cd30822594cb2d83c7149e147cac38cc90bb21a042c88c8d0ea63334355939116ca093c173931f243e1b648aa86d4a7234e44125809d0cee207c41f87e704ea446c16a81e30db217dc26b8423094d561e18186fb0ea6333433d86ab0b223234337842d2cbe2d940de9587049e0b9c5f2931f0db20e1408b8c9d09ae57a4194565fa722092cb20881eacb7594c669875323d63332b29d14f19a5593635b9378ac770e14acac11707960ca2431d59510c64b12096c021025958b60868148abbb19fc36a55cbab4e0eaa9a5c3d12696569e8fa873aa8a31ff419353d18df65772096c06d025935c612091769adb35ac6b68d70a7230f3cabb4c05847a55c4a28435b840a2074404835a970f30145c35155a2aa3f8a278c4f123b54e3e984814890d3569c434536f81d60a5a917c887245e17fa98ec3d32bfd095e164823904ad487e33c931c9fc7123c2834d6b8e3a1d646b54ea1849a49626a4c51f185a35247508cd308062b92750c71d243e3a84527917d17ca045c28f8c2d05fe0e141cf86fb0a264cdc90285ab078e332c2bd8cbb0652175c288854d2c5a1fea6a4c71d243e3a84527917d17ca045c28f8c2d070a0e7c289936f1fc60f846a4812f02624294835802700f605f48a88f28a6df1c747508a4f0a3e30b42898d8b17ca0e7c1c281171fc604bc18a83bea6831cdc12592c78926572a962c6fb258d4a1697d93409d432b9462c87370a3e30b438e8513250a15ec7508cbaa50b2b9428f8c2d0e1e31649428cd30606487c3a98ccd0cf6293c96285a919394b1634f943f22660f2c5b2958717c94a1662c85ab0e6e1c74289857b250a32ea90fccd1243e1d3466952858a3e30b45728ea186061534288870f0df60fd49ae8ea110d5487e66887592c9945f61ef917d0cb64e5a887c6710ca9147e90f92850a3e443c65d85110a9a16449e88c8ca50b443c3a985ab19a537be33282d727124a1492a477d82ea41c228fd36f221e33249c792c10a26487c9628be50602293c1e581170e6e06f434486fb0e3a57d42d58cbb0af614442a6870d1bde1bc43be880310ae0cac9c8851ea58b0f8c2c892c4a6df4dbc9c7ccc92c7631629b7c3a7243e3324b2d83e522794b063a98cd2a39f045c180888b83d24e24445832aa21f4e3c887936f0e161cd490f8ccd18b219ecb2981bd239e0f8497c8c9d174a58d45728bc311b2597c64684932581597e2c8921eaca7487c33d8a4f16ca597c9cb921ea87f1a7c0ba83fd287e1d1a2f6c301049607a41d885ed0655590604e842d0ce259829b7d21f0df63334527867b2c82561c5f2811707961644646842d26de2e941fd88b5103e2074933885b243a1c7c2915641a43e19ec52783a70bc2144c5b2965307ca1644646842d013a59049ed5661a4ce20fc3f3921d094e09d430784d72b3959062ee865d08825902b29cb65149e0f3c90f96532cbf2f94b2bd13f0b223232b29cb65149e178428983050b223234216809d0eda078c1a18349072204ac0178027088202c4795510fa71e443c6668cd3254e3162887cccd19a647142d685ab174a327465d86a30a2215348878ccb0bb6595a9c7d653199217649c7965da53631629c7d21f0bb2333433d8a4f078e0e9cb2b8cd32cb62f941f28117271e564c5d2538f86021bec1fd88b5103a216c3fe832906561c8c0f1938f0a45596e2ec93daacb3446c9c88518acaf487c33d8a4f0e3a144c35391c50b5a16ac5d28c9d15ca32ec2bd8663017605d42a693191edd594eb298cc8acab092c5b2558b86020f249ec81e92b15594e89e921eaca3142c442521fa43e3342b27c4d70db5487e3a6964f243e334a98ec6250da94a76216921d253a4c7292cc6a30926228a90fc3f10df64714b288ae5174a) (ReplayFast.packedGroup 6 0x45c19556858ce64bdab41c041007e0d1a0e7c1cf186d56ae03b8041007e01d4ad55629a2ea1834b14860aaccb1754b3256818c3a184c66f47a780921e9a8edc6a723b559fe2428460acfb1a742fe567b836e16f2aaec66f2aba21b29bec67f26f93a8639b8ea0876305d41d8567984fa5022b3bcc652ceb0f4c52d5673acc23262981c3f9260559c61378b709fd71b4c36a80fd0a0d3cae7f58f2aacdf0fec2008c1cacdb1d3457751b1840246c2139c27701c209cab35c553065122261268888acd3124c94242f781ea0bdaaaed3e92ab959061fc83ae84cf4b0cb20876d119620fc1335641a586590446542678ca6099ab20c3db2c810e8612483a0accb10b43379664accf190c36d45198a2214629c3c67f2ae21b6228cc54b0a31222639a869f0926222440f88d9270e0eaab32c4d90edd21a6434853cacc71d3c67353458a22152c39b8303026e1c6c9a2566190da497439d56598eba333a8fad2c323ea448a3f6c69701760d7426e87ecac9f1aac9115629890a08fc32346cd8d9a198a8d8c2d5236157f633e91d4abdf15042bd4d798ea635e2acec6190c2235f2252d1131165099e13384a4a60f13642499306aaf71a9c8ff55398906118a8ffc6790c66545494685ef0da647fc39555198b46567aa7ac48f2a3150a61f2873ea4330bfc38488b0855f08d40ef82af04251f7642484c48f4f087c90c45718f4e1f742b85389811602f29b7c28328154d76077955f2af60342962d309028148e60cd80d92a7248e4a76411d82b2041408e480181ea0bea3ffc02b005256ba0e7c1cf19e24b1465c87ff10024d745f882ff14b61bec39f867b0d121a04a148b7104e23372400c7ff243e31941a6830724191ffe1e392c51972487c63281cf19e20f7c5f886fb14b64d7417f887d1002217c3ff883f022e0f845b8936f19324f4466385a9195247a42ce8cd2a6df073cafe52c5839e163c67851d3a3a602c2898c02700f604a2251c20519c909c61ea877e839f296c13881ce84eb096498f42718dee487c632938926de53d464c8673258a3394ae28b7107b61cec4659267107e1f9c138827519ba21b49b84275813a19e4312827484e30274307827119ba19e413ad1270be2108c0f1913084e3183c04e82710bc61294253865309ae567413a4271813a09c488d82d50ca6593c25152c5a712487c63292c52b8a2dc2962d36f258a53ee2cf8ca8a58b1bdca7a8c990ce60f6c39d88cb24ce4dbc9628cdd0cf253ea962d2c526e153eea7a8c9907b602749b793710dee19cc39d88cb107e124c252842323f210b466e91270c1e22f4b2a54f58b124dba9c4d36f17e20f6417f935d0dee162464c86730e7623243fe887d26e3161c65c536f8eb6334a90fc1a910ba32e490f928f8b0e334a90fc85d279621740d4858f19714616355824f05ce461290ecf89287946169b782cca1ff46140904daf8cfa58a2685c10329a130161e68bf097c70bb4602443188ee10c25dec0db29f522ce3898bbc9153176498d48878e0a4dc2436c705243921ae3338d0a90b319c49c446cb809a1b2a22dc49108b51f960ee94f48f130dfc3c4477f8ce24e240f4928e8e1f19f436a44398c4a10e2328c15529a106a63288887035119460d4886d07a6217443586fb193219cc39d88c30a16522c57841cf8eb233aa0d7c66f2ab906a64358513115222cc2cd81af10d6154c37d85130e1e1c741818737074e0d340d486a70cf616ac2bd921f2cb2073c28886512bde1dfc57385d90cc6091c3f2964326f20e7c560840f155e0e141f990fe8fcb2a94b1f809d1b5e1f920e7d65910d6322c571885902ea522c5f188212c861edc0e78b62acb3293432889e8a43f487c0d4c75f14aa16ac57582e319820fd40ba81a891671684454435b86060d6c94a48a990da598442e81af074e0d342098af1039a0fd40db96368fcb22cc45487e510be5962b30c85d0b1633c2b2fc42d19b9596e1e583cf17e233c4b218b70acab1674663563b97d2338cb218b68ac3f0fcc55755ef90d62b743288c8aa6bb0e145f8477f8df61dfa8a1c48d0a0d1dfe2ea83b3085a19bc3bf4e418ebe33aa443c75b0b420ca242cc3f510b121b642e8a5a8f7b06dc0ba88870f7a450a435d5ef035e21b43ad85530df6144c387871d06061cdc0e685ab0af616445778fcf198a3904288886b26b921b6af781af0eb6587a0d4c51126ba04dc43687c5035157be2d095eeac5313ec36c55efabde217452d8af107a616741fa95ff198d57be2d095eeac3f2174afec59119e157be2cb885d19e119461fa86fb0e1e19429a5c675269557a63409618aabb10b4aae55ad80f6141a991c07f26451dbe249876eaabb1364aae4859ac522162a45c30307ea4caa452c5d5049a1a8c337914909262292900c6ad0c16587c1008445055a1fb626192010fd951463b882aca52b0c0c94a542999ba18746755421a23a4f8e12683aaa7630944109441f883e10f20eac79b03a94e8633f86ab28414e5e34f92c6a72316a406653278ce619b4530531382a6522a942c5d50cde465639b86a1049a22226a4d451103933ce26e84df19e521763a68d490eaa33443a083a7069a104c57785891a921d3452c81750ea633a43aa8cd110ba0d34942867f232a2eb4443882311ba167c9b08ca6a50b35243a68a590eaa3344387830316de0f3c2cf943f194d))))) (q (q (q (ReplayFast.packedGroup 6 0x123c36a41f383ce197432c81f32766521436a41f383ce1bcc2ec85df03e649e411d81f905ce47041ba9367082949e693c81e70cba1964b6e823f2d6907ce0f3865d0bb219642ef96cb03e65a3c36a41f3ad9649e40f3865d0cb21b540f996cb0cba1964b5a5279a4f2079c395804129c219742ec86590bbe18e431d968f28e61b6404392eda1aa578293cc72d03ce35fca70872b03c617642ef94850da25a3c66e8cf10cda1bfcacd882f11924bb424686f3068a05b4b7b4d7f8c1e49e43958d7eadef01043308659053207cc07b8086adeb198432c829517e25bce8968b70895b12b421e520b8bb2177c020823b241607e2b78c5db0bba150c23156ef9c8e178c7314d7f8bb25bbc6bf45298a525b5ab77c5db2dcd457e37982e705da0a1c8e0915f06e95bb624686d2add7079cb6ec65d0cb21b5293cc60f03ce197432c96dd0da944b61eb92788bd3079c4d289a12a6a334c1c98bf129c619b41bf86610cb2232c41f832d16e2518414b90c9013213cc27c8ca9225a3262196c8c90ffa232c93386ff0cda0f5c0f48e570bd20cb408885152dd314b465c55358bb21774243953521915b76b6e85db2dce5b742ec8d7f8bb6304c6bf56e799ca184c67756e58b2610f2b6ec1e70cb2269403481e70c1e59f2b63c1b714b559f632e86590da6489407e90c8abc31bcc2ed85df06ee22b49db546fa8de38ba94ec5a90af9457e3308659052e0b9c20a488f8cc2196414b82e705da4702401c26b1b65199608480912371159632c873e892f00e41149246864f12448af42e18642395a0f3d6dd092e33ac0f383930b165b1a0f3c49719d60b840de96c7072a5b544d289a12dba176432c81e70e5215242bb85670ade5184b6b929d280a50920f3cceb092e0b840de96c70e3a176466e8bf10cca5b742ed92db0e4e11a42478485064e079c2b281bd19e22fc463283cd0602176466e8707133e268c2ed8ce507d23a4ca0d8e951d2e1ccc2d98e3701ce057439d9555119214c4af04565892e17642ed92db090a123cb3f8ceb05c206f4b638727072e33c466e8bf10e0e1994b6a8ce50cc21bcc5788a5b03920f6439d88cb23f215941e292f906d22ebc2a38cc70e2e200cb3e85351c56065472148039bfe1b0c70545658e4e59fc97c8564864f125c2ec85db25b6123cb3f8ceb05c206f4b63872719e233745f88707285a5b541bf959b1caa223c36188031c92159419392f918c90c9e18083cd064d0b865f8942d2daa176466e85db16e207a472c92db048a59fc24782fb05c23952b70d6e117e15b8e6ef85151ce55b860f48e58adbb125c67585d919ba334cb6a96dd159a1d741c994e319e22fc472c81bd2dbf07a45b856dd99a617642ed863d25b61c9cb3f848f2b6745340df449799d61bcc2ec85db2b6618f4a0e872d25ce12441bc849719a615042be858f2db71d7467844978bb6176424b863ca53b33746788cb9198e326437f929cadb308e48e0567f8bb2176c03f807d0c81597e2ed85dd2cfd56ce67585d92da21cacad98acd19de334ca2785950b2e518c65c8c992cbe3ab2ad9c5db2b655b5e244955aadab17642ed8cdd0c223392b69cbaf05ae2dc2ad9d5b30c3a18446c355b38bb2176cad956d18e56598aad9d5b31afd5b3e37982b9056e0dd2b66c10922212b363af8accad9717642ef82832d9308ec0fc5437a86e36cab63ccef0eb233c2a0dd41b22c122461808707049607a492a8891064d487671d8da91c46037c0aa921cad8b1cb42489240ad8712ec06856c1a89e339a973c5d90bb618f411c92e6ad7f124432052e7a5ce1902b5ec5d90bb601f427b8640ad77176c2ee84bb0176112c2338dcaad734c8cb5bc48d0a19350e6a18ccea7974f2c669514fa796453c66755b98d5656e26f7c2491bdd5ad636c96b3891e5a4260cca5b1972045c5f84c1399ca184c66e4c0d983230343098c12ad5f196c32f86d4acc733c4675875919dd35be3a696629ad75acc6b78d6b2d5e35b26b7cd6f199d5aceb588ccf0eae339ab58c7551ad95abe3af8d8c9adf35bc6c74d438652350ab56c7552d55594e9e59653199d4f2e9e58ced0ea233ba9e5d14f27955aae1948cacad5303e4ae45209891a4822b53c329199d582e666874f19a10efeb0583bead4b1d3c4c956a38e9a265ab50c755065226dab4fc6850c4e17c2b4ec33d07395a6e93b88951179478e31c863b010d22063548053009a478a2dec8810b795a6635695faac9718a430443a18cea0e82adcc67f05ce219c36c80b52c9524a60208928861f0c3c37a51c3ab721a1431391c292fb0acc8ad497b92f625f40435545815a02cc33f9500a6af04249ab532180a65512566c75719dd2ae6566840308022ae2566cb97080a2b3229bc3cf013a14dc99055a3a3de568c1565183845a460a990c3cf26410aa634e82a8ad2f0fdcaff5695a69a032ab49c751199d443e420910eac831204231528586021c0cae551af8e261d1a376c13706bd1bae38b91ae8dcf4a1446c46e18e221d1a1adc71906b5192e37586e10dce1bb432544a7849a5902250c4a70c9a1282b48c5db0bb2190a887c5d50e6e092c887528181f64532154c3f3252a081494082a89a930c049c283cd0e063522b47c23f03f10976189825d07895a36a8080aaad1757440984f299e5205f485256899f2242ac0cd9032a35f1a6c8d756878e12) (q (ReplayFast.packedGroup 6 0x85c20386d1059a03c4403946b0191201e0b2950f2aad03260f984a90c720914330865d080e17a4368905b0bb6079c2ef8217059a03c48bb86f319f6043c2d880c9134246e22f4c4a903e61c9c0df93a726cd12a60f987270bb6079c2ec92db2cfe1d9cad9440799a6101c0f987270bb6079c2ef8245042e1764254839d0bd22ebc40381bf065a123c15092db0da2313671985b91cf530ee632895987e630da2f4c24503ce07cc393840709520e742f48ea30b72201c71c45e983ce105a254c5d90bba020c0b7816b037e14b4254843c880f334c0f985e907361c9c2ed81e70bbe091410b860f0bb219645d78807037e0cb424792db0da2101c626895b12b2310404388a709fe30ecaae8c38900f19742ec86590bb6201c96d90c925021b62864c5d90bb64b6c0f9839b0cb25aa407c81bd134a4eea403c07f22991eb612285d90bb64b6c91393668bd307cc39385db03ce177c1228217073a05bc669832d0a02101c5d7450183ce30da203c5db09450cb673485b91c6107ce2ed85d9048a079c32180830745079e0f3865d0cb20cb44d289a103e61b54b3e872a83e707cc0de8b71134226942ec8cdd0bbe0cb40f3904f03f2197432c8639250e1b642038393072e43243938bf10a0203dc07d81e919a646fc2dc8e56880f197432c81e703e60cb494386d90c7251c40de8b71133e268c4d089a50bb233742ef904f03f21c741a6872d080e17a40b3880717e2478c0f480d509fe39447258e2f193210a4b6e91ac880f079c32c832d0cba4a1c39687ad19a61bcc1bb93b715e25b642038c6514b60734a2652ed90b259449ec528783ce0cb431c860f0bb233740f981bd16e219c44d089a50bbe413c0fc86590e7e0f1cb308bf1250e478c86492ecacc31bcc1c9937f068e351caf0565581ea54d6a869150a9f71244a0d4897912e520e0c39482a8c30914b59541b84865a429fec6590cba1b4a9b8c5d90bbe5b226bfce551b3a126c728432d865a5bacb7d832d03ce197432c86d903e606f42ec85df19de337419696eb2d1e2dc40f3865d0de61964b59824504720de42f48bf103d2392c3918e570f5a436452d8af119a606dc71745e983e61bcc1a3838f8b1e5302196c1e70cba196419693fd065a176c2ec8cdd2dce07cc0de8b71134226940f3865d0de619641c7873f0da65b2c2e5848d1cb2481ca6281e9068e2fc21c7c32d0bb6176466e96e71d7233bc0f981bd16e226844d281e70cba196439f86d3289e5b2c120930f1cb207a45f88391010e1404243966b2dd10cb62ec81f30bb6090c32196b3010612442c58cd3231206fa0f9c1e70cba176432c85db1afe07cc1c7824519ba33c433686ff065a0f1c2f486432d665c04987807f092214b465c9661193212e4b8386d88bd30cb41e38cf10bb2337433689a1134a0e3c0f98d7f03ce197432c8393072e478c3938bf1250e1b6428194610bd24d3c5b8528785aa0bbc1758b71175e07a442c8249250d0cb64d08cf1134a176466e838f03e6079c9b894e307260e5c8f18bf1065a0bbcb79432d83e64dc41c98bf1071e1c9c4d089a503ce538c67885d919ba0dfc32e86610cb21b6414a953516e20cb49a75371a79653ec2ec85db071e07cc12286430922121467796550bb633942258eb10a9a4dc21c7d41b03e635fc2ec8cdd16e20e3ca1696e0871f26940f9838f03cd506e0f981e7134a0e3c0f98a5b1afe5c2c6f9941b1c8a05ec716438f87260e3c1c896f98cba1964b7c86d2ae1707ccb858d7f067a50b472c85d919ba2fc40f48b711c5a2bc4a0d8d651c8a06547094c0599e23014632570b9afe3a64b3bccf10cc21bcc1e19676ae133a5474984bd1b895c062ec85db048a5c029fcd3f908795c1e14395c925f20faab82cda51d22126c74a57018916190ab7cc9a10a024f2ab7ac66d2cc14bde0c38e44a51f03c436c51bf9b3638cc1358e2ea2bf07e419d82988ba70a8c71841f395e207cc9db86f306ee296cb7c8d7f2dea319420a8175058609966fa8db9033638520f9ca5b03e61bccb80834719e25be48af92f729822bc4acf928f1c5e38cc70a87330bb2337437f866d078e174c0ba8c6507ba4be42c685a916e22ebc64c8ca904ca46fc39d528f83e61bccb8083472982296c0db928eae07385c70d826b1b315c060f996f922be4bdc6bf86610cb22fc41f483ef052e2bc4b7a8d65284e109c52d81b719a605ec0cb8db50b1203aab7ac6f30bb6177c1bb93b7080e085411c8e451c26065471652f78de617641a18cdd2dea33c28afc1f32bc2457c97b562b9c5e38d418e8e36a5ef1bcc1a18d6529b62fc28afd5e12df207cc6bf81e7078e58ac14382ed22be0f746b292f717e1225e44b8dd8a5ef509ca2486d114b62bc42ec8659036e33746788cd30cda1bfc97b88cb24ce179421184b91932598465c852d24ca1244b48515f83ce58ac0f9915eac570facaf081f329c2079c37992f907de58ac1a356ff846a4702b15d59f0212197432c96ff01ea56f417884b12c555bfe87391110b524762b7cd6f92bc25bf60b195b6adf701fc03e9690adf353840f3865d0de6196436c80fb2df252341bc56f98cb2197436a86d9091e17642ed96f9047205c43968642adf319742ec86590bb61b6436a848f01f608e49dd8642adef39b4725826b1b455b76114822d1c915ad6211852ca6cf197432c86d8a4f3) (ReplayFast.packedGroup 6 0x1d8e06481e70de61fc4702876326ae0d123b1c76317e1237e37985d90bbe5a0c1a18345177e5b323f8c763019239fc0f386f30bb2176c2ef83531cbe085c8a5823906863a643958c0c8ec7032473f81e70bb6177c1c087631cbe085c10d82c3228e452c04082391b8a39bca6d8e9925ca381470f808f03425b543f84763819239fc18c81e70bb2177c1a98e050ec60504040816103f652f23b1c319019239fc2ec85db0bbe177408494bd290a07ec74c80850bf6237c74946318bd2032439544a39bf6384c2fd8e0888fb512c71841cf8bb6177c0f3829f0436128c20b8e60819303240f3865d0bb217740e789b30c621d8c9b9966327ea26fc23e808308791d8eb6b87632ab5469e041808507453646041808507393636b698cea936726cc318c1cf28e2073c0f380c90106021424486309a2f353475749119a2e38f223ec65d0cb21ca4488447b9b1a11f423d8eb49b1b471c75c4d7b88e211bc75c4d638bb21774a2a4d4d9d6e17ec7334d179c6217ec72249b381924f2c43589b30e5131d623b847d1d5531060b5969c93af176c2ef940c921f176c2ee88df88c616a423041cf921e237c0e780c903ce19742ec86590bb6177c36986d50ece090407e96cb042e31040b989d72dde33942fd89df13424c82620c1e701921ca42f44c1388c23a9a4efcea70bc6394a4ecce570a2a376a4e2cda91b6214546ca490f921e237c06485d90bb61ca46098cee921f073c064865d0cb25bb448749bf82e6197432c856f122356ec36a490f82e6073c06481e70cba19642ef85dd0da61b5439f824101fa56eca87950d00d2269401948df81923ab40e781e70cba196436986d501fa1d9c120895b137e06f439f86dd067a237c6f98e45121e1ca475c852d0a2a31d4620921f1aa1243e12080c902e659546d981871222243c90349bf839e26fc4d9c9a5136526fe0648659039e197436a824103ce1b4c3b38ead0bb617743948eb927960e8c93a816b02ca11846f9852d1c2651ac75985150a6a34fa4d9c0c90cb2197436a824103ce1b4c3b380fd02e6481c03496f892b7432c1cf48dfa29a4cbc2e88728839f03242ec85df039e08f40fc81bd2cc621ac2df872890d733acb6d8cd290070904ab7477fa8f237621aac33d14ed073e4018355048203240f385d90cb2176c0e78cdd19ca33ac67786110e52432c7568e9902e60cf44418df31b6621ac2b7877f197212e42168c9890d7176c67285d919ba18448c492f714b5200e06481e70bb2176c66e8ce519d6184472c94251cfa1d9c3bf8cd30eba33c40de8b71286a200a3bfc1e7039e33bc2e287288ec351bc72245e9839e33ba1aac3c704071bcc32c873f0cc2080a064c6610de619642f4873f0192080e1e181f398ca59d467840c9848a07cc39380c906aa505cb3f941d23c217642ed92db091e4bcc2f482030ec23a5c74985132982151c7028535198d1d8632c873f2cee32e42c98e950cba33ac64c970509b603ac26a8ca889c30f6c5b8420383e617a412281e706aa50741ce83190bb2176c96d848f08d2505cb3f91e101921c9c2ef82170de6455c93281f91972098c2ec85df10d61d843658bbf0cb212e4a5781e70bb2176c61b8cdd19ca268c6758c99085a3aa47558e631bce36a427082030efd1d863b08cea90d73a5c74885151bc51d8636187608eff05640c694b08bd309140f38355283a0e7418c85d90bb64b6c2478469282e59fc8f080c903e61c9c2ef82170c1e19641e3833d067649942f482fb1106098c0de84b91972256c435877f11be35fc68e495b9af6363468b88e18e0a5bd23bfc5d910d6237c6c08d1d085a3aac3bf8ea891bf1c04b398cdc8eff52bc2ec8d811a3a13842168e631bce05643d345e986aa505cb3f8245283a47840f980c903ce0e7419e92650bb2176c96d848f0e4e17a43b086c30d9632e23b0ceb51d52358c6f646cbadc639ea2f4c35519d514ce09892d30b26521a1aac0c90b6607cc393871d0bb6079c2ef8245042e183c35c85e9080e0d540f3865d0bb2176c027804d00a623844ad89d913be13542a389b3138a112c6c88eaf1cca372c7588e0908f2080c06e85332afe469c46f86ff0ec10d562f4840703e618e406487270bb6079c2ef8245042e19741aa8e690d9605ac8bb920b2d3a51cc07a8e471cbe59c46cf46cb8bb217746ee92812a56358c7314355a35a4a1c2ec85df0bd22ebc173968f251e176c0f38245042e197433082d30d9607cc25486390192183c1bf9281197230dc66e89a116e20d641aa870523c60e6c86a8bf11bf23754191877e8d9701242f4840703e618e406485b30e4e1c742ec85dd1bca393c7518e9f006e056410f84790d9638e494080e72a56019c6a694888d9707cc3938ea30bd218e406482450d96489c9328d4d137d4a3e4d081f301924a1c2f48baf0572177c17385db03ce091410b84a923c60e6c86a84130de64acc33086f307860fbc2cb95bca50f17a40f98639048a45dc1758baea35b079c8d652818bb21774b7292648947128c61b51ada192081461b50c98bb633926b1c515197117a6064865d0cb2358a254c65d0cc21964175928f059903260648cd2880f17642ed84a88193101c0f987270bb6079c2ef8245042e197433085d901920b2c16980ef229a06fc254c48f293103260f984a90c721c9c2f482450cc219742ed81e70bbe))) (q (ReplayFast.packedGroup 6 0x185607c816f1d521bcc2ec85db07260d24a82863d238e4dc449484910d720b9c7538eab0b6a13ac25d84bd23b237221c3cea9048221c43e486f30b9a38ec0b780f9073a455cacc95bb12520e1c38e87271d4e3aac2da855b0a5e14d40a38e06870f177c2ec823d03f219742ed8469070e3ab420392db28e63aa4494928e8b9b06c4a3f81c6870f31d4a5a847101fa4c84753400181f200041a9948d1c0d00068d680f904020e1c00081c91ca20dfc379817102d2058c3978de7068e4edc1908bd28003090c000808300ea01b4913969080030dfc2e6837f0c2a0e1c72881d7296e03e4000829f044617642ed8079091e12142488ea91d4e3aac39685b50c7a1ae44098da90eee037440ad4cd1b911dde02487772aaa49843f0881490270124409880f0fb2555493088158896082a2e6c2432d2217343964615848617642ed85dd08d25a44920872d0da205c4754846d1d4e54a42b39188870f03e4111837f040201242ec85df008208ec5df93b324e636a418c8169006a0e2440a83870c2a203c8c9846924ea021c9db8952901f038c06b8ea91b92013489c4615806a088c1bf80491d5a1cac2fd89571d4e021c234848123ba038c754438781f20dfc2ed83870e56234c4c891e2870f176c6704001870e000471d81692b6d000697392f7235a185411180490bb2177c1c5880f102a1f64103800103ae477472880df177e36a297bc14b02b6057c71d85cd1d554b5e0248e51296e075c96b52e7870e0d341a993571c0d18561c3837f040217642ed91ad24ea381c9db835325ce3ab43958c4b0c2a313a973c37f08d217642ed941b24821cb43688ea908da5174753527588d200fc0278161250e3ab4a0d913925ce1cb21c3c37f0bb2176c939838706a6381c93a8469250e3ab4a0d92410e5a1b44973d6f125cb3aa4947c46d1d4d49d61bf9273070e0d3c74d92751c764a3c6f38e510642055ca5782230092477440a929da35a0e32947c0d901be37246d482b901220354065528788d231d42389281ade23a9a93ac37f24e60e1c1a996fd1c0d49ce37996cb068a4eca1c3cde702ae088c72881d70642081c3ec880f070d46b68d6871d283612443918eaaa38f11a4a0d94b892af176c038805329c2255ca0d8ea70bf63ab28dec091281146b63908eaca2fb024405551478bb2176c31e941b0d720b7c7394e7fad964dc474882630316027a6bcd2b51d4d253e2ed85df053e0a9c10d8e6291173a3472c831d1d31216606c80e51b811fc64c48859125d18c666c8755199114066b78d791af90ef611c96b284074b9c39541e78c26184467341cfa35a06540cb8db6819318c40f38203039e0fc43f88baf019218c4280865d0cc21bcc1658af107ea31941de9273129d1fc628087f1039d032628081cf01921fc61ff8af081932ebc31881cf07e2079c32e86610bb603248a582cb0fe24dc2064c631039e0fc40f3865d0cc2032444591470595222e31887f185ce253a064c63103ce0324101c9b30f7639fa064c0c90de60d0c31881cf07e2197433082cb04060b4a318c501039e0fc406481e70cba198437985d90bbe06f43f88c6507e618c4b4189a50bd22ebc39589b32d1e0b2c1698347183203bc25446318bbe06f42ec81fd0c62073a3f8c5df037a17640e783f122fa07f4318c5010192079c2f487f10e56183c7258e59069e26cc72344a98e561cb40b691e284073e141f541cf83ce30dc0f385e9039e2ebc318888b040626944a7865905ce079c3dd84a901921cac39696cb0de64eec0b68ea5868e0fba704c659280a12e4a8680aa929f0324b3188d38bb2176cb62872a8f77176c2ef8235042d11f623e8e348c63382431881e724ea104c752463183ce382437980c90c62253c330865d20b6222c1018bf115e20f7452d8b710f76234c73f865d0cc21bcc2ec85df13665a3cb3f941d059a0d1c0e493d726ae471cb8147bb94b646f42ec8cdd0dfe3824330865d15e2079c93a8cd3039a06dc72289b3059a02d43dd48d383ce17a4064865d0cb239fc39686d90c76234a93ac88b0c1e39fa4a7d683129d471e8df819502fa365a8dec88b19e146b66fb81a11b75451e4d98e7ea193149c2be4e7f8192197432c872b0daa598a318c1e70cc219747048e7f059a26cc3184e7f8bb2337418c888b0406382486483ef058602d438391471cfe1eee0e6888b04060f1c0648af119e2296c669866d036e1cec71a8e3111860d4c3dd81ac9cff0c640f38e7f19d5451e18c888b04060fbc35c80c90cc2176432c85db2da25214a0e863d052e1cb407593b9092216242c6929ca1930c6444582030cc21bcc1e283e89d4b197433082cb13663a9273fc65d0cb21b546d7948513664612738c3030496572a730c567028d38260e78bae9117080c0f381bd11160f7c7308e09082236341798e709c133824730820311160f7c0de83c7019217642ed8ce519ba2dc46328ceb0e32092c18183ab103e47e48de82011cfe079c32e8661246539fe60c872a9cc3222c0de81cf0192079c37985d90bbe382439592e90e5a18ecb4789b3068e05b49e0950f09522eba704c1e70bd13066b3f95b4981b05c42e6488b837a176410183c70192079c5f882ff19ba17a45b887070ce21cac307888b0b1e30624dfc1871b3926ce2ed85df0ec708e410b4203839e432410187631d1d1fc65f896df19b9) (q (ReplayFast.packedGroup 6 0x1e9410389d7046e0dac1b382b5069a47047038e9b1a2a018c167819d243638ea103c111006e398c0248207041a381c0a68387101e1dd42238ea901c620946d44447888e0a7c731820d1c0e05341c380370092203c3ba80d50206081c32c864f0b8a36a407080df01ae39cc71d8dc9048205bcb54804d2b760be40de93a88c9f0a7c06a87a510661234240848f1d563a9c756864f0a6a17ec05b84532d863722223ce63041a381c0a68387006e0124407877501aa081c08884471b52209440a8ea8904b1bcc2ec85df01d203740738e731b9238ec1208bbf22fa05bc8ab4815888e36a4106880f1c0e398c3ed88330b8a1234240848f1d563a9c7568535170217ec00984508b8b398c1068e07029a0e1c01b80490f4a203c3ba81030de6176c2e28eab28d64ad4753864f125239cc07288708b8b398c1068e07029a0e1c01b80490f4a203c3ba889d0de6176c0b988071d5a205429792b51d4e17142fd85830e3a188435c9434902b05cc45789291ce6039493d8e3a901f176c2ee846908921fcc4038ead08e2517c7534807848a1c9cb5947f388d21bcc2ed88071d55111e731820d1c0e05341c38049006e1bcc2ed87f3088e020c0b9816f1d5638ec06f87750892201e237946b1af11fce3c7807f01aa1dd422480f101f6372471d819b271111262ec85db129e3aa2223ce63041a381c0a683870206012401b87f31ce6201c6e480e10eea11a43d286f30bb6218c09d852f256a3a9c2368449088e3aa42678b08900f03843c7886327111fce1068e070f1e1fcc6e480d7109e4e223f9c2070fe60e8c74d47f39cc6083470387a506b213a668a81a31c450e8e12082b9073a2d24ae2840e841b081c3c7816509d23a6c1d187f31ce6203c1068da9102a372415c80cb004e0502106c78f09d23a6c1d187f31ce6201c2348079101e09040b282072b76013c73180490fb6044401b86f30bb2177c5df8e5122ae075c10f88830412478c75685fb1d4e120c2408eab1d5205641068774902b1e3c2748e9b07461fcc739880708d2059410395bb1cc6012401b80d7028e15ac75581591049201e4078241100d203e2ed85dd00fe03bc07e80f51b923aa46d493c5097612f460947f382ca081c7318049006e197433085db0bba0b541108815059a05040138e610fe601fc06380ed01e2118471d8ea91d4e0554a2347f3840e0594330865d05aa20541668141004e39847318221074601243f9803722a638ec0aa880f0ee9454e0b282070cc2197416a8815059a050401395509cc3035407480cd099e3aa240ace6101aa038406d88151b51398673182210746059410380490fe600dc8a991ad101e1dd40aa81591c763aac73081d0901f17642ed8469250e203c75651ad9cc6012401b85d90bb646b43ba8469250e541475651ad82ca05540e48e3aa2a7398c11083a302ca081c3f9803722a63ab4943861502b23aac2a08146a2a759fc35c82de874705941038e63009200dc2ec85db053e0e8c7398221054637240a08027019601fc06a80ed01e238ec75481550eea253e23c94b91d561c9ca8244e982ca081c73183f109d2253c1508dc91ce603bc5e980c904820a7c1f895c9073a4c5cb374bd38cba1d2a274ce630fe60e8c739822109d23aa44abc0e90d860b7a274ce63074639cc110865d0cc20fc41658165040e1fcc2ec85db29fe13a46e48ead01b6123c407d49305bd13a694387db106617749ef8ea70bf62e0400984510a5e051a1d1c24102ca081c7318049113a00dc1d184e91d5208344078eab02b211e4412c3870ee9203e754871d28ba1c9c7538ead297217ec11286bd0c4113a60b282410746101c3b380fd0e52543c2a08144841b039c0718e3b22a636a2103ce6309d20da474d834d0fb61bcc2ec85db040e01840aa81591c763aacac494f31d4e009c1068ead0e4e1244a82420daa7617ec6e4820d01da2092103c3691d360d343ed80370bb2177c4ab8387101e3ab49438615040e075c728942d047a07e419d93171d2246b46e480db01ae2f4a8d6c5db0bba388c1d48c5d0bf63a9c268854508cd081e99d820b040e37242fd829f01a21344753480f92ae0da474d8165009e0d3402487db048a46b472881d72676081c6e4829f0542032c7398017012254346d48469101e1dd28d6c2450bb2177c02094e3010e5acc2348ea90eea038c0748bd39b522efc73943878bb2177c02e821f044208947288e731d5a5b2c5df8407070e36a24abc165009e17642ed807f12ae087c11082251ca239cc756920b25b5255e06a807f06d23a6c1a680490fb617642ed8775250e3ab4a8294e30e4e394475581d708f24cec75480f11b9113a61a68e6300921f6c3d280370de6176c703814d0206345409e852f125239cc110806310c601fc06a8957256a1dd46e48ea7054611242744063829a040c09e852f0de6176c0418173256a3aac0318ea692af1bcc2ed807f01aa03c495a92e50ee9218e4318e3b12570654711486383a2171c2e48eab1d5211e44314929909e37240778e23032a21c68b08e3a909f066c409ce3b0eef05bcadb42b58482176c2ef8217056a47041b582b7069a3a6c7038dc9034e345230ac049044a1dd22e6c049008e398c1b58e06870f0444748818d070e090442787c90132196439f85cd1c7605bc07c8615285a479ca648e5105f609bc191892b2775) (ReplayFast.packedGroup 6 0x3942000c0231d52018c74081570002381c081811f1b520ad408c879d000e1f54074820d1ce6398caf087ba856b018c74085d90bbe0c64190831f1ca23a4414681fc823f00047038103008e008c75480631d02055c08880370bb2177c071800702320c641908e5124e652140fe8e731d5a52e413186c12441001e08180471d52018c7408157006e176c2ee87970f3a1e8c8ee8469297211b475384630a5e04f41a683531366398a000c0231d520004003879d023e018c7408157006e17642ef82dd1ce60ad47288e23020a046418c831f231a52140fe8e911cc63ab4131828d0c2a36a49158206856b001c3ce8063056a3a0216ec0631d0204449398e51056b09e4711400180c63a040ab80d501d2037407180e71ce637246d48e3b0002024473182b70195001e0118ea90faa001c07480dd041a39cc6e48e6303e308d415b91c0800f00dc0118ea9023e018c740815723ba0124731800700c63a042ec81f1231a394419088ea83e3044437985db06320d1c5d3834d2295047e234847908da4a04755402380c63a040ab8111006e1bcc2ed811f1c4604140118319068e046493987970f3a1e7c739878d0fee205c0f88dc9008a036c8ee8469174e0e341a6871d2296398c5de82a31c0e451c9438eac83e303c4711810500c63a04011831902221bcc1a3811f0bb62e9c1a6914b1cc60d4c70381f1291a38ea0f8ce23020a018c74080230632047c5d381110de60d1c2ed834d2296398c1a98e070092055c08c879f102e0e3438e87990f9249cc739879d006e03940e391dd0b6611a42aa8eab02ce058e2a085828047388c08280631d02047c0ab80370bba008c08c879d0f321fdc3e481631c7607c473980e5174e07041a68195032e381c6e484cf27be53fc07880cd1d4e0a7c013804b05be050492191dd0d7250746bd41f180c6388c0828e8102ae008c08c879f102e047c94e416380c63a040ab80fb03e2000473187bb2bc2058c94b41f1856a3944711810500c63a040ab802302321e743c38e7303e236a4135820683e307c414ec4b1170507c615a8e511c4604140318e8102ae008c08c879f102e1e743ea811f0bb6098c0f88bf31cc6288416e8ead077a0a744d942dd80c63a040ab861307190ad6711810500c63a040ab802302321e7c40b811f290a3ab4390838c840f0234070809e8047388c0318e81023e055c08880370de617642ed85df0bba0c8418f8e511d22010493981fb290a008c0fe918d051a39cc0428ead04c6398c6d480e10092531c3c2877908b24a1c753947d2565070e2e481cc823f17642ed821d046208b47568e730da2123c32040c3859a103a05fc20511cd018e05f80632456388c0618da90302070c739811f080e081c756411f80c6388c0618da90302041405f87990232047c0ac814d0a263aaca6b8e06840f018c9158e23018636a40c081c3040e39ca0e1c0e10386531a103c2071c760c6430780bf02de479c0b787290ba24622103ce23018636a40c08105017e018c3cc922b02aa50f415a811904c6070c74883191ce6090407e8407040d030e7118105070e02fc031879905ba38eca4d815502320c64a168e51088e030c113822b1ce6101c7564447817e111c4038ead250e203a223c0f7007a3aac63a87f308de3ab40b28ea7048a45721c3c0490b9a275c73142dd817e03dc2e7914c856b041403187990306046418c8323285a3942061c0bf01ee388c08280630f3238eca4d815502320c64a168e5106463a440618e730482101c143820785e2256c97c83e4818738ec0aa8e23006e03943bc879101863724ab982a3054a398c74d836713ad030ea3a80bf80c61f4401b80c31cc6012410680bf1ce60884a9f8e3b02aa0ad414f82a31b92533ca9f80c31cc602fc73982210092081c01b8da90386487215acea90d86081c96441c38bb2177c131826b275e394205fc813056a372416e8da90116018c3e880c31cc6083402482071d5248ac01b81551cfe061c728954d043e1de43e58791070e02fc26c81c2870f065c71142dd856a372412080630fa2030c731820d0092081c01b85d90bbe2efc07a8e51043e0b7414382f11c460a7c04791611c7605540cb87790f2202f216ec5df0bb22efc72882b50482030c73180630fa21e64088865d0cc21bcc7488349064653541318e23020a060c08c8155029a38ec70396a911420b4a15ac0630fa2030c731820d0f32013415a8e510eee38ec0aa82dd007a02448dc810122fa3a44191818902310b7601b80c31cc6018c3e8820d056a394410f820700921ddc71d81550ef21f2c6d4818705ba098c90e42dd9ca2087c077824105e22d2417d829f1d364b5c87180c90806460215ac24100c648ac2ec85df285a07e45df833b04c636a4748818d298e388a106cea90bb2177c07480dd01c639cc6e48da922fa2efc8de8e911ca2098ca6a40c3840e3aa411b91c1018603a406e8e73056e3722103c4690891030e06189d706d6381c0a6823723820a7c2e680370ef247743fa87a9056a255c73940c3846e470414f89d706ce3a6c1b58e070bb2177c10387ab0f521fe43c9820d1ce60adc6e481a72712030c6d484bb097a2efc7538e512cbe0b3e1158eac841b08dc8e0829f13ae17642ed85df044e08bc7288ead29c607e431e82630d720b72103c9d706ce3a6c1b58e07069a13a2031c65d0cc2)))) (q (q (ReplayFast.packedGroup 6 0x190a27dc5d90bb613ec2e8863d25b61cb21c3c5d90bba122c21e84b51b5905e62458043053e5b641c38e67054605e473b4387853e5b6424581c50a420e1c01a8d9f05463682290c5d90bb614821c3c52901f60a7cb6c85dd0bb2122c21e80451cb6181472e822d0b9a0e1c734460581f619742ec85db02de4b6c6d781d08a5303ec3cd85d90bba122c21e8045054614a427d86d10c0a453473646058446173486c8e7a8b9b11bc41345298bba1764a9585130916176c320863d25b6490411f8e6d1c92541c6ef85290e5915666b18e3e8a431b4492044eb86d6275a274c109088a02d426b865d09aa2922273c5110a41047e30886d314dd0426000953f021207142ec85dd28c634f408f80228213385402280b50cba17642ee8d9b006a225c06b81850a5238dc7218d63089214ac1aa90bf1c7e135471e84412a5638d439784bd092a39140af8725021112b603681ca8893010c37985d90bb6014c5fe940f222214ac2a2810e871314d498943878ba243621b9c72d059f19742ec86590bb618f4a0d86d8838b17642ee8487095905e6121941b244e01b4adb411f8bb2177424593f92a5504262ec85db1a6234b4308861709cd008e7228e431c7e197432c80228003047c00085c31c7500060008e2280471ca4369871f03890006011811f0b6600046f385c10b7e3aa4755847901ce05e41b98e81070e05aca548e51296e0b3c703810929823594289833d0aae3a44297817f028a491c1b58776859f00046f394a9296e39440bc811f0b660b3c74883550a2615742ab871f09d23ab2167c11f0b6605fc91a91df09d20b3a1b9ceab1d5211e408f85b30002379c32e865906fe1c8c396855b0aba144ca608e0709d23ab436981c58d7a339a0bcc11f0b6600046f3803f10e61f2c0e3817d038a36a449581971c0e37240278664804700040118de682ef013c029854682c301349b2411f823e00046f381611c7605a471184490cba072c8e8959f01f603b44878e071d5213546e481771d4d047e0008de702c238ec0b48e23089216a40e591d101e603ec076890f023e3aa46e48ea71c0e05de25e81a113d90586711844902f21c740008de70bb205dc755815d09d6381c0b0810929823594289858f0b1a0c642e6852f0a8a18140a08ea703320d341c9846f1d363a042ac837310ee398c40b8223071117360008de709d6381c6b281770b9a05e2302c5a913e227cc4f6814113ee27ac2db9603264e1bfc249860f27d51736084816126fe0512275c1771d560574711844912561734275890f1d4e14d453e87b10b6e02240468ea9297636a22e6c52f0b9a1ec40478dc889d705e4912892b02ee3aac2248ea90b6e27c20bbce23089200046f3816d1a8e149c703814f125605dc6e485cd0afa123427545cd8a5e16a43d893b9011a36a2275c44902f219742ec86590bb612447569469286250e20bbc0011bce4f040808d471c0e5174753852702da388c224808f02ee1ec43d9852f0f2615f4a7e848d1d51112627581790002379c71184492782111c71d817f1d22540c39644499c4613ac0008de7004e52ec6d4817d0891171614b83ee89d71e7475480011bce388c0bf817d1d2236a4a3484eb1d5651746a3852727825064753947b1c0e0d54013834108da053c4958e81015652dc73996dd24a513ae0bc80011bce152423c872d0e520cf42758d651c0d13ae0ae892b020e13a40039257285d13a62ed85dd0a5e14d4a948ea682f31e7c71d8179199e00046f394690b72193a15ac4b10b3505e615a8ea70002379c0bc84e9298a149c9e0807f0af6009c9c844e9856a3a9c0bc80011bce388c3cf8e3b0f2e032427584cf0b624ee42a38da9298205f42c784e889d73aac3cf8e3b1d5216dcb35879701923c9c8a742b58f3e38ec32e8659121e517424284811d563ab475485b70da617320bcc79f1c76372406c8797019200046f382b5097616a4acf8e070336053c0bc8e2285bb12342c14179820e023c95e86050f1e21743d78178856b1e5c0648755056a3aa43cb85b1088a00046f382dd0c2a151a16ec52f0f3e38ec06c85411d560574237800710e6388c3e5819703890ad63cb85b10a5e1e7c71d80d908da12f415a86b90b8a2c1453484eb033606cc4288e0710e60b740038eaa8b8b00046f385b71d56351c70393631c450ad63cf8e3b0f2e17642ed85c50c7a3ab425982b50b991e7e0008de70cba176432c85db02d2072c8e8933901f203ec076890f0c8639cc7548dc909aa3a9c75686d70d8212f466f81e71a551e5e3cb879d839a38ea3cbc5ab0bb617742d684671d4e00046f3959f1c0e24ac3cb85ab0002379cacf8e07125616b43cf879d163e27bc3ad82b5164d1e7e2ed89f5165a1d6c15a8b3e8f3b176c2ee84671d4e1e5c0008de72b3e381c2ec853508963aac583816d0b06184c2488eac8f2f2cf4592844b16191e1e1aa873e8eef087c731464f9d56185624694c48b9b17642ed91708b8b5ac40644555821246e2274c7550e9a2a2a231d5e522a1112671d844782d24f22203c52706a90b7e430960a85bb00046a38de6856b06f40d882b51b520a74a3f42b582fa388a106c5db0bba590208fc169007e013c084911101da072a031c16901e6074a011c14f02ba381c6a38eaa800f155cb35855a8003001c000953f2935001e0318e81022208b41148e7324e6) (q (ReplayFast.packedGroup 6 0x11246d6412182ba155c3cf88791b5a37b401a81871206019a04fc02302ba00046b185d90bb6177475b94a501ce027c8c7847f17fa503c25d843d0a5e144c24a879e813f008c0008d631d6e039ca52815d08f617642ee8eb30096027c6d98035023e1dd4033922b10aa0484aad844100fe1254050954d09ca0224a988dd28243008c0ae80011ac6529404f8db31d6e039c23d8eb3009600d43ba87990116144c295877b1be614bc2ac87d302ca04040a1409f9d66012c01180011ac63adc073815d08f617642ee8d3d096a37cc22080370a2605e2045c0011ac611ec01185d90bba1ddc04f808b02423adc6d980e71a7a12d46f98441087a00dc289847f1d66012c0bcc7750f321f0471641218002027c04580230eee358c23d85d90bba0484289852b02f23a146d18de101ce12d401b843d08fe3a0c02587750f321f0470e41798002358c090852b0a8a027c045872f00461ddc23d842f000214ac2898d630046181475a8df101ce05e43ba94e50f321f02302c0010a56144c6b1802303621c9430285b7293a36b425a80eb28da539430b8105820a5342302c0010a56144c6b1802302f2333c07386170b2603ac6d645458e5e19742ec86590bb600dc3028df124e61c9436b87d4885f000404f808b0e5e358c32e85d90cb2176c022842f0e4a27544ee86d303cd10be6d88dd1096a03aa0bcc0230eea019c3cc8879085e37c43e08e2a8243000404f808b0e5e008c3bb8d6308f617642ee8441281e125425a8dab1b6236b46d1804b0e4a16dc07381212982365401b8544824336ac0258db10a8e365c29a89c12aa9027e33086f30bb219642ed85df043a04841178231045608947368e4b1cba07e4b659273013e45b2090c21d0bb6177c746822d044608a473e8e6b1cb2085c93995e1013f14aca60408b8116008c06f87770002358c23d809f023e0484289852b023637ca090c02301be00d400085d9281e0484759411fa6d6008a04fc023023e027c0be8e1c813f00046b1811f0116008c06f80350e5e1ddc23d809f1d0604860259246823f022c01180df006a1cbc3bb80011ac611ec2ec85dd0242047c6f8852b0882503c24a8eb108b238ac3c2817d0f65047e01180df006a00042ec85dd0e4a333c08f817d02f21fcc289852b242e012c6f447f39ac617642ee8441092a389c2a2804b28f653046f4454580ce0b8642a9524823f00046b1811e8243008c39780011ac6197432c81870da612ca04fc5d90bba11fca07843d0b262a12045c0230eee00046b1847b0bb2176ca5287f3293a022c7448231013e3ac45fe940f0a8a144c4088e10813f08c4011818701be00d400085d90bbe012c22c87750f0a1e6417085130fa60484a83800b0632395caa7809e85c300d43ba87990bb2177c2ee955b0882021424a80a12316002c131811903f20b82045c0230002358ca5287f3293a1ddc23d85b71d0a08c40454449804600042ec85db17fa503c2a285131022382a045c023030e00046b180df0132176ca72808b1d5e463c26884488117041404680350bb21774025845929a21e14289808b01411fce01180df006a1ddc0008d630bb217742958441281e1254a72808d02fa02843c287f308b23ac42db8eae8fe71e9411894dc8fab276c0f389d28f9713fcb3f47c9845e089c1168e5929523a323d9c0a1011a38aa3d8c65d0cc2176c2ef8237042a085c8b4836701fa4c323d7c5db0bbe52a49248e53042e14d41b58df88f573674a548da28f53477443a95408f4b08c41158e85295239523d1c52f0a6a567c7054555809e15523cfc47909ca483c2ab479d8bb2176cb4886410e3a1ae445f479b832e53f216dc1c72ad60b6a3cbc0e501be36823c9c15d029e38423c7c04b009239923bbc15d0ccb056c744464f843a4704924461781ce5362302c0370072376a2e8c32917f117367168eb71c26578c2acceb911263aca294c5d90bb6343c688861d1a1107562ed8c0703aa079c30e8c0e81171254220402381160004a9f8dbb1ac6008a27dc24522ed008e27d9463004513eea3185d90bba122c21e8495059e1c74a95851328e238fc026865d0cb2176c72181bf0e5a11e496d86b90db203bc9dd84b50296366c2ae80e3242113a62ec85dd09165b94a9543878d7a50920eac5db1822301a0e2c5b5199d05e623f96e5281d03e60b4929681170004045953f01f1047e9fe84b282130a8c9f740f98bb612ec8c78e3d097a1562045c1090002022c07c8e3d0bb2177423f843d281e176c5fe85451bee12d424a85131b365534295878503aa376207cc0011ac6000402185d90bb6177408f848b2a5603e4029918f17fa168c99c86430f5a438207cc65d016a13542ec85dd0002047c245952b0086176c47d81790c861eb48a28001091617642ed864111f6197432c91e101f21b620bcc0b50cba198412182391cea399416682a3141d047e05a865d02f21354759865d0bb219642ed811e82f3197432c85db231e11fc5fe85a30b5e5174a3886d30e5235aa045c109016a000432e85d90cb2176c22284e90ab2022c6b184d51d6e047e536811f14d503060a68d0a8117122c04580d701b60e1c0e285211b41022e2ec85dd091610f424a808b0f0a55340bc408b8182022c0bccd63070d03060bc85d90bba122c21e84952a56176c060878f245602841c380fb09f645340e88081228a) (ReplayFast.packedGroup 6 0x36cc08c8dab0bf6198437985db1b3206c46d283c318ba0ea409041b18046037c00180d91b2607c46cf8a89013e36cc08c8dab0bf600042ec85db2d9636742f18cd48243369c15c94fe8047000c07380d50cc21bcc2ec85df007a2efc090861722fa39540488e951c4e0f0c0d8855500460d246f68e9f06460ea40cc8abe8363039c0908e0b0006185c0f88e6722fa3a5406a86610de6389c1e1817f02f23a7c1be8359075228a20bcc091004504e602e80d506b22df2090c5df000617645df80d90002176c04f94751ba636f42f181030242374409c88ad1b8e05e42758db90e5e370c0cc8725166905e66e38dd11b9617646db85470a6a0674590413981b251d40908dd10206372c0008003013e374c2ef85d9177e36f42f185db1b7e17ec09c87291ae504e604f871f1ba5048606c94750206372c0008003013e374c2ef85d9177e36f42f1803d01aa176c24681391b6e04846df85fb13a2481caf08dc306a6312209cc48d00020364a3a81031b961074001809f1ba6177c2ec8bbf1b7a178c01e805f01aa013c0b39207010e370c11a8dbf0bf604e441684330a26535a09cc1d700be01743f087d710f6082c0f783850c3d048602887bb240e5782081c4c7020504662658102820b000421189df0bf65bba081c5db0bba54ba04fc48f0a41022e3ef8138800703943cb885901ce51d473b40018002518c001406581be1f049d5855680470ae40654003804600042ec85dd1ac6000c245952b087a144c2958495096a027c121806501161e746f881871b61027e00080030916358c2ec85db013e4d9c96d409f8002358c001848b06e5022e6d681871bd90196000800309d2358c01181b100c306fc5274003804617642ed85df0116000c10e810500c23ae404f822f0456089473d8e69177e050c4eb8119042901860828003043a022c0008d6308f6008c32e86610bb219642ed85df0bba01941158061096a110421e851308fe047c4eb8367042a13ac081942d03f22efc19d937a8207376c72a8e4f1bf2394c2db8103033a0e2208fc5d90bbe527c5df924880c3000c0328225020a022c0008d630046047c73385b700c1047e011810500060194115808b043a08bc090814300ba13ac08f4143a9425b2c4df8dda824319842ec86590bbe39248af942c823f176c2ef8215053e275c1a68367004607c408c8ddb1b3a393c6fc8dbd033a4e248928d14823317642ef81f92d96538c9be84b280c3018410e85d90bbe367c9248dfb03f2098ca118e1880c3018402e821d0bb2177c2758ddd1b3e4924a1681f90632098c0c3811e80cb0414001806100ba087404580011ac6008c2ec85df294a37cc08c942d03f20c6419d82631d3206240328db3023f13f4a884065820a37cc011808b000600046b194a5023250b419d8e99031217642ef85dd096a2efc220843d293e144c23f89d700ca0dac2ac4119804649243278e5913ae0a7c113836b1cfa384c0f88dd3247238b2082c003011600046b180230bb217742958d3d2952503c92489d706d6027c08294a51b66047c2e64105a95249244eb836b00ba087411587a51b3a1ebc6fc8e170b6e05f491a409f9d7208ac72b40038002358c23d80230bb217740018eb51d72039c04f81050a5634f42208db1092a38ac2ab82e10f15041600181211d62022c21780230002358c75a80e71d7211ec2ec85dd29a637c401b84590eea1e143cc81050a26110424a84b5023236c2082c0031be2008ca69808b024210bc0008d631d6a039c23d81051c55048604f80230002358c0018eb501ce022c1bf847b0bb2176c2ee918f08fe503c25d843d0a56164c24a84b529a637c42728db10a8a061c42889030ef1027e0008d6328b6008a001c0011ac6008c0d881bf011600046b1847b0242027c01185d90bba000c24a844102f2050c217815d0a260dfc2a287a8828700046b1847b011604842ee85d90006125422085130a5605e4224843d010601fc217809f0046057407580ad004e114c01b81050ef638942978535028637d2229c15d1bd2375c6da879b08a61e42224c42f004605740008d63089237b401b877a82f300046b180230c2e03ac54440038002358c01181790002358c23d808b013e0484001842f004605741bf85290c321514302877500ce48ac42a85571ac654947134605885e008c0ae837f0a8a019c42a86048c3300046b185d90bba34f425a8ded1bd212f40758db48a5300046b1847b0116027c090842f004605742ec85dd006e1dd4033922b0f32215408c8605096a1104289877b242e112438e84ed0d72186429446058002358ca928dac8233022c0118001030e028400587d30232144c18c955b0e52523a001c42f004605741bf80011ac617642ee80030a26110425a8a890a8a1dd4033922b10aa13946d68e270aaf05f4a8d4545806e00e401a87ab1b2910be3c784eb28f5000e011815d0002358c001842f08921394428845390e65502224c02302ba00046b18eaf0096389c08287a31bd904160bd8104885f00046b1802302f3035430b8a890122548a001c15d0aae21bc418800301ce039430b8eaf1cee114c0f88d4c8007155c43a879f00063aba090c0011ac6008c2ec85db0bba463c23f8bfd281e12ec21e852f0a2614ac24a84b50b2605e4544812082f300042ec85dd08fe10f425a940f0a56358c01185b7293a))) (q (ReplayFast.packedGroup 6 0x99c4a84209838657a44c48209078e23cc89f83cf127e4a844af42678412070caf48989086249fc13342e185c2257c1258209038657a44c4842d0002175421881450e6a01d4039803f007a010cabb881f24ce4e5c436911712ee183c49f859f0dea1cac0e988f3065e3caa170c209038657a44c482e104cf24fc89f88f28387082421881450086266cb528701251249ac034892f0386262433e8973085a114449f927f12a2114c4af92a1078e099c479445387ee0f447384451a69e497488b44498cee47921d4c03f007a0ea494f8fc1007e00f4af342098412161c0a2858f087b49a44cd420184021262060c047018110d6314872888630514b518430886719e42f94431933610c40a2858b2d42265a218c145132e1d344cd8595132e05143aa8982883f19e42fb43898baa48ea0a2c1451342245c03a8073071216cc0e5803f007a006499a840d11e605044a881b71dc604dc2d5897e883b3f24788818120a90e261c4873900ea01cc01f80431306072447992650f7e265c4af817507a60ea41f592890eb2264a1d4c03f007a3c5a1c4c58f13350dce8428323214508368268b8f202d05164d0807900ea01dc039897b00ea168403c91c50f7e16ac2be8075003205144af895112fe245c106898286d710b404e8f1e85c30f7c950422f9daa3f040be8fac841b04dc01f80430a96383c7d1903f0a2e4d12104c07500e601dc03c897a83df25a4af4896c83d70c14b4141c38cda19d449a41798e0a4ae20b8c6832c310586aa684bd245904e62f195490861048623f841e823307ac9ea827881f32ebc06ac3fd173102e60ca814f0f8d023eb538a7280bf09f498a405d86423fc2011c66f27fd00460088023000607346fb4023800600442e18df6802300442e1802280b72fbc3a68bec804707340084015a986370406e8e768023004400180d50002198437985d90bbe016c70a80151c7e03740748dbb1c66013404881f100464f5c5df917d1c62043c1318e2f1c6e0f0c02f94191c8601741208a7722ee144c21a8e4502f2121471c837d1c7a151c1d483590a6a308202ece372bc258ac23e8bcf07a6285200ac0031c2a041c02d80110232000c70a80110bb2177c0118dbb01b6023c7198bbf013e38bc02e8103002901762ef85d9177e0004211809f0ec2385401181cf0f765bfc97c8ad713e60f4c71b8055850e0a7200ac001000638f420e8e4500aa017401d8e311222075c00a876510721f6ca7b80b90411016e00880030002108c2ec85df01f204840118dbb01b638cc5df809f0ec2016c091c1bd0539048607c80110233009ca5d40f98006385400880d50cc21bcc71f80dd01d236ec71981f127ae45f471881bd1c6e0f0c0bc8e3906fa0d641d48c2480bf000c71781f11c62075c02e80d50de60c641a1812317e61f3c5be8139069a0e8c71c405b9c2a073c2ec8b36804700f42ef85dd02c1004601180e10386046409081b1041a004473a8dff01c239ec29a80031c66035460a80e10002108c2968ddf0d9629c40c08e1a8023048408c81b1041a070c011800301aa000421185d90bb6027c07c8011069a1eec8a68df71c8639144888e3d0a6a355ca3794a9112e29fa008c0f90386008c06b800301aa00440f8914d1b75004607c8121013e04640d8820d0386000c02d805f00ba03540008171229a390c71889111c7a107429a84510f4220dc00894f082e303e40e1800301aa45346fb40f98242027c08c81b1041a070c00180d52bc21eec0b880f90e5e07bc71a40f9abc21eec04f872f0362083407c944f0bb2176c6258c4f188a04142ac41ef8bb6390c72289110e4a313a07cc0f924e505c6af087bb08fa05c48c441b18362151a0b8d5e10f76027c041816928d649cc1068171045e000421186f30bb238447098dd51bf2380c0f78788845f0004211852d0e5e08bc170836b1cd60d4c746436b8bb234dc0f7813716290b8600085d913b21454b358df3292e178c6ac422f9d120d4c73441718002108c296872f0bb2176c17089d9045e348c0b88eb885c31bcc1a385d90bb630f461f8bd1020a5122117c0010a2a59aca4b8c44824304640e1802301c2035c071800301aa000421186f31c7e382c6e68e771d6a07c4733914d1d0a57841a981d102d214b46f69273068e145472a832117a1046608c802301c6000c0908e3e82e3178c62441218386048208cc0d50386436408c412182e204820f7c0010846178cb77943b06a637e208cc48d0046038406b800301aa000421185d90bb636ec719804d0232027c0f88e31122207bc90380410ec2273a0f7ce451bee176c71a95e10e560d4c3908c4e8387170401180e30006170c71f40238046000c2e18d9a83631204a354023804636ac2ed85dd038608340d884668387008c6d5945d0006366c2ed85dd23a21184a3581b189a236b406e8d928047008c0018d9b0362364c0e18dad01d236840f88d9f045e170c0f7422f9b2a365c00084230de605bc0b892731b4657844e2852d1b3a0d1c19094be83df000c0908d9a8387000c0e18d9a8363008c6cb80031b36035406e80db1b5a36842e481b103a6027c6d98d950de6020c0b7817128d649cc6d183470e5e36c46008d9c836303746d680db1b42000c6cd85c90a6a50046d8412181aa0742011c0031b36035495640038046037c00180d91b2607c46cf8a89013e) (q (ReplayFast.packedGroup 6 0x577c3a583e70812084a0b8c079127e00740e1899b12e60c9449783d702e2109a192c14500e601dc00e82f9038615141f495d683d7264c0e18759133501e60f5897709d21a8c249807300f200740f584950a12005c0a280cf127e070c01f803d0082010c1d4841f1f2e3b1c7c38f45093a0c8c19284c1108a1dac39d899a883f02ec48b43a989b60bd600e899283d708244d0801d132607442d3875d130501a63ae936c803b24fc10489a100ee01d403483a50082010c0e8801d083e262202ec75b130500764cb805d00ee01e42f0864303d6257c35381450036007403c875b254e260c2d3843325f907ae3368145126e0f34126962f250901761d489890cda07ac4af805d2c5e19fcac5892e83d70ea44c486a7028a01d400c801b00ee07ac4c7926f0c12084c204830d2ab20dda0f5c145126e006c03b85f9042a0bd44a8838503d50176353801d00f258bc02e875b131e260c30485a70867169422f405d828a24dc9c283a9131200fc020861328924bb4497881f24ce566c02e866304f65aba1d4c041008610ca17ac40924d907460e1899a80d3070c4cd81d1008649ac4c482e1038601a433f807500e601dc03c845112f50b860e1845912e507460e88077008649ac0e18069219619fc307892f098e1fc20e8c1c300ea01cc21e8069254e19fc92783e70a2e07441d488f283d7081486341c383d624fcb21892f09d2070caed843d0e7e195c3a583f10d0e0bf401f8041225247ac4c9897312be561c47941eb863207ac039807905c2070c8f5873f0d0e143c0a280770d120bd4af48041126e26244c9892f12e607a416b85f286d70dac2da85b91f8d0dae7fa85bb1f9107ae03981c323d6051403b873f0d120bd4170893b13960dac49941c383d6070c1ef895e83d7070c1ef83c7087a05140f5860f0a5224dc4a89295103e47e42ff827184e2263a294c1450036005c0e183df07c6098421e95e900ee01e493f96910c8e19ec353866284e3103c90241eb838605141f190e7087a099c4c981c304e249fc21e83e303d60f7c1e3837d828a24dc49782d706f909c621e81c3028a0f8c873826704e107be0c3817b1ddd07ae0a2801b00ee4814aef821306ce07aa0e1c43d05c257a403b8079038607bc30286430e7a16442d683e50a523fac138c2711325185e13d94028a530514039803d008201dc32f86a70a51181621e85ab087a070caf4801d00f216b4302845f2601181621e85ab0cf601cc170843d0d5a176c0a2801d00f2117c2c8860d0a0e1b64945963286fb051449b898f12be2544154c24d055109c617089970ebe260a0f7c07700ea070c1d2843d028a006c0f7939d061a102435693f083df0f840e195e903de265c4c4898f11e624fc4a8892f0dfa184c17f838504e107be03b81450036084c0e1843d2bd201e42ed86ad240a182c1db85cd0c8d070e1e3843d2bd201dc0f793a306fa1ab49ce90cb0386183c213c145126e262449f892f1bde264a1bec1ef05c201d403981d3087a57a400c807700f20df41db840921960e740a086410d4e109c2e6c67b0cc5109e00b814500e6032c01f8041122e24fc0e7842686fb006c03b8145042a10f4af4807921c61d2c320865d0e52432ca84830d06f911ee01f803d252107be48b807500e60b840e8843d00f216442c785ad0a0e07bc2e6847b036e260a2e6c73705c257a40a288e5120e240447c88a511ed11ee01f803d02ea3c2c7d28eeb08f6414a0f7c2e10e7207bc4b388ef12c625940db842d1e151466383937688f7126c23d405d80ba43ec1918fe689eb09240f483d5223510f610489a088630cbc86542e1841216844d042678cf61a9c36a4209887a266c133807500e601dc03c82090b1e25ea104c431132619ec27a89832bd22624170892f028a24dc12490e70d421cd4104842d2cca25dc35486d50c1e57c4446885f0a3216a44bf44f5abd210c44c482e1125e19c40a289370492439c2ea89930e6a01d4039807700f2165427a897b12ee10b42499259110a20ec436860f0db6135c24f42e185c210c4b21893f132619ec0a289370eaa265c8f593a3078e17344af898f08fb0fec45a882311ba22e2218c43d0862266a1b5d5e90d7201cc01f803d0082010c03c82d706d6271c4a481e91e2a43447e6847d0a1e26a424d90d288fb166423e89b686d757a401e80430b2a165c302861703d22514474836b1285185e01f803d129a241c4dd89af022e02747684605807e00f402080431e2a43447e6847b013a1814483447b88f6269a302c42d013a23f22f9c4df21a5173635292ab0932592c13d860680bb0c7402e45578082010cafc4545828a01cc01e804100ee1a2c129852985f20a5a290c11727a110f621e807500e601dc03c897b2d4649a428bc043007e4992263c82f098d13f6352964a887b5a9421e89512d4649fc49f804324d61ce403489890cfa19fc4b9845188a224ba21ed6a500ee051400d834d04261ce401e804100861d34274843d132e1624935849900d225cc4c4898f0cfe10b410290e7125e433478d826b21bd13a60a28936898f23249a7447f85fe0e2223ec117120111ee47b811712851146216845088b319f403444538e0a19c48e742098e0a1c044c495e91335070e31490ca828b05140e18209125e4a244c984318eae0b862c589828413070c10482678b2225ca104c20905c2) (ReplayFast.packedGroup 6 0x42a42da90a68b7b16ec2dc91008a6f05d40db853686f7013c028837a862f009c18b44a1813a128477c8edb107e05ec2de480780a208e4043477ba67a5a1a22ec1b72c4d07f6a0c93e083bb07740fe41af835e10b43bd445588ba115497147fb978a136c5dc47f989be136453747f7950e297c26d8a688fc30c24b47872a827704ec1fe87e080ef14d403b426f84de1fd62f18b668fe701d46358c7a80eb01d463484dd18cd1fc63f886c30d7e42023f8d0630d7a419a3f0cc4707ea31fa3efc7df171a101455e47df8802100c55647db87f625623ecc5cb22851f5e852908906423f0a3eac42d1f891f4e3e985b90b76442a3e9d0bb0b6a42e23e7d0ef0b7242423e3c085010215f23d9c69f0e8e22cc28e87151885188e2f184770c451096212917524f91ec618481f88c030e4c39543af849a0fec1d7439d80f60e72233c5dd08ce3a7224fc69d0c01113e420849e841710b49518886802717ec310889b10621f64227801304151ebe041932c8f5b08fc1228346886713dc17580c708661b622afc5630abe333a3d5c33b03ed1ea612793b088df19ec35386d2800f054c2378535000d1e9e9ed8d648ab71b0c07484ec80ef054c2ad925700ed15c6b378b9107ee2e6205ecc9305ae2e7a045c5d90de900363888ae8801708842b88791017a002c006808a8f4b0fec5dd47a38c4e1caa3d0c62925564fecafd872b0e5212340b9803e8dc31d5c659462f8c5e234228ec6990dc1131e42b87fb0e12045c26393dd0a39173635285cc8c5b5404057420f841e18b4937479f848608d493740b986a602e23cec0b10166009c9c5479788f61c243cb479b8c661b4a3cbc5112bd91e2e92e86048f1318cc9a947778b0e1e243bb88f107b20f4c1ed893d12ba571449647778f1225e4380858912e21ddc2cf89748eef19cc3bb91b70e751e262c589988f0b1aaca8a45038a060bbc36d453d826e4c2c89d4357a4061444b0483570a79184e2008612897f05d425f477ba7d2445a3bbc0350076573a103c0e104423e241034017802e1ec2254c0170951155600b85548ecb005c904472f802e1eb2392c01723c51c8600b93208df7005cabd46eb802e47fa188c01706211b8e00b95648d97005c9034687802e44e2341c017223119d600b92b28c8f005c8884577802e15da30fc017237100ce00b8032810f005c043461980da0722309c2050bf91846110822d21c9182635396108c0b1bfc90945fd8dd646ec45945f98d6a1ab410a45f3802e12348fe40b9820e02e209cc22b027117c629796ba8bdb0f3494243a18e660e8201cc0390f4d17861e9965a8aaf19fc8c245458e024c0a274c4e90001035620280d48a530f24448438789ae0e1a187c5df061d148e37d935a86b70fcc1ad451b8eaa3902263c709098d12fe1e484be8a2f01fcb5e450d82d605b439843b38e0a0eca284c65b25e113a60888a74898f0c04aca44c58e1221f225fc7070bd902866048000803319a4af9400f802e1244121922880130d049b74005893600243c280a1000a003c00c427184e20f6c1ec8b4c893b0f4ca45447b8e12357222fc57f18bd11660ba84a688a345e437a443d8ea6333a219c65709a9075e0cf81a72039033e0b680ce8233075c08c442789a6198a20fc17b04f10ea62a0933e87170e2cb358ccf0a962c921c5cb131622153c58c436582ca0d94962437d8002369c24d8e9e86ef4764269955e864b02ec34b84c50986194c36182aa85eb18b495442e181a203342868507012a593a153c01729e909c659d8a16841311cc01d80e702b61dd20f5c73d2549074603f807d0c89070e2fe8895097d05161bd938106ed04fe11183530716545c09f413b96622b2c1fb8ad4819f149c02c407782a604ea03ac4df09b631ba039c3df2251017629186e30a35010e34482930532076c0fd4041802e021c90382430e5500fe00b80fd2272481c395403d8cf218cc2f8401d86ee22b41bc401b802e013c92d40198076126c23992f4802f08244d085a1002e265c02e81d0802f006400b801d0412051493f801b007a268449b895106060fcc01f837f23f609c201fc01b028a24dc00e927f12a20fcc181824d03a2006437f866d007e01041a583c72b9500f600e927f002e08240a289a12532264a00dc01712bd006600b895f003a010c00c9325131100660208043003217dc4c44019925e00644c489970cf207aa00cc1d107a2007493f80170082010c4c485f50cf2189c1be8992802f08244d0801d028a00fc020912907ba439c0398017003224dc47985ad019e25dc48b801b01760a9a00dc01d00e601d401f80412252072400c814507ba439c23d40198032102400e803f008244a41ee8145126e24bc16b90e3132500660e180750032050400e8073007e010489481c9002e051406583072b5601dc00d821307ba00f449b892f11e6254448b82d713261264170898f013a081475f8f0103363b920e1c01d028a00fc020912907ba439c03a8073002e032c0e481c30b4e24dc479891712ee02ec7b982a7807e00f476081871e7d070e00e807300ea00fc0209129039205141ee90e711e6245c4c181b708f505c67b982a7211901e6770819b1d7500760e1899b00f225cc192892f028a24dc49f83d7064a05c43078557028a01cc03b801d05f210f40e1801b00820bd416b89890c2207a44c790cf0d5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27560cc819d2019222e379834315822b9c57481051115274ea2e886e93a30f2c1ec8c62939f0d0414b49cb82b6464211ac23510610a6e32c86610535271e13e828b0cc527066798d2719e6136c68249bf8cb2198414c49b79fda05ec837494da9224f6cae147f98d7226da0a6c94d02991fde35c87f70ff2137452e49bb9f963c4c0c09056936f2a3c54d4483890611924d7c1811e1d26a60b692ca934f093c98c499b93362db24d0c3fd24c5266e5a9921f16ad1a461fa869086e71ad41664323984e137c616428f851e552a0f0c37103c2086a18ec3731f723efc18e8fc08643266c1918fed0642436a4cdc323063e0c747e94999ab3a36146ba466b8cd63f1a191d0d71fca0c8c87c4997a76608ec14193110de9264e34095a892cf00dc01d80351db10d8ea93811312cd03a611b83631061037606e80e891cf012c473414d829a3e740a88fbe931f263c0cc81952051263e830819d1ff926264a88af88c3b18746058cd893070ae4aaf95e1081d037607280dc81d3037407480e11e1d25fe3b091bf16cd25ee00082931b4239bc73e826f1c9125e626e84df190d0d661ac90fd206e0d4c876435986b240c41a7902486b30d441ac90e48df30d441ac908e834f1be40d34977a1fa41dc81b80b921d9187e087861e8c3b1874a2249658346412a4afc04712bd258e7b4819b200919ae84990a720a6046484540e78076039c4b2420d808e258a0d3c20d0cd63d740d38ff892eb0acc1794973869e403a16dc0e505b525360aa894c92e30ed437a496d844e08b484249698a4e3f1a4b3c5df0de92596239924692c7012c024902292bf01240228f4a92bb014411a808686e70dcc18f8321210d256684e9063032a40aa47cc95911f123c6805819d20f1075e478866b03ae3d720a6c15702aa0534809495b91d20102407c04d101d02bea8680ae92b325640cb81951e6d25667ce81a11e751be633586f9033e06747a34957a2ce55d4207494f8d7a40ba06fcf250d7a3c8206ec0dd01be039c79040dd9e06038c84e40d7929e037406b495189be137457940dd81c6037475e40d79e1e035c7bf494f81be039c06c8ec683af075c85c494d82b6053c7cf494983f20d1a0e0c15521fe07024a2d09d0d7a42824a1cfdf0d7a3f6a49fcad107ee2bc249ec23b04820d1a49dc99d0e9e269249bcc5d18a622f462b49358922160a47ec8fd12671d64b2c492b8d7224aa412c8250e8d23ee35c88fa91d323a44c3492f8d664e62496cb6d05ae2eaa316c62d2a0201ac371492bacc635bc3a98cec92533f1c7d981971e89245e572875d15dd241e35c890185be21aa47eccd10ebe33b247dd2b70eba23020acc15502b123e679c8fa503363e6a47bc25b0cc523ce26d8c9c8ff71ae45d887fb176502f605e8b5d09b62d7a05ec6b905ae02f426d8ba091e319ac477cf6d11d7066c80448e98eba2672473c0451ead1fd613587f482b305640a6901e91cb053c0ae8fa291a3177c32c86f32afa0d1a460cb6505ae2e92044c08928b122fe15082a51e7922e607b850e84131e6410448b7a86a5104246852c91631b0c79a48af8d863fda452c571175d150e24185431147059c2c1489d9c2a38d46ec83451c6e0c7c0c18a169137196425c48919e22061482a433986721bd224bc15b092d221618692b08a7b1c4c29e487d845e062c45b486d9eee412c0d0901490bb2dd450b47e183060614766422fa53e08ba09fc13f2b991be6801904d03363d9a348c3ff173119ae33581a50332068c7a4466b841a065c0ca8f5280170a8c005413f82fa05ec09f8ed287e70b0498c43ab95822f940db8a16827f056c764813f1d9d0016239800483cf590c0f381a911360fcc17e8a5513fa47ac01e824b078e0cbc52883ab0e56207c30792670b1e292c43688c083cf0c14515889b14ae163c43e41a991360c1444e81a92c8619ac51a885d03ce339a335d64303521bcca8583350ea61d5c89e87e10b16333a0d4d643060a22740d48a39066a226c39b89fb0496079c51b8a3513f619ac0f192450e7e44f45168657146258a42ea861d14661be434888851146124c2d68a2e83cf1bcca85833503cd06a6379950b066a06a4b2181e7a27a1f820d4c1a91542227419a83092c86491489e8a092d1e45d40fc8a651526577c042807d04762a5c05981e70b16339c2878ccf09be3cd4883826d21ed06a644e889b0352162c2c78890913b0cd48f54653840a112c329489b860e28ea44aca551127293c3ae8a58912329cc446c75f14f121f60d48a4a90f71d7c52743f3860a21ec1f9887d07fa0fd451c487d93f20fdc4f243f3860a21ec1f983f126690fce1f983f907ea282a1f9c9e307e6279243dc3f1060a0c1c4f38a2907fe100c5069335148921e638493a490ef176c9ed487382de03ec153480b8d624de2329c0bb0d4647bcad1880b0ca61f723b2c04d0ec921c68ec85b1057a0ae43a5486f8cba1352431c053090a13ea42fc0470336494a3d3c7a726ad21667b0904703363ff2427d58d223e46ba420c713226520e6288871b26b120de22588b110ca4692419cfaf209a061c77a431780520c5a418c1e1042d20b65168a6707ee28f2413d10d21ba178c88448258e2a1c443898c42902f41fc2dd9054902b3ccc2dd8f10902741d483b849b1de920460c0817d1f85157623c855c901f03bc04345bd8b7a) (ReplayFast.packedGroup 6 0x1f862fc94cf10161f1c35c912f05f205e486c87e1267e28ba3f0d2050fc221622fcc0750b22202c3e386b9225e0be40bc956721b201d42d685f90e9223bc9ed88b1112923be89780d10f8e1ae417c817921b24cfc20784c7263627c4458822e8bf344bc06886b90f8e0be486c874b22de12242be8167115d080e4a287f10bf205ec10148eb87d622561178894918b1bcc33a48b193c60fba44ed237299e0ae40bc4265922e073e0e782648ba7174c6dd480b8b1a01d23d4c04d246e024430f461198c61d7462c43318f5208cc14b43278c220c9c0cb88ea864f3db40ca8f5885cb23cc64642c385ae245a05ec06f008101d62df880b066201d435c87c7225e06ac2cd85ad227a1cfc9c982e5017a195c32c80b30e96559c11789e9098e0b5c06680d1058600aca89832690170cc42e388c48c8340d47c981a120dd0cc619885bf0b1e23f2218c2b923b10cc603a86b90ade15cc2ba83310e4e0734405861b0c82276c46987e10a4e08bc218480b8ade0cc439380750a4e16b42c788930d7214140e6822f113a4ee43f088ae86631cac2ba85730ade01d435c83310c36090440786410a4e56dc11787e50863163c2d687f70862245a3f2c7e119f62f4a218c4310c211b7e96583330de90fce07a8040866315bc35c86df0ade01d4292872b14521f8437a83310fca163c1f942d7928a1fc40ca82d70d86253a16bc94512b21afc16b43f3945207342d6880b0e920fcc9dc88af898e245a1f9c1cd0d720a4c48b868d098e0fcc3314331a82217d4198823d2621202e0e6880b122d22a60bf817b1fe121c6293857a81bf037c35f88b090b347140a2407580ea16fc2bd858f00ea16fc47e480b928a263c35f89d48ff724cc54f875f15151b0605682912a0101d620380748d772f746478c5125da2d72203c16d0a4e16fc20392e90af901d62df80748d0b3dec4b18197032a3d52320c0f529560102263c66b0ff61a1436088ee86b301341ac44a1850e56f203ac5ad00e910c67e7875d149d06ae246850e80eb06ac89787c70d7201d42cd82e585f60be435a937885af0b943f841d78dea10c4395407583561f1c35c850502f244bc2cd873d017a01d40688859019905e635c85db0bb25afc51440bda9e6059c3f0950f092228a203ac1ab225e23142cd873d00ea1ae428280bd13d2184432088ee817b06ac89788c50b361cf403a86b90a0a15242fc8a150c1e1244393857d283a02f4308892903ae28243a495be817b1ae428286bb017a02cc5528ae505ae2abc5708adf15ba1efc250955d07ca108c5168ae6817b0f8c9d180bd075627ac5708adf15ca2b7457181172d3614446f58ae9098e05e43d1880b1d422aca05ecfc715c2045c56040758fee02f403a93b901a2033444b88598d6a23da05ed4f30fc2009c0de80b1112d01d64c4866b00ea0f843df80bc8ff71b0c33546418d8219023e1c23f26211b060cb81950d863d62342c6c30c2119ae42c86418c82065c0ca8f4c8c833dcc0d0901086b303bc02041ab8b5a06ac35c83590b1e0bcc3df83ea86b315bc2c786b90a0a06ac2b983588c2340747bf81a120a50d6635c83ef07d622a498d83070bb61902172c1952085080e4a186c1115d02e60088e0b0406399c71f8e2701723a1216dd46d1bd901d64c4807502ea1fea0d5c5ad06b21d242b986b90b1e06aca79933f0fc233ec086939d0bb61764395861107d106ae2b7858f0d7214140e683590e920fc4131857314620a7c12787bf07d20b9405a93b910e20b0c0d5852512d24c9448b895905b6176c3798641945218463d6864085b7163c0e686f51ace0cbc0a686110cd63f3c3ae82da83570fa42b781cd078e1fdc4c48075112e05d437a8d6705fa0a5c1d686851042208c4e087c3119e18147e781aa85cb163c1f4856f0d7214140e685750ae6277c37a832f0e560b9412782cd13e6256e148866285cb0b944ad4a318b1e1ae42828a3113be03448ec967f1451277e35c8505039a277c6e68e271c16068448b49df8fee277c4c44a318dea0ed420793db07d1277e44b81cf050e1fee361885886b31d2c32e858f0fc214941ac45f98fe2251450a817b0d7e3fda1acc56f0d721d2c35985050d6a197c32b81cd14624ee406880d323b20a5c03e802913be17e4a9383e90e4e4e6c3fd896906b228aa3fdc9890ff60c8c1ff86c3233d28c60e68a2f834e245a516cd670bed28a6a1283870d7e39da510d60107d528568318fdb02f642724a2d0c512890cd619a931093534c6c4d449d593aa41ec0ca903a941f42e480e81a320a525260168948801705440054a0b8cb612e24f9c807058603fa4f3c9e714163eda0f7c9f303de05f47684a0b830e3bf24b4c96914123b6c0be8fb2941305ec0c38ef892d3414c787818112d11ec61a287b1069527ee4fe82d71419187e379861e913b1bcca59889c93ef01c4036857c93eb0d141a586f3051d26264a8898909b62c12005c3530015239e02388e68bf307642fc49f193e21d744fb487d85124a2a3f0c16729f108be43e822f0fc258847d249f383de3ea24f7cef1030e3eaa4f6cad107a62bba4f5cad1036e31623c0c0850f01279e0bd817d1dbd277e32b865f0cba359c14b4897912e277c6cd49e387d21a0c8da49dfa90636540bd8d9893bb1bd419b89a893b7090c40749d994ae285c1c28a2a93af2a7c52183cd1449)) (q (ReplayFast.packedGroup 6 0x1dac02e8605084649ac66448ab8cfa0ff454288ab10462374955851d199522ae45583af16ca58e45d24a8582ea293a535c56314d6166a53ec4d9092602ec8a4884b108a1ba4a104a6b94d620ac5178f8314fa1d4498d85632ace073441595fd17de3f3c52c8bad022e10144b88fc294fb1d441e38c63194e3f3c52c83eb2c4e58e45d64a6b90d64c6c5f88af10ac60734ab38a5b036e045c2a08f9d1f4a068c4a18fc2945f1d445774a2d8ac61d4465b491f8cf62b7c48c891e942b0ff46314975934a25d2435c86b10552826319929293df0e6404349759952247e35488a70e4a1b523b7ccb9193210b433785d70e6e1a6c26c955d0ede247c307824d27422eba48fcc990e6e32e45b880bd0496599466e486b98ca0f1c1f483eb19e21e2466e86051186142c9ed8c372b264a545d7482b81721e94401c57f15d51e963d286f505fa1644401856301720f1c6598c5f14aa33345758c9307fa0b8c0ba8537031e2dac08b83e317d5200e05c8cea8f4b02e49c6886a8b0b4b0c3028b668ac3447c3d245458cda15122afc7ef0a3910f648f811711f10cd63a8890485771c44a1f40bd8cf202f44158a1483a710145cd40f995fa136458540bd94d600f205cc6b9017203e405e82bb11fa06f42c28561037a0bccb6586f30f7e4714a6283e52b620d1a05ec5ab017203e40e9856b0ada02f406486b90bb2176c2b592410ada0d644e9875705ca539c75b40bd8002108c32c9405017a382215ec001084652e47228eb71b6638b4aa18e1283a702e435c848d282616bc35c80b9091a504c30d80f9013e241c0de87f71006074a08ccda31b3236546ce81191b3d0aee064855f0eae10f207cc5a90b5603e211dc23b066903e607c873d017230342a0897507c221f415e89ef057610524bac6b905e625d440389ee93e72b14a6f8abe93df069c533494392e20fa215ec2bd23b1161631f932323e61612403c2b10576198a3fbc63f2c9a17aa22dc56d007d074e2cc872b0b0902e63fb80b914521ae40e9845b145a27ca22dc48d0ada005c39541d38fee03e40de80b91452197433086b90b2216ac53482cd019217642ed87571412539c73e40b98fee03e40de86b928c619642ed8943283a1244b3f845b0a82074c403850f016616a41728e271b5a02e40be8e3e900f1fdc35c84912cfe50742ed845b28c619644a188070cba158c07c8541276e06f4a0b80870cc20f1c53e9419145e0f7c44d84ab13de16bc16680c90eae50aa53ec6b9092259fca0e81d3282e021c403865d28c6183c33086f30f5a29f444d93d7059a073c2ec8aa5155e2b9c6f78ac094fb1244a0b943513de23123fbc1cd0fed20c6418911514f929fe189830907c929f68bd83e4945b1ae447e8a2d0b3216bc4584a6f8ebe2bb2452c57118762292534c0f103551fde2a08a6f0d72033c53485a90b56299c26380eb14fa25640bc87f694fb1b0c42c89ae94eb29cc7be901b03424142539ca731ed6066c8034a73832e06547ab4a71a0fa065481e4a6f8b2203e203cc17b00f129b62fb828d14d70cd437a4a6794ce2b922afc7530eae157a534c5a90a09299e3ab8af093df133c4f74a65ad56333a4f9d6b90b5e27ca52ec167034d11b6667832916250016071800482c311b40b0453382d614ca472c3f52c3d119e2ed84668f4319ec3d044338d5610ca0aac15511c917362ed85cc8f5708f43d54a458d46480201fc48d007d047601b811c83871a6c0e1416181c6058246fc04f11bd290e4d08c36947b4a6c96240f98b56241a06ac0f901aa0fe463241efaa0207ba51ac5410ce928ce2b693db258910f621e8d4294630f8c9eb4a2f82da2a041f18462945b158c56692c10abd285631b872a94131ae46c68757118127ce56689f1999e5ab46a149ef81e25ada4f1cf0904d642224efc2a31e3107be0f7915093b71bcc4ee49d593aa1d743ab8aa293ab2a343a78a8a92db25b48418229212d27069dc94cf2c9a4f5a4bcc41504db563c20b41a9869606a41a2426984d209b477f42e592f20b924d7ca5b0eae293a40cc037103125a601481df118d258e5688aa515824bb4573442b8856032a4a7d24f2661250e24894070c7924ce8e282f292530fac1f4828d068d23de77981951dcd23ceaba915a91df2a9c1e78ad280f3061c03c48eb93da27a2458c5cb0a0922be26d8a48913b27bc0be817b1da5225642c86c302f1216642c8fb31412414a42cc859141205f476d4859935e3f1a405c3cf07a62dba3f0c217238a0852329d4850bf3536c50b458180521d8a244c75d18590b0e1ff865280eb16fc03a42658152187c0f74075901601d435c912f0b5a5ada0f7c68b0502198a0bcc1ef252101d603a859100ea17e4405912f0f8e1ad43a58489113a471499f90d90d7205e417d826522c905e640581790b0217e48e2933f225e43641614489901605e40b9857d09121f1c2fc91c50b024cfc89790d900ea226c2c886b92c620bec1614179901615ec2fc86b50e96471499f912f21b21f1c03a86b90fc205e444e84c70fcb164448b417990161f1c35c80750af644bc2fc87e10b2205e23f0c8d32c620bea0bcc5f910161efc89790d90f8e01d435c81792ace58c447545f9901644bc86c87c70d720be40bc85f90b021f9416b9567040627a22fcc0750b2217e4a67880b0f8e1ae489782f902f243643f093bf115d) (q (ReplayFast.packedGroup 6 0xa941508f8a814b4c5405245fb9e0217ec789491d94822a741e88a0688032834490840508022792072c0e51239248651c83ff13f1247e5ec8a23153a0f34520491d9862320c5a240e598620fdc2018ad881b3247407280d91f1d247684f80db1f0117ee2fd8f0c92371c0437f870317f524361ed8b4a91ff48f456d84051739238e664924d195922fe4308cab0aa6330a455cb7516f22d32435c75717d521862a7854b1969212e9bf841290632d841e88c5490574dfc5f24813873627ba138c27114b22dbc1ea8bee9017204c4058b5707b6318a409ca3b13fa0f4452c47e387360e6427c47a58e4a1ca227cc4ff09f2021a3cfc0832b59188e1b08412845708ac311478597322eb41e98a0c84a3094401945eb8bd64b623b7cc2d243e3162368c43124a21b62325cce718620e145f5456d814a1b620e9c2ff08024d4208ac11507fa074a2b5c56b0ada0a841528ebe8adb277c761456b88ba060428dc51b05420a947af451b9ece0a8c82e445d917e3f5c1518f4288b71a940a69666887f197432c82cf0da510f628d8ce685c303c4170438d8d4e56921b8c11315dd0ba67ff8f630336412211ac491091a1b5a106c48d2ac50536248848d0db504fe000847708d63aca089c75b15d901760348ce8808302e42b585630ada0174020814d0b520084095801f00d606f48a890d9009e00042ec8591027e077444b811311fd079e0e788e283bb26e44e4842d1359053602e8041039a06f4000865d0de6176432c856d0ac615ac05c8591027e58fc0ee863b029a02f451a8d47039e2cac58941dd8daa116c369414d8cb21974b1f86f30ada158c2b5860f0c7602f451a85d91a8e16a40e781dc827f00042ec813b9966335c2168c92808301740e6804100e7013c026813a8083158c2cd805d00e615acaad856d0cb204fca028040827f197432c86d50db21f2c9dd413b839e2462089c65d0de6176432c8feb0c1e18ec05e81cf0cea2474490955d123502f61ac87650db101ce05c8ccd00ba16ac43080c880bb15b42b1856b00ba053410695670dea044c33d8359181a04ec11d80bd00e64a6c1c6413b87c604f402789b9129610f448240bd841a044c2c8805d094230342b6856b06b219ec17485ab0dea158cab3814d0e3a02e429780bd07ca58749ed832f0616079c11a872b0da2490c20981a715aa2be409d813f102508360a6805d0ada15ac089820d06e24c6c1f743718ad615b402e814d02260fac106c9870279044e089814d80ba15b40a6820d06e20f7c33d929b0dea0e3696c83b90e561b1c33143718ad615b402e820d029a4c6c1b6801f015600942b1859b07de09ec14191b5280600f421f916e86db04f41f743358ea22bc2175c33512190ba62b6879f0d4a57ec2f993fa85770ee437a420d829a01742b6856b0172500494d86f5076a0c549218359034e2baa0a6c5ab00ba15b42b587a506b230340a682e7027a105402781a71231053602e87a5029a30342b6856b06b2158cab386f50b2216a411d80bd07ca49f4519832f08261cac30781a703bb2b8456e8adf2aba2b9a0d7c2e905d6021a0a6c56b0ada01743d2886b07d604f43a8899c827b0bb41778086822b2b641fd8ab6822702e4666405d8b56158c02e8cad105604540e6867b255616a437a85632ace01742b680b902264c6c1f0929b147a0ed418980bd03ba04f410d8563029a32e2089c82b022a19ec2d486f500ba15b42b183c7022604f45708c551496326c22e8ba2822b01742b18cad00ba28b42b18cb880bb20ac2b6805d0cf6164437a85a9022a06bc98d83e1076a02f409e8b870e6a58d46468a4f193a2e945f28b6506da33220d7c1151056017433d85a90dea0bf495583c7035e2b945278ccb18b20aec64e41af99a60456415805d0cf616a40e692ab0dea158cab3856d017206bc08a931b07c24a6c51e83b5017a077409e919b029b16442b1961d1fa215b41b881a72772494436d853f0e4e05342018405172105360a6820d01ba069c8cf838d00ae15244b69220871b06dc2dd897686e31cd448f8add13d22abc5528ae715821a7c1b6c4930fc504562b6882b00ba19ec37a8113027a06bc1b680d5022904f695586ab0daa1b64393863b0eca219c164825706e220c208ac82b00ba06bc089867b0b520db40e692ab0b22158cab380b9078e04541f1838d027a29221c6c1b71f86045cb1b8bd4827b28ec5238a7d1419045637a85632ace1c742978a7f07ca0c6451993db03ce359c197821b036e05344b690a521223f0c80b838d022a0d4ca8b813c86db1bd417e867b255616442b6856b078e246448f8add15a22ba426c836d07ee0fec5638aaf27b6413c35583e5010e1b64078886686db1c442eb84930d3e147442588d911aa02d49a0911d154a4f8c4338aae835f20ac02e867b0b2215b41b6931b07c202f40d7454993c6426a0d7c97519322fc45b881af19b90db6415805d0ada19ec2b185910a91044e37a8591082610541b693db209e1aac1f295150226155a2a4d2ab078e25d452d8ce515e231940db876f2c4e33743c28bae80bb29ac41583c719a63344572870100ba32342d48673193a1cec24988cb1186444c9b08c2d2cba0ff432591950a3a2e941088cca80bb29ac5728cd119a620ac1e385491156316498d95fd17ca0fbc5278ba5236a045c20286a51996147446b88d510b6) (ReplayFast.packedGroup 6 0x154e59581c51009146e44892a512ea067c2da8968899b2c347bb445d81ee2fcc26695be854b27e42a942a18a3605ec22e41718f9e0a840b885b916250a8628d845d05420a940bd8f708f9f1f3c60090f30b72426a600c51b08ba0a8c0bd8f7897ff05d48258bfda002066c7b24bfb833a06648004bf9a15640cc0ca906c97e712c42824bdb81a644c40684bd9896250ca5e9c57b05a216343ec4bd188d611d47584bcf9f2240cc0d0906c838b1c8c0e24b7996f20daa5ddc2b5045d2b5e5dd8ad702fe06247d44bbba13254cc7ec4b13ac263f72005c66b07162c4c0054bb980f64b2a5d9c1b710d926264c48b2e976301f40408d38965b2b342c68b56817302e403a4891965a22440c5817f1df52e9e7218e2b02fa36c25d0c18320a92e7e6ef8e3302f6386a5cec02727ed2e6e84f85b521392df62cc8fe316f92e3e38f89ba971b2eb45d78751174907660ec8214964b1ac496d476f8ede333a0e9ca350bd22f945d28c2d03a6332a588cb2516212e1e2b3872c91fb23f439f486790ce2dec2e681448bc32c845c387550bc12e1e5f683cb18c117862f08c64970b1d5463083fb175529068f5843d887a290259dc5af120124aeb318d6f125523f6020872c80bb23f402e8ccc93cf274446d8270830f3bdc7d8818720a1107659d841c8ba7174c71949758b7616e4799817d12e926ee4f389ba970321642da85bb08392df633d86db0daa1aa48a18507090e14b217ac2f504252dee32d9282866319fc1984b5b8cda17b2198cb5b06620bd617a821a96f316ec2dc8b7582f641fa5b3cacd0b322d5a5aec0f516b92d7e07a95bd037a55125aec05f2b7d2d6e0ef961496af04c4097807b2a5928d66678a3517c92d465ab8b511e092d5e0bf818b1de12c9659281892b8d0a3e4e8828f04e12d460c29048967b46849db428f851e565a589d06502fa3c8a147d485051d05661168b1282ab05540ac4b21967a2f92511cb211f75256e140895a82b3056451181531f392cee59d8edd02fa3ed259dc18702f63bea590cb211d9e05f47d34b21830e05ec7764b1384423f5256bcb21208d26de58989b695432cec858490d95422b5c4864b2da1622cb48384b4f810604a25a5d0ab20da05ec7f44b3d879631624dbc9b7215d2cee7f7907092e725cc8094b31a99638da596c17d1e5d2cae796906f02fa42ba592cfab02fe3efa590c1831f7925a60c28f0e83b307644b44b1f846e465a589cb1302fe06247d94b13a0a6060c7e34a35870a30b2454ca6b115117462e88cce940f281c51a4b11a0d23f840bd90a2961b3d040bd8f6480bf03d402f90bc82d3111c0b491890db10e7603e839c961305a49654b0787d20fbc1df86f323692c160b9857c8aa75404a5d427783d219c413b44ad80d612b2271c03d050654521d2c553013a138a1bdc06f00da0e941bd477b86021dea57cc6a50cf618949f68feb090e449a3d0c6a50f4124361e9890c95e7322404e8b6091572dd44558bd48f3719e43cd49d193a22f541e98bee95432b5c5508bda95af0f541e583d916b52ace5598cf095ab34bc5fb8cf716f644fc6904643816202cc5c184a12c7e00ac014807f00fa1b6c35295af0c852b36058913101652b2e82f817f03163bba55fc3db16d92af62888bfe95670f645f8477b8e120f543bd4aadac0a49f2551c585195d1dee2ea81e90ef51d4e3a98ca4933326646c14aa187960f3c5a84a9f90261cb254ed10f08912a6e39b83010e1244d2252c4a511852a3e4708cdc951b10b45ff43af87f60eba545c74f198124ae4958ce883eb07d4b4f48cd919a4f4244ec30d077d1d8e3b1872880471c1401141c38c1e070a0c0c89d03012a2685e80b2950b09648aa4a7da72602ca535ca6b02fe060c7e54a6b9f6e062482b4a41999e4b0466648a9a0e622a485944f1a1d61aa433f881109e24eecaee4a3fa96638da51ec6ab05ce56922b0c3fb0ac222d24a2c3e111b523064608ccc9103204c1f743af875e22ca419c599094113c607a88110e4a04f427895bc90232204a5547f190662044784817b1dad06067df8f05030241221d7d11f075d075e300872b0732075a06fc7f1128a05f406f4a39a32e4bfa51ac2e519991b0651a86c1016528d625b81ee939f273c510405d91fa0172519c5bb1f3128b668f867b0d120bca511c15502b23f22009c2250025281e1728a06941f4f6c9c74a079946136464949f9ad6a000244dc0010846226a12fc25f012d187630e8cd72d02339a4e4c9bf06720a4a0fbc23d03ed26e637993710691154e4dc8552935b26b4507455399f2154c6804831906232da4a8cd892d2903e64a880f891e323c482a90bb0346407a0cfc5b91391043e0cf90bb033e41540d28f80806742d41dd825f021e00ca364c6cf0d92558221ecacd087927be1fe8c5093cb201c20a49e38542088496a495592aa04dc4da46d78cb6197c36b49df8b6a40724e4c5b520a526e62a7854b19f90dbe086836f029126b64d68199032a40da4d6d077033a40224bbc197032a3d42478d03911e1067e0cf9079032e3e524bac5bb20fd067e0cc819f1edd252e5608aef079a2b4206cc0d9129603641ec83db169d25b64b6897507b60f4c5ac4975970a0f3c63e496d951628fc501494b943a0f5c50140d9970a2a2c1ea8c02814b03dc0528b828017036484f8f812152407c00590949243)))) (q (q (ReplayFast.packedGroup 6 0x35940f081bd04360d4216bc39f034638d470e817d1b45086e32e865925f2086c36986d501fa5724af0421badb22cf20d8c00b039a225c6b281cf028a1bcc33083c50bb2176c0d8843d0c7a017420581bd17b60bcc2bf84cf05ad06c63798661078a086c0d8840b17b6133c21f807f010610aa0d8cd650cba196420b82b90db2506426781b10b61086e3798661078a197432c92f9254e2f6cb2984cf037a10fc36c80851691002e005821b074b2b941a9ca6f15d50d469cd843c869f0d4c1a8834f1dca3fec0be900e86a70e941a98f19212205f482e425d95963c7210dc145043635940e6825d034e115c5dc895088af086c6b281cd04ba069c005814500ba10f49d192050f7e0bcc5ed857f0e7a1acc267915b03a20b5a12ec1cd0436002c0a2825d00ba50642bf93a3087a22449d695c1073e0bcc1c2872316da2fb449683d51e3909764b881448437002c0a281cd045e15fc21e80b9083a115c3f8825d240a1efc9cd821b073e288c0c0834f0e4630ca22bc00b039a10f4117874900ba1cf427d400b839a002c3538145254e0e7c22b81a3070a25c43a5445780161a9c3a584570cf61cfc00584570cf615a222bc4bf028a002c953839f039a174433f867d07de0e14a0c8a350a3616b422b45d1897e051400587bf0ba22f6c1bb84cf16f6109a2e8c4bf1aca051400592a7073e073435382e9146a17445d9916b04e1174600585698d4e13ea25fc1cd045e002c25f86a70e9613ee957814481a7034c1bb88a70195002e00584f3a3d6594a22ecb971726153c5ca438596a220120d1cac115da0e14563419da39616c20ccc199034606748244199a02606647ff43a5a02e3ba40be900286f73ca48354329846a228a005c3a50652594c0a2894506f6002a1c5c5e90ad22bb21bdc67b0b1e4754b454329839a1fc4194839f030217a451a845d0eaa100c6194329828a074e18688850789002e1d281452ca61744005858f025e164409883150f3e0ca2005cd650222594c33d814504ba073435491cb114e1b6436a825922b613cc30781a706f60bd4a0c800b0d5e074c576875515e1002e1cf81cd034e1174b29858f00160e2c7f98921155d0dee1bd84fb11751746b29867b074a07340a287f10b1e4a6c8ea85e92d5a2ae225fc73d23990e961d2965288bb17a451a875515d90e960a2867b076e4a6c304866286532dec1e242e985d20ca47ba81a120250ca60cb81951e9d0c3ea508d9b1c6e06346ec4145839a051445583e5061e2cc45968a3e861f0e94187814507ca22ac0e6858f0b222cb40598b83136e52449918328874b01740a2830f07ca07341d28b572ca62eec2cd86a72446017c5bd43a5861e05141f288ab039a2cb42c69653053a02cc2d589b729220b44194cb11038a2a82187c30f08ba07340a283e500ba22ac2c8822f0262506494f913d074a0ca222ec30f0b1e0172187c30f0cf60514a144329999e11b42e8832918e6350425f8b7e874b224428d85b90f3e3c1c2d483a4862f2fe45fd896520290c3e0a283e5039a08bca0c88911156594c0ec85ad0b1a0c3c18b44578f3e4b2a152c2a52149067e0cf8816854b0d4c84841fb84aa472a0f0c37115c905160a281fb025e009c098807b1502078422b80ad0b220a9222bc1e1272607840e681fb028a2a0411cc89103b3594c2d588bf14c905160f081cd028a06f44e88a3e828b07840e6822f03f60514152859108ba10f44f882392b2616a420a81d904f726dc9528b7906d616d45d041d9887a48dc5ec80f7276a500c042845703b209ea22ec1e103f607341178145054a16442d685530a0a116e50389b6854b07344e882b5254a299211cd6530b6210f434485910d5243acadf414583c20734117923703f64b742bd9347264657bc2d59653087a1a242c8913d2b2656fc4b484150d4a116c0a281a705aa178411c41fb8b1e07ec2d5965283f707842c789d10b1a073415285dd0bbe176c32c85d90de61984a648a3f1c3e38dca748d3d01d62ec46b2941912ee009c5ce81fb02520a54041941b22da243c44542a58b1e0a94b2994190b1e163422e85cd80ba154e33f86a72b7e03dca39445d861e16b40f0858f13a216340e68891062f4b2c3cf8552854b07842c7858d039a08bcb2982a500ba0b4433f86a72b7d0a96b29805d0cfe1a9cadf82a528e50c3e0b592ca83c307841f481bd0b1e57d211ccaaf15d22b441548ac683c30fa42c883e9037a1a2411c830f08ba0c5c4e0828d050e07344ad843d0d6a1ab435987490b561bd42bd81e1040605c20f0c1d10c7a02b42fb802b2ba505c60e685cd03c205c222ec4b108b91736503832715d50c5e2c783e882e333340b88ba8861f08e41f481cd04cf10f42c885ad0a0a281c42c423987d2099c4e08281050e06f42c7859123ae564c4ad85cd0d4e105430b86db062e085620a81cd13e21f4c13d88a504720c3c10a4317850e0fa40de92dd268e4c8caf786f5015a219c18b4617882a52ec4b494330052021410a827b839a27c40b889f117561d545d74267839a0fa434481bd0b1e1644ac9826710b2185c13d887d05da173435389f113ca16d43f8841d114a4b74af781448c2f0e343e7426787d206f4ac98617039a25a420e87cf04ce16ac2d68fe3292206043918ccf10c2330a3e7c1cd13e210543e787f092d315ec99185a922851f3e5c280d515e1) (q (ReplayFast.packedGroup 6 0xcf42aa809703e203bc9ab96cf06ea0bc4a7f8415048611ba054c0a7028206f432e86590152050400e800b014e06f432e86610de6176432c85df038a1b5436c968f091e0d1c2aa94c10b32558c04b40a7803a050433086f30016029cb65814f050e02ac2508a21004e555c1a3858d2981053e0a080a7003a198444b8555024a025c51081e1086104962aa866105de0b9c0f080d1012d029e00e81410cba1964092814f014e02a614e86d8814f155405380a903c2197432c86d51fc61b620f0c5a92b3d053e00e8141024a050c32e865913f20ad436c4125803a050432e86590016049444b83eb0aaa097c9ab86d925f253fa0a1c65d0cb2086a00ec141003a10f402e81bd0286053c49995b0829f002c0a1833d0282007402e81bd0bb2176c31e889714620a740e78a2915d5050e0a0801d00ba06f421e865d02860bcc3a582b9039e0e920a1c141029e007402e81bd0bb2176c31e80010076108c005861d1cfa3a347098e451c5a08b40be8db314620a746e994b928ce217a00ec1410cba19640058143003a0cf40f081bd21c6225c14e843f05ae10348d341e18016007419e8143028219840f08241112e0a1c07a83eb05e2102c51041e1803a05040e2c65d0cb2071436a41258cc2196414b8341112d00760a181410cba1bcc32c85db0bbe438c133801d03c21b4ca7d8243037e04940de8b49039e163c23641258282197432c86d3087e53ec03f80710486177c0a190e30bb622b4b65800b024a0a1c1f587bf05e1049687180010846196425c859b05ba16b409287bf01a2191a0f0c00b02821bcc13396cb068e050c871809f03c206f41ef829d0c2a513c667944f0002108c32e85d90cb2260c0e78ba7166a16e43b041e18282099c04f86f30bbe176c00e81410286438c0f083eb2742103a16ec3eb0aae103a133c1410286438c32e865900161b5436c83bd091e5acc9db823f04ce0f7c32e8661081e0b342c8956284cf099c2d68bd884cf05043308659052e0fac0f0c7bf03c253fc0e741438282002c13382dd067a5b2c0648001084619742ec86592ca618c40de81430da653ec29681bf13e1050e0008423013e1d8414e81430bc650da16ec00b0282099c37985df0bb6007432e865905ba1b4ca7d81bf2ca60f7c3b742dd8282099c2ef85db0de6007400596cb013e594c1ef80c90002108c2ec876f0c620e2c0db876084cf0504133800a829f053c71a81511bed053e0a7815b1c05099e32e86f30cb21b5436c83bd28c2123cb5993b7047e1eb4b2981bd07be266c14e94c5237e1dbc10ac5b9189a395c1358db0838b518436c4141839a05020ccc1670a860b7426a41418016085423581411462066439e85910f4e16b4133846508ad06662358591042a16ac005846b028228c41ef8215083615ec39e85ad08ca4f6c4ab845706a6099c4d688f1067a07140cc44578d4e115a20dc58f08d50506235859102810d4e1a9846c86a3096c20741d1a2e613243ca417182e22bb20a0c2150b56002c0e8814082e32b942a78ae2828311ac10a81410e7a106c1a884a101662e0cb07807f00fa0b443a486ad0d6a1acc322820302e21bd220dc46b0b1e15ec20d8a6488d705041f5931b0015085610a85912ca5085600581d104291196928833105c21b243559278842b594c39e800b07be050421e846527ae0a7425080b32c1e1b6c35286ab0b1e4c8c10a446580164f6c20987f1071626842f4445d8d52133c22bd5610db1106e45f841c81f303e44c443dd98521364613438d8d8e1b32198c4cf0a090bde01582f6865303440d342f78cf219f420d94530db50bd6ac08465090a1b5a0efc65b03be0bd20ccc19906f50a46342847508d629cc860421b8a820ca20d8cac711ca2b420a0c00b07c606c414382910502050402e821b0aa506c60d8814100160f8c02e86a710f906c60e6800b0362074619b86f481a71a9c33f95930cc6095406981a703c106c600583e300ba050400583dd07c607840bc867f0d4e1b541c6800b0b5616b49ed86c52b26269c5e98331081e043c2b587f10d2211720a0c00b07c6594a005c1410de619840a283c3028a06c40e68141037a19742ec86590bb6002c5b3829d03a21efc16b82f30c7a080c40142d788de0bdc36c41d1801605040d881bd0cb2197421e85912c7d06c61f7800b028205141439653039a1efca6781b11aca073c0f041b180160504b29805d0347197432c86d90daa0ad4b5989f90b561e020a0c00b036205040a281a327462d9c0e6829d136e4eb41cf8b112b824cdc3a481d105e6192c3618ad683a319ec16b41a3828229040d841418362002c0a283e116ce115c0d88145039a0f84005939b0f7e0d44179873d053a05042cc800b053a0e7c0e6814503a2068c23685bd01722baa0e8c2f30afe02e453281b70ebe24b45cd4141a46e02cc058960f00f6009c3a486ad028207440d3820315d50d4633d86a706a2583a22bc1b1028a0f84005843d0b221cf42c786428363002c22b8b2d0016115c14e827103620514b2993ad073e073491b8b11034628d45d983a92549115eb2981b10016051446d82530e9242f42e6442b8cfa15b436c8253014906c60d8800b07de0a44143814504a6594c10d805c86a31a9c33e80a52d1a1b6216bcb5d0db1086e353856c8363017400583ef0aa6594a005c145001606c40e682d7112e) (ReplayFast.packedGroup 6 0x12e41a988fd21c2166a1a9c07701f605b4248801521910ce62ed8d55178a34a459785f11ad10b7603b816d09221c9c00a865d0de6176432c85db03a20ad40a7857d07e6010436c834305af08fcb5f42b58a4e01da0e8d41900ed03ee44b80770e4e1bcc2ec85df03a201dc00a80fb04cb010416840fb80ee03ec2ba858d00ee124400a865d0cb252ac07583f313a61b64b3f80ad05b6009c07c94f3039d03ee03b8491002a19742ec86590bb61f1c2be89f72d7e435436c865d01f61644168826507dd03ee5af859a80ef1cb407d807682cb38bc71b8d9b04de391203bc72d02ca01dc12f8355054f163c146c729048a310419e92d3004205ac32c82ef242a0fbc04f92f903f24eec113407782ca05ac394826704ae01da133c4b101ee52ac15342578cb206f45b3833d0e7d01de3948165295201dc12b858d05ba03d40b2872910c6198437983c3295205ac00a800108461964a5580eb016653ac9dd886f173a4dfc9ab81cf01f227b474a42578002108c19e8b9d07de07e4a404077837e1ca41228165295205ac00a871d0cc21bcc32c94c1029e0d5409583c3004e040416b80f510c645dc9dd846900ee073c9dc85ad12010596396816501f7095c03f806b01f61cbc3944257802a45320e8c7ad068e07441a241f98cba1ca4a39967e82cb27e400a8165112e048e09182b482f736e46dd817b1b69074614681f882cb27e40df8165002a00042ec859111c5059644b81bf0e5a1ca44fc80150b3605942d585a927720b4444b81bf0e5a097412b81d1173d05961688897002a19740b2874b0b5a33ec9dc81cf15c905962ed85dd2a5200542ef82670cba16c443781650f510be632c85950f0d057e0af815d1c690bbe34183ee82731f44414813882a7390c0a98df684d301240238dfa84cf0a343d5416582ca33ec0a38aad160d05be37985d90bbe5a3c75240158b7e0052083ce67043e395200ac72d02de05ac3948245002a041c32e86610de619641e18355067a17042ca83ef25a6507c341802125f2089ca18813c844f59fc17c416f802a05bc44b40158b7e005408386610de61cb41e182270b2a0d52113c72d0e520054083865d0cc21bcc1e1833d0b820fbc299825d2b4a59fa00ac5bf0cba196439480150b2e06f4134963f2cfd00560b785c10cc2041c37983c30e5a0f143948245000216cc01d865d0bb219642ed825d0db22e7c96d967f08d24bcc21781d1016603acae2828d002a22846c88155039e0d9c11387790f22494c70a8df71c622ef46dd41d18e5a176439485db0cba196433086f307860f1412e86d925b64bcc2178469282e59fc12285df092a099c18c95c506764dfc9eb9151281a0054013822725c2000401d815503a21de4428855a84cf19741f788a104c9097632e8659015603d44418287003e50c444041d18002382c7578eb503a237b2083c16f0b661c7412e85c10b7e1ca439682670b2627e42ca94ab01d652a490a82dd01ea35c4299886308d24dfc9ab81cf13da01dc70f81071c090b7632e86610cb21b6414a967f0165099e2df872d0e5209142e0825d02de16cc38e865d0cb2099c0a794c114ee05ac09594a906aa4dfc01381010e7e0b5c07a8d7110c61e942348077039e52b43a583170192268471c817f1c4101de4f68e971c0a01dc74942d78cba198432c86d92cfe231a133c25d02de0b4413380f5050e09a41f5426782de0b442df87290b82097432e86590db2099cb3f826885a328fca598e1503063762134c597037a02ca133c26904cd089e11382211c8d09a62df87290cba170432c86d9282e507412e816f07d20fac9bf8265028e16942d193b904ad099e2df825d02de03ac2d082578e5219742ed83e926fe104c12b88a51c7238840bd8de484bb05bc2df825f112e1cb412e85952429097ea658b311b36061470a425d912e1cb4a54865906aa1cfc11c8b3082df171c394816f0e5908e614d880a82df05bc2e4865d0cb24584adb81e0843705bc32e86592b6e07240f0c6d92cfd05c6038806b0a1d030e00580c3015216ac50740a9803a002c05480c30d4e05c418395c50786474c0499409085505c605480c30d4e050406185ab0016007406180a902e24f6c8f586a716f65694544880b05a24a946678c59185a2b946688b650dee4d2a0b8c0c301521a9c06f41638d56564cb07414f804201b4095414181ea017caa240df81ee12c4aa240d3829a160a054c00b2636007406191eb045e02a42d58871047102a606980c321c60074005822f024e4f6cadd83850a4e103c05482b12805034e005931b018600742d580df23d608bc438889101a6202c18b817081a7030c00e85ab01be47ac06940df803a08bc438889104ba044400583f113920ce437a82fd06660e143918171199e2db463081b704d205d40c740c3803a13ca054c8910a364f32053c3cf07b62b6a00ec1cd02821974005801d014e10f402e81bd07be02a4518829d0e960e3c37980c3127a2002061c5d90bb618f432e86611452339c06f836909d6030a06fc00108462344a2780850102058a054c00b0282029c02e81bd0bb2176c31e843d003a19743a5889726ae567c206833d2982351c2d782f3289e166428280df19cd029e00e81410cba1984379800b014e06f405496cb029e28c407a8833298224f41a382f119ea13ac169414f87be06f433086f3112e))) (q (ReplayFast.packedGroup 6 0x90c00284910002108c2b785791c1200541ca42578cba196436c81e1047b001400a820784ae29520b8c8f5007d042606489d523e104064d78a5481830004211876128ca178ca33408da4920004211865d0cc2176432c83a5052e1b544bf817114d2191c08086511b2a376c6eb8ddf1bba36d4046826b0211004e00287270bb6177410385cb008254e409f848d160a144c11e8173002e492400a85d9002600fc027890b121200442518105018237ca009c0050e4e081c2e58041091a2c1415385db0bba54e409f842f0a2608f40b980172492005438e80010846197433085d90cb20e9414b86d512fe099c1b1859914d222c40b88647059a12ec08086511bbe37cc6f48ddd0d7e4aec0094363802a224c1714267802a099a153c65d116e12c414e84a12bb9081e0f085db0bba001402095390e4e197432c86d3047a0054103888304ba099c1328a5284cf2a1c12bc0b9135d081e002872703e3197432c86d3002a000421185d914522a1c54882e30ec107862df8005800a1cb208ec36703e21e3a07dc9f91c86376470a8339128e047205fc6f3068e27e419c9442800b02fc0b58005244a005ca548729013e0054133820703c2196439f829b0cc21bcc07d420782d60cf40988267054d0786000803b1d2e387c1c58da51c9a39bc72f847504d601241034165853600042ec8164800b005400281e1037e095c33086f30786196439f80bf29520a6c146c0010846196425c8a5f12da5c1212bc1bf0002108c32c81e1097202fca548005002a176419e8a1d14be2a0c6bf81e9140606f414641e1817e00140df872903c205ac00a8257120a1e945438015112508f600084230bb208f419d836287b700042ec8da51c9a1fd474c43cf8006000401d8423085e0e3c3ba918b0f3227146ca87c11b310e960018e3301c2366a05fc3a50cb202fc39f81bd13f200141e78123002a177c3d58729013e31341ed85b91cae55b46d843db93f20ce48df8a00872b00042ec9456817f27e4002859b092a0f3c09186610de602fc1e1806510160e544df4065800238dc74b8de31c3e369428a8064817f27e4002859b079e048c05f83a483a3198432c942d0b8902fe00a865d0cc217642ed85df0e52489404f824525b60744177940d0fc60cb4485905b017e23b21e7c1bf074b001400a8a4e8747000421186590bbe08f4abe4395813e1ca20f6c001007649243ba95550fa2395c73481ed1d7100162e0800484cf1ca40b58266871f2f440004005800a1cb20b0c00108465c1474a8da51b8a05847494375800200ec3ba9247245638fc70a951d1b35087e71b8e1f1c0a065400084231c6e5c146d287831c3d079614d86610de60e5407dc3c3101503e6717821f1c61001632c80fb0e7e03e4a5483750536000421184b9002a198437985d907860e3c289880b2e0a3a546d28e4d071629844ff81e500090e5614d80010846196425c85d92e0a39345308a1903d227fa1c7d4a9053600042118659097205ac00a81310726168440584132e0a20b4747438b9c6e057474b437581f205ac39481e1044d00e672680391cbd089e2c38589294d078632e865901ea078207cc7290b66089c32c80fb0e7e005433086f30bb2177c2d080c907860dd4a71968f01f24df403b43758e3a0dd433086f30786196439f83490536253a113c2270e510e1e74b8e9909d2378a17cc96112820f344ce42278e3a16cc07d83750de617642ef82f9177e0d2407a86610786196439f8245002a197442e822705ce50c400d94cf039e252a1bac0011c6e3a5c6f194951c3d0be633080fb0de60f0c2d9865d06ea538c4d982f90b4e1d2c20793b906e50dd6330865901f60a5437983490bb2197436c941d07860914307915706ea03242d2874b081a533c67d83f1039e258a1bac65d0cb21b6407d873f002a01da0a9c79302a5057e0af86651c850d9e02580451b950d4e000847308ea3ad217cc65d0cc248cc07cc0c9082215c407c425d80a207c427588c483f3534c6a241d1872a0e4c17740fb8e5a074407d82f904ba0a3207dc58b0e5a07e41cd937f03a21ca412280150cba196412e859d27e603eca18880f03cd03ee00a80fa83f3162c0fc43398002108c3bf41f98cba196400a87290e5a07441139431048a09741f781f905ce006c2cf91d903cf079c4624227848a507460c822725b206f48e280770191074600a865d0cb21b642c580fb80ee1684064407780ee295207cc0150e3a00047518de52496388203bc74f14b1005603b8015039901de03b80fb04bd01de03b81d102da03e424680150082432216ec09f0e55074644b80fb80ee005407c848d053a50d40918bd9037a15d427840f980ee00540e8804101f2097c07d865d0cb21b4c39582570b562402165c265056b240403a8cde83a301dc07d872b01f20744a0c833d04bd074607c959f01f61caca54865d0cb21b4c2ed85dd00ee54e40b680150cc21bcc12b81d1056a0cf4300812b225e0f0c01388c712021d2c03a85ad0746073c4f697091615099668b85bb122103e603b801504ca225c07d872b00ee005432e86590da60b4416d8883070e0b2c4e985b105ba1d2c3e38cfb0b1a073c07c42cb8cba1984a6787a909d633ec16542dd9106197433085db0bbe16c49dc874b0fc233ec16681cf06722adc17185d281f703ec03b8727002a0004211865905ba) (q (ReplayFast.packedGroup 6 0x5b3ca8c80d08183090498740a1800a176c2ec863d2d96226c2d0858701920d54a6095e10f76492415e80a10a0102f6057833d03a1023644d89f9112e0e5201fc005007e02342c98355015e0a1c07a84630106020421f82fa815f001432e85d90cb2176c36c863d14525b02046c0050cba176432c85db09421b6431e8a2919ce513c19e94910a6500fe2c481f913f216cc00280010076197433085d90cb2176c25080eb0db216842cf859d0c7a03245148ce703ce513c0bd82db173e00fc0e7857f09d633ec166811f022a4664233403f9682001600285c3007e12b4002403f807e00140e685c7000900fe3948005007e21cc396403f8e521cb410d80048037000472685e31d31005e00b8231044a397200bce8d044639aa00ac0010bb2287c50d842d1431004e71c8dc7032e3882002c073011a005c39580050922234c00980150de60d141a1816d24150056046801711a6004c32c80150002108c9d9801b280a12a42fc401b8036004c32c873f000a00fc2ba859a807f02349d980170e56027c00284910026196439f801507e6079200dc08d002e1cac121809f000a124446980130cb21cfc00a865d0de6176c2ee85b30ace15e4a9c80bd241604f41f9834304e2058200bc017000a02341208527003603f4aa3401b8026001400b85270cb21cfc04682410e4e005400084230cba1b4c00d9405029e09bc2bb88928037001432c80170a4e004c0604017811a17642ef80130de6005c1a48bbf0cb200140b980150002108c00d81710971006e04685df0026005c2ed8393281a26e418c8241000a1c9c0b980150002108c057848d01fa172c01f813b00361c8413393a10022144c22689531322260449c89110946081409b81c11bb902be04685df0026005c2ed8393281a1964002873f0e4e05cc00084230cba177436981e1015e0d644e98267089a11845038d17056902be00285730b35005e0468241000a05cc00084230bb219640579405020a04242468017007e1d94120823d05f50426002808d048200042118659280a1c9c32e86d305f504160468659015e4ecc00980050e7e09043938173002a197414d84b10da64b648d5812d14a902be0468241000a05cc00084230bb2041408492650ae60d6405781f101fa005c01f813b047b09040b9837f05aa4b64178898d128224c4938852912c107c604693b3000a1c9c009816513a6197432c86d30e7e08f450381f11d2902be07a80ae827712342e5861a820b0014046824102e6004c9d9829b01ea1c84379865922821cfc39385d90bb604ec2b983f312ba26344c882f9020a3a6209dc08d000a05cc96c80f5027612342e587d90b522c1209dc08d00261964002873f04821c9c000865d0bb21b4c8d5813b025b47140f089068213004c32c80c1800a1cfc2df859a811b004c08486610cb2023406084b1053200142e5848d002a1bcc2ec85df0e7e1cac3e5968f0686095c0b68527025a021c9dd857d167612aa12bc6f3068617e2084c0130cc2196404680c109620a6400286f30bb21c9c1d1873f12f60f6c0848527069209c2084c00501821c9c00986610cb2197436a873f02e6123400b85cb0de604241c9839912021d941e1874b06e6103a084c0050182172c0b9848d0afa023425887270026198432c8299074617644bd83db0cba1b5439f801501b216ac08440c180261bcc00282570a4e000421192650bb61774226953901820d1400a865d0cb21b64165826b149d030600280150bb6177c39393671452030454a8a8729c650341324257802600143798257054e0d0c165c65d0bb219642ed86d905ae1caa153c0050e4e4d9c514826f802a295212bc01304ae023444d80050cba198432c873f0db21caca4282950b7e08f45ab826b8cb21cfca6d8bef0eba2faa12bd42d000a1c9c5149367002a0784060c5d91522030454341f1800217646d6946504de519a046c08d000a00540f8423d8bb22f946688cc9225a2d920f8c5270729023611e80050e5605cc0f8848d002e196432e86d500261cfc00a8001084619842ed85dd0b9629a445c94a305320e8c2cd8513089a54e409f808c847b004c00280150de61c9c1a2865283e3095c002865900261cfc0f885630b3507c612b8005047a1cac514865d0cb21b64009873f002a176c2ee953903e2538c8a582cb150d07c612b823d03e1099e32c80132ad1095e11e8a290cba196436c8005002a15bc0f3423d8cba196436c80130e7e001400084230de61764393834504ae536c5f08beb24ca113403a890083cf00042ec8a79152210b45314013800a004c020c5670081004e00984070009004e00981e705ba004c395860f078e00542ec85df047a078cb478a51037a29643c5959a847b004c395800503ce172c11e863b0c1e010400a86f30bb60d1c47a8a4f14a62934133857509f21c9452385172d362922133c5cb02460e542c882ee83cf004c3958013000a079c12bc65d0bb219642ed9273047e1b64b5f41e7800a099c02082570486004c46986f3068e005413581e7037a0f943df82f10b1e44ba0f3c65d0e9619640b783e9050e0b9c20485ad267e1b440f3426b800a099c02082570486004c379834709221984064826b037a0f941e28b49054e163c2be89f702ce2312153c591094109ae4698491002a0004211865902de0a1c25c859b0aea0bac1b6426784ae) (ReplayFast.packedGroup 6 0x23402a80fd02065b2c0098005003a005c32e86610de6176c2ef801b068e0f941e288ad0112023c2cc820d228619d42a08198811f0014af7934716922312044c0050002176c4fc944f011e2a5c53d898b0a2a348a00dc013002a023402a8011037a03f4002801d0cba1984120801b04ba5724169808902e61d92044c9f90b220e52008c015011a015400b80110002108c33086f307de288449e801b11a1004600b80152d96004c002801d013e0b9c327808d00aa223c1768263020604fc08e80010076029c2f9814b02ce05cc008861f023202243ba40a793f207e42cd8495014e000c1e7918b0231029e00281d91c85027e00287fb266502360098005003a005c00a80010cba196436984b3011a391475b8db328ce226c24d8a5e811b00048be96cb000a12cc4418df31c8a3adc7168e591ba63a3420f80450452082200bc01500260014a0d80832312176c2ec8015000a196400b873f2836020c03f809f29f618f400986610de606fc03083c3011a029c12f828c814f56f42c68462811b06fc1a9808d014e097c52740a78de617642ef8bbf00720d0a046c0050016293a01cc5d90bbe2efc17396ff04c6198437983c30cb21cfc00291e72b760c6401c96530cba1d2ca678369014d018600289f905a2023a00bc01500260014a0d8083231253ec00e809f00c1005604680170026196405780150e7d012e48180e6802b001432e8659003a1b542598015039a391200ac0050cb2197436a84b31cfa1f2405e861502063ae41c78eb302ba16e40258014817b001432c865d0daa12cc5149467150d02be00b808d002615940de85d9000a176c31e865d0cb21b6430a829d02d200142ec801d037a177cb4789fd149e08548df409198ba28141e88a98811b02bc00980050cba196404880050cba1bcc2ec86590bb618f436c81c52d6608fc1a1800b011902be0098005003a02360028a5914ae1d6c5274017811a196439f808d002600140de80170cba1964057823502861b5421f9691053a01f49a38b7d099e2312057c005003a081a046c08d0026001432e865901231b5402e408d811a005c00980050de617642ed84912d2254143d6823f001617e2046c08d0026001400e80050cba19643fd86d526650236002801709225a4411f80130bb61764a8280050bb6176431e86610cb205bcb2981a3052d00fe000851508ea000c2dc811a802f00fc32c873f13f2004c002800108461974379859b002e1b54046800b05a20d14640914c802f198401f86f3002619644fc83c3000a19742ec85db0c7a1b640e296b30206048c1a281452672005a01fc013000a007432e8659007e1b54046c9f9000a000404784b31d7237cc28a888d14f500fe0098005003a27e432e85d90cb2176c31e86d92d6601f404081230396197432c80050bb6176431e86d90206005e1d280050bb6176431e81f90cba196436c96b3047e08741de81c50d72000401d838f0f1e1dd400b8799002a262c62692212dee5c0c2dc82791cad004e2e085bf0025006e12080050de633d45a48674802f1bcc1a3942701f50056000803b0006491a009c58b0b86005c009803f002a161ca60401782a60044009803f06a616cc00280010846198437985d90bb6177c12f83c3043e006c04680912bc21eec13480170c7a1ae4057968f01f20dd4a3b82291afd02be009803f04be054c00d80910cc21bcc1e185b3043e0234af087bb002e02bc0534017800a197432c86d3002e12cc15e40af800a17642ed863d26fa578444d865d0cb2260c096840106fa291a053c1cf11d5024633086f3078616cc10f94a904710236002865d0cc2176432c85db0db20a6431e80bc803700fc009801584be226c4fc83948027198401f86f3002a0f0c1a9865d0bb2177c00d94c10aaa35949ab859301220c640468bbf2b7a237c13184eb06d21d2c169801311d600e61c580388027035400940399c6e000c01c408d800a197432c86d9015e0da43a5892a8037005401f83530b660014000803b0cba1bcc2ec86590bb6177c008815300362efc07a80bf2bc20d0c3dd8269014e1b4ca278017011a1dd42898131025e2d5c041802704c602b40f684950a5e4ad42ac89990966075409c83d91c99029e00285d90bb60b3c31e8083014e04c40948593004e53a205fc03f002a006c07a816b044d029e32e86592c7e164c231401b8cc21bcc1e180050cba176432c85db0db202bc31e94a914520a549eb81cf003612cc48e8e98803700142ed85d90c7a2aa459980a70035005601f85b30cc21bcc1e182d103f227e41a980050bb2176c2ef813b177e0d2408382cf0c7a090c24286b9023a0414a6d80bf002a289c5128003092a1d3407c87e10191041e3798349000a197432c810881f304f407c81c70f9a20d42768106827b000401d8067248e21542768e3e827727e400280010cba176432c85db0db218f42598a291d7237cc28a8a7882131b4c1c384b3123e275c5da8759144d041600291a0817b28a448e40a1a3b210c41738a20811b0d4c0028001007617642ed863d289e492467392171d6a1af475c403f800a00fc04680bd0182226c08280a1087e01fc0418587021104b632e85a708621d2a08fca59022b1d3452b4109825616842cf8027019203340e7966d000a00042ec8aff163210b459a40a1811a028405e41058cc215549ab809701de))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc1ce9544825b56848e986410d0a585c24d88f6823b49ac9bf95c5086a1ee408e8add26fe57141e3843501920964b0083f1025a04fe67b8d031a2630e46868cff107218d4302411d878e49ac08e813d95c22b7c09c8ae7154a124c465813b907e112208ec3c724d6032412c960107e20474096c12d02721fbc3d941398c0a2a8a096cc9b1942157c2c241258002530496293f3029202044a44123800203ac0a080b10db61604166411d9972331c6728c3719521614288844b0d3604dc4648013002103260008417013e03245bd81a72ba24b1208dc65f0c12580208ccab507f6317200ac5870029042e000816b0dbd0426000931b2595039e90687b902164f82072d1d900ab00041594015802a16840484015802a00fa01cc327086226b200ac03900aa005408c40398072005402a87410212580ca60859d0e620d543dc841301ca039c18b810719d100e600a80550072046608496032982168439883550f7207cc209831715e100e600a80550212580c3a0859f0e620d5419f87b90bea104c3a78039194e336c91884db104d0426286813080fb2e3c20e405580aa00fa014c0b32b7a01f40144055802a0152083c3d318bd01562d0859d0b3e01540484105a7e633ec44e405580021cc402a937f06ca041420980fb01ca040c07340fb840603ec45484a113750416ae287b9067617d434681050406023c575410580020bcc12c88071441040e3f880eb034d015602a810301f62bac6758ce915162fac6518c5f0d3e0012081c055100603ee35e8203136e128442c405594d622a44dd83e909420fbc10194110afe2d0c57e80551689005601f80150e5a03e6000958281cf2c8c6188b43162e4c7456c40dd89b632a2064d319013d00a607580b101660b240148a38811f15fc44a80eb015e023a00ac015007f16844954015807e005205fc9e907fa28ea03bc9e9080628aa00ac5a1002a08bc0484049860244da00ac72d00021bd4030832f07d2250c1f7929b002a0a24048885902f21b0c401401580020cbc6c883ef04c60fa4189815512ce45ac58f80911446107442c8479009200542f585f71649012602487f101ba278c0bc403f80ee00fa05ec9d1169501de06086570b42196c2ce859f017a02fc03b40c1851656f203bc077011202444db8ad70d86324c62f8ca319d233ac1fe869f07a61c0403940bf87820f0c1b78307061a1cb400080eb073a02cc4e3808f00ed02f600086570b42196c07584a112b61b04058868d00fa00a431383eb00024a6c10b82cd013d029e5878b2715762b3c3098b3e813f105c51040738ce61d3c39d88c32226142c3a391af0dd24cac63c40558e9e01cc58b404b88062e4201fc0eb0b42167401f804b00aa17dc1428077011a131c2bf80a6811b0184396407795e201dc56b89b70d862baa02ac0eb0c1e023404f8055014f029c39640af828e57dc0a440a78002018431181a6813f197c1e087b907860c3420b872d0d62364496d408d800203ac3078b5d2c1e198c8b5824f082a015406a81a7141e0234048c07714b502361478b4a8113023465c405591d60222025c0010b42167c01f804b00aa18dc536408f898e15fa02ac3c701d6183c02a86b10112023c65c8a8f19e1023e046808f19d2336c5d68ca7085a136c05d8f96811f23843a78cd6811b32dc3a78cb281132b840448b3911c22d1a044caef00e723843a78b3280ab01543964065962a181458d406180020d9202ac00125b61bd419783e925363642025c00112b6583a01fcc990073325c3a78c9280370abc0ef4017970e23f200ac2830475004e38d835680231c5c434400587fa213a001c705041500060098003095a0002001c07300031964000873f002a006c9d98013000a002c0088003274e000400b844729b5006e00880150006004c9d380010de6111c1a24017800a006a001c0010cb21cfc01f80150022040c08e80050006004c30a8001002e00e402a9371000a1854081811d00aa17642ef8bbf000a176c3fd944f199e2a5c673937d024a5bfc50995e1065a081451b403f802a001400980010de617642ef800b007e0d0c5df825e807f000432c873f0073005400194a9002203f400080130112000c0b594a9002e0044081813f000a004c30a8001002a0a6c01c8d6b0b5a2fca008c0010cb21cfc0098017000a197432c86d300b9000e00086590e7e004c00a8001000600143798011068a49cca6d801b943a289c3ad8a24802300540008013000600440258103002e001433086f3003627e40fc80610b36262c24a83c304ba0194196803f26e2098c0468e451c860ce438f8a7a811b0f3c11285b91d7100fe2ed829b02ca4924048803f1a45006e07e801a8113090400286f31a7657248e29652809703f400986f30bb2177c5df8123069227e424686cb0bf1004600086590e7e004c00a80010006005c002865d0cb21b4c3fd84b3150e519c7224003800a1bcc2ec85df00160c3c5df83488003004c0e680152d96004c002801d002e000401d84230bb2176c00880c100961854081815f023a513c6678a930ec2000c2dc8eb91cae1fe4115405582be0014000803b084617643fd944f199e2a4c3b080030b723ae41158e568097001400a801101825b2c009801d002e000432e86590da612cc7228eb71cb23a34a33815b0452012a00dc48d0d95004600881bd002a) (q (ReplayFast.packedGroup 6 0x10ea039c08f0b0e167c2ce80dd0e9e32cc6498c5f020e328c38083fd0d3e01ca06ec00d011e161c2cf8423197232a46758c9903e600648db935e811f00342bf808f0e9e3262047c57f0b3e16742c3874f000215fc0af80fb091610ec017929b0292023c06e803882bf108c0888cb9198e32a438084e7260a0062008c69d08960b0c09b82050dde004200ac22f01d61332006c5a10b3a003400a8a5b0b0e167c52c874d14ae49ac5258a49148e01dc05f816f26fe057a0b7ca4d116627a446b9203086a28ac41c8a5280ef01dc9bf830d077e0fc40afca4d0e6a1c4c28888b311b2235c46a92670ed6294450b888726be0c6c1c44077949a01dc39a87130a2222cc46b88d50ed628ac528935f08fe0f1c3dc8a16822b296408a8a5a801b16740064119a53617a2006c00d002a161c08c415d957e33b208cc59f0232050e578966d15d90466000811902ca564c20a814302ba0f1c4f38145034e057ca6083652705057606a815d264a05bc385874d0a3e1d1c46c8ca7175a325c631966919b505be0968c851796357c6998175075d04b6652869f0259050e0f9815d264a33bc67886f7028619cc39d88c30a162ebc22c8c6482cb0fac405816502de1d345b78ca7198a05c4631416f82de32145c48d5f1a6605c634f884082df2db465a91f518c105966778cb9198e31942a6877c8233000408c867f2b2604e612995c522d61a3c352813902ca0f1c13689e682cb05943a6870b175a331465b817917dd0596676812d9756330c64a8cb5080a04b48d7413999e22acc09c8cb91932331c0b28bf082732f346a88d351b1e346c6b08d8726be02ec249844b0fba232a08cc0010232475412c92f90cf258041f885e902720f1c9aa8270827301243a68ca7198a32dc8e48c34809304e45c48d191abe34cc6a780491af904e66528cc3094a04e208cc11902de016e676870b02e2016c65b8bad198a05e65e193690a4105c6385851f0e6a32dc5b78ca7175a331464b854d0a2219dc1248bc3092614f446c8c352bd621dc671416f8e9a05bc02d8ca51756330c64a96850d3e10143f791ae82df05bcb00865b0cbe4c64b1f81a729821fc42028baa82df0fc420b8877194a33845d58cc3192a2db434f88b30bae124c1d088d4823333c42708cef02de0fbc08c8aa119721534663416f800233bc0b896010cb6197c98c963f034e043ca60836502dd05c6399841710ee326465c8b7119522ebc672935f0d4609242eb92c7119505be391818082cb045c466935e825b1fbc9af4119a9822b340978a7711220c541c2812d0e46346a082c30506f100362ce8001002a49ac00681190b0e167c082867f2b264fec8d48165168e2c3c4758b01166e2b6c55d88ff0cde22220b2c16502d327440ae416581aa105433f937f02be03ac98c91d9028a0a5c1a087f082bf10540af8153815e069a0a2c0eb26324764b2241058002167c935816107d6202c0a9937f020a28540a283610e59054e0a98cf082c32c6c5a38b0f16022cdc5558adb09261a7c54e4105820a34720afc41501aa069cacf87f08233003400a811915de0004ac980650b3e4a6c09dc001082e1cb41b2839d0651046600a806501cd04166c08b8b183644fc6a9406580024c6a024c8b3092604ec46c400d800200542c3859f001a0194082959313a204640ae8b0315622b0c5698af515ee0fec02441439a1a31b467f8545176d0466339867f27f649ac48d873b1192216c0ae814307d210540b0811915c22b0456895d515c505761f4813f882a03540a241058b3e0034032926b121a0fb4082860f027e04f45618aa715a62bd42298afa827f0414314860f0e6649ac09f815d13de1aea0aecd031a2634345bb8bf518da33fc28887170ef504fe08286290c1e49ac48d859f0ce61cec46588c323f2444c285813f02ba0ff449b415d8a3a3174ac68be882a7104c4d08144820b1cc436d8a77020904fe56a815319710416ade822e80cb0004935937f086a019408e959302be2294082813f1605041664387b311aa1dac082411da6fe04744778ad315922bd4581969715ed047621a937f08260fac405813f13de0512032c001086a4dfc935811d2b2622940af815d15e2059446a876b26be01920b2c8250a3a1a8455a4161a2062b842168ae682bf07cc1e9878518ae31746298613183905764528419028a1cb41aa93f30205051618b94c116950476935811d101604f208ed37f08260fac4058317298202bc117400d8002167c935811d01ce19fc129959327f6050418683bf07860fc41e3800d1932041446191130a3a3242082c605191d0036000859f023a039c129926b2b2619fc8b593fb02820c341e183c7077e0fc4347891b0ce61cec46488c310b6444c0828143001a1d1a0a1cac5163a2ce45948117085a139a082c00124d6167c08e891b01ce094cac9867f22d64fec0a0830d07860f1c339873b1186444c1df83f10d1e041428e91af197d0416000926b0b3e047448d80e704a6564c33f916b27f6050418683c3078e19cc39d88cb23f221243478143092605140a9860f0e62140c36d8a7701a2128420e810502b723e428a868482a723846ad88bd1aed051669f8d4b26ea2f020a1c6731a4234946978bf70a222a320a0c41707821cb41e3872927e60e7430780d1034e2b8456e88e115cd039e000929b00020fbc08d80e70e5a) (ReplayFast.packedGroup 6 0x94038843b0b160134027926b02b62b940ee868482b723d40a7801f00d602b403681c913ee107401280710876013402785b91dc62464145815b0a6a26d2165c8f5009e02a2162c6a700e50b0e3a68924857b1d0449d89948577403c15acf7103424112159c24f05ce1aac82d42af933a1d444c342a791d2265214dc9a50eae261a147c409051d0416028804f02090a663a889a4852f254c1028938852b1aac0f2428f861a4082146c28d137a153c4da428dacd6152c4e14177808205da082c3930209014e02980510d4a1832145c053009a013c53a42878e32127a142c6252bbd09e63ad8c6083cf079c99242758dc6019a137c7092c0d09964e8826514b109ae35380fa84cb274413283cd147509a634a849309b61302133c0bd0e5909964e88a1684bf120c277872884bb19e4504425793de3262128d20d0825090e18383df241908c61188a5a8483073406141e7886e079a11fc095025903b60768c14847b426c7c6819720c108ee50389ac84732bac1fa8c5e846b045420b42318eaa295a115c041039d05c615c8170844f163c53242258ac601d210fc5ab00e908768f5867b0c664a342f7872b00820e5c2be421ba1c602842074217a64601048974215804e2d3a106c4cf0245082e26785c1090e048a0e0d4bb053a50d45ec867f0381045633d8114811719e401e863324d616249468a092bb2022c82780250aee140c9884209a31a18aa103c5c30ace00320fec5c303c106f649f840307ea3192060c5bb203d017e0de805f0181024604881fc840743540aa40af815e05220fdc62524de502caa941f984da0f020ecc30104960ec2086c149021a07620f8c6a524de46c436a41ef849a1c5c10286ec83db4bec40541e784aa09420f2cb7b059907862df800c83bf058436c41d9a6ae4fcc1a240778cfe01da006c58b0019075e1808117031d07560958416801b170400641d1826e30d20e7c72d038f0cbc03340018002115a0e2c00108b9070600081fa81bf000406f41bf80020e320cec001033902a600080a881870004061405f8002017a0dec00116b906c6000895a83470004584419980021b020c3c00108a1060600089a882f7000454441798002075a0b8c001145905be00093bc82d3000436441658002593a052c0010149058e000894282c30004403415f800227720aec00103dd055600094f882a700044794145800225f20a1c0012c1d0506000894c827f0004316413d8002255a09dc0010f4d04e60008376825b0004213412b800209d2092c0012bf9048e00082e0819f0004067411f8002559a08ec0012589046e000935c82330004afa411580024752083c0012c61040e000931e81f7000491140eb8002564a073c0010589037600092ca81af0004a8440c98002542a05ec00106c101660008058815f000498440a7800248da050c00127b5027e00090bc812300048bf407d800246d203bc00122d501ce000866280cf000437a405b87fe30da018d5b913f900362c485a100190066000929a8027124c00c84db1076210c260400d8b3a00c408a800d0062161c02d8a5b0b3e2964a8f80bf012213f45268a53147627a45248a4b0e2614442eb8699089617f428e870125de235c50b801326fe28aa02dc05b00ce00c408f40678062296a02dc5870062167402d859f14b629640008a4713d2292452580770f364a6c07d811a80b70244018c5a1006101260758152806301240a18031001a01240338073147a108c2c3859d13da105403e809f07d2016c05e8745155e2b442b08ac0813f28f49bf878903624f943f88b4b09421b6a03ec08f0dca11049f2802f0a1a04aa033c0490286000401895c504a60124006842300e619fc51e93fb0b0e16742cf805b2536029c946814080b72c0c5a38b29163a2b143398abc80630124006807d0062050c1f5858700ce016c11740678b0e167c2ce89ed011e1b940b0813d023900c6024814300fa1ae4024800d0b661c742c3951f01ce16742cf83070f724dfc3bb811b0f3658f422093e50886049432d802b00621cc436d84692c02028404f80b106aa461c06b88e7053e216420e89bb02aa288c112960d24c2019c3b4889f0f1a1884225818729da3b140be8f7c80fb0124039caf115d61d3c577404980e6003402485870b3a167c03e80c9147a105406a87f1020602bc0b48001060a0d9449483448193000440583eb045e04fc05895bd05ee058a03ed4c1011e01f433f8a3d082a069c0758145263247644e7407d90160fac0b2884b062d016e05880b30056341a024c00100e600342c3859d0b3e0324024867f147a04e2024c11900924be402d874d02ba04b2024c11b01ba041c22093e52c7a00ac32d80b12c0208bc03e83f1078e012208cc0010231041e00086792c7e198c15d822e81bb000498d808f825e04c4017808e819300042c3859f0b3a0034a8f80730b661c7427e8777253603ec073811b060e1ee43cd963d019211049f28443024a196c01887310db611a40919601014222b41aa841d144626ec06b88e711f2055406e40fb947a571409d40dd80f2089477190192aaa0684966407381ba003403984230b3a167c6748c9719e233146538693142a00648d191ae81bb00340398587084615fc2ce859f196e325c6788cc5194e1a4c2888019107a20ec42d91130a4621e489d8ced17de4dfc61a408f8106))) (q (ReplayFast.packedGroup 6 0x62c836805506f600240238469041a033c4d6847911e1002611682290446263c82c800920b9011e0239193139604dc18c9555283223c2003cae5149e018c0e687f126ae042418b8185000e429402ac16b067a0372003cae5039a293c03187f126ae069c0c28f0901c2015c076871d02120c5c0a58035202e011c02c817502a2026c844822901461de443a885100aa46742a48007053e4b52003d01715ca069c06880cb09a2009c85b93c1000e23c202acae5034e01544d680e323b204e425d84d10a120a2427283c5013a2d62071cf85056e060a070c0e101c6426c85c805582d20cc4a7f84af00a9026e80b81511e1200d40d38a4f0fe20d04a0c88f102ba0634070809b21360024141834f16a9063602b8047242e5554289852f0a6a04c409790b7010600bca77415d845a088c84d80092121052e7848035202e011c57281a7149e1fc40ae83370106052c0b58119041a0dec28989db135a23c423c855d10ea038c8ee80a3045a265c84d4185832a05f477440a3a02e028c8444109830a05fc784405995ca073452780630fe24d5c0d3807b01de019c0ae80dd00b2272408483170b1e25b20c1c34f1845057619b80dc80c72b945278175039a2b940538063149e069c0c482752c5a4fcc0a3814916960124040807b005a009c0559159096e057411e83470cbe465c1e282c917322f5c15087d680c74d5c03181a681db2b94527800b003a0a946c5810d01da05d463b8c23026e40cc0c2818302fe3ba47d08063202d03b6527801d20da0a9c0538ef50316063482680ed1f5d0a9e527801d00160a940868ae5039a069a152ca4f0b5607341524275949e2b940e685ab054a069c2a0808c831309d40bf81891f5d0a965328ccf0186163c6b6429b8536100c1ff8bc685372e542028c468533334c20283fd08062e9462c92f9185909b603280a1082502be05781fd112502be13680af14ad09b60fe887a849301842a340af815e08960fe8a4e815f02bc52485b3044a29444d785b30e7e02e4394860f0c4e294cb4d85ab149908962d980af1492089439f80b90e52183caae829a844b16cc4d740af815e07f44d740afaa7e0784a9f868114a21a244fe8a4909261a544578669092a1ae42828a4f053202bc50689fb0492427473c826d0b72292c11290f4815f1efc0578737049609b414dc58f14950a66a9f82f30c7e47144f4811d007100362e7800c852f0f8c8f5424f85ce093cb23428f862a019a13cc2250e5905c60fe800a827b1d5c65c412983d22d82057c1fd015e16ac62b40af82e2471435a812900d60794568874b0d0254fc29780af00d612542d687f30a0a04f4193412998b216b456891c50252316c95f930710ae307c429934282533154094858f03cb184462f412982e214bc0e691c5015e12542c78c1d18a628ec09b829713d64e84147817910164052063c06d09ee031c219916303c902a60948083015105c613c8c63053207f40e680c3147503c633d817101e21b6214cc58b18c2089c3af8c5e84f3168413c42978c1e18a4b4d8c5c851f1cac394817325b20e748a186da84f309e462c428d87964b3a0afd4c102be04c4097854701064b7a145c5110bae1c5c41b4275a09a060c7e1426d8baa10b4227865481ab035492f8af082a70c742dd832081e303c40a941e78d5647ac3df937907c9077611591ea839713f431484350e5614fc3e3912f07361c82082cb7b020a5aba0e4c6a700ed06be12983e104da25120bbd39f02764f1a0adc75115c9007e00f81e6829f007c13a4129803e2a7a082c01f10e500ce00f80328183007c3f140a9803e1e92043c01f102501e600f81ae80e3007c375406f803e17ca007c01f001d01b600f872480d7007c37d4053803e0c42028c01f0dc5013e00f8686809b007c0434025804a1be4152402592e6405a010c0210b72277a010c0c12081007e48c8025003e0a6c0108994803f00940108051004a008415388f5029e007c026806d00d600940e5804f0516008403882970b2202b42879019064e16b42d5815b015101462c782a6804b16842c58021004a162c2d0893a804b0af44f0402180d61864028806d00d601bc038802100a601e44938025139901e60bb8739055e008448c8025809e01342ce88f500d6007c01280710b0e16fc2c4814f087602b447c8685083a01e428a89551dc5014e028829902ed008600c81770e72008408281c900a50416010805102ee1ce4026804f034e105415983ea804301440bb802100a604144b5874d12dd041647a804d009e0f4c5ff405380a205dc036806b00de01c416189268043014c08288f500da0084094801f045e52ec4db807100d601bca9a82b329561624408805102ee01344b083d3099a07744938923122a11f448941dd91ea0134027828b176602a625e89b080a305dc39c88f500da01ac02785a11232072c0548051051e041414b896107d20be4b1140518b42246414b806d00d6072cb4c828d03ba014214bc8f5036e261a146c9190b4201b447a806b039605dc39c804f21c6013420582b310160fac5d9898683bb0a5c4c8419b9ff6066c7af41c9820a0fa2028c051009a013c15d4177933a23d400f806b00da07242c585910b1e02b40a7822f03ba05dc16541dd91ea163c0a7801f00d61644056858b00da07244fb841d03ba0a3453241dd80d6164403681c90b1e) (q (ReplayFast.packedGroup 6 0x32ca040c0030632008c66b800900c615fc1f2406380124e4c9228b6b19260f5404e806308bd008e0fe800300464e4c922808119922d94646913f1e4d02062c78023272607f418c8003039a05c408c8081022e04f2040c009036e3f041ea80e0804707f418c8003039a00240b8858f0232008c66996c719ba32e42c8811722421f5464c40238eae0c64001858f0232008c0fe8cad022e00dc02081fd039a00242c882492242238c22a8fc5140e14140468a708047163c0fe8003001205c42c8802319a6337464c8cb9198e4afc26f854b10b621fcb3d402383fa00243498757199232346568cbb0baa44fc0408b6527463162001c58f03fa1644523817114b6293c5258003149202bc24984d914aa47ac3d08a530e22052c52680410e524a34307802314a1000e0fe85911496291c0b88a5b0e6a293c18c85a9149a144438987570a96295433d91eb0d5201cc0c38a510766000c18081e914764e8c4fe4187807a545427181db2b0905c60b88043063207f40be818383fa54fc2c885ad0b1e04640c180090b56080c0298a070a0a061642c89c1064d014e2d5858f0b5a164433d86a721c601ac0f391eb0f420b14b1e840f07ca097c12a842100a5060e2d6859103fa293c5248a47015e292c52a85ab00d629349838a5082e307f40b885910b5a16ac2c78183149e29245268a47015e292c9838a5500d629420c1c31902e216ac10181fd039a002408c817f8b5a1644033817f0cf6438c1dd82c482ff07f45038505135a0ed44db417180860c640b8417d8016295a021c1fd008605fc52740438e3a00fc2c7817f14aa05f40c1817d0d4e00240bf86fd0e3a07f42d5857b149629343868511030a4a9c8e285ad147628345248737060202ec1458a53041e1d2c12681fd039a1a9c33d831907e203c47c08dcf0b7628cc54d8a45078e07b4a0a848f0c4a070402141858a220c641cf89d914563a2c743921910ca4d0a0c1c71d0b5622fa0bfc1fd02fd05f60fe817d02ff1c7418c800a82fb1c74118415d8d56077a0a3c267082502be0578a4681c707fc9f3872a81031c4c288870925dd00be0a38149010200bc016821301c500fe01f815d0ebe07f4113415d807e05740be8b6c82bb098c004817f097600fc35c8a570b16333c0e684dd036e163c2c88c950a0a0274787801d02b905fe35c817f087a167c3a98d3482ff16b4652417dac8605c60b88a56807f1ae401f805c801b00345f9416982e61c9c49a405b880a016a025c04b175d05765e48b830f3a26da0adc22f096226da0acc17503ad054628290c2828b0744662410f94b6043c515411380da1b6a004c1450b5a00242c78aef0b0e2b94089814502a22bac35380090b1e2bbc2c68add13d2161c2d5806b15c62b9c0ac88cb2d0a1814560806511d5056656f8add15ca002441f884923d249dc5528ae90cfe18a43178fea82a300242c3858f122d051657880090b1e2bbc2c3815a801305145778159001216b419a400982ba05a40ac815115ba2b8456f800900d62b9c98385ab15c500260ac8145001105760ac85b3028a05720b4c15906e205160a2815983fa2b920a2c5b3039a27a40b4814502fa05640ee80c282fb051457881690b6607340a88add15c227a457185b10a961d5c57586a90cf60a5c552963f013a02845638243037a104c79880cf0fe105162d981cd02a22b7457089e90b5616b4571817d15be05142a584d915d6141403a8b75218505f65708ae30a9605a42d981cd02a22b744f485ad15be051426c8aeb0a0a01d47fa90c320fe05fc0be9105102a0f8c3ce41698b6607344f4815115ba2b84560811702d204642d585ad028a2bac282807506d505a64f48ae115e2060c0b48ae283071cd42d9800b15821c4c3ab8aeb0f422ba42eb879702f70bf403341698b66054456e85a9028a05620a8c59102a22bc40fe8a2f15c905460a881fd15ca2b842c88aef0b562b8c3ae8aeb0d4e019403b8ac1154a4d3c464885b08f627a20aec91715d505665338aea82a316440ae8ae302b20544575867d15a207f45728ae115de0dc4871806b07e22b9c162866d048e17b4560821b238a23acaff8ac682bb16ac0accaf103fa2b943a8859115dd05460fe87e4828b162c56f8ae115ca054457885ab15c64c1c573806b028a44f20a8cadf15ca136424987410eaa16c457691eb0f42010401b824915d21ca422287110385052e28892770896152c8f64145803a27a208dcb49295a0ae433f811a827707f40614139837a2b1a087c3f7147504261f5806507dd03de3ae8a5481df1d6c52b405380a6019a076d0bb202e14d485b40e38c1a564430540638496018c3b9827681c31d5c5b840bd817a4e0a06ed37f00b21092055c303049a1a7410285ff245e4f0c44c81a128a1028e0ca85b51f01026e1ff81ee80271a54009406f83122d2a019c3b70065015e269805680c70f240ec405982da061a006c5cb0019015e077814480ab06c44fa404f8f6218cc3954047809e01bc398400f8e5a003c3954045a62a05ea01bc0410e5900d607b804c801328bc5784007839a001c076871d15ca293c82681b50366002409d8faf0fe2062401b80a716963d9c0228275075201249f981470292043c25a808100f600b40139075033202ac28a8475232e41840ac92168013293c572904d036606d438e81a72006029c77a87f1006a) (ReplayFast.packedGroup 6 0x2760a3826703a9026647881a70b6a133c4d6408f811a00a2041d64d08290016002802983fa163c53281cd0b5a08c40fe807e800b163c00280f90e5a033c002c0050b1e16440fe80290b5244bc53e4029813616b48f58028800b16b48f58005005307f40804005800a07f40e69393053a08ba002c5a903fa073400289c1045e00a400281fd039a16b40018a17149e4e7c08689e909a21ee4209810f149a23c44d685b701d900a600289c103fa16b42c78a65013608c2002c1fd039a16b4002802900ff04ec21e4029805207f40e68003142e06a41c88155017a0272014c58f03fa001453281cd0b5a00a420b807f01aa1f4a03fc5ad03fa105c0e69349013a07f46c5800a805307f40e685ad0b22000cb2680290826090c047400583fa07342d6858f0b22000c002964d2af2547c03f802908261ee450b872d045e0e740594029805208bc50b89e9021a069a03fc6b72c9a07f40e68591000600649cf83ab142e22ac1178aa1215a3f040a1851503d638a2002c5ad000600149cf8a1700fe006420a407f83fa073400c80d500dd00160fe81cd0b5a164420b8005013201fc041811d01560354200934d015a026a002c5ad03fa105c8f581cd05e61fdc08e8005015701bc04ec1a713d100162d6800501a902662d684170b22000c04c80d50802026c91f93170fbe2fc204dc1fd039a08ba04cc1fd039a02640378003142e021c0d4409983fa07342c880ff00de01244f4408f8016285a016c3fd17a9006e00d8081005a0a7c1d3929880370e9c3a8802d011e1f6c040875d0b661ce42f48009180a006c04c84990c521cac11b90ca813309340048c3723ee207c3f587db074e0a7c20c8ce50d3a081438c90e9055a0d7c10c80b502664ce4b44401b849a0e9c6028c3723ee207c8fc87eb17e2268c4cf85e9053e0f9c131867f0036339434e820506b602ac1548287055a0e0c1c08471016e488200dc49909fa006c303408f811e071c01687db074e0a7c20c87510e720262047c02d0fb60e9c14f841901021d4439c808f013300242d981f3039a5b1c855408f8bd20f1c3ed824d006e30dc0048cc7013604dc38d8ce504020d7a040c75d0ea2010c6754063904204dc0ba81b727a5010e3ae8aeb0eba0e9c016829f125e328c61887bd01ed00b63ae802d01422fac1e687390b66240412685ad0012328c1fc86a301764e1440f88490bda193426085bb2c4e03da016c02d0ea216cc126829f074e1ce4b2980d501422fc42f6866d19ba18cc01e872b03c60dfc6a4402da1c60fc400485ad0eb616cc050802d00d605f2016c739074e0994126802d02ea285c5ad8a50805b0934253881f10462124467860517ce327c2f686a30176284432685bb0981004e00992ec804707a43388707103e20743f387fd24aa09cc28c832b02ae460a00bc30107fa0eb2009c1e90ce21c1c12583c90602207c40e92670fce1ff488b925504e614641958477045a2062001c043063207f4001817c800b094c34481fd0b62040c0d7400382e207f40018009000a1a0489e83c70026008c6698c591e4e1cd4180817507fa0eb440e87fd098a0dfc3d18017199609bc65d4023800a163c2c8831903fa004c00181cd001205c40db802d18ca32e40ba8117004500b6002858f002644f41e38003005a315403187a10dc100b60018319001206dc002858f002644f41e38171022e00b41fe8158805b44f40fe83e5039a02440fe875718be087404084131f85008e7d29419011e04c40cf926b0f5d004e0018005274600b434081fd0632073400485910b1e1ffc0588013195a43c457987570afe1e84319803d24d632c4a05951f0bf5004e18c80052746000c01681fd00120264009802316c902662c881fd0632002464680238eae006412e857e8027000c08b8319000a4e8c2c8858f00461a043ff80b1005a44f40fe800902e2027404c80e10846004c6668019053208d4003401383fa0734766800900323b2c14c8007032e0edc20b801302063272070c31925d6586c3e1806681334e8c2c886810b1e1ffc05881fd039a06dc766875728324a342bf402d8d0207f418c81cd001205c466996c716e216442c78c9919721ffc04e811701623b34011c08f025e00b44c94005800605c401191eb078e00149d1809919ba2dc42c8858f03d232643b68cb88133163c0018099000a008c8f583c70f4219ec070858f000600149d185910252044400c8c27227e30ba094c01916a5044600c8c2a81c3002439a93a305fe100c38a85910222175c28e88d701c21ff409e8129195d04f6262879706fe005c5b181e9197904465b48cb119aa44fc64840e191b2235c41f87e70ffa5a1c6448caf16c247a427a8c9b02562e8a04ccf2703fa332400293a316ca595c0014005804647ac1e387a103fa000c00481710132334c6658c590e221a64180943f000a32742d48cba813305c418c8003004647ac0fe83e501020f1c3d081cd001206dc0708c6518ba147446b88d510b61ed42c78c55022e11ec0c98c57013216a4020815f028e1fc2070c319001206dc0b88081060205d4995818f104204443db81910132038420a86ab049e0b9c078820881c307f40e687f0810303ac06a4063860200240db83fd2656056441188dd0a3a163c658402383fa000c0048171004633ac66682e319ae018c1e3808127464e5462f81590b1e)))) (q (q (ReplayFast.packedGroup 6 0x8e02890e301d6008c0148259022d008e87180eb16e21aac35c829f00121c741a6807119ba0374632824b01422fc418080230762296a06ec6ab01b901463a0800907fa1014201805102ae31640a18119025230b20abc741005501463a8875500a200241fe8751080610143a080bd0286046408081298d5603ac06ed2d101564c5c03880dc81cb08bc00d405780ae039207ec74d2d25021e054872b091a021a07bc625050a08ccaa940ef84b6053a064c0c9056a06540cd40c9a01e3fec0cb8f4a817f21b44bb8bfc810b438c33e815c808f14143cf918901fa141c04292a70ece011c061803c8117090401ec157149d006e0fe8a4f01da00c452a801b01dd00c611286b901ee03b200dca3b007a28340188a4f003603b201ec0eb01da1aac0388031149e28ec3a88a5b14a227f48e286ff14564d2c4f4403181da167c2c48a49148e081c5268a3b007a29442ea86ff006228ec09e84930b4204a405f80eb0d3e46bc3738a0c8063124c339873b1196230c2d0884922263a8452d88b3141a1a7c1f89341006100f601e863326e61cac064808a82b3033408080b7002203fa0abc0ef01d9044e4158cce81a7044c0694035aae20a4c9c38be32bba123c01a404d892205cc0264155822601b496c8730812b282c04a953c8213104c09284168007000c0844145800605120a8c00303c9052e00182648113000c0444147800609c20a1c00317190176001805c827b000c4054139800625b206cc00301b104ce00181628263000c47d412f80061842096c003120d04ae00183be8253000c0f9411980060b7a08bc0032c0104560018fce8223000c66d410f80060faa086c00316dd040e0018c968203000c61a40ff80062eb2078c00319a103b60018a5881c3000c60b40cd8006338a065c00318f902f60018c62816f000c65340b180063312057c00319e102b60018ce88157000c1f7409d80060fb2049c00317dd023e001859a80ff0e746c8850680b7000c1f4405385362b92028c00319d900ce5bd80932cf100b600188308057000cb2940258006240200ecf491f0214d47be4005865e1cb2001c00503fa00740048591005601440198a070a0a000c01281cd2d8e014a001c03300a216440048005005a07f40e68003000a16440198505140e00ac00e805384da42e2001c03300a2000c435403380560014019800900061ce48f587a1078e014c13183e307c258ec5ef8025142e2f54388817b287d014e028802b0b22002400e805314b6009464c8b710dba14dc632405380661e8400280510b22000c00e805317ba285c5f4851d22262f7c41d91e91699014e0fe8033005600140ee85b080a300ac01981fd0012000c0028be519a6327434f8a4f00a21e8436e8297199631645b287112265014600281fd0b22000c5f28a0700a2590c5b2405183fa001400485910056334c5278c9d191a44ac41d91130a164d848918c2d00323162015c58f006616ac101953f0b2207f400480050056293c0288a070a0a016c6664051806607f401585ab040654fc2c880090d4e438c03580f12242238c342402b806616ac2c8800500a619ec01587a100d61b74162821b04be4484033825b08420142029c59100120074029964300fe29546498b6b0afe14dc62f407f83fa00142c88505140e00cc2d582032a7e0024057805b80ea1cb407c818480a700cc2d582032a7e00240018091030605fc50b40338b1e07f411381cd0b22002400280330af622fc02981b70186281c0a8405383fa02bc5248a57149629345238a55260e1c34528814b15f2294a019c1fd044e16ac11885ab03fa073403f402d836e02bc171402b8b56080c2c880050cf6163c87186a700d61e84b1e825f01221084029803305890076015801d015a00b200ec5ab07e20074a9f809c803b07f4047801d005627a40018a17014228ec1fa8a2a8057023c0fe83df0056007402d402b83fa07341f8802b0b5602768718591040602aa015c3f1003207f404781cd07c20f7c00285b10082019c18a83b914fe163c097873d0b22023403980370e52151c301839d1b2207dca8f8fe301661184b0d802b25b6033408a81a708022e04572408f87e2023c04e8177266e090c014409d811e0fc46c5809d015b0284014409d83fa023c2c881cd07e2027406185ab01420434055c1fd000a141411d8008813b164400280af23d62952016c0030059023e002858f0b22016c0fe91eb0a0a073408c845a80b7000c50b404b80b6012a016c02d13e5020e5908a4e80b308e4618402d805a0092014c1bd148604e2012c00317e100162d48029000a1cf42d6858f0b22023c041809d00b20094056800903fa085c0e680ab0356069c4d6823f0196593409583e5037a095c05084df186102b60b38154815707f440d81c514ba15f202cc5ad000a1cf4041808f03fa07340018a1713d202841d481a7038a0402012c5ad000a00a42d4808f0e7a020c04e858f0b2200240fe81cd036e01640fe8217039a0ea402481a70fe2133c11f80cb025a0afc0e28355135a00941918c30813b07f45728a4f05320272041c083082e04ac20940838142006404183e4813b07f457281cd000e016602c82030fe227040d3408f8052001439e81fd039a16b4001809d011e2b945278299000e028400c83ab2c6e2f5a047c08f0b5a001439e8029013a07f40e680990011) (q (ReplayFast.packedGroup 6 0x5402e80690036002c0a680a106a1006e033805d077601ca00ac081001216b42d5801b001600e400a805b015a080c39687bf02660e740ab80d1005f051c05f40158102168401e801b001600e41d4858d010200242d6802f0b4202b42b987bf0266055c0a380e3017e02d409180d1002a0e745278153142d02062d081cc805f006c017800b0302012402dc5a100790126085872c807b030c01e402f8346006e2d08065005e006c024852700b50126032801b00ce0c2405081cd01861cac07b968f00060d2a017c04900ce01942d081c7066614b4a9b80690b5603940b480df00be00ba024c0670612028403285a10b1a04842d5852b0a4a006c004805b038e073406180e500920384054876301ea029c03480f7014a04ac207405b8e5a056200cc069028a01740448019021a04a4033843700b64d4c09f814f01de039c04b405b811203340ae4053899612040914017a6fe002a009c053000d002e02d953f0296006c0048013209605d40fe800b002e08bc6b29419017e4a9410682152a79005e004801b2a7e052c009904b02ea07f400580a7002e02fc855812f02de459c1d480df2549004e0fe8012802f002482581a5014e3dda005c00b0195004e00d8009036e0454005cc590036002c00980170012006c0ba808300d601441f88be5051a208c46786051991005e004801b02ea004c041803f00a20fc45f286670e06569c146401398b2006c0418be519a600240ba870307fa1d3c07e874d002e207c41187eb119e2374b42851d02be1d0c38a808100ba01840318d051356004c5b94081985a332c05780810262050a0afc7470c921cea07bc0ad016e103a015c02b00871684021402b83fa00aa008c6b90021006607b8018810b021400c4087810e00620aec1fb003105560aa8018806b00d400c415984820062069c0d300310426084801882af072400c403380660062082c105003105461358018829b0b1400c413b82760062027c04f003102a60548018818f031c00c41498396006203bc077003105161428018826f086c00c413183e20062095c295003104a6b248018824b28f400c411985ea0062000c0010031037e06f8018822f06fc00c40fb81f60062089c19d0031003635c800c8187030c00c411196f60062086c4390031040e21a80188203059400c40c18182006203cc079003103fe0a6801881e3182400c40eb824a0062036c06d0031038627e801881bb476c00c40cda742006205dc70f003101ae0358018816f03ac00c40b1a54e0062057c211003102b687180188127126400c408b9f060062044c62500310206314801880fb1b3c00c40718d560062034c6a70031018e33f801880c319f400c405d8cf2006202cc6390031013627f801880971b6400c402f8db60062008c04b08160044026802f03fa2e92026c01101fd012e0fe801100321d2c35a804b174900e62048128802307f4008402f8eba0062008c04d00a200443a4840907e200642d585ad043e019402e803900120a7c00c82f30eba040402c80b7012602c40ac810d06ba1fb417f871b005e1fa43b88dfd1c0240b429c85310de1017614f80190262006401cc07d00ba006401c875d016d00e600c82e50a0a002434b829f01761d7402c80930162056408182ff0e36470c01791490a7604448208e0d108e14c41c44011809a01443a4840907e20a7c00c8ae500720b6446080f1130a30b4ae2866717ca1c0c17f85ab0b5a01f465d8c9d191a04dc05d801104d2332c35f8847108a21348e1882f10121dac3e28cc90bca179c6389685035a10a424b4039807201945f24039851e0134028840901e22b9414f831900720bcc5b283d70b56052402c80ab204d00e6026805108120a3c3a4801915ca07342d581490b5a01f428282e50072256202ec75d0201016600c814500e21d7409b8cba809b00fc00c404381160172012c24500990066004857f18be01846608aeb015a009400c834d0b4201640318ccc804b009402185870111018e00d8063093901862d580ad19d61d442ce8ccc8033018461880190b0e009200cc5a1199a47145d480ad0102006462f40619966010e5758043015e16cc01285ab1981010e05680af0b661c04034802500a20fc42bf8c5f00862ea42068c31268a4d2caff85d50bae2dac0a58cd703ea018205ed3b9017d02be0fe8ccc80c303343ae8cde80a34cd4871805100c202bc3ae8043175102be2d581fd017a02bc65d40bd8e961acc0fe8c9c815f018487181fd0e3a481499a85ab00a2333403a80dd1996112c00483f9002201c40899385103e1fac424832480c307f407885ab0e961acc05b80b121c6018426e80ac80c3481487180cd0896014499a80ff049a0e9c3a5868f00120fe400880bb0202130c0508847108a21340a591b3223a1dc445e88b505561afc070405180a200242d5874b0d664cd49028061069a0564058406180a2438c0fe815127360402028c05121c607f408b4051a1c607f4028812f18f501460fe8ae50b561d2c359933521c6481464e8ba5199632ec008939b00e1012e3ae80fe806f018401b402380a2002401180af266a03fc1ff83f902024e6c05e40238046046487180090096074c06a4129861a04aa08cc0230012009406e83ff07f201c408b939b18b1045e004875d0afe054206ecba90eba2e92038c4891861008e01193350049) (ReplayFast.packedGroup 5 0x135c09680a1003a018400483a900ae04240d3401d80c2028400b858d0116012c0338071060e047c06a841100de01042d8401b839a006c00e84d7000a007c0308017018600240128b81014e00cc01080370225009600b80c30012001414c8025000e4dfc0e9800a804b001400b80c304ce042200fc009002e007413d822f053200cc037810112f1007600b80490185006e002812c803300fc09d40058b56010c00080110016019c03a80190b1a00140e68011002e01d4028872d0e9203e436180e500be2b5a00cc5ad05ca000200bc0ed03fa293c3a880310002296a00ac0c700b201e2000c5a10056000400c872c800300040588019002e00f40a0914c800300540a880610b564fcc2d6801b003a4ee4000820b0129006e9d38104802b16ac9f985ad002a01941ce914d0f7e034400f4015802a570c8a6803c802b073400c85ab0b5a02b42078025002a01ac890814904be108405b80a927e6002401c801b027200b201cc0c5029d00b608780be804b4fcc03f839d024a45340aa816b0071007e004801b015a01a4032807701b202fc1da8066803b005400d8a65015a00240348151003a01dc03283b701b202fa00ec0ad081e0214060800a8037006401e801b26fe009200dc03d003e024c03580ad001216b42d58019002a01a4016895f01920084ac0801b009a0544054800b00ee0edc017401b80120084b128685052200ec00d80470cd6088400e81bb037216e496482a31eb606547b7401d8442007406d82a32592154409a901e808f01f40b08047081d00860108327033e0684051402d807a0064046401f803e00f2012c0b10015007e00c872d00ce040c0744019802a01a42d5857b0f8e44bc00c8151003e02ec06e8a85010e002a00fc01902a202b400f83bb00cd007e00a85ab0af61f1c89790d90032035c012806d02da007c0568107081616b40274019802a16ac897857b0b5a450c01680d302da03fc58280ad003247141d48125081643643e3804f8072043c027401b803632aa01cc0090296027405e80e4805b02b400c82b1022e00542d5857b00d616b489790d9001258748a180ad0032102c8e2812507521f1c08d872b160a3644033817905fa0dfc05683f100d60c9c34280bf005a04e41ee801b26862034638401b991610b465e4019802a16ac897857b0b5a03448a1806b2c3a002486c80ad003203fc0698b0502ce05b4033801b003f04dc005401b876a23e41748685017e0c7c0328be08033005403485ab225e1f1c178801900ee002a00cd5c5026d0056056801500ce0174034801b00160284184830b029a006400f8039029e098421b8161084216ac2d681188073))) (q (ReplayFast.packedGroup 4 0x4f405f800d0031003e002800b00020f040078011003e4f5c00480f1028e027c00c80be8023001400f80f301e20112007c0070135000600380050cbe003c000801b002208ba00dc0010cbe0014008800f0036001c0f083c70002043c1db80230fe10006007865f000a01dc05b802105020004003801f082222943f84021800a197c03b800b001e006c003822f04fa09fc02a839b0069003e00d81fd00424e9c0074021800a044408293cf0e5900460528032800f07f40e6801f26ae00740088007019e005600481a711e216d404c89ad0b62014c2a3400780220074004801f0532001a008c005039a04ec0488005039a04ec00e8011003e008401282c7058203ec0478527024e438439880150b61009600f841680430ccc19e8250803b00140004011839a007c9ab80050012007c2098417016e000c3dc802e800b07f401f8005025a02e40084019803e02cc03d811c802300440e7800a800b0074002801900160ccc0334019825a00143968279023d003600c815a800b04b400885ad000a073400680e4800b00140e689b6803707f400d401f80ce0c34182800a803b0044096401b807e056200cc017039a006400d81cd002e001426b801d0016506400f80ab045e04b4075803303f1007e09682530d1603ac089804103f1007600d81cd000a) (q (ReplayFast.packedGroup 2 0x2400180630002001c00f801d00165714452841100de08ac089400b800a030c00e80090006018c000801f001607e408984170026010404680148013001405b80038006001c04d8001000a00345e480612a42053400f802726524f5c004800f26aa04f40848029179d00369eb80090002003c9aa800703c2) (ReplayFast.packedGroup 0 0x2e07f40e680050186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39435 : (runProg 6 (evenMask 217) (s39435,get4 s39435 0) p39435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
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
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h109 h110 h111 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u105 := (R u111 (R u110 (R u109 Z2322 109) 110) 111)
  have u101 := (R u111 (R u110 (R u109 Z2323 109) 110) 111)
  have u77 := (R u111 (R u110 (R u109 Z2325 109) 110) 111)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39435 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R Z7178 u77 77),(R u1 Z6 1)⟩,⟨Z917,(R Z4758 u78 78),Z917,Z917⟩,⟨Z1571,Z5387,Z1571,Z1571⟩,⟨Z2639,Z6187,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z171 68),Z3761,(R Z7386 u77 77),(R u68 Z171 68)⟩,⟨Z1110,(R Z4872 u78 78),Z1110,Z1110⟩,⟨(R u68 Z1851 68),Z5582,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2784 117),Z6502,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z387,(R Z4022 u78 78),Z7718,Z387⟩,⟨(R u57 Z1242 57),(R Z5000 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5677,Z2073,Z2073⟩,⟨(R u57 Z2952 57),Z6780,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z657,(R (R Z4436 u32 32) u96 96),Z657,Z657⟩,⟨Z1396,Z5154,Z1396,Z1396⟩,⟨Z2292,Z5862,Z2292,Z2292⟩,⟨Z3372,Z6941,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,Z7205,(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z4794 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1706 u101 101) u105 105),Z5422,(R (R Z1706 u101 101) u105 105),(R (R Z1706 u101 101) u105 105)⟩,⟨Z2691,(R Z6258 u77 77),Z2691,Z2691⟩⟩,⟨⟨Z250,Z3800,Z7432,Z250⟩,⟨Z1134,(R Z4902 u78 78),Z1134,Z1134⟩,⟨(R Z1946 u46 46),(R (R Z5603 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),Z6581,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z466,(R Z4100 u79 79),Z466,Z466⟩,⟨Z1302,(R Z5023 u79 79),Z1302,Z1302⟩,⟨(R Z2161 u46 46),Z5716,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u64 Z3070 64),Z6823,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z716,(R (R Z4466 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1443 u96 96),(R (R Z5236 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z5982,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3420,Z7044,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,Z7278,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4822 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1763,Z5472,Z1763,Z1763⟩,⟨Z2715,Z6329,Z2715,Z2715⟩⟩,⟨⟨Z304,Z3868,Z7469,Z304⟩,⟨Z1169,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1169,Z1169⟩,⟨(R Z2001 u47 47),(R (R Z5621 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,Z6719,Z2878,Z2878⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4264 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1331,(R Z5051 u79 79),Z1331,Z1331⟩,⟨(R u111 Z2222 111),Z5768,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3211,Z6891,Z3211,Z3211⟩⟩,⟨⟨(R Z779 u32 32),Z4609,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R Z1497 u77 77) u125 125),Z5276,(R (R Z1497 u77 77) u125 125),(R (R Z1497 u77 77) u125 125)⟩,⟨(R u111 (R u110 Z2482 110) 111),Z6054,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨Z3464,Z7072,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3715,(R Z7334 u77 77),(R u4 Z155 4)⟩,⟨Z1070,(R Z4843 u78 78),Z1070,Z1070⟩,⟨Z1814,(R (R Z5518 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u117 Z2748 117),Z6414,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,Z7579,(R u4 Z346 4)⟩,⟨(R Z1208 u32 32),(R (R (R Z4981 u32 32) u79 79) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,(R (R Z5644 u32 32) u96 96),Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R Z6748 u77 77),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4372 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1368,(R (R Z5117 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2270,Z5815,Z2270,Z2270⟩,⟨(R u64 Z3285 64),(R Z6920 u77 77),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4720,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1535,(R (R Z5342 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2560,Z6126,Z2560,Z2560⟩,⟨Z3505,Z7118,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7182 u77 77),(R u1 Z11 1)⟩,⟨Z940,(R Z4765 u78 78),Z940,Z940⟩,⟨Z1592,Z5404,Z1592,Z1592⟩,⟨(R Z2660 u123 123),Z6206,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z175,Z3778,Z7402,Z175⟩,⟨Z1117,(R Z4886 u78 78),Z1117,Z1117⟩,⟨(R u68 Z1859 68),(R (R Z5588 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2788 117),Z6514,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4028 u78 78),Z7770,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5007 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z5693,Z2079,Z2079⟩,⟨(R u57 Z2956 57),Z6784,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z664,(R (R Z4446 u32 32) u96 96),Z664,Z664⟩,⟨Z1418,Z5190,Z1418,Z1418⟩,⟨(R u110 (R u109 Z2376 109) 110),Z5869,(R u110 (R u109 Z2376 109) 110),(R u110 (R u109 Z2376 109) 110)⟩,⟨Z3378,Z6957,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7229,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z4799 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1724,(R (R Z5432 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2697,(R Z6273 u77 77),Z2697,Z2697⟩⟩,⟨⟨Z264,Z3808,Z7439,Z264⟩,⟨Z1151,(R Z4917 u79 79),Z1151,Z1151⟩,⟨(R u110 Z1961 110),(R (R Z5607 u32 32) u96 96),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2835 117),Z6606,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4120 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1311,(R Z5028 u79 79),Z1311,Z1311⟩,⟨Z2177,Z5734,Z2177,Z2177⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6830,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z728 u47 47),Z4486,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1450,(R (R Z5243 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u111 (R u109 Z2438 109) 111),Z5998,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3427,(R Z7056 u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7296 u77 77),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1773,Z5494,Z1773,Z1773⟩,⟨(R u53 Z2721 53),Z6354,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z323,Z3876,Z7491,Z323⟩,⟨Z1176,(R Z4954 u79 79),Z1176,Z1176⟩,⟨Z2009,(R (R Z5632 u32 32) u96 96),Z2009,Z2009⟩,⟨Z2895,Z6731,Z2895,Z2895⟩⟩,⟨⟨(R Z545 u79 79),Z4286,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1339 u122 122),Z5069,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2242,Z5780,Z2242,Z2242⟩,⟨(R u111 Z3257 111),Z6902,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4652,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1505,Z5303,Z1505,Z1505⟩,⟨(R u111 Z2489 111),Z6070,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3470,Z7077,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3721,(R Z7343 u77 77),(R u68 Z159 68)⟩,⟨Z1087,(R Z4852 u78 78),Z1087,Z1087⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u53 Z2756 53),Z6430,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3986 u78 78),Z7588,(R u4 Z353 4)⟩,⟨Z1215,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1215,Z1215⟩,⟨Z2054,(R (R Z5648 u32 32) u96 96),Z2054,Z2054⟩,⟨(R u57 Z2922 57),Z6755,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4398,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1373,(R (R Z5122 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2275,Z5843,Z2275,Z2275⟩,⟨Z3327,(R Z6924 u77 77),Z3327,Z3327⟩⟩,⟨⟨Z882,(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),Z882,Z882⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2585,Z6142,Z2585,Z2585⟩,⟨Z3539,Z7128,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,Z7190,(R u1 Z15 1)⟩,⟨Z961,(R Z4780 u78 78),Z961,Z961⟩,⟨(R Z1601 u96 96),Z5409,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2667,Z6214,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3784,Z7414,(R u65 Z202 65)⟩,⟨Z1122,(R Z4890 u78 78),Z1122,Z1122⟩,⟨(R u68 Z1864 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z6538,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,(R Z4048 u78 78),Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5012 u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),Z5699,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),Z6788,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4452 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1423,(R (R Z5209 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u110 (R u109 Z2382 109) 110),Z5927,(R u110 (R u109 Z2382 109) 110),(R u110 (R u109 Z2382 109) 110)⟩,⟨Z3385,Z6992,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7242,(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z4807 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1735,(R (R Z5439 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2701,Z6298,Z2701,Z2701⟩⟩,⟨⟨(R Z279 u78 78),Z3835,Z7448,(R Z279 u78 78)⟩,⟨Z1157,(R Z4925 u79 79),Z1157,Z1157⟩,⟨(R u110 Z1965 110),(R (R Z5612 u32 32) u96 96),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2845 117),Z6634,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4140 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1316,(R Z5041 u79 79),Z1316,Z1316⟩,⟨Z2191,Z5744,Z2191,Z2191⟩,⟨(R (R Z3104 u122 122) u128 128),Z6851,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z758,Z4528,Z758,Z758⟩,⟨Z1472,Z5247,Z1472,Z1472⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6010,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3445,(R Z7061 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R Z7300 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1789,(R (R Z5509 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z6370,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3880,Z7504,(R Z332 u79 79)⟩,⟨Z1180,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1180,Z1180⟩,⟨(R u111 Z2021 111),(R (R Z5636 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2904,Z6736,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4318 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,Z5086,Z1347,Z1347⟩,⟨Z2249,Z5787,Z2249,Z2249⟩,⟨(R u64 Z3267 64),Z6907,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4676,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1509,Z5317,Z1509,Z1509⟩,⟨Z2498,Z6082,Z2498,Z2498⟩,⟨Z3489,Z7087,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R Z7357 u77 77),(R u68 Z163 68)⟩,⟨Z1097,(R Z4859 u78 78),Z1097,Z1097⟩,⟨(R u4 Z1828 4),Z5538,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2760 53),Z6458,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z3997 u32 32) u78 78) u96 96),Z7621,(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z4990 u32 32) u79 79) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2059,(R (R Z5652 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u57 Z2929 57),(R Z6768 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4421 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1381,(R (R Z5126 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2281,Z5852,Z2281,Z2281⟩,⟨Z3339,Z6933,Z3339,Z3339⟩⟩,⟨⟨Z890,(R (R Z4744 u78 78) u79 79),Z890,Z890⟩,⟨Z1553,(R (R Z5351 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2608 u122 122),Z6150,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3545,Z7135,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,Z7194,(R u65 Z21 65)⟩,⟨Z968,(R Z4787 u78 78),Z968,Z968⟩,⟨(R Z1605 u79 79),Z5416,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2671,(R Z6242 u77 77),Z2671,Z2671⟩⟩,⟨⟨Z228,Z3792,Z7424,Z228⟩,⟨Z1126,(R Z4896 u78 78),Z1126,Z1126⟩,⟨Z1931,(R (R Z5597 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2817 53),Z6562,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z461,(R (R (R Z4072 u32 32) u79 79) u96 96),Z461,Z461⟩,⟨Z1288,(R Z5018 u79 79),Z1288,Z1288⟩,⟨(R Z2157 u46 46),Z5705,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3014 57),Z6809,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z708,(R (R Z4461 u32 32) u96 96),Z708,Z708⟩,⟨Z1435,(R (R Z5222 u32 32) u96 96),Z1435,Z1435⟩,⟨(R u110 Z2391 110),(R Z5966 u77 77),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3413,Z7022,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3651,Z7260,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4812 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1755,Z5453,Z1755,Z1755⟩,⟨Z2709,Z6314,Z2709,Z2709⟩⟩,⟨⟨Z291,Z3841,Z7455,Z291⟩,⟨Z1163,(R Z4934 u79 79),Z1163,Z1163⟩,⟨(R Z1973 u101 101),(R (R Z5616 u32 32) u96 96),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2859,Z6682,Z2859,Z2859⟩⟩,⟨⟨Z514,(R (R Z4204 u32 32) u96 96),Z514,Z514⟩,⟨Z1322,(R Z5046 u79 79),Z1322,Z1322⟩,⟨(R Z2212 u47 47),Z5756,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3158,(R Z6885 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z765,Z4564,Z765,Z765⟩,⟨Z1478,Z5261,Z1478,Z1478⟩,⟨(R u64 Z2473 64),(R Z6038 u77 77),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3458,Z7068,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3708,(R Z7311 u77 77),(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1802,(R (R Z5514 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u117 Z2738 117),Z6394,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,Z7522,(R u4 Z339 4)⟩,⟨Z1192,(R Z4975 u79 79),Z1192,Z1192⟩,⟨Z2032,(R (R Z5640 u32 32) u96 96),Z2032,Z2032⟩,⟨(R Z2909 u128 128),Z6740,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4366,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1358,Z5108,Z1358,Z1358⟩,⟨Z2266,Z5804,Z2266,Z2266⟩,⟨(R u64 Z3275 64),Z6911,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4692,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1519,Z5336,Z1519,Z1519⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6110,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,Z7108,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3732,(R Z7365 u77 77),(R u68 Z167 68)⟩,⟨Z1102,(R Z4864 u78 78),Z1102,Z1102⟩,⟨(R u4 Z1836 4),Z5555,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2780 117),Z6471,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4006 u78 78),Z7691,(R u68 Z377 68)⟩,⟨(R Z1233 u96 96),(R Z4995 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2068,Z5663,Z2068,Z2068⟩,⟨(R u57 Z2948 57),(R Z6773 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4429 u32 32) u96 96),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1391 u123 123),Z5144,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2287,Z5858,Z2287,Z2287⟩,⟨Z3353,Z6937,Z3353,Z3353⟩⟩,⟨⟨Z913,(R (R Z4750 u78 78) u79 79),Z913,Z913⟩,⟨Z1567,Z5375,Z1567,Z1567⟩,⟨Z2613,Z6178,Z2613,Z2613⟩,⟨Z3550,(R Z7173 u77 77),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R Z7179 u77 77),(R u1 Z7 1)⟩,⟨Z926,(R Z4761 u78 78),Z926,Z926⟩,⟨Z1572,Z5401,Z1572,Z1572⟩,⟨Z2645,Z6190,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z172 68),Z3763,Z7399,(R u68 Z172 68)⟩,⟨Z1113,(R Z4883 u78 78),Z1113,Z1113⟩,⟨(R u68 Z1853 68),Z5583,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2785 117),Z6506,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4023 u78 78),Z7733,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5001 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z5679,Z2076,Z2076⟩,⟨(R u57 Z2953 57),Z6781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z658,(R (R Z4442 u32 32) u96 96),Z658,Z658⟩,⟨Z1397,Z5162,Z1397,Z1397⟩,⟨Z2293,Z5864,Z2293,Z2293⟩,⟨Z3373,Z6946,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,Z7220,(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z4795 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨Z2692,(R Z6262 u77 77),Z2692,Z2692⟩⟩,⟨⟨Z251,Z3801,Z7434,Z251⟩,⟨Z1135,(R Z4903 u78 78),Z1135,Z1135⟩,⟨(R Z1948 u46 46),(R (R Z5604 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),Z6582,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z469,(R Z4104 u79 79),Z469,Z469⟩,⟨Z1305,(R Z5025 u79 79),Z1305,Z1305⟩,⟨(R Z2162 u46 46),Z5721,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u64 Z3071 64),Z6824,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z717,(R (R Z4467 u32 32) u96 96),Z717,Z717⟩,⟨(R Z1445 u96 96),(R (R Z5237 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u111 Z2432 111),Z5986,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3422,Z7048,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3680,Z7281,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4823 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1764,Z5476,Z1764,Z1764⟩,⟨Z2716,Z6330,Z2716,Z2716⟩⟩,⟨⟨Z306,Z3873,Z7474,Z306⟩,⟨Z1172,(R Z4940 u79 79),Z1172,Z1172⟩,⟨(R Z2002 u47 47),(R (R Z5622 u32 32) u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u64 Z2879 64),Z6722,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4266,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1336 u122 122),(R Z5052 u79 79),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2224,Z5773,Z2224,Z2224⟩,⟨(R u64 Z3216 64),Z6892,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨(R (R Z1498 u77 77) u125 125),Z5281,(R (R Z1498 u77 77) u125 125),(R (R Z1498 u77 77) u125 125)⟩,⟨(R u111 (R u110 Z2484 110) 111),Z6058,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨Z3465,Z7073,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3716,(R Z7337 u77 77),(R u4 Z156 4)⟩,⟨Z1076,(R Z4845 u78 78),Z1076,Z1076⟩,⟨Z1815,(R (R Z5519 u32 32) u96 96),Z1815,Z1815⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z6418,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3976 u78 78) u79 79),Z7580,(R u4 Z347 4)⟩,⟨Z1209,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1209,Z1209⟩,⟨Z2051,(R (R Z5645 u32 32) u96 96),Z2051,Z2051⟩,⟨(R u57 Z2917 57),Z6749,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4374,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1369,(R (R Z5118 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2271,Z5838,Z2271,Z2271⟩,⟨Z3317,(R Z6921 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z864,(R (R Z4734 u78 78) u79 79),Z864,Z864⟩,⟨Z1544,(R (R Z5343 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2576,Z6130,Z2576,Z2576⟩,⟨Z3527,Z7119,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3577,(R Z7183 u77 77),(R u1 Z12 1)⟩,⟨Z941,(R Z4769 u78 78),Z941,Z941⟩,⟨Z1594,Z5405,Z1594,Z1594⟩,⟨(R Z2661 u123 123),Z6210,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u1 Z176 1),Z3780,Z7405,(R u1 Z176 1)⟩,⟨Z1118,(R Z4887 u78 78),Z1118,Z1118⟩,⟨(R u68 Z1860 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2789 117),Z6515,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4032 u78 78),Z7782,(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5008 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5696,Z2080,Z2080⟩,⟨(R u57 Z3000 57),Z6785,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z666,(R (R Z4447 u32 32) u96 96),Z666,Z666⟩,⟨(R Z1419 u32 32),Z5192,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u110 (R u109 Z2377 109) 110),Z5870,(R u110 (R u109 Z2377 109) 110),(R u110 (R u109 Z2377 109) 110)⟩,⟨Z3380,Z6966,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7232,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1726,(R (R Z5433 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2698,(R Z6274 u77 77),Z2698,Z2698⟩⟩,⟨⟨(R Z275 u78 78),Z3823,Z7444,(R Z275 u78 78)⟩,⟨Z1153,(R Z4919 u79 79),Z1153,Z1153⟩,⟨Z1962,(R (R Z5608 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u117 Z2836 117),Z6610,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z488 u78 78),Z4128,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1313,(R Z5036 u79 79),Z1313,Z1313⟩,⟨(R u110 Z2180 110),Z5739,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6840,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z729 u47 47),Z4487,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1469,(R (R Z5244 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6002,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3428,(R Z7057 u77 77),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R Z7297 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4828 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1782,Z5496,Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z6358,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3877,Z7492,(R Z328 u79 79)⟩,⟨Z1177,(R Z4959 u79 79),Z1177,Z1177⟩,⟨Z2010,(R (R Z5633 u32 32) u96 96),Z2010,Z2010⟩,⟨Z2897,(R Z6732 u77 77),Z2897,Z2897⟩⟩,⟨⟨Z546,Z4288,Z546,Z546⟩,⟨(R Z1340 u122 122),Z5074,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2243,Z5782,Z2243,Z2243⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z6904,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4658,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1506,Z5310,Z1506,Z1506⟩,⟨(R u110 Z2491 110),Z6074,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3471,Z7080,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3722,(R Z7344 u77 77),(R u68 Z160 68)⟩,⟨Z1088,(R Z4853 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1822 4),Z5528,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),Z6442,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3987 u78 78),Z7597,(R u68 Z361 68)⟩,⟨Z1218,(R (R (R Z4987 u32 32) u79 79) u96 96),Z1218,Z1218⟩,⟨Z2055,(R (R Z5649 u32 32) u96 96),Z2055,Z2055⟩,⟨(R u57 Z2926 57),(R Z6764 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4412,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1375,(R (R Z5123 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2276,Z5847,Z2276,Z2276⟩,⟨Z3331,(R Z6925 u77 77),Z3331,Z3331⟩⟩,⟨⟨Z885,(R (R Z4739 u78 78) u79 79),Z885,Z885⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2598,Z6145,Z2598,Z2598⟩,⟨Z3540,Z7129,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3583,Z7191,(R u1 Z17 1)⟩,⟨Z964,(R Z4781 u78 78),Z964,Z964⟩,⟨(R (R Z1602 u79 79) u96 96),Z5411,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2668,Z6226,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3786,Z7417,(R u65 Z207 65)⟩,⟨Z1123,(R Z4891 u78 78),Z1123,Z1123⟩,⟨(R u53 Z1874 53),(R (R Z5594 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2808 53),Z6542,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z446,(R Z4056 u79 79),Z446,Z446⟩,⟨(R u121 Z1279 121),(R Z5014 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z5701,Z2136,Z2136⟩,⟨(R u57 Z3011 57),Z6791,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4454 u32 32) u96 96),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1424,Z5213,Z1424,Z1424⟩,⟨(R u110 Z2385 110),Z5954,(R u110 Z2385 110),(R u110 Z2385 110)⟩,⟨Z3386,Z6995,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,Z7248,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z4808 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1736,(R (R Z5440 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2703,Z6302,Z2703,Z2703⟩⟩,⟨⟨(R Z280 u78 78),Z3837,Z7451,(R Z280 u78 78)⟩,⟨Z1158,(R Z4931 u79 79),Z1158,Z1158⟩,⟨Z1966,(R (R Z5613 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u117 Z2846 117),Z6646,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z493,Z4162,Z493,Z493⟩,⟨Z1317,(R Z5043 u79 79),Z1317,Z1317⟩,⟨Z2193,Z5750,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6869,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨Z1473,Z5251,Z1473,Z1473⟩,⟨Z2454,Z6022,Z2454,Z2454⟩,⟨Z3446,(R Z7062 u77 77),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R Z7301 u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1790,(R (R Z5510 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u53 Z2735 53),Z6374,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3881,Z7506,(R Z333 u79 79)⟩,⟨Z1181,(R Z4967 u79 79),Z1181,Z1181⟩,⟨(R u111 Z2023 111),(R (R Z5637 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2906 u128 128),Z6737,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4320 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1349,(R (R Z5089 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2254,Z5788,Z2254,Z2254⟩,⟨(R u64 Z3269 64),Z6908,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4681,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1510,Z5324,Z1510,Z1510⟩,⟨Z2507,Z6094,Z2507,Z2507⟩,⟨Z3491,Z7089,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R Z7360 u77 77),(R u68 Z164 68)⟩,⟨Z1098,(R Z4861 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1831 4),Z5544,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z6462,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7655,(R u68 Z371 68)⟩,⟨(R Z1230 u96 96),(R Z4991 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2062,Z5657,Z2062,Z2062⟩,⟨(R u121 Z2943 121),(R Z6769 u77 77),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4422 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1384,Z5131,Z1384,Z1384⟩,⟨Z2282,Z5854,Z2282,Z2282⟩,⟨Z3341,Z6934,Z3341,Z3341⟩⟩,⟨⟨Z901,(R (R Z4745 u78 78) u79 79),Z901,Z901⟩,⟨Z1564,Z5359,Z1564,Z1564⟩,⟨Z2609,Z6162,Z2609,Z2609⟩,⟨Z3546,Z7140,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,Z7195,(R u65 Z22 65)⟩,⟨Z969,(R Z4789 u78 78),Z969,Z969⟩,⟨Z1659,Z5417,Z1659,Z1659⟩,⟨Z2672,(R Z6246 u77 77),Z2672,Z2672⟩⟩,⟨⟨Z242,Z3793,Z7425,Z242⟩,⟨Z1127,(R Z4898 u78 78),Z1127,Z1127⟩,⟨Z1937,(R (R Z5598 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2818 53),Z6570,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z462,(R Z4076 u79 79),Z462,Z462⟩,⟨Z1293,(R Z5019 u79 79),Z1293,Z1293⟩,⟨(R Z2158 u46 46),Z5706,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3015 57),Z6810,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z710,(R (R Z4462 u32 32) u96 96),Z710,Z710⟩,⟨Z1436,Z5231,Z1436,Z1436⟩,⟨(R u110 (R Z2400 u78 78) 110),Z5970,(R u110 (R Z2400 u78 78) 110),(R u110 (R Z2400 u78 78) 110)⟩,⟨Z3415,(R Z7037 u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,Z7263,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1760,Z5463,Z1760,Z1760⟩,⟨Z2710,Z6318,Z2710,Z2710⟩⟩,⟨⟨Z301,Z3854,Z7456,Z301⟩,⟨Z1164,(R Z4935 u79 79),Z1164,Z1164⟩,⟨Z1977,(R (R Z5618 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u64 Z2874 64),(R Z6715 u77 77),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨Z515,Z4226,Z515,Z515⟩,⟨Z1325,(R Z5047 u79 79),Z1325,Z1325⟩,⟨(R Z2214 u47 47),Z5757,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3183 u46 46),Z6886,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z767,Z4566,Z767,Z767⟩,⟨Z1484,Z5264,Z1484,Z1484⟩,⟨(R u64 Z2474 64),Z6042,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3460,Z7069,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3710,(R Z7321 u77 77),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1803,(R (R Z5515 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u117 Z2741 117),Z6402,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,Z7525,(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),(R Z4977 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,(R (R Z5641 u32 32) u96 96),Z2033,Z2033⟩,⟨(R Z2910 u128 128),Z6742,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4368,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1363,Z5113,Z1363,Z1363⟩,⟨Z2267,Z5806,Z2267,Z2267⟩,⟨(R u64 Z3276 64),Z6912,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4697,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1520,Z5338,Z1520,Z1520⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6114,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R Z7368 u77 77),(R u68 Z168 68)⟩,⟨Z1104,(R Z4865 u78 78),Z1104,Z1104⟩,⟨(R u4 Z1837 4),Z5568,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2781 117),Z6474,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4008 u78 78),Z7695,(R u68 Z378 68)⟩,⟨(R Z1234 u96 96),(R Z4996 u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2070,Z5668,Z2070,Z2070⟩,⟨(R u57 Z2949 57),(R Z6774 u77 77),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z653,(R (R Z4430 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1392 u123 123),Z5147,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2289,Z5859,Z2289,Z2289⟩,⟨Z3355,Z6938,Z3355,Z3355⟩⟩,⟨⟨Z914,(R Z4753 u78 78),Z914,Z914⟩,⟨Z1568,Z5376,Z1568,Z1568⟩,⟨Z2623,Z6182,Z2623,Z2623⟩,⟨Z3563,(R Z7175 u77 77),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z7180 u77 77),(R u1 Z8 1)⟩,⟨Z935,(R Z4763 u78 78),Z935,Z935⟩,⟨Z1573,Z5402,Z1573,Z1573⟩,⟨Z2649,Z6194,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z173 68),Z3775,Z7400,(R u68 Z173 68)⟩,⟨Z1114,(R Z4884 u78 78),Z1114,Z1114⟩,⟨(R u68 Z1854 68),Z5584,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2786 117),Z6510,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4024 u78 78),Z7754,(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R Z5005 u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2077,Z5687,Z2077,Z2077⟩,⟨(R u57 Z2954 57),Z6782,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z660,(R (R Z4443 u32 32) u96 96),Z660,Z660⟩,⟨Z1398,Z5176,Z1398,Z1398⟩,⟨Z2294,Z5866,Z2294,Z2294⟩,⟨Z3375,Z6952,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7221,(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z4796 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1713,Z5429,Z1713,Z1713⟩,⟨Z2693,(R Z6266 u77 77),Z2693,Z2693⟩⟩,⟨⟨Z254,Z3803,Z7435,Z254⟩,⟨Z1137,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1137,Z1137⟩,⟨(R Z1949 u46 46),(R (R Z5605 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2833 117),Z6594,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z476,(R Z4112 u79 79),Z476,Z476⟩,⟨Z1308,(R Z5026 u79 79),Z1308,Z1308⟩,⟨(R u110 Z2173 110),Z5724,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3072,Z6827,Z3072,Z3072⟩⟩,⟨⟨Z719,(R (R Z4468 u32 32) u96 96),Z719,Z719⟩,⟨(R Z1446 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u111 Z2433 111),Z5990,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3424,(R Z7053 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R Z7294 u77 77),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4825 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨Z2717,Z6342,Z2717,Z2717⟩⟩,⟨⟨Z310,Z3874,Z7477,Z310⟩,⟨Z1174,(R Z4951 u79 79),Z1174,Z1174⟩,⟨(R Z2003 u47 47),(R (R Z5623 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2891,Z6724,Z2891,Z2891⟩⟩,⟨⟨Z543,Z4274,Z543,Z543⟩,⟨(R Z1337 u122 122),(R Z5053 u79 79),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 Z2233 111),Z5776,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3218 64),Z6895,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z783 u32 32),Z4620,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1499 u77 77) u125 125),Z5294,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u111 Z2485 111),Z6062,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3467,Z7074,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3718,(R Z7338 u77 77),(R u4 Z157 4)⟩,⟨Z1077,(R Z4846 u78 78),Z1077,Z1077⟩,⟨Z1816,(R (R Z5520 u32 32) u96 96),Z1816,Z1816⟩,⟨(R u53 Z2754 53),Z6422,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z3982 u78 78),Z7582,(R u4 Z351 4)⟩,⟨Z1211,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1211,Z1211⟩,⟨Z2052,(R (R Z5646 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u57 Z2918 57),Z6751,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4382,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1370,(R (R Z5120 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2272,Z5839,Z2272,Z2272⟩,⟨Z3319,(R Z6922 u77 77),Z3319,Z3319⟩⟩,⟨⟨Z877,(R (R Z4736 u78 78) u79 79),Z877,Z877⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5345 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2581,Z6134,Z2581,Z2581⟩,⟨Z3530,Z7122,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3579,(R Z7186 u77 77),(R u1 Z13 1)⟩,⟨Z942,(R (R (R Z4771 u32 32) u78 78) u96 96),Z942,Z942⟩,⟨Z1597,Z5407,Z1597,Z1597⟩,⟨(R Z2665 u123 123),Z6211,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z180 1),Z3782,Z7411,(R u1 Z180 1)⟩,⟨Z1119,(R Z4888 u78 78),Z1119,Z1119⟩,⟨(R u68 Z1862 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2805,Z6526,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z427 65),(R Z4044 u78 78),Z7785,(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5009 u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z5697,Z2081,Z2081⟩,⟨(R u57 Z3002 57),Z6786,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z669,(R (R Z4448 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1420 u32 32),Z5193,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u110 (R u109 Z2379 109) 110),Z5871,(R u110 (R u109 Z2379 109) 110),(R u110 (R u109 Z2379 109) 110)⟩,⟨Z3382,Z6973,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7233,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z4801 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1729,(R (R Z5436 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2699,(R Z6286 u77 77),Z2699,Z2699⟩⟩,⟨⟨(R Z276 u78 78),Z3830,Z7445,(R Z276 u78 78)⟩,⟨Z1155,(R Z4921 u79 79),Z1155,Z1155⟩,⟨Z1963,(R (R Z5610 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u117 Z2843 117),Z6622,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z490,(R (R Z4137 u32 32) u96 96),Z490,Z490⟩,⟨Z1314,(R Z5037 u79 79),Z1314,Z1314⟩,⟨(R (R Z2186 u105 105) u122 122),Z5740,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z6842,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R Z730 u47 47),Z4488,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1470,(R (R Z5245 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6006,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3430,(R Z7058 u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3688,(R Z7298 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1787,Z5498,Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6362,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3878,Z7493,(R Z329 u79 79)⟩,⟨Z1178,(R Z4963 u79 79),Z1178,Z1178⟩,⟨(R u111 Z2011 111),(R (R Z5634 u32 32) u96 96),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2898,Z6733,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1341,(R (R Z5075 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2245,Z5783,Z2245,Z2245⟩,⟨(R u64 Z3265 64),Z6905,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4672,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1507,Z5311,Z1507,Z1507⟩,⟨(R u110 Z2493 110),Z6078,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3724,(R Z7353 u77 77),(R u68 Z161 68)⟩,⟨Z1090,(R Z4854 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1825 4),Z5531,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),Z6450,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3992 u78 78),Z7599,(R u68 Z365 68)⟩,⟨Z1221,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1221,Z1221⟩,⟨Z2056,(R (R Z5650 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u57 Z2927 57),(R Z6766 u77 77),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4414,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1378,(R (R Z5124 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2278,Z5848,Z2278,Z2278⟩,⟨Z3333,(R Z6926 u77 77),Z3333,Z3333⟩⟩,⟨⟨Z887,(R (R Z4740 u78 78) u79 79),Z887,Z887⟩,⟨(R Z1551 u78 78),(R (R Z5349 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2602,Z6146,Z2602,Z2602⟩,⟨Z3542,Z7131,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7192,(R u1 Z18 1)⟩,⟨Z966,(R Z4784 u78 78),Z966,Z966⟩,⟨(R (R Z1603 u79 79) u96 96),Z5412,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2669,(R Z6234 u77 77),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z213 65),Z3787,Z7418,(R u65 Z213 65)⟩,⟨Z1124,(R Z4894 u78 78),Z1124,Z1124⟩,⟨Z1924,(R (R Z5595 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6546,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z447,(R Z4060 u79 79),Z447,Z447⟩,⟨(R u121 Z1280 121),(R Z5015 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5702,Z2151,Z2151⟩,⟨(R u57 Z3012 57),Z6794,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z706,(R (R Z4456 u32 32) u96 96),Z706,Z706⟩,⟨Z1429,Z5215,Z1429,Z1429⟩,⟨(R u110 Z2386 110),Z5958,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3388,Z7004,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3647,Z7251,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4809 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1738,(R (R Z5441 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2706,Z6306,Z2706,Z2706⟩⟩,⟨⟨Z281,Z3839,Z7453,Z281⟩,⟨Z1160,(R Z4932 u79 79),Z1160,Z1160⟩,⟨(R u110 Z1968 110),(R (R Z5614 u32 32) u96 96),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2847 117),Z6654,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z500,Z4166,Z500,Z500⟩,⟨Z1319,(R Z5044 u79 79),Z1319,Z1319⟩,⟨Z2198,Z5751,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6872,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z760,Z4556,Z760,Z760⟩,⟨Z1474,Z5254,Z1474,Z1474⟩,⟨(R u64 Z2471 64),Z6030,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3452,(R Z7063 u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3696,(R Z7302 u77 77),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1796,(R (R Z5511 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u53 Z2736 53),Z6378,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z334,Z3882,Z7512,Z334⟩,⟨Z1182,(R Z4972 u79 79),Z1182,Z1182⟩,⟨(R Z2026 u101 101),(R (R Z5638 u32 32) u96 96),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2907 u128 128),Z6738,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4332,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1352,Z5095,Z1352,Z1352⟩,⟨Z2259,Z5798,Z2259,Z2259⟩,⟨(R u64 Z3270 64),Z6909,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z811,Z4683,Z811,Z811⟩,⟨Z1517,(R (R Z5327 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6102,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z7096,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R Z7362 u77 77),(R u68 Z165 68)⟩,⟨Z1100,(R Z4862 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1833 4),Z5550,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),Z6466,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7673,(R u68 Z372 68)⟩,⟨Z1231,(R Z4992 u79 79),Z1231,Z1231⟩,⟨Z2064,Z5659,Z2064,Z2064⟩,⟨(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R Z6770 u77 77),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z602,(R (R Z4425 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1389 u123 123),Z5134,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2284,Z5855,Z2284,Z2284⟩,⟨Z3351,Z6935,Z3351,Z3351⟩⟩,⟨⟨Z908,(R (R Z4746 u78 78) u79 79),Z908,Z908⟩,⟨Z1565,Z5362,Z1565,Z1565⟩,⟨(R Z2610 u122 122),(R Z6170 u77 77),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3547,Z7158,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,Z7196,(R u65 Z23 65)⟩,⟨Z970,(R Z4792 u78 78),Z970,Z970⟩,⟨(R u1 Z1663 1),(R (R Z5418 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z6250 u77 77),Z2677,Z2677⟩⟩,⟨⟨Z248,Z3794,Z7428,Z248⟩,⟨Z1128,(R Z4899 u78 78),Z1128,Z1128⟩,⟨Z1943,(R (R Z5601 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u53 Z2819 53),Z6574,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,(R Z4080 u79 79),Z464,Z464⟩,⟨Z1299,(R Z5020 u79 79),Z1299,Z1299⟩,⟨(R Z2159 u46 46),Z5707,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3052,Z6819,Z3052,Z3052⟩⟩,⟨⟨Z711,(R (R Z4464 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1441 u96 96),Z5233,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z5974,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3417,Z7038,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,Z7266,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4814 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1761,Z5467,Z1761,Z1761⟩,⟨Z2713,Z6322,Z2713,Z2713⟩⟩,⟨⟨Z302,Z3861,Z7459,Z302⟩,⟨Z1165,(R Z4937 u79 79),Z1165,Z1165⟩,⟨Z1984,(R (R Z5619 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u64 Z2876 64),Z6716,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z517,(R (R Z4261 u32 32) u96 96),Z517,Z517⟩,⟨Z1326,(R Z5048 u79 79),Z1326,Z1326⟩,⟨(R Z2215 u47 47),Z5758,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u110 Z3204 110),Z6888,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z771,Z4580,Z771,Z771⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2476 u46 46) u47 47),Z6046,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3462,Z7070,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3712,(R Z7323 u77 77),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R Z4838 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1808,(R (R Z5516 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u117 Z2742 117),Z6406,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,Z7533,(R u4 Z341 4)⟩,⟨(R Z1206 u32 32),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2038,(R (R Z5642 u32 32) u96 96),Z2038,Z2038⟩,⟨(R Z2911 u128 128),Z6743,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4369 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1364,(R (R Z5115 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2268,Z5807,Z2268,Z2268⟩,⟨(R u64 Z3278 64),(R Z6917 u77 77),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4699,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1531,(R (R Z5340 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6118,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7113,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R Z7371 u77 77),(R u68 Z169 68)⟩,⟨Z1105,(R Z4869 u78 78),Z1105,Z1105⟩,⟨(R u4 Z1838 4),Z5570,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2782 117),Z6486,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4010 u78 78),Z7699,(R u68 Z379 68)⟩,⟨Z1235,(R Z4998 u79 79),Z1235,Z1235⟩,⟨Z2071,Z5669,Z2071,Z2071⟩,⟨(R u57 Z2950 57),(R Z6777 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z654,(R (R Z4432 u32 32) u96 96),Z654,Z654⟩,⟨(R Z1393 u123 123),Z5148,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2290,Z5860,Z2290,Z2290⟩,⟨Z3357,Z6939,Z3357,Z3357⟩⟩,⟨⟨Z915,(R (R (R Z4755 u32 32) u78 78) u96 96),Z915,Z915⟩,⟨Z1569,Z5378,Z1569,Z1569⟩,⟨Z2634,Z6185,Z2634,Z2634⟩,⟨Z3566,(R Z7176 u77 77),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7181 u77 77),(R u1 Z9 1)⟩,⟨Z938,(R Z4764 u78 78),Z938,Z938⟩,⟨Z1590,Z5403,Z1590,Z1590⟩,⟨Z2658,Z6202,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z174 68),Z3776,Z7401,(R u68 Z174 68)⟩,⟨Z1116,(R Z4885 u78 78),Z1116,Z1116⟩,⟨(R u68 Z1857 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2787 117),Z6513,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4026 u78 78),Z7757,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R Z5006 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z5692,Z2078,Z2078⟩,⟨(R u57 Z2955 57),Z6783,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z663,(R (R Z4444 u32 32) u96 96),Z663,Z663⟩,⟨(R Z1415 u32 32),Z5177,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u110 (R u109 Z2375 109) 110),Z5867,(R u110 (R u109 Z2375 109) 110),(R u110 (R u109 Z2375 109) 110)⟩,⟨Z3376,Z6953,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7228,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z4797 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1715,(R (R Z5431 u32 32) u96 96),Z1715,Z1715⟩,⟨Z2694,(R Z6270 u77 77),Z2694,Z2694⟩⟩,⟨⟨Z257,Z3806,Z7438,Z257⟩,⟨Z1146,(R Z4909 u79 79),Z1146,Z1146⟩,⟨(R Z1950 u46 46),(R (R Z5606 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2834 117),Z6602,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z482,(R Z4118 u79 79),Z482,Z482⟩,⟨Z1310,(R Z5027 u79 79),Z1310,Z1310⟩,⟨(R u110 Z2175 110),Z5732,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3098,Z6829,Z3098,Z3098⟩⟩,⟨⟨Z722,Z4474,Z722,Z722⟩,⟨Z1447,(R (R Z5241 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u111 Z2435 111),Z5994,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3425,(R Z7055 u77 77),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R Z7295 u77 77),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1023,Z1023⟩,⟨Z1770,Z5493,Z1770,Z1770⟩,⟨Z2718,Z6350,Z2718,Z2718⟩⟩,⟨⟨Z317,Z3875,Z7490,Z317⟩,⟨Z1175,(R (R (R Z4953 u32 32) u79 79) u96 96),Z1175,Z1175⟩,⟨(R u111 Z2008 111),(R (R Z5624 u32 32) u96 96),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2892,Z6725,Z2892,Z2892⟩⟩,⟨⟨(R Z544 u79 79),Z4275,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1338 u122 122),(R Z5056 u79 79),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2239 u105 105) u123 123),Z5779,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨(R Z3237 u47 47),(R Z6901 u77 77),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z784 u32 32),Z4650,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨(R u111 Z2487 111),Z6066,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3469,Z7076,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R Z7341 u77 77),(R u4 Z158 4)⟩,⟨Z1082,(R Z4848 u78 78),Z1082,Z1082⟩,⟨Z1817,Z5521,Z1817,Z1817⟩,⟨(R u53 Z2755 53),Z6426,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3984 u78 78),Z7586,(R u4 Z352 4)⟩,⟨Z1212,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1212,Z1212⟩,⟨Z2053,(R (R Z5647 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u57 Z2920 57),Z6754,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4394,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1372,(R (R Z5121 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2274,Z5842,Z2274,Z2274⟩,⟨Z3325,(R Z6923 u77 77),Z3325,Z3325⟩⟩,⟨⟨Z879,(R (R Z4737 u78 78) u79 79),Z879,Z879⟩,⟨(R Z1548 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2582,Z6138,Z2582,Z2582⟩,⟨Z3531,Z7126,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,Z7189,(R u1 Z14 1)⟩,⟨Z952,(R Z4773 u78 78),Z952,Z952⟩,⟨(R (R Z1600 u79 79) u96 96),Z5408,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2666,Z6213,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z186 1),Z3783,Z7412,(R u1 Z186 1)⟩,⟨Z1121,(R Z4889 u78 78),Z1121,Z1121⟩,⟨(R u68 Z1863 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z6534,Z2806,Z2806⟩⟩,⟨⟨(R (R Z436 u77 77) u105 105),(R Z4046 u78 78),(R (R Z436 u77 77) u105 105),(R (R Z436 u77 77) u105 105)⟩,⟨(R u121 Z1276 121),(R Z5010 u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z5698,Z2082,Z2082⟩,⟨(R u57 Z3003 57),Z6787,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4450 u32 32) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1422,Z5204,Z1422,Z1422⟩,⟨(R u110 (R u109 Z2380 109) 110),Z5872,(R u110 (R u109 Z2380 109) 110),(R u110 (R u109 Z2380 109) 110)⟩,⟨Z3384,Z6977,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7236,(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z4802 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,(R (R Z5437 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2700,Z6294,Z2700,Z2700⟩⟩,⟨⟨Z277,Z3833,Z7447,Z277⟩,⟨Z1156,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1156,Z1156⟩,⟨(R u110 Z1964 110),(R (R Z5611 u32 32) u96 96),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2844 117),Z6630,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4138 u32 32) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1315,(R Z5038 u79 79),Z1315,Z1315⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R (R Z3102 u122 122) u123 123),Z6843,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R Z731 u47 47),Z4490,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1471,(R (R Z5246 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u111 Z2444 111),Z6009,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3443,(R Z7059 u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R Z7299 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1788,Z5500,Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z6366,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z330,Z3879,Z7502,Z330⟩,⟨Z1179,(R Z4964 u79 79),Z1179,Z1179⟩,⟨(R u111 Z2012 111),(R (R Z5635 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2901,Z6735,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),Z4310,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,Z5081,Z1346,Z1346⟩,⟨Z2248,Z5786,Z2248,Z2248⟩,⟨(R u64 Z3266 64),Z6906,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4674,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1508,Z5313,Z1508,Z1508⟩,⟨(R u110 Z2495 110),Z6081,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3488,Z7085,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R Z7356 u77 77),(R u68 Z162 68)⟩,⟨Z1093,(R Z4855 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1827 4),Z5535,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),Z6454,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3994 u78 78),Z7600,(R u68 Z366 68)⟩,⟨Z1224,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1224,Z1224⟩,⟨Z2058,(R (R Z5651 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u57 Z2928 57),(R Z6767 u77 77),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1379,(R (R Z5125 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2280,Z5849,Z2280,Z2280⟩,⟨Z3337,(R Z6927 u77 77),Z3337,Z3337⟩⟩,⟨⟨Z888,(R (R Z4742 u78 78) u79 79),Z888,Z888⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2607 u122 122),Z6149,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3543,Z7132,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,Z7193,(R u65 Z20 65)⟩,⟨Z967,(R (R (R Z4786 u32 32) u78 78) u96 96),Z967,Z967⟩,⟨(R (R Z1604 u79 79) u96 96),Z5413,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2670,(R Z6238 u77 77),Z2670,Z2670⟩⟩,⟨⟨(R (R Z225 u77 77) u101 101),Z3789,Z7423,(R (R Z225 u77 77) u101 101)⟩,⟨Z1125,(R Z4895 u78 78),Z1125,Z1125⟩,⟨Z1925,(R (R Z5596 u32 32) u96 96),Z1925,Z1925⟩,⟨(R u53 Z2810 53),Z6550,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z459,(R (R (R Z4070 u32 32) u79 79) u96 96),Z459,Z459⟩,⟨Z1282,(R Z5017 u79 79),Z1282,Z1282⟩,⟨Z2156,Z5704,Z2156,Z2156⟩,⟨(R u57 Z3013 57),Z6796,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z707,(R (R Z4458 u32 32) u96 96),Z707,Z707⟩,⟨Z1430,Z5219,Z1430,Z1430⟩,⟨(R u110 Z2388 110),Z5962,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3412,Z7010,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3649,Z7259,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4810 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1746,(R (R Z5442 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2707,Z6310,Z2707,Z2707⟩⟩,⟨⟨Z289,Z3840,Z7454,Z289⟩,⟨Z1161,(R Z4933 u79 79),Z1161,Z1161⟩,⟨(R u110 Z1970 110),(R (R Z5615 u32 32) u96 96),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2848 117),Z6666,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z512,(R (R Z4202 u32 32) u96 96),Z512,Z512⟩,⟨Z1320,(R Z5045 u79 79),Z1320,Z1320⟩,⟨(R Z2210 u47 47),Z5755,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6884,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z762,Z4562,Z762,Z762⟩,⟨Z1475,Z5257,Z1475,Z1475⟩,⟨Z2472,Z6034,Z2472,Z2472⟩,⟨Z3456,(R Z7066 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3707,(R Z7305 u77 77),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1799,(R (R Z5512 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z6382,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,Z7516,(R u4 Z335 4)⟩,⟨Z1186,(R Z4973 u79 79),Z1186,Z1186⟩,⟨Z2030,(R (R Z5639 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2908,Z6739,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),Z4352,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1355,(R (R Z5102 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2264,Z5802,Z2264,Z2264⟩,⟨(R u64 Z3272 64),Z6910,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4690,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1518,Z5333,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6106 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,(R Z7364 u77 77),(R u68 Z166 68)⟩,⟨Z1101,(R Z4863 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1834 4),Z5552,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),Z6470,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4002 u78 78),Z7676,(R u68 Z373 68)⟩,⟨(R Z1232 u96 96),(R Z4993 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2066,Z5662,Z2066,Z2066⟩,⟨(R u57 Z2947 57),(R Z6772 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4426 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1390 u123 123),Z5137,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2285,Z5856,Z2285,Z2285⟩,⟨Z3352,Z6936,Z3352,Z3352⟩⟩,⟨⟨Z911,(R (R Z4749 u78 78) u79 79),Z911,Z911⟩,⟨Z1566,Z5372,Z1566,Z1566⟩,⟨(R Z2611 u122 122),Z6174,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3548,Z7161,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,Z7197,(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R Z4793 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),Z5420,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2690,(R Z6254 u77 77),Z2690,Z2690⟩⟩,⟨⟨Z249,Z3799,Z7429,Z249⟩,⟨Z1129,(R Z4901 u78 78),Z1129,Z1129⟩,⟨(R Z1945 u46 46),(R (R Z5602 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),Z6578,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z465,(R Z4096 u79 79),Z465,Z465⟩,⟨Z1300,(R Z5022 u79 79),Z1300,Z1300⟩,⟨Z2160,Z5713,Z2160,Z2160⟩,⟨(R u64 Z3069 64),Z6821,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z713,(R (R Z4465 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1442 u96 96),(R (R Z5235 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z5978,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3418,Z7042,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,Z7267,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4819 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1762,Z5468,Z1762,Z1762⟩,⟨Z2714,Z6326,Z2714,Z2714⟩⟩,⟨⟨Z303,Z3866,Z7468,Z303⟩,⟨Z1167,(R Z4938 u79 79),Z1167,Z1167⟩,⟨(R Z1998 u47 47),(R (R Z5620 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u64 Z2877 64),Z6718,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z518,(R (R Z4262 u32 32) u96 96),Z518,Z518⟩,⟨Z1328,(R Z5049 u79 79),Z1328,Z1328⟩,⟨(R u111 Z2220 111),Z5760,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z6889,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z773,Z4586,Z773,Z773⟩,⟨(R (R Z1496 u77 77) u125 125),Z5273,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R u111 (R u110 Z2481 110) 111),Z6050,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨Z3463,Z7071,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3713,(R Z7333 u77 77),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4842 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1813,(R (R Z5517 u32 32) u96 96),Z1813,Z1813⟩,⟨(R u117 Z2745 117),Z6410,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3889,Z7570,(R u4 Z345 4)⟩,⟨(R Z1207 u32 32),(R (R (R Z4980 u32 32) u79 79) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,(R (R Z5643 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u57 Z2914 57),Z6746,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4370 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1367,(R (R Z5116 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2269,Z5814,Z2269,Z2269⟩,⟨(R u64 Z3281 64),(R Z6919 u77 77),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4708,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1533,(R (R Z5341 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6122,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,Z7116,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3760,(R Z7383 u77 77),(R u68 Z170 68)⟩,⟨Z1108,(R Z4871 u78 78),Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z5571,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2783 117),Z6494,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z384,(R Z4012 u78 78),Z7700,Z384⟩,⟨(R u57 Z1239 57),(R Z4999 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2072,Z5671,Z2072,Z2072⟩,⟨(R u57 Z2951 57),Z6779,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z655,(R (R Z4434 u32 32) u96 96),Z655,Z655⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨Z2291,Z5861,Z2291,Z2291⟩,⟨Z3359,Z6940,Z3359,Z3359⟩⟩,⟨⟨Z916,(R Z4756 u78 78),Z916,Z916⟩,⟨Z1570,Z5386,Z1570,Z1570⟩,⟨Z2635,Z6186,Z2635,Z2635⟩,⟨Z3568,(R Z7177 u77 77),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39435 ok39435)
