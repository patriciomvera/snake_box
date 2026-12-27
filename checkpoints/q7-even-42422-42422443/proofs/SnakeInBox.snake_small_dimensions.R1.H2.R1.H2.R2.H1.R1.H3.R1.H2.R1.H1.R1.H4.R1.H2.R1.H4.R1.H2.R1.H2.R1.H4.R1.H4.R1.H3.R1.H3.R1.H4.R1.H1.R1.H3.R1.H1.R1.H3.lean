import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32443 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14093884496544365527102) (lf 90117) (lf 90117)) (node (lf 88521357615255) (lf 1135009369739460666) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559963) (lf 1144052852273938496) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601361141784) (lf 6936669408524805292054) (lf 12691900403601361141784) (lf 12691900403601361141784))) (node (node (lf 1187973) (lf 3244321) (lf 1187973) (lf 1187973)) (node (lf 10846928731713944436742) (lf 16107044869) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362575905) (lf 136355548954736) (lf 4362575905) (lf 4362575905)) (node (lf 140202699514015) (lf 6936714446720102334490) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1204243) (lf 3457359) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 100067101294636) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 7674566187574735667212) (lf 14698537163) (lf 14698537163)) (node (lf 909411) (lf 7231952429390097743908) (lf 909411) (lf 909411))) (node (node (lf 10404224882845061103626) (lf 3424633) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 6936723447322287325198) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367919587504) (lf 7969849227131725791292) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 105014031999119) (lf 131948912050183) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723839311925) (lf 116562057658446) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825607806998102042) (lf 6789140491931134230550) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 10403045515) (lf 3375405) (lf 10403045515) (lf 10403045515)) (node (lf 7046766629) (lf 1144040757645852679) (lf 7046766629) (lf 7046766629)) (node (lf 55531042054213) (lf 846754801915494414) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 7969732118148251156512) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14295408787) (lf 3178841) (lf 14295408787) (lf 14295408787)) (node (lf 11879637135) (lf 125355869110316) (lf 11879637135) (lf 11879637135)) (node (lf 114912724082829) (lf 7010609501709550452748) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 8191147093527231856678) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805797013) (lf 3506559) (lf 10805797013) (lf 10805797013)) (node (lf 34638307581975) (lf 918836583665762362) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933443) (lf 8191201123528620867598) (lf 5704933443) (lf 5704933443)) (node (lf 8389566565) (lf 8191237178713918963774) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 1297071879269580816) (lf 1035941172919189582) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738356244511) (lf 126458065109076) (lf 35738356244511) (lf 35738356244511)) (node (lf 1567320846287667276) (lf 7674674279463350894614) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 1171471) (lf 3522871) (lf 1171471) (lf 1171471)) (node (lf 3959791659) (lf 8412553054010376405022) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 990893079735795768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 7231952427191074488352) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 3244383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1071961176328683662) (lf 1026919677798383668) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707854109071898132620) (lf 6051207674188580175886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 8191201142220318539824) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684796045) (lf 963864887183458348) (lf 12684796045) (lf 12684796045)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510330671253) (lf 6493974571253223391252) (lf 121510330671253) (lf 121510330671253)) (node (lf 2039929) (lf 8191345269503022563398) (lf 2039929) (lf 2039929)))) (node (node (node (lf 335879) (lf 3326229) (lf 335879) (lf 335879)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 125358956118106) (lf 17114325151) (lf 17114325151)) (node (lf 69825364451407) (lf 8191246163922941165590) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 3288473613) (lf 3195205) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 117658348077086) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 8117206980551277395980) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 7674737335355692335136) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10268893333) (lf 3309929) (lf 10268893333) (lf 10268893333)) (node (lf 132503030833321) (lf 138550545711156) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858267791) (lf 8117261024846317568014) (lf 114912858267791) (lf 114912858267791)) (node (lf 2089199) (lf 7305766438277950718008) (lf 2089199) (lf 2089199))) (node (node (lf 34636831121431) (lf 12080021511) (lf 34636831121431) (lf 34636831121431)) (node (lf 833265998702641304) (lf 1144030862041055296) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881943) (lf 7969822183543728963604) (lf 122610110881943) (lf 122610110881943)) (lf 2072701)))) (node (node (node (node (lf 286727) (lf 8523849841) (lf 286727) (lf 286727)) (node (lf 88521357582479) (lf 113258623778880) (lf 88521357582479) (lf 88521357582479)) (node (lf 104466222637210) (lf 117661435084876) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311374647448) (lf 8191048005539336503318) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1384593) (lf 3178789) (lf 1384593) (lf 1384593)) (node (lf 11342766243) (lf 16643981317) (lf 11342766243) (lf 11342766243)) (node (lf 4362477601) (lf 139654620758136) (lf 4362477601) (lf 4362477601)) (node (lf 1144036915530023070) (lf 8560081968405024210970) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 10134659219) (lf 3244369) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 8560027917512914272268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811051) (lf 8191201135623248773156) (lf 811051) (lf 811051))) (node (node (lf 10671579283) (lf 3375485) (lf 10671579283) (lf 10671579283)) (node (lf 103916265447573) (lf 116560447045686) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226540187664) (lf 7969786151448175050766) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1085497268139327664) (lf 8191237177614407335996) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 7010483411371519295630) (lf 981896877879017548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107381) (lf 119860592590926) (lf 12685107381) (lf 12685107381)) (node (lf 122060556427466) (lf 8560027923010472411158) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 42334217674763) (lf 3211569) (lf 42334217674763) (lf 42334217674763)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115941660810297348) (lf 972859989528608790) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474179749) (lf 7969741125347505913888) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7822230218758660702340) (lf 3293529) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040468623) (lf 139649520484396) (lf 16040468623) (lf 16040468623)) (node (lf 121510062301381) (lf 8191237151226128269324) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 7010609516003201613862) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094669) (lf 819742002660163614) (lf 10403094669) (lf 10403094669)) (node (lf 105015777091735) (lf 1080966172667019322) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 7674728318260832927758) (lf 6107586579) (lf 6107586579)) (node (lf 7852564533) (lf 8560226103384309628990) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1613957) (lf 3326221) (lf 1613957) (lf 1613957)) (node (lf 1335331) (lf 1135020364721520718) (lf 1335331) (lf 1335331)) (node (lf 69823350956063) (lf 139652204838996) (lf 69823350956063) (lf 69823350956063)) (node (lf 139103053766861) (lf 8560117995003019984918) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 9961593097067773902854) (lf 3309881) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1417387) (lf 10603724830) (lf 1417387) (lf 1417387)) (node (lf 98531217821735768159698950) (lf 891816086956720188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 8191183119025716002848) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 3424613) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 113261777895476) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232238784583) (lf 7010438366023221690382) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 8117450194722365145136) (lf 8523751535) (lf 8523751535))) (node (node (lf 846764701211852940) (lf 11543830572) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 66524279119897) (lf 9372026955618059157562) (lf 66524279119897) (lf 66524279119897)) (node (lf 120960574849172) (lf 7674566191972782178324) (lf 120960574849172) (lf 120960574849172)) (node (lf 8120901689) (lf 8560280156475442823248) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 335877) (lf 3277079) (lf 335877) (lf 335877)) (node (lf 125905424130211) (lf 1080981567239487574) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592317) (lf 138553095848026) (lf 4362592317) (lf 4362592317)) (node (lf 52232641437727) (lf 8191327228716233981974) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 5436219409) (lf 3342661) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238059478307651620) (lf 126454441230366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 7231790286609372577804) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 7969930276531855818784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10805780629) (lf 3441003) (lf 10805780629) (lf 10805780629)) (node (lf 3959857203) (lf 9371972909123995729972) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 6936696425724523053070) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 7674728341350577111096) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 52231030448159) (lf 100064484130870) (lf 52231030448159) (lf 52231030448159)) (node (lf 1116994424628641944) (lf 1135026961187029056) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 122609976533143) (lf 7969840197942238478356) (lf 122609976533143) (lf 122609976533143)) (lf 8389500989)))) (node (node (node (node (lf 548875) (lf 8523751489) (lf 548875) (lf 548875)) (node (lf 122606352326799) (lf 119855827861568) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 126457528238156) (lf 1548349) (lf 1548349)) (node (lf 1794139) (lf 6936696430122569564182) (lf 1794139) (lf 1794139))) (node (node (lf 1006739467) (lf 3309861) (lf 1006739467) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 16912523388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97322144410151951708749891) (lf 9298276031209849946212) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 843875) (lf 8191201130125690634266) (lf 843875) (lf 843875))) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 8707655931444491223180) (lf 1035922479140831276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388872717) (lf 8117360102938608271372) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 8191246171619522560036) (lf 1958125) (lf 1958125))) (node (node (lf 14698111123) (lf 3473789) (lf 14698111123) (lf 14698111123)) (node (lf 103366442524820) (lf 126456051843126) (lf 103366442524820) (lf 103366442524820)) (node (lf 132505178579089) (lf 7231952417295469838350) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 8560181066288524214332) (lf 811091) (lf 811091)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843072142) (lf 1144026464464650316) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980091067) (lf 138552290541646) (lf 16980091067) (lf 16980091067)) (node (lf 122060489179290) (lf 6789194535126662774806) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653541) (lf 98966650126366) (lf 11879653541) (lf 11879653541)) (node (lf 125908377182403) (lf 846764697520144416) (lf 125908377182403) (lf 125908377182403)) (node (lf 1062977070777794724) (lf 7010555469509138186272) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819161231) (lf 9372080991117006307372) (lf 12819161231) (lf 12819161231)) (node (lf 121510062301325) (lf 8191345237617185357836) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 8191345251910836518950) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832328845) (lf 963857190736281630) (lf 14832328845) (lf 14832328845)) (node (lf 12416639127) (lf 112162668904506) (lf 12416639127) (lf 12416639127)) (node (lf 51133264076821) (lf 8191345238716696985614) (lf 51133264076821) (lf 51133264076821)) (node (lf 2040023) (lf 7674737355146901635140) (lf 2040023) (lf 2040023)))) (node (node (node (lf 581639) (lf 3260687) (lf 581639) (lf 581639)) (node (lf 11476983971) (lf 981901275925528660) (lf 11476983971) (lf 11476983971)) (node (lf 69823216672799) (lf 119861129461846) (lf 69823216672799) (lf 69823216672799)) (node (lf 14832804045) (lf 7969840199041750106134) (lf 14832804045) (lf 14832804045))) (node (node (lf 13892837519) (lf 3473723) (lf 13892837519) (lf 13892837519)) (node (lf 1532075) (lf 112160789856286) (lf 1532075) (lf 1532075)) (node (lf 1035941177349128326) (lf 999902478013808700) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 8117414157129253093408) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3825410071) (lf 3408231) (lf 3825410071) (lf 3825410071)) (node (lf 11216124835161333661736) (lf 9371900851529957670964) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 52232104501263) (lf 8117243010447808053262) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 8191327243009885143088) (lf 8523735119) (lf 8523735119))) (node (node (lf 990895282450497676) (lf 1144008872412823596) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 94300641436780481642561560) (lf 13690830912) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 52232775720983) (lf 8560009907512451268628) (lf 52232775720983) (lf 52232775720983)) (lf 16712016057))) (node (node (node (lf 598033) (lf 3195163) (lf 598033) (lf 598033)) (node (lf 125905692598437) (lf 1144031962022789206) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356162593) (lf 131956697071716) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245099727) (lf 6789122479731647971354) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 14026940559) (lf 3260743) (lf 14026940559) (lf 14026940559)) (node (lf 97318390292645) (lf 139648580960286) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107537483) (lf 6051207673089068548108) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110461608) (lf 8117540257918819696672) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14563942553) (lf 3482023) (lf 14563942553) (lf 14563942553)) (node (lf 31339638579221) (lf 9372080995515052818484) (lf 31339638579221) (lf 31339638579221)) (node (lf 131406606491791) (lf 7674566188674247294990) (lf 131406606491791) (lf 131406606491791)) (node (lf 7583965233) (lf 8117504242315940200504) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636696870927) (lf 1135007170716205110) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064487979) (lf 16643981376) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106603593) (lf 8191237155624174780436) (lf 48934106603593) (lf 48934106603593)) (lf 16980476124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8121098305) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606218076311) (lf 1105984) (lf 122606218076311) (lf 122606218076311)) (node (lf 33539064504365) (lf 139651667968076) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 7969714098252183502870) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 9597722763) (lf 3227943) (lf 9597722763) (lf 9597722763)) (node (lf 3825541159) (lf 17046683655) (lf 3825541159) (lf 3825541159)) (node (lf 111063963566275) (lf 9372081028500401651824) (lf 111063963566275) (lf 111063963566275)) (node (lf 59930430971973) (lf 8191345245313766752282) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 10182981044251920580612) (lf 3424599) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879669927) (lf 9371873825534146887724) (lf 11879669927) (lf 11879669927)) (node (lf 100344827939109294114947084) (lf 7674674273965792755724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958059) (lf 8191327236412815376420) (lf 1958059) (lf 1958059))) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 139650191573046) (lf 1499191) (lf 1499191)) (node (lf 131955422773392) (lf 8191183109130111352846) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389599349) (lf 8560262131081817030716) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1089541) (lf 1089541)) (node (lf 1297054836638023696) (lf 981897977524863054) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 16980091053) (lf 117661971955796) (lf 16980091053) (lf 16980091053)) (node (lf 68725718605901) (lf 8191147084731138834454) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 11611021453) (lf 3506485) (lf 11611021453) (lf 11611021453)) (node (lf 15637815465) (lf 100066161770526) (lf 15637815465) (lf 15637815465)) (node (lf 1026937276495052932) (lf 846773493613166640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273252903) (lf 8191147090228696973344) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118207768879251) (lf 3244381) (lf 118207768879251) (lf 118207768879251)) (node (lf 1071961176731369638) (lf 837768491032854580) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306960629901) (lf 8191020979543525720078) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177901) (lf 8191183127821809025072) (lf 16175177901) (lf 16175177901))) (node (node (lf 14832378005) (lf 1144001175831429150) (lf 14832378005) (lf 14832378005)) (node (lf 12282290327) (lf 117660227125306) (lf 12282290327) (lf 12282290327)) (node (lf 102762974726246480931749908) (lf 7010438369321756573716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089143) (lf 8560226106682844512324) (lf 2089143) (lf 2089143)))) (node (node (node (lf 1630343) (lf 3195157) (lf 1630343) (lf 1630343)) (node (lf 29140078370853) (lf 14228185172) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 131955757547606) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 7969849206241004863510) (lf 1826911) (lf 1826911))) (node (node (lf 2214731791) (lf 3522881) (lf 2214731791) (lf 2214731791)) (node (lf 1417261) (lf 113260301500446) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 990910671921840216) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642313) (lf 8191210140623480274976) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972893717) (lf 3178857) (lf 5972893717) (lf 5972893717)) (node (lf 11879686289) (lf 125356405981236) (lf 11879686289) (lf 11879686289)) (node (lf 122609573945547) (lf 6493947546356924235790) (lf 122609573945547) (lf 122609573945547)) (node (lf 1974511) (lf 7231970454783723536440) (lf 1974511) (lf 1974511))) (node (node (lf 18144022454287) (lf 954862085975212084) (lf 18144022454287) (lf 18144022454287)) (node (lf 136901614297257) (lf 1144027563506122816) (lf 136901614297257) (lf 136901614297257)) (node (lf 12617996333166656897046) (lf 7674638249566820237332) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1024123))) (node (node (node (lf 79791760605869320014184452) (lf 3490079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8412526037914533249156) (lf 15301910628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010401) (lf 131956831289446) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245034143) (lf 7674566195271317061658) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 11879587985) (lf 3440973) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059277) (lf 98967589650476) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 5903651734897633214476) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 8191147092427720228900) (lf 893027) (lf 893027))) (node (node (lf 50029859659795) (lf 3473779) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339638464533) (lf 963870381587300406) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 8560009904213916385294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057856689) (lf 8560280143281303289912) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52228882882575) (lf 963872583764852794) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178124558541550600218) (lf 1080990361923141696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691760790363645214744) (lf 8560226080294565445652) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 139104060407996))))) (node (node (node (node (node (lf 155653) (lf 17114587327) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 1144016568994218042) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399583387) (lf 9371873843126332932172) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043093) (lf 7010456384819777716246) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1253509) (lf 3277089) (lf 1253509) (lf 1253509)) (node (lf 10847144904496058220550) (lf 16107217008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35737953509409) (lf 138554572243056) (lf 35737953509409) (lf 35737953509409)) (node (lf 1144036915530088654) (lf 6789194537325686030362) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1543675923) (lf 3490127) (lf 1543675923) (lf 1543675923)) (node (lf 130304812916909) (lf 9371765739143089799212) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893197963) (lf 8191075021639542636556) (lf 13893197963) (lf 13893197963)) (node (lf 909387) (lf 8117396144929766834212) (lf 909387) (lf 909387))) (node (node (lf 10404368998033136959498) (lf 3449251) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93091568025196665124454420) (lf 9371864823832450269238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434569) (lf 6789194530728616263694) (lf 62127843434569) (lf 62127843434569)) (node (lf 8892402629997261095088) (lf 8117423179721670639676) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1138823) (lf 3227907) (lf 1138823) (lf 1138823)) (node (lf 122606218043535) (lf 138547391594560) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311917) (lf 8043744299713359953998) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610379350171) (lf 6936714444521079078934) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 11476787339) (lf 3440941) (lf 11476787339) (lf 11476787339)) (node (lf 3825606697) (lf 1144046255204073479) (lf 3825606697) (lf 3825606697)) (node (lf 55531042086981) (lf 828743701940862996) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 8191093047033168429088) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12147957909) (lf 3211609) (lf 12147957909) (lf 12147957909)) (node (lf 16040468647) (lf 131952938975276) (lf 16040468647) (lf 16040468647)) (node (lf 121509793849541) (lf 8191201122429109239820) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 8560081975002093977638) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805797005) (lf 3539327) (lf 10805797005) (lf 10805797005)) (node (lf 11437260579666835947558) (lf 954865381221597242) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 5704933395) (lf 8117423154432903200782) (lf 5704933395) (lf 5704933395)) (node (lf 8389566549) (lf 8117459209618201296958) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1155205) (lf 3244301) (lf 1155205) (lf 1155205)) (node (lf 10805829785) (lf 1080977169192976462) (lf 10805829785) (lf 10805829785)) (node (lf 69823350956091) (lf 131955623329876) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733455565) (lf 7969822184643240591382) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 9961376916589078724614) (lf 3178809) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3020251147) (lf 9150422816960100646942) (lf 3020251147) (lf 3020251147)) (node (lf 98531217785703672605851654) (lf 990893081346408504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 7305739403486046912544) (lf 15638257831) (lf 15638257831))) (node (node (lf 7895918115861830975622) (lf 3318163) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 1080962874132135988) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 6493929531958414721038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 8191210149419573297200) (lf 16980484269) (lf 16980484269))) (node (node (lf 14832279693) (lf 11543085061) (lf 14832279693) (lf 14832279693)) (node (lf 35737953558569) (lf 136351925076026) (lf 35737953558569) (lf 35737953558569)) (node (lf 120960776315076) (lf 6789122476433113088020) (lf 120960776315076) (lf 120960776315076)) (node (lf 66528305946681) (lf 8560289158177139441734) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 598023) (lf 3162391) (lf 598023) (lf 598023)) (node (lf 88255274414891845003001860) (lf 14362402902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196298398) (lf 126458467762266) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 52232909873183) (lf 8117504223624242528278) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (node (lf 33538393350157) (lf 9371909846634584522782) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286981) (lf 8190993956846249820172) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404901) (lf 7969885240535582031904) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805780631) (lf 3342697) (lf 10805780631) (lf 10805780631)) (node (lf 132503030833297) (lf 139650057355316) (lf 132503030833297) (lf 132503030833297)) (node (lf 131406606508239) (lf 8191048001141289992206) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958095) (lf 7969849224932702535736) (lf 1958095) (lf 1958095))) (node (node (lf 52229017165847) (lf 12080701492) (lf 52229017165847) (lf 52229017165847)) (node (lf 1116994424628740264) (lf 14362001472) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 14564384967) (lf 8117396136133673811988) (lf 14564384967) (lf 14564384967)) (lf 8389566557)))) (node (node (node (node (lf 548871) (lf 8523849793) (lf 548871) (lf 548871)) (node (lf 105014166282391) (lf 116557158711360) (lf 105014166282391) (lf 105014166282391)) (node (lf 855787295844155546) (lf 119860458373196) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1117012018962530456) (lf 8559982887014198624278) (lf 1117012018962530456) (lf 1117012018962530456))) (node (node (lf 1384601) (lf 3195173) (lf 1384601) (lf 1384601)) (node (lf 12282290339) (lf 16644087928) (lf 12282290339) (lf 12282290339)) (node (lf 96716463925156082222497824) (lf 139654889193596) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1144036915261587614) (lf 6936804518712649908250) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10403094675) (lf 3260753) (lf 10403094675) (lf 10403094675)) (node (lf 130304812884109) (lf 9371783753541599313964) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 6936768482219049484300) (lf 1679437) (lf 1679437)) (node (lf 1007659) (lf 7231979450987862016036) (lf 1007659) (lf 1007659))) (node (node (lf 12550660251) (lf 3391869) (lf 12550660251) (lf 12550660251)) (node (lf 101716973625493) (lf 117659958689846) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716465226405969936) (lf 8191147080333092323342) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958563) (lf 7969885255928744820796) (lf 958563) (lf 958563)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 8191075032088930599054) (lf 13691297868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021045) (lf 9371927887421373104206) (lf 139100906021045) (lf 139100906021045)) (node (lf 122060556427418) (lf 6936723451720333836310) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 42334217707533) (lf 3244337) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653543) (lf 94568603549726) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115943859833552900) (lf 828747000475746330) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497435301) (lf 8191102054232423186464) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1237015) (lf 3342681) (lf 1237015) (lf 1237015)) (node (lf 12819194023) (lf 9372026947921477763116) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323589) (lf 8560172032700990390284) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 7969840207837843128358) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684845205) (lf 837756401169678366) (lf 12684845205) (lf 12684845205)) (node (lf 12819308727) (lf 1116994970222854202) (lf 12819308727) (lf 12819308727)) (node (lf 1744981) (lf 8191237152325639897102) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8191327250706466537534) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 122887) (lf 3162383) (lf 122887) (lf 122887)) (node (lf 2617548835) (lf 1144027563506122757) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148511) (lf 9372026969911710318676) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853197) (lf 7010609507207108591638) (lf 14832853197) (lf 14832853197))) (node (node (lf 10671497359) (lf 3359035) (lf 10671497359) (lf 10671497359)) (node (lf 11611234467) (lf 1116979577060065310) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 936852083230507068) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243941) (lf 8560118000500578123808) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (node (lf 62125695672337) (lf 9371873829932193398836) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523106831) (lf 7231799294908138962958) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 8191237171017337569328) (lf 7584211023) (lf 7584211023))) (node (node (lf 990879889287708812) (lf 1026915279751708679) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 94298575369917379513745432) (lf 9298276008120105762874) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 990910679573102740) (lf 7969714097152671875092) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 66527500640313) (lf 8560289163674697580624) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598021) (lf 3293463) (lf 598021) (lf 598021)) (node (lf 99517413499043) (lf 1117010363385823237) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356228145) (lf 139652607492186) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364418591) (lf 8191345243114743496726) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9731956877) (lf 3162439) (lf 9731956877) (lf 9731956877)) (node (lf 90673421238059478307651596) (lf 131951999451166) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047159881) (lf 8559955859918876213260) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 8117504229121800667168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12416393365) (lf 3457387) (lf 12416393365) (lf 12416393365)) (node (lf 3557187619) (lf 8855473082258443518004) (lf 3557187619) (lf 3557187619)) (node (lf 122609439694991) (lf 7010483402019495477262) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584161873) (lf 7969876246530466807864) (lf 7584161873) (lf 7584161873))) (node (node (lf 17044242358287) (lf 12214902838) (lf 17044242358287) (lf 17044242358287)) (node (lf 1116994424494424216) (lf 15301640256) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14967038103) (lf 8117423157731438084116) (lf 14967038103) (lf 14967038103)) (lf 8389369917)))) (node (node (node (node (lf 286739) (lf 8389599345) (lf 286739) (lf 286739)) (node (lf 122608365609119) (lf 524293) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 131955086458956) (lf 35738222026805) (lf 35738222026805)) (node (lf 52233044189211) (lf 7010483406417541988374) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1812045835) (lf 3326245) (lf 1812045835) (lf 1812045835)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 9372026979807314968678) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 8191210137324945391642) (lf 811075) (lf 811075))) (node (node (lf 46732801122323) (lf 3473749) (lf 46732801122323) (lf 46732801122323)) (node (lf 8707709976289488486540) (lf 1116987273641459756) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140365) (lf 8191147079233580695564) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 8560181053094384680996) (lf 1941707) (lf 1941707))) (node (node (lf 12550627467) (lf 3506557) (lf 12550627467) (lf 12550627467)) (node (lf 101167217803412) (lf 131953610063926) (lf 101167217803412) (lf 101167217803412)) (node (lf 131955422773452) (lf 7674674275065304383502) (lf 131955422773452) (lf 131955422773452)) (node (lf 811059) (lf 8191291220809935880252) (lf 811059) (lf 811059)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1144026464598868044) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 139651802185806) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 6936768487716607623190) (lf 1810525) (lf 1810525))) (node (node (lf 9887797121270128132100) (lf 3391797) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12416524453) (lf 9297969747952281223198) (lf 12416524453) (lf 12416524453)) (node (lf 125908377247941) (lf 972865487086747680) (lf 125908377247941) (lf 125908377247941)) (node (lf 127558718357668) (lf 7674638256163890004000) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 84023517438318590189256710) (lf 3473755) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040386703) (lf 6863008549512073887796) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323533) (lf 5534689832924518449166) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 6936804530807277813808) (lf 16175177957) (lf 16175177957))) (node (node (lf 14832607387) (lf 10604290078) (lf 14832607387) (lf 14832607387)) (node (lf 105015642742935) (lf 9371864826031473524794) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 8560289127390813863950) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039991) (lf 8191246189211708604484) (lf 2039991) (lf 2039991)))) (node (node (node (lf 1171591) (lf 3293455) (lf 1171591) (lf 1171591)) (node (lf 93469629776035) (lf 14227767301) (lf 93469629776035) (lf 93469629776035)) (node (lf 12819325111) (lf 9371927891819419615318) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 8117414151631694954518) (lf 16980353237) (lf 16980353237))) (node (node (lf 7600770206283894702214) (lf 3506491) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1400971) (lf 9371864810638310735902) (lf 1400971) (lf 1400971)) (node (lf 1035945575395639430) (lf 1044938474623098940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454227529) (lf 8191201133424225517600) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5972893719) (lf 3424615) (lf 5972893719) (lf 5972893719)) (node (lf 11216124835161333661712) (lf 117659824472116) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 100949364644900102929465414) (lf 8191029986742780477454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 8191345257408394657840) (lf 16175194343) (lf 16175194343))) (node (node (lf 990895282853150860) (lf 819754097153851444) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 101717107974313) (lf 1144026463994478656) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106488855) (lf 6789140490831622602772) (lf 48934106488855) (lf 48934106488855)) (lf 16711884985))) (node (node (node (lf 335897) (lf 3244315) (lf 335897) (lf 335897)) (node (lf 125906229502117) (lf 14630821978) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592305) (lf 136354743648356) (lf 4362592305) (lf 4362592305)) (node (lf 140202699612375) (lf 6936696432321592819738) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10805715085) (lf 3293511) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511147) (lf 9372062969021915398174) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107553867) (lf 6789077436038792790028) (lf 6107553867) (lf 6107553867)) (node (lf 1117020816129425576) (lf 8191327234213792120864) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14564139161) (lf 3359091) (lf 14564139161) (lf 14564139161)) (node (lf 33538661834773) (lf 102266795671606) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297862) (lf 7969714093854136991758) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074449) (lf 8560226100085774745656) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 52228882915343) (lf 1144014369366392839) (lf 52228882915343) (lf 52228882915343)) (node (lf 32439015923739) (lf 16912449600) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 8191246162823429537812) (lf 66526426882133) (lf 66526426882133)) (lf 16980476092)))) (node (node (node (node (lf 1138821) (lf 1729451534465302592) (lf 1138821) (lf 1138821)) (node (lf 105014032031887) (lf 125353251864640) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 9371981929517390020684) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961242) (lf 8117288050842128351254) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 10403029131) (lf 3260711) (lf 10403029131) (lf 10403029131)) (node (lf 7046766631) (lf 17046757502) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 9372081032898448162936) (lf 1613893) (lf 1613893)) (node (lf 59930430971941) (lf 8560289133987883630618) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 83418980840614172431630340) (lf 3473751) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819243179) (lf 116559775957036) (lf 12819243179) (lf 12819243179)) (node (lf 100344827939107644646129676) (lf 7969822179145682452492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 8191345250811324891172) (lf 1663147) (lf 1663147))) (node (node (lf 120407194820747) (lf 3408255) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638441930791) (lf 9372026953419035902006) (lf 34638441930791) (lf 34638441930791)) (node (lf 131955422757008) (lf 8560117990604973473806) (lf 131955422757008) (lf 131955422757008)) (node (lf 8121131109) (lf 8191345264005464424508) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 106501) (lf 3293449) (lf 106501) (lf 106501)) (node (lf 1297071879269629976) (lf 13825515598) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1135011022429913260) (lf 9371909876321398472788) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 68725718556749) (lf 8560081966206000955414) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13758505101) (lf 3522869) (lf 13758505101) (lf 13758505101)) (node (lf 15637881001) (lf 9371765731446508404766) (lf 15637881001) (lf 15637881001)) (node (lf 1026937276964839556) (lf 846777891659677752) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208364209916567371846) (lf 8560081971703559094304) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 118208171548823) (lf 3277149) (lf 118208171548823) (lf 118208171548823)) (node (lf 1071953479747289230) (lf 102266661453876) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898132676) (lf 8559955861018387841038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 8560118009296671146032) (lf 16980484325) (lf 16980484325))) (node (node (lf 12684894349) (lf 94566925991980) (lf 12684894349) (lf 12684894349)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (node (lf 121510599237829) (lf 8117243013746342936596) (lf 121510599237829) (lf 121510599237829)) (node (lf 1892567) (lf 8560262135479863541828) (lf 1892567) (lf 1892567)))) (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 1026937272199315540) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 136353804124246) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938767) (lf 8117423158830949711894) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 3288473615) (lf 3547567) (lf 3288473615) (lf 3288473615)) (node (lf 26941055131661) (lf 9371873817837565493278) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416071) (lf 999920070199853148) (lf 5436416071) (lf 5436416071)) (node (lf 108807456308923179341512744) (lf 7969876233336327274528) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3825475609) (lf 3211625) (lf 3825475609) (lf 3825475609)) (node (lf 16174686381) (lf 126455917625396) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 6789095451536813932558) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 7969840217733447778360) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636831121435) (lf 963869285229969460) (lf 34636831121435) (lf 34636831121435)) (node (lf 136901614297241) (lf 963886874261880896) (lf 136901614297241) (lf 136901614297241)) (node (lf 12617996332616565440534) (lf 8191147083631627206676) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1040507))) (node (node (node (lf 1187975) (lf 3522847) (lf 1187975) (lf 1187975)) (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575929) (lf 136354877866086) (lf 4362575929) (lf 4362575929)) (node (lf 140202699612319) (lf 8117288053041151606810) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14027071633) (lf 3457357) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511141) (lf 9371756731943835041836) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 8191048000041778364428) (lf 14698520779) (lf 14698520779)) (node (lf 1007725) (lf 8560081973902582349860) (lf 1007725) (lf 1007725))) (node (node (lf 50029859659787) (lf 3506547) (lf 50029859659787) (lf 50029859659787)) (node (lf 33538661720085) (lf 12214337590) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 6789140487533087719438) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 7231979464182001549372) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 52231030431767) (lf 12482723845) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178115550791936065562) (lf 1135033558256894016) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601495457816) (lf 8191345242015231868948) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 2089087))))) (node (node (node (node (node (lf 90119) (lf 140203706269886) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 112159112134720) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911211163) (lf 116561923440716) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026649) (lf 7674539171474529533974) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 1384581) (lf 3293473) (lf 1384581) (lf 1384581)) (node (lf 88859811120682653817520134) (lf 16107044871) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362543153) (lf 139654083887216) (lf 4362543153) (lf 4362543153)) (node (lf 1004422578034032798) (lf 7674638252865355120666) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (node (lf 130304007577741) (lf 837764092986343468) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 8560009903114404757516) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 8560118002699601379364) (lf 909355) (lf 909355))) (node (node (lf 10404369013426501148690) (lf 3187075) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 93091568025198314593222676) (lf 113261912113206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418185) (lf 6936768483318561112078) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919390896) (lf 8191210156016643063868) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 122608365592727) (lf 138547525812288) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570810925) (lf 117661569302606) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733373595) (lf 8117306065240637866006) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 13624270987) (lf 3457325) (lf 13624270987) (lf 13624270987)) (node (lf 7046832169) (lf 1135043454465704056) (lf 7046832169) (lf 7046832169)) (node (lf 97926090784102505085681668) (lf 846758100450377748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132933) (lf 8560027928508030550048) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14295441557) (lf 3227993) (lf 14295441557) (lf 14295441557)) (node (lf 12819243151) (lf 136350985551916) (lf 12819243151) (lf 12819243151)) (node (lf 112713566560397) (lf 8117423153333391573004) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 6936804525309719674918) (lf 7584194605) (lf 7584194605))) (node (node (lf 12684894363) (lf 3309953) (lf 12684894363) (lf 12684894363)) (node (lf 11437260579666835947542) (lf 12482773050) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 6107619411) (lf 8191210130727875624974) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 8191246185913173721150) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1220741) (lf 3260685) (lf 1220741) (lf 1220741)) (node (lf 10805829777) (lf 1080977169327194190) (lf 10805829777) (lf 10805829777)) (node (lf 35738356211743) (lf 136353669906516) (lf 35738356211743) (lf 35738356211743)) (node (lf 139103053766869) (lf 8117396137233185439766) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 81605370651179753903570950) (lf 3227961) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959775267) (lf 9297996769550045495326) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821732469624815622) (lf 855787289937690684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 7674674284960909033504) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737416605737) (lf 1144013269854847028) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 6789077437138304417806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 8560145030894435418160) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832607381) (lf 11543814188) (lf 14832607381) (lf 14832607381)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 120960776315028) (lf 6936696429023057936404) (lf 120960776315028) (lf 120960776315028)) (node (lf 8121032793) (lf 8191327260602071187536) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 139269) (lf 3211543) (lf 139269) (lf 139269)) (node (lf 88255274414894044227608580) (lf 1026938371710943318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35738356260921) (lf 131956025983066) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825364451359) (lf 8191291199919214952470) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 3288604689) (lf 3260741) (lf 3288604689) (lf 3288604689)) (node (lf 33538124849165) (lf 119857371365406) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 5534689831825006821388) (lf 7047028805) (lf 7047028805)) (node (lf 128108608659625) (lf 8117459193125526880288) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12416393367) (lf 3359083) (lf 12416393367) (lf 12416393367)) (node (lf 1080961228892078224) (lf 8486529193584326639668) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609573945487) (lf 6493974567954688507918) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974385) (lf 8191210153817619808312) (lf 1974385) (lf 1974385))) (node (node (lf 34636831121423) (lf 1116991672560844852) (lf 34636831121423) (lf 34636831121423)) (node (lf 1116994424628740248) (lf 1135024762163740736) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 119311441649815) (lf 8560117993903508357140) (lf 119311441649815) (lf 119311441649815)) (lf 8389566525)))) (node (node (node (node (lf 155659) (lf 8523817073) (lf 155659) (lf 155659)) (node (lf 122606352326807) (lf 116557292929088) (lf 122606352326807) (lf 122606352326807)) (node (lf 103366643761306) (lf 9371927886321861476428) (lf 103366643761306) (lf 103366643761306)) (node (lf 136354006220952) (lf 6493974572352735019030) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 756688309946728580) (lf 3227941) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 15503515811) (lf 16643981319) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 9298194966416557129828) (lf 1597507) (lf 1597507)) (node (lf 9371950412022486253726) (lf 8191183115727181119514) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10403111059) (lf 3342673) (lf 10403111059) (lf 10403111059)) (node (lf 6936768500368374268044) (lf 954857684640202796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 7231916387398939181068) (lf 42336231399437) (lf 42336231399437)) (node (lf 614443) (lf 8191210142822503530532) (lf 614443) (lf 614443))) (node (node (lf 14698143899) (lf 3416479) (lf 14698143899) (lf 14698143899)) (node (lf 103915996881045) (lf 119858981978166) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178595533) (lf 6936804512115580141582) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 8117459208518689669180) (lf 958547) (lf 958547)))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104918) (lf 13691314252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107373) (lf 131955220676686) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 7305658333195195957270) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 9887652990688889487364) (lf 3260721) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12416524455) (lf 6862999530218191224862) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115943860034904068) (lf 846761398985261082) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 129757943210180) (lf 6789194540624220913696) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 47830836387863) (lf 3359067) (lf 47830836387863) (lf 47830836387863)) (node (lf 11476983951) (lf 9298276000423524368428) (lf 11476983951) (lf 11476983951)) (node (lf 114912724033677) (lf 8191291194421656813580) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501005) (lf 8560136018197622521894) (lf 8389501005) (lf 8389501005))) (node (node (lf 14832328853) (lf 86870478815262) (lf 14832328853) (lf 14832328853)) (node (lf 101717107859607) (lf 1135009369000771642) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 8191291195521168441358) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089209) (lf 8191345265104976052286) (lf 2089209) (lf 2089209)))) (node (node (node (lf 188423) (lf 3211535) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 1144027563506122759) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705591) (lf 9372062998708729348180) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353243) (lf 7305757412386998288406) (lf 16980353243) (lf 16980353243))) (node (node (lf 13892722831) (lf 3391803) (lf 13892722831) (lf 13892722831)) (node (lf 12550774955) (lf 1134993975837982750) (lf 12550774955) (lf 12550774955)) (node (lf 127008023109831) (lf 972880880249536572) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755045) (lf 7010609512704666730528) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1677910037) (lf 3506533) (lf 1677910037) (lf 1677910037)) (node (lf 62126769446929) (lf 116560312827956) (lf 62126769446929) (lf 62126769446929)) (node (lf 61029271347279) (lf 7674521152677973508110) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735143) (lf 8117504237917893689392) (lf 8523735143) (lf 8523735143))) (node (node (lf 990895282853200020) (lf 1080958476085460999) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 94300641405253634983526424) (lf 9372062984415078187066) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1761367) (lf 8117288049742616723476) (lf 1761367) (lf 1761367)) (node (lf 13872496542763149099064) (lf 8191345279398627213400) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 204817) (lf 3326231) (lf 204817) (lf 204817)) (node (lf 125905692565667) (lf 1117010364258517078) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356228129) (lf 9372081016405773746266) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364353055) (lf 8560289131788860375062) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 10805715087) (lf 3211591) (lf 10805715087) (lf 10805715087)) (node (lf 90673421238057828838834188) (lf 136350046027806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 5682272791614206427148) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 8191291205416773091360) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14563877013) (lf 3539307) (lf 14563877013) (lf 14563877013)) (node (lf 3959873587) (lf 9372026952319524274228) (lf 3959873587) (lf 3959873587)) (node (lf 122609439662223) (lf 7231844330904412749838) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584161841) (lf 8117450199120411656248) (lf 7584161841) (lf 7584161841))) (node (node (lf 34636696870935) (lf 12214919222) (lf 34636696870935) (lf 34636696870935)) (node (lf 1531963) (lf 15435874368) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 8191210134026410508308) (lf 14430036119) (lf 14430036119)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 548883) (lf 8389599297) (lf 548883) (lf 548883)) (node (lf 87421577519247) (lf 1089600) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026797) (lf 136353133035596) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398278171) (lf 7231844335302459260950) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 2885787659) (lf 3162407) (lf 2885787659) (lf 2885787659)) (node (lf 2751782949) (lf 17046683653) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 9298276032309361573990) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 8560226083593100328986) (lf 811043) (lf 811043))) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709974640019669132) (lf 1144008871808335916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132458639373) (lf 8560081960708442816524) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 8191291207615796346916) (lf 1941675) (lf 1941675))) (node (node (lf 14698111115) (lf 3539325) (lf 14698111115) (lf 14698111115)) (node (lf 103366241058964) (lf 136351656640566) (lf 103366241058964) (lf 103366241058964)) (node (lf 114912791199888) (lf 7969822180245194080270) (lf 114912791199888) (lf 114912791199888)) (node (lf 679987) (lf 8117540273311982485564) (lf 679987) (lf 679987)))) (node (node (node (lf 1597603) (lf 3211529) (lf 1597603) (lf 1597603)) (node (lf 1318945) (lf 963883578881130574) (lf 1318945) (lf 1318945)) (node (lf 139100905971885) (lf 9372026966613175435342) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398294605) (lf 7010555464011580047382) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15637749925) (lf 9371756724247253647390) (lf 15637749925) (lf 15637749925)) (node (lf 954875284410613892) (lf 846766896543399972) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 129757741613220) (lf 7969786161343779700768) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040583311) (lf 100067638165556) (lf 16040583311) (lf 16040583311)) (node (lf 121509793800333) (lf 5903624714399380570126) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980517101) (lf 7010591507102250238000) (lf 16980517101) (lf 16980517101))) (node (node (lf 10805747853) (lf 10604306462) (lf 10805747853) (lf 10805747853)) (node (lf 12819292327) (lf 9371873833230728282170) (lf 12819292327) (lf 12819292327)) (node (lf 51132995510293) (lf 5903633724897170210836) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089191) (lf 8560181070686570725444) (lf 2089191) (lf 2089191)))) (node (node (node (lf 1237127) (lf 3326223) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 14228168788) (lf 1351717) (lf 1351717)) (node (lf 105015911309471) (lf 125358687682646) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 8191201127926667378710) (lf 16980353229) (lf 16980353229))) (node (node (lf 1187857) (lf 3522875) (lf 1187857) (lf 1187857)) (node (lf 12550758563) (lf 7896134291938117009438) (lf 12550758563) (lf 12550758563)) (node (lf 1035945575865442438) (lf 972881979761164350) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738633) (lf 8560136014899087638560) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214797333) (lf 3457383) (lf 2214797333) (lf 2214797333)) (node (lf 11216124835161333628944) (lf 8855401024664405458996) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100949364644899552838074382) (lf 8559964868217642598414) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114734831) (lf 8560280138883256778800) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302559) (lf 98964972503092) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 13825065024) (lf 101717107974297) (lf 101717107974297)) (node (lf 52232641372183) (lf 7969732111551181389844) (lf 52232641372183) (lf 52232641372183)) (lf 136904835801273))) (node (node (node (lf 598041) (lf 3277083) (lf 598041) (lf 598041)) (node (lf 6641602578041397330052) (lf 14630838362) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592289) (lf 138553766936676) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099679) (lf 7010483408616565243930) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 11879456909) (lf 3342663) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292621) (lf 6862999537914772619308) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521035) (lf 7010438364923710062604) (lf 6107521035) (lf 6107521035)) (node (lf 1117024664621465768) (lf 8191345248612301635616) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 7969822190145161576596) (lf 3391859) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286629) (lf 9150422830154240180278) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191291231262545068174) (lf 8117288046444081840142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191877809) (lf 8117540271112959230008) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52231030431771) (lf 102263507386426) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124558541550665770) (lf 17046683712) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 8560181044298291658772) (lf 66526426865737) (lf 66526426865737)) (lf 16980345020)))) (node (node (node (node (lf 1204357) (lf 1729451534196801600) (lf 1204357) (lf 1204357)) (node (lf 122606218076303) (lf 125353386082368) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860077) (lf 9372026965513663807564) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357895706) (lf 8191075027137100775446) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 11476770955) (lf 3309863) (lf 11476770955) (lf 11476770955)) (node (lf 3288670245) (lf 1117018060839911524) (lf 3288670245) (lf 3288670245)) (node (lf 55531042021443) (lf 828739303894351884) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 6493992592248802672672) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10182981059645083369476) (lf 3490135) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11879669903) (lf 117659287601196) (lf 11879669903) (lf 11879669903)) (node (lf 114912724082885) (lf 8117396131735627300876) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857723052202) (lf 8560280132286187012132) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 9372062982216054931510) (lf 34638441930775) (lf 34638441930775)) (node (lf 5839167571) (lf 7010609502809062080526) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 8560289152679581302844) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 172037) (lf 3326217) (lf 172037) (lf 172037)) (node (lf 1297071879269629968) (lf 13825531982) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1564735) (lf 119860995244116) (lf 1564735) (lf 1564735)) (node (lf 1567303803656110156) (lf 6936804516513626652694) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 13758734477) (lf 3408183) (lf 13758734477) (lf 13758734477)) (node (lf 1400875) (lf 837756396404949022) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 972878681226281016) (lf 1630279) (lf 1630279)) (node (lf 13208364209366475784230) (lf 6936804522011184791584) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 118209782145171) (lf 3342685) (lf 118209782145171) (lf 118209782145171)) (node (lf 1071961176731369614) (lf 9371783757939645825076) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8117504253868195217548) (lf 5682272792713718054926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 7231970450385677025328) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832377997) (lf 927836090164428844) (lf 14832377997) (lf 14832377997)) (node (lf 35737953558581) (lf 125356808634426) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510599237781) (lf 8191029990041315360788) (lf 121510599237781) (lf 121510599237781)) (node (lf 1892535) (lf 8191345268403510935620) (lf 1892535) (lf 1892535)))) (node (node (node (lf 139271) (lf 3277077) (lf 139271) (lf 139271)) (node (lf 55528894341157) (lf 1117009264746889300) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866527) (lf 138552827412566) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451415) (lf 8191210135125922136086) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 5435957263) (lf 3490115) (lf 5435957263) (lf 5435957263)) (node (lf 24741897609229) (lf 116558836432926) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973286983) (lf 6789041407241773760524) (lf 5973286983) (lf 5973286983)) (node (lf 108807751456828358694338600) (lf 8117450185926272122912) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5972959257) (lf 3228009) (lf 5972959257) (lf 5972959257)) (node (lf 16174686377) (lf 131953475846196) (lf 16174686377) (lf 16174686377)) (node (lf 122609573945543) (lf 7010456380421731205134) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958119) (lf 8117414170323392626744) (lf 1958119) (lf 1958119))) (node (node (lf 52229017165851) (lf 12080021509) (lf 52229017165851) (lf 52229017165851)) (node (lf 136901614280873) (lf 14227767360) (lf 136901614280873) (lf 136901614280873)) (node (lf 122610110881991) (lf 8560081965106489327636) (lf 122610110881991) (lf 122610110881991)) (lf 1007707))) (node (node (node (lf 1253511) (lf 3178785) (lf 1253511) (lf 1253511)) (node (lf 8412526040113757855876) (lf 15435874309) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 138553901154406) (lf 35738221944865) (lf 35738221944865)) (node (lf 122609976598687) (lf 8191075029336124031002) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 14027202705) (lf 3490125) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 6863008545114027376684) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 6493974566855176880140) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 6936804524210208047140) (lf 893003) (lf 893003))) (node (node (lf 50031738740763) (lf 3539315) (lf 50031738740763) (lf 50031738740763)) (node (lf 93089501971846011145191444) (lf 1080963973643763766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8781650092016033906830) (lf 6936714440123032567822) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789224625) (lf 7305766440476973973564) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52231030431759) (lf 12483338298) (lf 52231030431759) (lf 52231030431759)) (node (lf 94905178124557991190806554) (lf 1144046255204073536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048106303450790821912) (lf 5903651740395191353366) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8523735135))))) (node (node (node (node (node (lf 155655) (lf 8523849849) (lf 155655) (lf 155655)) (node (lf 122606352326811) (lf 112159246352448) (lf 122606352326811) (lf 122606352326811)) (node (lf 104466222637226) (lf 9371900864724097204300) (lf 104466222637226) (lf 104466222637226)) (node (lf 136354006221012) (lf 8117261029244364079126) (lf 136354006221012) (lf 136354006221012))) (node (node (lf 1253521) (lf 3326241) (lf 1253521) (lf 1253521)) (node (lf 10847144912192706764806) (lf 16107233392) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362543137) (lf 138555109113976) (lf 4362543137) (lf 4362543137)) (node (lf 1144036915530088606) (lf 8191147086930162090010) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (node (lf 103915460010125) (lf 102266124582956) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504331) (lf 8191093036038052151308) (lf 14698504331) (lf 14698504331)) (node (lf 811083) (lf 8117414159328276348964) (lf 811083) (lf 811083))) (node (node (lf 10404369013426501148682) (lf 3219847) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 103916265447589) (lf 9371873831031705026614) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396576851988690042896) (lf 7674638246268285353998) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1085498367650955440) (lf 8117450201319434911804) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 122608365592719) (lf 927853682350473292) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399665325) (lf 9371909873022863589454) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245001371) (lf 8191093041535610290198) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3178801) (lf 1155085) (lf 1155085)) (node (lf 7046897705) (lf 1144052852273938439) (lf 7046897705) (lf 7046897705)) (node (lf 97926681079912863791333380) (lf 846759199962005526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 6494001599448057430048) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14295670933) (lf 3277145) (lf 14295670933) (lf 14295670933)) (node (lf 16040583345) (lf 138550008840236) (lf 16040583345) (lf 16040583345)) (node (lf 121509793849485) (lf 8191210129628363997196) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501029) (lf 8560118003799113007142) (lf 8389501029) (lf 8389501029))) (node (node (lf 14832378011) (lf 125353251864583) (lf 14832378011) (lf 14832378011)) (node (lf 105015777091751) (lf 1026922976333267002) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 7305793436785970806798) (lf 6107586627) (lf 6107586627)) (node (lf 7852564565) (lf 8191291221909447508030) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1351813) (lf 3293453) (lf 1351813) (lf 1351813)) (node (lf 88521290481808) (lf 1117005966212005966) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823350956087) (lf 138552693194836) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 8191183113528157863958) (lf 14832853205) (lf 14832853205))) (node (node (lf 9961593097067841052678) (lf 3277113) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3959775243) (lf 9371783745845017919518) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768226848774) (lf 882808887701962812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 7969822190140798730272) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 3375461) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416605713) (lf 112162266251316) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 6936651389728249266190) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7674728336952530599984) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832607373) (lf 11543085063) (lf 14832607373) (lf 14832607373)) (node (lf 66524816023605) (lf 139650460008506) (lf 66524816023605) (lf 66524816023605)) (node (lf 118761551593620) (lf 7231844334202947633172) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121032761) (lf 8191345275000580702288) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 204805) (lf 3227927) (lf 204805) (lf 204805)) (node (lf 99517145063587) (lf 1035945570965700694) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356260913) (lf 136354072559706) (lf 35738356260913) (lf 35738356260913)) (node (lf 69825364418639) (lf 8560226081394077073430) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5436088337) (lf 3293509) (lf 5436088337) (lf 5436088337)) (node (lf 90671650296583557193433100) (lf 9371927861033094037534) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973352521) (lf 6051198665889813790732) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803303) (lf 8191246169420499304480) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14563877015) (lf 3391851) (lf 14563877015) (lf 14563877015)) (node (lf 3691421747) (lf 8855464075059188760628) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 6789122473134578204686) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856913489) (lf 8560145035292481929272) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 52229017165839) (lf 1144013270459334708) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150418326558640242840) (lf 14630469696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384919) (lf 7010609506107596963860) (lf 14564384919) (lf 14564384919)) (lf 8389501021)))) (node (node (node (node (lf 286731) (lf 8523817025) (lf 286731) (lf 286731)) (node (lf 105014166282383) (lf 119855693643840) (lf 105014166282383) (lf 105014166282383)) (node (lf 104466155389082) (lf 125358016593996) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354006204568) (lf 6789122477532624715798) (lf 136354006204568) (lf 136354006204568))) (node (node (lf 1138699) (lf 3260709) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 16644104312) (lf 15503646887) (lf 15503646887)) (node (lf 4765294659) (lf 9372026978707803340900) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 7010609509406131847194) (lf 827491) (lf 827491))) (node (node (lf 84672462880915) (lf 3375445) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 11543248940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140421) (lf 7674638245168773726220) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 7969885242734605287460) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12550627475) (lf 3441021) (lf 12550627475) (lf 12550627475)) (node (lf 103366442524836) (lf 125356540198966) (lf 103366442524836) (lf 103366442524836)) (node (lf 132505178595473) (lf 7010591488410552565774) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 8191246184813662093372) (lf 958515) (lf 958515)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104910) (lf 1117004866700378188) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021037) (lf 136353267253326) (lf 139100906021037) (lf 139100906021037)) (node (lf 120960977551514) (lf 8191102048734865047574) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 9887797105876965343236) (lf 3309873) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15637749927) (lf 810734798640676894) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 828750299010629664) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757943210148) (lf 6936768493214165762080) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819193999) (lf 9372062976718496792620) (lf 12819193999) (lf 12819193999)) (node (lf 130306960662733) (lf 8560226075896518934540) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389500973) (lf 8191210143922015158310) (lf 8389500973) (lf 8389500973))) (node (node (lf 12684845197) (lf 927828393717252126) (lf 12684845197) (lf 12684845197)) (node (lf 12416639143) (lf 1144016568389730362) (lf 12416639143) (lf 12416639143)) (node (lf 51133264076869) (lf 8191327224318187470862) (lf 51133264076869) (lf 51133264076869)) (node (lf 2040039) (lf 8560289153779092930622) (lf 2040039) (lf 2040039)))) (node (node (node (lf 319495) (lf 3244303) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 963886877416013908) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705567) (lf 9372081013107238862932) (lf 69823216705567) (lf 69823216705567)) (node (lf 139103053717709) (lf 7674692293861860409366) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 13892706443) (lf 3440955) (lf 13892706443) (lf 13892706443)) (node (lf 1400995) (lf 1144001175226941470) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 990895278759051324) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642343) (lf 7969840204539308245024) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214797335) (lf 3539301) (lf 2214797335) (lf 2214797335)) (node (lf 11215908654132547092496) (lf 8412670159695316156468) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 52232238784527) (lf 7969669057857863204878) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 8191291214212866113584) (lf 7449927759) (lf 7449927759))) (node (node (lf 990895282853200012) (lf 1116987274514333740) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 94300641436780481776779288) (lf 9372080998813587701818) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 52232775721031) (lf 8191075026037589147668) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712016089) (lf 8560289170271767347292) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 335889) (lf 3162395) (lf 335889) (lf 335889)) (node (lf 125906229436579) (lf 1135024762768031830) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592313) (lf 126459138850916) (lf 4362592313) (lf 4362592313)) (node (lf 12913288357382309134366) (lf 6493974574551758274586) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 11879456911) (lf 3227975) (lf 11879456911) (lf 11879456911)) (node (lf 90673421238059478307602444) (lf 138549069316126) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 5903633720499123699724) (lf 5302231115) (lf 5302231115)) (node (lf 1117024664621465828) (lf 8560226086891635212320) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12416458905) (lf 3285391) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 9372062981116543303732) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 7305631307199385174030) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129454063665) (lf 8191237175415384080440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 52228882915351) (lf 1080963973643681799) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638710399003) (lf 16107044928) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 8560145015501272629268) (lf 1777753) (lf 1777753)) (lf 139104127525053)))) (node (node (node (node (lf 548899) (lf 8389533761) (lf 548899) (lf 548899)) (node (lf 105014032031895) (lf 524295) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723839311931) (lf 138552156323916) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398212635) (lf 7674566193072293806102) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1812062219) (lf 3211559) (lf 1812062219) (lf 1812062219)) (node (lf 3288670247) (lf 17046741118) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 9372063008604333998182) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 8191327230915257237530) (lf 1876069) (lf 1876069))) (node (node (lf 10182836929063844724740) (lf 3408215) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947140) (lf 7231952416195958210572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958091) (lf 8560226089090658467876) (lf 1958091) (lf 1958091))) (node (node (lf 14698373275) (lf 3359103) (lf 14698373275) (lf 14698373275)) (node (lf 846777897163456660) (lf 138550679928886) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1080978823360118928) (lf 8117396132835138928654) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13651140117477859147826) (lf 8191327249606954909756) (lf 13651140117477859147826) (lf 13651140117477859147826)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625612834976808763408) (lf 963883579015348302) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 16980091061) (lf 9372081009808703979598) (lf 16980091061) (lf 16980091061)) (node (lf 68725718605909) (lf 7674638250666331865110) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11610988683) (lf 3473717) (lf 11610988683) (lf 11610988683)) (node (lf 12416589993) (lf 7527091324072197799966) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878448541828) (lf 846767996055027750) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 8117360113933724549152) (lf 1892455) (lf 1892455))) (node (node (lf 84023517546408279848181766) (lf 3539291) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855780697633505422) (lf 9297978767246163886132) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130305886822541) (lf 6789068429939049660430) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 7969822198936891752496) (lf 16175177933) (lf 16175177933))) (node (node (lf 12684894357) (lf 1144001175697211422) (lf 12684894357) (lf 12684894357)) (node (lf 12819292311) (lf 116560715481146) (lf 12819292311) (lf 12819292311)) (node (lf 102762974726248130400632900) (lf 6789077440436839301140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089175) (lf 8191291225207982391364) (lf 2089175) (lf 2089175)))) (node (node (node (lf 1368199) (lf 3178773) (lf 1368199) (lf 1368199)) (node (lf 29140078338083) (lf 14227767303) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866551) (lf 126458199326806) (lf 140200551866551) (lf 140200551866551)) (node (lf 1135028616763703500) (lf 7674701301061115166742) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 1140973581) (lf 3350935) (lf 1140973581) (lf 1140973581)) (node (lf 12550758539) (lf 8043708244528061857822) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 999903577525436478) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 8117423164328507850784) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3825410069) (lf 3506535) (lf 3825410069) (lf 3825410069)) (node (lf 11879686313) (lf 119858847760436) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 5903651735997144842254) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 7010609525898806263864) (lf 16175194319) (lf 16175194319))) (node (node (lf 18144022454295) (lf 927840488210939956) (lf 18144022454295) (lf 18144022454295)) (node (lf 136901614297269) (lf 1135020364117164096) (lf 136901614297269) (lf 136901614297269)) (node (lf 12617996333166656897094) (lf 8560027921910960783380) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 136904768684216))) (node (node (node (lf 598057) (lf 3408159) (lf 598057) (lf 598057)) (node (lf 8412490009117514285188) (lf 1144034161180262490) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738222010417) (lf 139653278580836) (lf 35738222010417) (lf 35738222010417)) (node (lf 140202699612367) (lf 7231844337501482516506) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 14026940557) (lf 3375437) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 810742495222071340) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 8191029985643268849676) (lf 13893214411) (lf 13893214411)) (node (lf 1117024664621449384) (lf 8560289137286418513952) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 954863182198341686) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 8191075022739054264334) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856721) (lf 8191345261806441168952) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 34636696838159) (lf 954865384510095418) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550665754) (lf 1144039658134208576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495457864) (lf 8191291198819703324692) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 139104060407996)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 122608365592731) (lf 131950321729600) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738221977645) (lf 9372081008709192351820) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584816600607743361050) (lf 8560009908611962896406) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 13624254603) (lf 3326247) (lf 13624254603) (lf 13624254603)) (node (lf 3825541157) (lf 1144039658738401380) (lf 3825541157) (lf 3825541157)) (node (lf 46734412161093) (lf 846753702403866636) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 7674584212968361459744) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10182981059645284720644) (lf 3539287) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819243175) (lf 119858310889516) (lf 12819243175) (lf 12819243175)) (node (lf 121510062301387) (lf 8560117989505461846028) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 6789194543922755797030) (lf 1941613) (lf 1941613))) (node (node (lf 8043618172539877081226) (lf 3473791) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339772698647) (lf 9372080996614564446262) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107603027) (lf 8117414147233648443406) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 7305793463174249873470) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 10625612834976808763408) (lf 1026933973664432206) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 1567320846287716428) (lf 7010591492808599076886) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251171) (lf 102265185058846) (lf 3020251171) (lf 3020251171)) (node (lf 56630687948871) (lf 972878682836893752) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 7010591498306157215776) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118209782210711) (lf 3162463) (lf 118209782210711) (lf 118209782210711)) (node (lf 1071961176731336846) (lf 12080119860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707800064226900869260) (lf 5903633721598635327502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 8117414165925346115632) (lf 15906676909) (lf 15906676909))) (node (node (lf 14832607393) (lf 954857687928700972) (lf 14832607393) (lf 14832607393)) (node (lf 31339772813353) (lf 126456320278586) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307415701) (lf 8559964871516177481748) (lf 119311307415701) (lf 119311307415701)) (node (lf 1761463) (lf 8191327255104513048646) (lf 1761463) (lf 1761463)))) (node (node (node (lf 204807) (lf 3293461) (lf 204807) (lf 204807)) (node (lf 88253503491431971867082756) (lf 1144030862645379156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 139652339056726) (lf 12819292319) (lf 12819292319)) (node (lf 52232909938719) (lf 8191237156723686408214) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 2214731789) (lf 3178821) (lf 2214731789) (lf 2214731789)) (node (lf 33538393350181) (lf 8043744273325080887326) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047028807) (lf 6936615359831718608908) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 8191237162221244547104) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5973155865) (lf 3260777) (lf 5973155865) (lf 5973155865)) (node (lf 16174686353) (lf 136351522422836) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967751) (lf 7674539167076483022862) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 8191201146618365050936) (lf 17114718415) (lf 17114718415))) (node (node (lf 18144022421519) (lf 12080685108) (lf 18144022421519) (lf 18144022421519)) (node (lf 136901614280857) (lf 1135023662652096576) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967054551) (lf 7231952420594004721684) (lf 14967054551) (lf 14967054551)) (lf 1007675))) (node (node (node (lf 1384583) (lf 3211553) (lf 1384583) (lf 1384583)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 4362575921) (lf 139653412798566) (lf 4362575921) (lf 4362575921)) (node (lf 140202699579551) (lf 8560009910810986151962) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7674638256168252850316) (lf 3408207) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 130304007577765) (lf 819749694476828716) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 6789122472035066576908) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 7010591500505180471332) (lf 892971) (lf 892971))) (node (node (lf 50031738707979) (lf 3252619) (lf 50031738707979) (lf 50031738707979)) (node (lf 93091568025198314593337380) (lf 1116992771199598646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 8560027918612425900046) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 7674701321951836094524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572614550798358) (lf 12483354682) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559979) (lf 1135043453861691456) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601495359512) (lf 6493947550754970746902) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523604031))))))
set_option maxRecDepth 524288 in
private def p32443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ca89dcda51f4e152c7d251398eae16343c251378eae163c3c2504582ae4112465c3430f1120c641888caa26b1e84393868f0fb2251c45889890d460e0c2da87eca2671eb454b50cfa19e285245bc8b7114b25c445250cf95221eb4867513189e63f52897c7570f0144b68968a9085e70bcc38e512d90162852895c6e70ea61e02894c5a50cba186a480c9711201449e1b4837ea24b0dfc4a5c94b12e222da891c2c1082a428a890c043008e0d6c1648310914725244c188a2a23f0d9c1de83a2a23b1c643c24ffb9ff61e5a88dc045008e0f5c1c950f7a1ee01e288cc6e90d59445e4b8894a818f012c063511591060902889c589047e242c4b78882906f25fc41b8078a223243411c88d7110d43162c490c500f1443e4a48983131d44360b2808ca2172b24884c80b15e1441e4908863930a218a868c16f21a125d64c689750f2d2bde8828b0508362bda882c41d084a2ce235dc2390d76219a881c0e50481440602085b321f2046487fc92310b3261c42c50fd989243ee4058bdc961731ac31c8c1895f72bec20d8b0aa1f3138c30050f7a1aa20d287ac8810481302e61e863b181543ce31c8637180943c60298057067543be0818132a1db12fc63f50eba1d630cc32d8c5ea1d719743308c24a1d331ac614866718a1439e5fa8be70cba2f8a1aac079106e25fc4558354a1cb2f9c31b8bdca1c731a460b8635188d43860b381409083322c634865d18b9061e0c38840a1bf134c2be503fa07e0ce259bc36906da2cda45fc983117d43763d48977930625dc3cb48b3931a22ca492c97f1249436e43e884b930a212a86cc23912a7249435dc97f110112f63a685790aee196425e880112a61aea86bc8810471246e2eb891b0d75241e48390d5930e2102869c17121a303e404650cf90162a5a866c0fb0119432e02688650265430e8618c76a193180441cc0791072249a862d0c5106d431e273815d0c02162c49290c592fe2422446c97f1119430e4058beaa18303c404650bf82e6023249ac65d0b4a186c49a894511a626841fc8705100142f6160841d07f142ee1ad90b98eb20cf285bc3f9215a188285ac4930b8542ce07d8598a163062c857c42d1fb542b646a88db126d246632987f091ff03e4123474b930624622a9c74b0b021c3c47f85529207251448150ab81fa0232854c8db11a925564b88954a09f1f7c226904ea14f1f7c1b6844b07e942967fb8988a1471f7c21f904ea00b1f7c220817d213e0fdc3869004a14303f42cd509f88823f4a313c45b0ec21c74313840e8d7b1a4435e509d81de034a84dc4bf0d75426639a87f2a12f16342bb509589f6190c3175093a1161032848c239030221f4437c98510dd423e441908d907201e2845c71b0c5d23164bf88c492cf0ad437a48ff92ce263447f48c992862322844c5a50bb1421e22d8804906320c445050858e6e1dfa4b5c96b0e1d420e39c850120c942063ac8338931716c47d5482b9056262a83fc2d10e3941f6168845b081d41ee27b907981a215e283ac74520e941de166842d20eb02f4189492d933224b2839c6530fe941c6218906f8e8241b632a87f6a0d71d544025069821a0522833c455081141963ab871ca0c7140c27f8036a0b713dc82d496590622594387482d905a24d2830c0bd0629417e4c6892ea0bb13f427c80369feb3fd4497495392a6267247dc97111f5416e3a2902aa0b3167c31a8618a0af1cf438e50558e761aba829c0d105a2116419e49539306254a1f2c3e50e1d1af625f86bc923725544b8891aa0a31c3c499897112d5413e1b683f48a33186428c892d133223da826c92d13322622825c109025141263ae900aa08f11ac1e55045879e01e4463883992de20e2821c49309a14106024809f0a4a02fa81fc0470552093413c503d87520f8281dc859030f261c43f4185830e00340c2503981be08da774c1410f7e050a771c55f0b2d3b867708ee309b63ba281bc7710b1140d681a8ead054e3aea81ac2a3054a3b2a770c4dd09ce3b82819c04502d6023280dc6c5203540c61268276a05f016424b84f7099d40b615582a9061d40ae166871ca05305cc81050278eb6409627b871ca047010c1848533017d406e02b901aa043015c156808ca03f1d84231501d89f61c7280dc291006a134a80cc0590119405e3b687711ddd40561808364a0270e541f05011834206941ca500f836a06ec1ca488b930e222a805c2a9201540360b78246a017015c126829091d7261447550098fb2401c30e83f7125a1e3c41889890fd9401e3ec88cb11a620c44168989126a186c30e878d0dfa1fb2802c7950c3d400e39d87f2a0031f6c22888009fff3ff43f689891062232c4b983f50e121e5a7fec6f90dfe1e5c1fa8ffb92ee260c4674ff9810e18220cdc7630af906660cc819b006d3fde4cc88ca9feb20ac4cd4ff3827e08ca7bdcf7b1a4214447bf4fdd8d1e1ea43958fdc8ff3102c38a87f89fe3219c4bf884e9fdf09541a182e885d70d0c1754fed89f618ba46cc127039920be41788d89fd705f41fe4fe9825e07fa7f3c6711fcb14043144fe38ce23f5a7f0c4b30d693f7e4cd88cd931a23327eec25d0d453f6e166840a9fb3212c4c289049faf140431843e5931a259a1f1c3e501160f8a7eac7dd0b3e18dc30c4fd38fba05f41fc49979332265a322c6450c513f46043808b06c9) (ReplayFast.packedGroup 6 0x49c1c851e191821e5a462c8ab118a0f428c9c75b2325477e3838618a39b1e9439791cca3bb103c0d98406a3b71d348e5899d200147663a89000a3af1cb43f651d5825e17cc2ec51d38e5a41328e8c1610281473e13986aea39b10943f651cb8d2225da8e4c1270b8d471e160841d214d423e8478236a38b1c6c1895089825e42228e1c36d07ed47060b38146a37f0dfc8dec8bb0f2d46ee09385c4a37305bc1f451b7810e166a8dac42d22ed46ce73481df1b5d46c60b18140a35f216441951ad84e646ae39f86b4a3531d0c8d3c4390fed469620a82c107f1468e3b1871ca34316742db519f8802118a8cec1710c19466e27d864b0c5d4666168840c8ff310c43fc5197859a101a8cac26b061d464e2668572a3231d1405e8540a127065c849518f8926133a489c8fb1225463648e8968a3171e6c2d285f320b1462625288e900f1461e39d87f0a30b266c82f90dea30710443f65181905a25a28bfc73b0d5941662519058a2fb04348bdc165028145e60b9860ea2ef0b34206495788521032481c2b707c1176e27985a512a2255c82f8903123a18842aa81eb0bb545d644e8280a2e70cf419f82cf05211d2e2eb874b126145c61688406a2df413430e516d889e23544c6516b8d9a40f6394903ca0b318d482c895ea2d309cc1c751679336417c4af504da09a1fb28b2c72f0fd9458e410884ca2c3028484e515f8142034a321c6430c5145763b08804a2b71a7c2db89151299456639e84b30d59455e3a086490fe145364808932a2531d0432787f0a20b1d04877c6550fe1437e2d2863921a313c430c50c7856209f285ec2b90de142de2cf906189e6186282cc5b7122224c2823c10d028140f6251869ea06f1c9c3f6501585721bd22bac7170ae93ffe24984d29ffb207c414495f89e2257a25ec7db0979189e16886269fd71f7c85b455389de154a28cc7dd0a3126963ec8ffe93330d648a649878046437a48dc691123524d63ef89348df71bec7fe498581ce431a4c1c2a3208d2606273903692ff1f7c7f5497d884644124bdc04d21dd25e615b90d092e71f6c89449718fbe42f24b7c165207925ae3a2906092bf1f7482c495d81ea40521fcc7df07f11a7e347869e822f00f408b4261807e0982131c03f04c5097e01f825e8957010425544a78082129a252c041094912a602084a8816300ec05840b3807602ca056c03b015902be01d80ae816b00ec05a4135809a04d2099c04d026504de026813682630134098411b807a046a061c04b0185031602580c48193012c0644283809e0a0a142c04f05090a060278280823f00f408f44ad808212b2132c03f04c90a1e0278286823b00f408e4119807a0462261c0510985131602884c48983014426044c980a21322263c051098d20f64cc883c904b25bc41248e592de239244dc96f1135223e4b7888e908b25bc422494592de257a456c96f115921464b78850921725bc48548f192de23c2411c97f104523be4bf895c91c725fc471489992fe2262433c97f10cd216e4bf885a91b725fc47748c191b6230245dc8db117521ee46d887a89232514248491d928a247248ac945122923f64a288fc90f3251443c496392e225aa4a4c983130122d64c188b49223260c488493d9306252246bc8d7127923a646b88e892c3235c4b1492b91ae24aa486c8d7121923d646b88f49287250c4b048af928622ba44ec943113922464a1889092db250c4d24821930e2082470c98711c121c64c38870903f261440f493f930a24fa44ac98511291e5e4be879692d325ec3cb48dd92f21e5a41ec9730f2d1c3e4b6870e907725a4387449191ba124203cc83d00f120d641d8078906720d403c4829906601e200cc829003120964128018904f209c00c482390460062410c8210031455625187290f4e146c053831504aa1a8a46ac8d511b6268c400498d8cca113c0be83f70f2a1f6c1fc870d0e0a2004497c99b131a24bc31043f58fbe0fd21fec7df07f90fde3ef83f687f71f7c1fd47ed8fb21fb2400c7db100118763ee861c8c431f7431046198fba186230dc7dd0c35187e3ee861e8d431a3c35046a38d1e1a8a8a4c0592291452e02c914aa28f014c8a351438e72450a870c05521c14276029909ca27b163489e51398e6e44e283bc74520ed42ee16490baa10f1d848434ee980aa3ba2825c0452095410e02c9042a0a71d8c829506980aa41a2818c2a92061406e157901aa04703dc811429180ae0a42269c05909a5135e02c84d689a3016426844cf80b2133a26ac05909a909de0238276828701540a1414580aa05120a4c0550291051e02a814681a7014c06940bf808602fa094c0450251050602a814084eb011c13a427d808e09f213cc04704f109ee023827a896f012425b44b5809212d225cc049097112ee02484baa29f014c8a74c6d8fb231b288cc7332231448639c9120903f207c00c40a5814a1c72880c15922013cce7998ebd090a3aba799c48709123cca8a9c033005614228a8c1d3039a026c05f514f81e2156c8a3514d859203c407b833b20160c428a5c5572293125c2685147814a034a8a2c72b04ba0ba2636c7dd0fb631b28a1c363226d0f6e24284891d910f661ed83d8a28330c43338c5ca27f3f3c78d869d1f79437e017850321bd44f63ab84f70af10f661ec808c9bef3a8c6e783791d9137ce6fb8d390a96)) (q (ReplayFast.packedGroup 6 0x4ec617080b0a707021c2cc87370b290bbe14c938285cf0b9c37f82ee92a708e44a985f8a75f00d425c53ad829e041c0eb86bb02614eae08281590b624ea608c90ff0bf1438608690e0a74f140431753a5852a092c13153a385760acc35753a18ada457a9cfc6030b8d4a1e0a6810303de4a1a8c0d1810c3d4e762cc85950e6e150a9cdc239207604629ccc56d231d4e5e29485c109694e5604b80c2a7271d0c9c8c4390fe5497606c925ca71f4e2c5d2538d88962b3a9c5c44d08862dea9c4c37702ae045a9c3c14d270b040c098538387360f2a9c0c85d02314dfe023804306294df604980aca6f705b42de860e96df0f8c5b783e8a6f3258c46883fa907320e487c53778266441c2fc4b6b96ce1b345b553759096030a9b9c18704714dc643e886302614dbe1e28b34a6db0aec379536b9fee22c29b4c14f02654d9e0b983eaa6cb1c3430f515b8e52128c8ad536386c61e129b0c94310694d7e1b082bb0f014d762d291caa6b703dc296859aa57b03dc95e535981ee16529abc66715b130963368c24a6ab1ea434e837ea6a70d6c3c0535185760f829a7c77d269b03f42cc4195832a064401b534b8cba2ee29a4c8390bf14d1e388871506794d164788926a687059c2f28144a683059c2f2860aa67f124c25c533d91ca249a99dc87f10b2045a99cc881047d412e0b0904aa66f093413a533585aa101a999c6b5056a1ab2998c74506294cbe6918f0905c23d02996c77b0eea1c72995c05500a608ca994c40d264f1c6c31853258b4a1882982c4a326094c8e27b858d23254c8627d8628a63f0acc13e531d806209e298dc7530dce1dfa98cc85110e94c5e39a931588561fca8e9d0df0c72474a3c4c25d23791e1e3c487110f0d426e348909aa62705940a350f5906e43d2988c64f0fed1a7e24d869ea61f04bc72548a981c20d3c05690d511514c361a482e8a24f0f1c89343f38e120fcc4ba48cb8e6223ec452851705d215fc465530b8f8a16da984c96311b946f6930836723794c1e88b8932a60b1a7c28b930391fa2532980c2b504f94bfe1b3883ca5fb0b041fa52fb8966446297cc4fb0a0a12da7f4c4511fd14bde139873f061d4bd60b892f381f6091a978c6472375473e39f91cea19f433c04652ef96362c7c31b8b26a5db166437384d4a5d70de412f475b89a6133c817875aa5d313dc3b191f6a5cf1304972c8f510a90a36167828d0eba0ce237bc1670bca050a2a2c6f10f5e1bda29ec5450e2614f2971c5390a4e1c72888c0e72222161a970c2d508194b7e08b88c98796217e464885ea5bb1ae414152db8e7e1aba96cc005015d4b5e35c8283098e23d444f5025897212d439e9024a5ab00ec07188288d4b1a9429584b6a5a74a0c41952d182de03b492c52cf8b364b363bb87730e394b2e1c58128a5931ccc379457b91ea21b22bac5750af54b1e028804d1cc14b1694c8888909312944748848a5871bd4960c08b0c194afe043860ca57b14c42cd52bba546166a95cc13100260a0295bd2ad02314ad60c6862a8c8713ec32152b38ec2118440252b18e221c5c2a052af8ca217128fbc74523ed4ab64748860a55702242cc52a98faa1bd2953c7130e360c3a952c7430fed4a8e29085330e394a8629987390b2d4a7e14f803f009a0544846529d8f5e183294dc95511b94a6644a8282a52f03ac92a52958d5212e2949c10302314a4603a807100ee097c448885f108e045c00680aca51b01d4038800f00264a32947c7d50c1d4a360569227a44e0462945c10502314a262ae85e9099d4a1e4bd928590ca4a0e42c8118a5030034057527f80ea01dc131927da4ee047a93dc28524f3225444452779122217a93ac39f04960a12935c09124d549ce86a884ca4e3201c5f9526f810e1652936c6e317d949ae062926b109921ce08381830266219c439526ba1aa02ba934c09901d6034a933c5010cf218c2932c2b104f1498e0938391072a0acc13b526186ce0ef41bf525f81f2403292ec1df029e4904083925b909e219c09952598092023292bc6a90975495604c80bea4a703442315251988218dc631524f962610745d5524d960e108c5e2524b8cba3182924c36d1349491e0838130a48b036c06c8eb2a48705ac1c483eaa483025c062523f81ce03746b24c4d852e0a1a5b7c16b07290ea61d48146965b20d44a186e096132dbc596841716112dbe211841517952d465a88b6f0f5631325a8c79d0f3e2d4257bc24b04bd2bd617e827692fb2bdc4be841708422bd291dcc832476321291ec36b04ae0e0a91dc80b17dd48e60b18146a46f045c91ac85910c91d6e3ad871ca46707ac6b55231916a0e0290ec445243948be16891e6a45b0a8484651d78f46475a915c59d23a945963d19164a4531ca48f65227908a2172912c36908260fda911c45305a2103a910c4f10a35487e5ae8c7104ba2c8a90ec12f2425486e22d9170a4331d0c21787f2a423114c9085217821a050a90ac80b1909484e1de83670749484616891dca41f0f5c1c8520d9016320a905c7430fe5482612e87a90d41481e1b38976a40b1c341fe52038d1e25da900c71d051641728ffc6ff0fd947f61eb838ea3f70b2418951f985920cf28fbc2c90e3947d606f80b4a3e705f41fd51f184ba0dfa8f7c59f0c3547b625186a2a3d709cc1ca51e9885246628f3c429080d47962148408a3c7) (ReplayFast.packedGroup 6 0x14662788518a91f139ca48548789d6523aa1ec0d7290d309e3d18c26867f07ac19f5409820e50229a5c0dd287921ee335887a9fd34d2c5dd470b8cd63fa21f9c70b07e545b6332916ca0b31e9c82c54cb86da532a8d3c735234d130626e84c0a917055ca454c5380aa314a9d9c15727654ec607093b0a79b03749e653cf81ba4f3a9e2c4e527894ed60a993b481630374058535f8e724d7aa67c155023149ae06b926aa5a30aec96852dd85364b72975c29f25d54aa615d92a8a4e3203c9385215902e4852950c0f7254112463498490930303a44c054ab81ea52aa2fdc1670bf5509615a9424a9270ad4a49506d886e41b292ac0eb24a9508e15d9422a8430abca1053bb8a024eea57bc29515ed4e8610e93a0a59705ac965509b8e9e426a57ac2b115e9491606e9244a47f03a491f43a982ca0ea28ecc66d23b125ee0a6897a92bb0adc4ae53118e824c42818c047206153363b180d10681532e160844d07e953260ef81e31b31115e22b8406a98f41740c7840ca98b204462454bd91a620b430f51278f3e449aa57d4af188d52d6a5a8bdd297a10e462394c5295f1eb4a5754c5a96a52f421c94b9988e52e45ee53a982b24ea28fdc35b23f552f6a5a871f297a531c62491a72987311ca628bdca97b2f74a618655297a3012a63cbdd296a1c7c40591a7188d531640a87ad1889530e623881510163114a60c7ad189152fe1228243011952f63948c3fa00630faa5dc4fb0c9618b221ac4350fe552e640a8c44a96f198430e54b596361cac61f872f188e1cc46028655230d52ce85683faa9633fd440054af9016312285fc2b7217d52b625b802f017d52ae15882fd06c952a615882748bf7179c0a243a392ea22f41d145f78bee01d42fd54a78ec649a29a2d3450bf113062e78549098152963568276a9470a6c34e94a184960982a4fc2d306660292a4ec6c509a1526e0788565293308748af54978eae1e0ca4ac7130af1524e3548278a923153c2c3548f854e057c41b44a58e721e0a005c04111c620dc00584a49fb33f642c3548d8e321c6c2be5291890e08da946d28d2521522e1bc811ea91316d49cd54878a2a49aaa42c7b50ddd520e2448240a90307649ca547f890e0902a3ec7110e320c3aa3dc205048d51e64568882a8ef1df4850544f81ee513aa3ac2b9215551ce07d859a8d7f1afc2af84d0a8e30cbc38e546f84964b149d2546d8a561aac25b546ba7a21aa415a803504ed4dd611c937510f951a607e8594a72f124c9cb54678aca51960788594a3431d5c27b90cd8e6e1c72629c163219930ae39b84f7277244f2613c63b23412b9e277851695c7309c5718adb0cb62b9a613cc2b184e198c6294c2b8cd2197c61554638ec21c727f8c0d9109e031a19fd3c9020e3fc219bc33f0e320cdaa30c6910e8e2592a2fcb9928bb1ef463f545b8e761fda43dcfe910f6268c8004fc59f8a18a2a2cc0ed22bd3f160b193b70c5d3efe33986289317262c6f64daf9b5e3f142a58fbe923712fc366891aa50b040c942545789c2123c2a493f0a52705349495455924e17faa29c4b5283212542b954518e661abaa27c52d017d51360458089048d512e069854725ad51269b086dca88f144ca21c0912885342e06b8d0aa88b1bbc7f0c73d1fc1510e06b80aea2eb45d4435544185ee1c72a06c54928190a061258280a87f0104270908ca6e74dcc057543d83e24f32a1dc561099d50e62b6821124d150de47a8078a86b1f142ff543386ce4632a18c10d039150be846942d910608e29ded269229e4ef2a15c56501e2034a42fc85f07a10c5e2f2860c861b0c3438a8316893f024403890d510b202bc24f8118a85315ec26254278f7a1bca7f8cff102614f060b893c0a84b1aa4379533da67a17e2a11c1730faa0f9aa10c6c505214cee99d8238a83f05cc306541d82e618229b8c1730faa182a012d371046d0076012801d21994a0e2fe92831245506e08b903b046d506624984b4a82f14b42ca541582e21822a09c0e30a2202baa08c093015d503e0aa81e327e5503626d84c0a8172bc4577880715d950260a781d70d7604caa03c2bb01195006a008d84a80b191c317540382e250060768246a70b05c41235285829a4a149c253ff875a4ff615683e0a42f080490b53fb840e091a9fcc6e927ef1ccc3c053f58a8e161a9f9c10327354fc62ea84c093730ad480c49b7937226dc04653ef8ebe20129f6c2bb07d54fae00e80250119006e00d802301194f5e10c93d6a7d3217c08f53e78a2a02ba9f2c0fb0b294f8e24a84b6a7c315742ee84cea7bf1ec43d784d2a7bb0b247e84c0f981e318431c8c74a7b7078c9b453d981ee14b49e8802f092a02fc17b92ce813f0554945409d813a027c38e53d78bc24f0a9eac1670bc218229e9c03d048221fc4408859106e001c08c53d18d5212da9e7c54f03ce031299bc2a9266d4f362a580c4a797022405f802f09694f260f59240a5a700f496953c7807a056427392d2a78b123c35c84c28163024428880b0a6c71ce49b153c382ce485a9e0c04301e6023292ac53324a94efe2ad93bd8ace1c72952c8e111d943ce27b87630ae5438e21a92a4981743cc60590e2a1e743cc87153bb8cf218a22b7c6570366400a2b4c5690ade1c729dcc31d06521c729dbc219242d4ed62e981328a4303dc290809f017d4ece0828379022d))) (q (q (ReplayFast.packedGroup 6 0x565e5e28aef2b2b062ca77557da0da55f45e2491d902a115c3db8737123a43bc84f543396a63154a698b1ca13f1f042d5860716c2317457783c70be61ee41f18b97087e11847b1491d8f8216ac40a84570f6e181c39b879d20da31a462e8aef0b3e17cc39b906d0f721184ac98b97164e10fc66a954888af24743db88150e6e115cacc50898b3e1f743e085ab0c0e1e745b08c5d078e1ee42f9865f07c62e5c65e94332111115e84f88150e6e1ee43da90ef16c22f1462e8b9718fa0d9c22b952f122d427e40a9596923b11043db88152b2a247440a87370f7243bc9b787c107c611043ef85ab0c0e1e745b08c5d172e104c2f98cbd29cd247640a84412b2a1edc39b906d18ba17cc32f873720da07543dc9593172e2c9c8448415123a427aacac73718d241b4aca559998d22eec32a84310fed565e39b906d2b1a2f12acacc690caa461c8d3921196ae2c7ca698c60a4031c244ba445785a2116c5498a910e6e1d540ea865f24562e5c22b92232422565416892230326063c900909caacf0d6c1649566ab2b06bcac75593886641d2ac8c67b031a52eaac7c7370b1a549a83dc7550d02163483d509f8582428c84f8ab8aafb55f4577558d8852486aac5cda31cb6077c76b55898b1a13dc29f507586b60b2483a4feb89e605f422086631fd546462c684f7232140ae21982cd205625ac13594c6ab0f2e5c20b8b72a46f040c0a69236aaf310ac90d55438be655e2a99c7df087e0db4a999542ab0b10fca6955838862542aac0c12307aa0e42865c821029a432aa5ec2c1082a1104a5e55318b3e54c2abfc049008e1ad2abec45d23c94dbe1e3936eaa2b32bc764897503de545282cc59f20b155ee5d88635177555e625f85d6a3f30b248fc909d24d209341885577832e47a27f7d297039134667f786ae84e709cc35a8d1923d524262f6810e90b7216c48451e583164792606c63b0c6e3032ab8c36d0f4655c2abac7a30fb21e4e2ce91ca8e131c243c983f4aae7140431655718b3a2692ab7c65b226155b634e84a6aad718dc8f755018c6e54020cec19d29e155a62748586aacf0954188556589de258aab1c1eb1b6155861de8380aabf226c441555d9fee24b420b86372009556e44d8868aab3198c85b55298b3e54a2483c9070b0d555e7b581dd12bd555639f86b09583473c5605553818a554686d8238a6e7024c06f9372a46f48dc098533b820a055499d554f807a01042dc554d913a209aaa5c17d1ed642b49124ae78b022b9aaa4c7df06da3fec891476789461e9c34784f10c6a1c8c88b88fb12c640f43b38516aa8f141c282803704d60e3a48ec91d11a555162d98ef081ff032c07f5543887e470a981d3032441550639884130f3a0974251912712961a8aa9fc74f12c9488631a9220a2d310cc13991eb22d24e8c18680b9206554f6160841305d222dc893552f8f3a54baa9dc7630a021c72a9cc4b90a79346624d81110b71345e68c850f1a2d54de08881d0a96752cc7b55535a52e072aa99d52b0c3f233c30f870712ed3d662518f58aa6354ac7b5552f8d2253daa96c2bd12c554ae3ef8931126e25dc854870907f93dae31a95129bc705f47f545db897e176c84d4ddf9ed6377c6f1552989e6187a6bccef71af207e470f54d98596536218ac7130e360c521f8c3f112ed52f62cf817d0c6a13c4a5e8fd2aa4f13dc2a051818066067a7b8c68f0f1134767b885111a39407639b901c998304440e28381198222c2655c7dd19564602a92c0f5017d548e75c8e6f03de3832a90c73112c535b66b681f91c29547e70c81f91ae5547677a85b11de535a66b48e1103f23b4a24ac4950a113dae6f185b10b6a3daaa8dcd751c3607e477a4d47aa3639540f38d46aa37078c0ef8da0a9935324a8d4ddf9bbe16bc6f0551b9d92383c0fc8d66a993532472381e71a893d4605e81d29a6b36d46e781f91a69109e21391969e973d4c7a885af1e9554660f38d42aa2f0b442054c958da23252292c5250a6e1c72a8ac8bd0749544e2cf84f10c3d544641e8946aa1f0adc1f4550d83a603d48a8550b88a645c2999c4b52665542624a84b4aa0f11648b8550583ae32baa24c4e92891540e0b6812889970164265803699870ac4a7a4cc19986330441e4de39eea378c2d98f6caa03167c30f54ff80aa014c11854fd81fa0d9284ec339213a0d02a7dc28b067553e627f9024a9ef1f742cf8974a9eb03bc1b25327a64e103aa79c0d1045d4cce35a933304e953c622a840ea0a70d6c82950798ec641e2a77c2d108b2103aa76c7390f0946561659194a9cb09aca7254eb833a4ca2a74c1090285539e1b6817d0b4a3fec8e146a18eb20d6c39c8781061e1b2412a86a0a9cb0b3c14582528d431c9c3d086a0a9c713ec31654e1a9ba065431554df8a0e00daa6ec5050c51536e5b7838ea9b309ac12954d7919a0ff2a6ac739059a0c3a9bcc7df26f1534e209825d25fa4dac893530d88261c84986883125f94c3612e82c126194cc616487390e3949963a2933124ca0c4a8b7c4f10c7245ba97ec36908324bf2a68c82510ea060aa48c7a911a2233c88b88b50d421f1c1bf53d382aa4f4a95dc0f7257512f634884bca9130554a444ff183ca3fc224fc155093d4fce0a793f2a5070564941539b82aa4e6a96fc15725bd4b5e26f92d68bb7198c2ed51db8fb6476a2a9c7230aa5) (ReplayFast.packedGroup 6 0x1e743e085ab0f7232bc1f1936f087619343db860711822c1c59d8bb916e616742f98cbf197a46f412e9187177923063dc8caf0152327421d864d0f824dbc3db88c10b56181c1f1891f031a41a459a8b0115562c7409785f31c85247e31580a891834dbc05486590cf62e2c55f8b3b17722dcc222812f24560d9c1d288c1123d2e2e054867b0cb23274208879d166a2c045558b1d087e0db4915859d2402245a59ac7c10b56181c64e843b26de0f8c22b879d230e2e2c2ce85f3197a32acaa48b352a822e3a5c5cb8b087e50ca657cc9d086e32bc64e84370f721e743db95910fbe20543da8b9718ba31f41b691230b3a472c46743e5919a1c241f24cd98c5206cc3184c9d993a02a4660c64d0fe93276acc921b193932be40a8b26993b203c64e4cab970230242ce95489953011c0228394993b206464e95992132321264ec819193a1ee46549099178132a680188190f3a1f7c6548b23172631c41b691231eea16743db8c58995302a439a8ca38c9a1fda64ec8150f3a1f042d5863f178a2c9c3db860718ba16742f98ccd2a921ee45cb4c639fee4bf25c8c16129d102a640780a910322e44acc8c8518af1cd421887f2972320640548c5718c62e4465192191939328e6318431015132762cf87dd0f3a1ee4801909917262d74638921f16461a3c20f91bc9723318c62b8b910152115c3e08b57078e1ee41f18c9d24322c7a64ec41f086216ac80184bb1eb23182631cc57102a02a41f68c690f6e4224acb4c57ab1a02a25c8c0a908ae2e4440a8431182d2e4622b8c19243602a640780a88b5b23ec88b868f0e5254b48aa412b88be3fca055c66b18a102a622b879d19b202a460c8c6b178e1f742cf80ab082210dc5b1836902562bc421c8b2905825504a598c7702ee1cec8c381bf0b5a2e648518819119e321445a91cb224e0954acd8c7e8b5b0e6460c8b290e6231ac22f945f0b3e1f74278879d0d22472c98489310e9e257c619865929e502ae05587f282571104aa540ab8e6a54f2054ccd9213e02ac5dd84572af61f0421b8b3b078e1ee41f1812b087202a2095cbb10b56461c25d8bbd09463db2054c79d08221f041f1859f16760f1c5b9836719822c1c22b8bb109e216ac0d981bf038e32ac09587b70c0e2ee42f98ec71a36378406f81550152044c848412b96762dcc1b387c107c60f1c2cf87dd08ae2ec43ce8445025624c44af95570cb25452095cb3b16e60d9c45f957d2a0a0e92055d09f19b21e743ef80ab02561ee479b859f19520da440c8b9308722c8c89188cf23961ed463c412ba13e10dc66c40ab8e6a1fc42d6859f08ae10dc3dc936f0f820f8c3ef84110f3a18cc0d981bf038a071c21c8c6309e202ac1b487b70f6a32ac0be8b91087e480445e83a50256315c467893125fa257c555865908c208b262bc7c10b56181c3ce91cb12ee315c2f98cbc97231f042d5860706d21f7c3ce8b0117162e442f991cb1d8e233c23a92fc81571e7422b859f18c64dbc3e083e30fbe2cd457c836d2a66448ca5e88cf12ee328c64e8caf01564cea631d36f0f820f8c3ef8b4717022c5c1b4843f2a66448c900817d119e22f490383a5193a32bc0a793728b5b1cd421b87b926de1f7c208879d171a2d5c21f836d0872484458f9123119e22d44a491270702095435786c90dc61f3463185ad2395427e66c87f30e6a41b43f987430e6a400c3ce87df0f7220645c98b2318ca31c41b691230b3e3dd63478ffa99b33dd4acc84570f3a33643dc8815172e305c6348bc5166e10fca98817d0f6e427a66cc5ab08ae195c605879d0f821ee440a8b9718d22f142cf8433164e1edc3038c5d0be63364aa44f75ab321ee448e95a70c7e16ac22b865718161f043aa8815090211ec3db860718ba17cc7ba8ef126be46e2926d00d01f64d8a31fc63f2499569e2d584570cae302c3ce87b9102a2e5c6348bc50b3e10fca998f8302fa56962308aeeab43198485b559b8dc61aba900c7df119a48029abc0d122793096612866b26ad30966128ae0aa7b2064642445788ae41c4acd4457ab361d0422b95a1101e2f1c5b18655230e1fdc63b84391652534c395825d08e654f2ad1cff520c1568649d959b88ae5662614d59b2b4219b43328c28ab4331ac3318c32ab3f105c2098b60ab3b56745b0841f164d5676210842315f1566e5788ae50cc22b6283fc75920fd5666938881519154cc63ac9330a27302f40e74c2b985644e231fc417082a2c9a22bc8190c7e115c40a91571905564640a8bc4aafb2cec9038b728c7f18fc22b88151032320c8388bc0a0db20645e0463f88ae1e7440a87b90c7e1d0432a87f7230e10e479b859f10322c8c5c98c710d1e55227b8c81915d53cde40c8c64995320645ae493b8e8241b248ec8150c7f206464144578c7e1d5422b881522ae192c5e281972116407231fc457102a564431f915715dd18fe48e84570c961f042d587550f6e181c30888150a16110465485f30f720f8c9b78f631eea407431f831b065e24ec79b8d95108a122423f94431d8e3d6c0dd8d1a995331748c391a72865247622b95910fbe1f042d587b70c0e205439b879d20da2bbc62e84410b3a17cc3dc8b97078a0db409783a5117a25d466a8cbd075232a222bc457102a1cdc3ce891d0f7256643ee859f2afa565c32a87f7230e469c2088431177a2c1c5b98f711675)) (q (ReplayFast.packedGroup 6 0x8ee11d806d0479460e12a82eca2d726642ca50858b1a421284fc337055e45ca7b1c733213d335e280933092ff1c04400491ba6ca0ff22ebc61107da449a1d1c3a311ba175a205c4310316102a46ec43122e10e8e054897f17ea23742eb8735074510d63ef82c109de54821d1c0a912fe2fd41d18be7174a0c545bd844d19aa175a1d1c0a912fe2fd446e80a912fe2fd466b865d17c619845ea85d7174a246c2cf831516f61e7439a83a30f762fb21d1c44d06da1f7c8e588cf07462cfc21a87f3161e1044a6543a38fbe0db48e588cf0d220f0497e83a3161e09fc16494cc99af175c0548ba512fe246c18a8b7b17ea11341b6879d0f8216ac4068bef0e6a335c3038be30be6438c59f83e307823d8a66bc59f0fbe1cd48b58bd50cfa335ca7b8977133624c4400895f0e9a2f449918beca2d7167c3a888011336417c90095a1082218cc3fb4fd58f3a45aa48dc0a915921e7418a8b7b174a25fc5fa891b17ce11342eb880d17de1cd466ad0e30c9a2cfc3fb9187087242245f5491b8cca246a4bfc0a9174a33544bf8e598cb24aca66ac0a9174a25fc5648cd517ce197c3db8be299ab02a45d2897f062a1f042d587b70c0e2f8c2f98e5892ff02a44bf8cd501520c545bd836d0b3e1ed45f6952f122e4acc054867f0d022f8caa18bd499ab02a418a8b7b0f3a2b2448d897f97ce1edc3ef80a90f8216ac303918d17c5246e225836d0fbe167c0be94df0c42189e38687071ff625fa2ebc0a917e6175c4038bf48baf02a43db8be30c4e2f9ca8a80a90c4e2f9c66a8ba50f6e2f8c2f9859d17e60c545bd879d1236245c2eb91d515921ed45f684bf2a09246e31b905f10563f54ab586fd02ee460c2044627815233545d287b717c62fcc3138659032e4c9a313c5f30b3a02a440987b517de2fb4835867717aa1d3c48d8beb0e66189a66ac0a90f6e2f8ca748be719aa545632c865b27de2f5266ac0a929d22f9c18a8b7b06da1edc5f1859d0f8216ac3038bf30fb21e7466a8ac90f6a2fb48e589312ade54165ea94f38ebe1a0440254e981521edc5f187c10b56181c5f987d9231a1964409906b17dd396632c8be316f62b24334812f08962f5472c850120d218c28c6c0a9062a2dec66a891f159133561b685f30b3a1e7422591d519aa4632a6fc44b06da05f4a9554bd8856101c38a9314a923228c8a2536b901a2fd21fdc369058209741fd936b070550ce22792fca12300cc0189332862b02a484883152b062e929b9d07117a1449e5f38ba5079310c4660431587920c52844cb0f0e56449a1e4d089101a4244326908901521e745098a1717de1cd49b18beb26e62cfc3fb841108722c3c1e4859d0f7e2f8a9b9c4370fed4d8e3269186a64325dc4988618a61703443b190790e360cf28c9c72923da40f412a86c928fa1e02893c36908324bf412e949091bb20345f746d589464c2c81e4315a11220340548be70b3e4224848879d0daa19545e884f1062a10e421b8b0f167e0b0439883690dae1ef45f646d78fb61b5a18ac0a917ce424436a865517a24224990831517c61974893431581522cfc1b490910daa19545e884f10c66167c84487db0f3a4d8c5f5868f0e52128c46e8977222e23ec4989229207a146c28b895f2b42095412e86cd014e15fc32c8bd5161e2fb418a9192a6c7400c848532181524244926cbef24231cd487146d78d221d3498446d5a12202a45f787350b3e285c50990890f3a48442088439086e2c3c59f91a707930da416087db0d1e1cac12e88dd0f2e445c45288bb24124514176837f0dae1b5407083c906a948463fb9090a3e703041a051b99fee251a8d3d18717d5462e3269155886e1fd2893d18b20062faa871c4370fe5424684880a917e5427e3718780a123201c844c0a90f722fd27e9c17d0c6e3f4c46990a9105a26543f686fd2a013fce38c83129eeb192c9904f5b8e661ab27acc7390621390ea6e94df0c513786145909c9a371ce41894cbf8d2254fa570c65d15c132be3688c6e966b1e742ce85f3199a25da48ecff723e5115e07680d28153115c48e921901525662580cb35168d02a622b891d059a02a40cb842d08b6102a48ec91d102a2f1422b80a9103232fc5e0491d88ae24749c99598923b205440c87c10b562c04303891d08ae02a43dc83e326de32bc68d84131bc217cc21c8f5a9a37115c48e8d1b015132be48e936f0f820f8c2d586070f3a567c5cb8b3718ba10fc2ce85f3240232bc7b14de1997e316268dcb5d197f19348d34cbd8c762692580c0a908ae2c04651c7430872328a659c73f05921d641ad878526b20c4a48ec457193a115c054891d1957065c8da491dab3232ac65f9587078a115c054879d0f8216ac58086072b221f7c20b843f06da31742ce85f3090224743aa891f15de04bc1d288bd12ea32f49268cb2997f32fcacc4675831a19d265fc457086632ac3ce87c10b561edc3039591102a2e5c62e83c5087e0db42ce85f324023e04657c8bd074a04bcad24cab88ae32743dc95988d430b243504c9d8e8610d25c5c71b0a0a141c9bf8036969319348714b3596ba16045a44b018f6e566248fc67b256518b6280862c91831cd43f84457993a02a422b88c1123e10c43268437101e461c5e38b2918322d8caa08c768c5b19e431646758cea18aa48fd599118302a4460819720f9230664e84110152) (q (ReplayFast.packedGroup 6 0x3ebc7d385ab006a4f1c13b82a11e19569623a84891e8612047c290cf2b2e202c408843906b6320aad0c0df2b520c0469350cf88ea121c7b284811f0a12247a182b72b3637b40aa95a106de10cc21b95a507d2569c72e8103022e216443f95a90472077c6d2805301de433aad4c0d501ce037c06c83651f4e349c6d2831d0ef64ef2ad3c7b1028d569623a84811f0a121c7b284891e86568421b83d72b471ee4accd599190e202c64455a1856e0f843d983eaab3f012402980ef217d566e0b5838924861ecc1f042fb9cba052c11a81d5046203441948321063a3cbc17d85f101ce037c7d38d2725464a5a2f8c10304724e6c43e85b310c63e8409993b50b9a463c7d242fb8206013401e830105f6349c78680df052a08e49cd887d1102218c41b85f10265565e23a84871eca059472e808709123d0c15b84811f0a457457881df03ae3694749831d22be06cc7d69597086e10e48c38b63165231dc13e825d1e19565e6459599242a32241ad91a107be10ec60c81970c7231aaac8c43120e5562607a8364a60740f425193028f13107c3c4558589ee163429d5231904a21d40c051a3a39a109412e9231131d346621491e297c30b448d1469f8b4a196c83042eb8e5613dc2c6958f0eae1a7c05382ea96a3126c08885c880074ddc001934882ff1f340bf8bf48ea71ccc3a986e31a311ad681d811e82ff566440a817f16a220645f086530f3e1e6c35a417f8f9a05fc6249599189f10dc8394b518f9a05fc3e08b5117c2313aab6c10325a54bde164835b08664bdaaa5c65328b5550620d8417168946361b0918ca8df0a54a3751ed8f4e47b2a47c4e52ad9512e06e948ea697025c9a552298f4e48a2968c7372b1140f63d3903ca4131cac9044c4b80a64b425fbc29b28952f860bf87cd17c21cd448c8c4897c305fc3e6836d17c2194cabf9073230e104421b8bf72a965504ac286d1224a206458a4be197c2206462551eb8866049c8f555858f9a2ff45b6958516554496395920904ba4492ac3c7370f0155fe32991a8aafb1b8c8ac557b82aa4b4aab7c17307d12fde5fb8819191d55961498282a3f30d6c8fc51e186da1f7c2ce812f23c1552e1e283c11689550e40287110fe555065b68819168946fe34791beaa7f1db465c553d8b1a15ca8f0d1e1074954ce15a8396a14b1cbc852553188322cc25b3c6cf0d9a2d9aa97c9130a3554b639d957eaa5703440cd55219286209a8dfc25d237d44e60c691388ceb193433a5515892612da902c8cd20be48129a9c7390eb24d4aa89c7570aed1a7e3c1853b0d921a7aa82c6470c554dde0a99376a40b481431054f7849a524aa74c72d2ac94dce25b85c8a62b1c5c2a1526d8fbe0b043928962a2cf459c400522b8bae1984ad14503a52e5494281857891f31d8c47c5085a57e410266ac6470ce92d0e164875906b60ce259ad0a91346234c41685a50cba2004381862092ff42a44d188cf0b4a19744bf89768f9b201c40787cd17e5262e3ac833a9293201c62348f981a20cea3e6c80d101e05fc5ee8bef0f3b1cd448c46d5886e2d0a35ad1870fe21cd45b3461fa30e31c22fac43511a117ce3ab90848baf1d44330880087471d443338800862b262c7d642ff85920cea178c7130e2e1e0212cc2f105fe1c7212bc161028902a6054831516f605fe0bf8257086202a41d1817f0bae1174564825720062fac12c8be70f6e2f8c2f9865f20b24dca2ebc25702fe10c4054825702fe2fd44068bef0e6a4c5459f825917ce167c3ed879d20061fdc5f586330d1e4bfc4a3890f0daa4dca12cc0a904ae175c0bf4257815205fc1d1927108b62fd20bfc8f90822187c0548ba506da285c50983a3087a1e742d58439086e2c3c59f83c125fa234446788d311f622d44a4882d07020dfc089811504aa096412e825717d61cec8c386af0d6a18cc32686550d92126c5f38bd10f9a12d4a8984f10e6217d4246817f0a36145c40f92d491f302a430f900317d61a3c47c8ba506da1f7c3ce906f17a22cd45f3859f107a251c7ea8cb38f6a2fb259accc10c3f02a45f98ba5074610f43ce8cb31592187c6598b3508220e8c0548ac917e623e45d2836d087a1e743db8be30b3a55c4900863b122e2f4491584fb0cb23362659c8f908c20e8a59ac0a917e62e941d1843d0f3a2b2459a861f97ce167c31b861e966b02a45648bf311f22e943ce87c10b561edc3038be30b3a2cd45878cb310262fba659c2c919aa2fac39990752a7632ca59ac36d0fbe10748e38b35119d33561b687df0d1e25dc41e88cf128e471c3508b0e91f302a45d28bf529d223e4208836d0fbe0e8c21e80a90f3a10e421b8b0f167e532c1e0880d119e2fbc45a873506fe335412a825d17ce2fac2cf86af239649b247cd4e901522fd4054900317d61a3c1b687df0f3a41bc5e88729094653dc5f3859f0c6a13c44bb883d11f2251c4068517207a2fbc2bf86c90e6a1d643bf54f78152193440687f70e6a2fbaa74c0a924e22fd236ac79d0da9246e3678ae88c3f0db43ee817d29be187c48d547d8cee3f5a9b2c7390f014d7e7b183f4a14b10748e38f63a14a1fb23a9c7531ec54c8e54d8807152509e6094808b04f148c645a837ea273192c89c51df856e40ca8ead231131d3bfe12e8efea31b0acca3e935e98a3167c2ce8c50962f4bf458b423d931e26244bb892d23bd) (ReplayFast.packedGroup 6 0x20b42018bc30d3e30bc7f087b924922e52613d59715cf1edc62d48fd886641bc6438bf120ea56823cbc433188a1e8c3278915105a142c396863b235a3e1ca0c8f8d0f2e029c61388fd185e3f9c633859f1ed616e40bb953691fb193c47e8ae723f63202613c797014e1e8c31d864f122a316c2ce8c270b72173c2e981111f36394c0e881d3072205bc9db47978c76333c39687a30c9e245447e84031786488428d8c670e1a13b42778c2f1fce316c2ce8c270b72173c2e9879702223e6c7298b951f8a56049db81cca35b126c25191ad18e54e46ae18c88993b264488b920891732024644464f97e222e4643864f2b4122e62018bc311720b0485148b9a722322445c88d308062f0c5f8844307ea104c20a8c9d16bd4e46add88d317e2100c5e1912321474e4c5924c9d993a2c9245cc40317860db45ca88b90f72322245cc64f15123202327c64f190e2fc4a7986a18e724e42327cbf108062f0c46984170c9e428c5ca87e12b45193e5f894f3129a193c5af92f708661a84639464f97e253cc2018bc306b61d6437f82bd082e1f8439c88b911a6264c1b487a50fda56643c287b92b7a2e541fb926102ee095418880bd26b23054a3e864eab8318e43f654f391a62c942018bc322462e543dc8c892b32110c39a92fd21c62d7a7f0c43d29e53bfe15d83e688073bfc201907c9dff2fc4acc843119122fc44088c8121325702327c63918cd100e201819718cd100e5f895cf0862321cad095cf0862321c2148b5f0f4a1044ae38b250e5e05dc3278c892b9a062c57695c522de3054201818f03261d548d08c2f0cc631145458a8f23422d7c5f895c92b8e2c94ae8909d006e0a2c1268b9507c63f841de8eff18e5574627c94b0ab9f45c4ae6c64f08b63222ae5c2ad16dd2a366c681df1c79193e327866503162bb2544c81117e1193e32787fb2b81193e0bb84310fea10c43ee95c92b8e2c945468a890c66195432786532b9630544998c4511ee1cc48018c730f4e128c9ba82dd0ece4162ae5c92d132e18743818800ab93572c9118bf10316572457655cb85a22fc421e8b95088a2bb40c5840e8d7b1d3c35e54b789e652daae4c4492b9232229aec7b70f6a316c9ae8c7aab8f10b4ae355c9888a56eaae3d21b17e2482cacc55c58f6e56b2ae1c80b17e15706acc8bf08c9f18cc8f7861d188a13c43278c14ab7f105c5f8479786da1f643cb8ffb215232241fa95bd8f722e5421f8bf0ab771ee45ca55b988822fc2a9ec74108221eac218843917e22f0c59292fd06d20b04986872b04ba234446788d31902445c45288b5105a0bac3518383185e16d485b497fa5fa0da44bf527b808e01141c949578316255a266c4cd2a5545a639f9168915713dca9e4009853a0d3c455888d106e002412f4af7849649ec57b55b78d9a426aadac5a502fa18828fdc73923f551a63bf94690f0151660548c488407080ca2c47cd8f9a2e22ad9c7570ae556c617680e105d1444e0ae80e7222556be7d681e51b61198e331913085bb1c3416e55ad8cbe316a898d1310c6e4132ad5c18d233556a62cf84a30c6a16e29b0c7db0ea213bc4b1899f1001416627886350b3e1ca425187db0d1e4dd44af9059126624c488b88fb12c6244481e851b0a2e1d342dc82a109d2038c0ac9360ab4b223c4634ffb8fb60db47fd904eab43205c640559f8d963ee2acdc0fd0b2d565e32f90dea9f318ec81e910f0fd9506e0aa941aa9631cdc83f49738cba52c44b94c918d9e1b2c64853c78dd21e1a16ec2dd0a354d869b086dea6eb257c9839228a573140433b8628a4cf170c0dc85c6828700ac0a15243824a17128fac5012a55433e0c692669e5f063484a453b8e6613dc259858d0ca214ea693c3670f5625d24d3c171011917c6433889925710bee04880c28073122423a8481090e08d47a18f651f0a17c40ea803901aa03d40778d271b4a08bc04881ab1bda05549ba4039846a53fc0ea82b700723e9c07389a71f560574273823910fe220442c89251e5e37b48fa836f219e059417d51f5823e045c2d981031f423974024910ca19f057411c8881124a0fac3e086010b6649647d04f2f83560e24921822d0f82412c2d58600934f08d4a7f82b7134e40cc6f649a782e63e9c073823529fe075415b803d02aa08e443e88831096269c867959f1f421384046804706423c347978295009e4232867d4ff03aa369411880c7227617940468021099d269e43e884b02e6075415b854701a236940628091011a010c6934039846a53fc0ea82b7007225741b28d2705920b6418180df206637b40aa823910fe435405691f50122142c6d28839a77e165a01cc23529fe075415b877b0efa3ebc8678fab0f8a00e40b5816505f637b201cc23529fe3ebc275815d011a40cc02480470072010c6f68fa10d623c3469385b30d3a269c15080df1071433e3be8faf0ef60adc85f90330092011c01c80431bda3e843588f0d1a4e055434e84e5134e0a8406f942e8be311d42448f4309023e142438f65056e5684acd8ded02aa433c043816502e6565c72e8fab101e013408191011f4256947e893c70be216ac949939b10c2077c0eb892b1b4a3a4c300915f063a4efc2738fa68be31d64081815529f208e42f8887d1856218ca0c93b51f4953e60ef81d71b4a3a4c8af831d29f24ee29e3c7370e661de43bd84bb096e))))) (q (q (q (ReplayFast.packedGroup 6 0x26e68ea87ec92ff1bb404649718eae016402984f7212d247e3ab87130ab21dfa47ec4d32a5522e677b86b91dcd0666a6e81990c5521e602389b882374d0c2f28033099d004e08d801304c520ee223911e9063291452180369057458c0624797902a06423caca0b141a02323a3c0912aa51c7e77185970aae1c7237cc39f050919ce08491d08c9f09fc8f945ad933623344ce88b5133e229488b872b05820da420c92fd0f520974904904f05d20dfcad8838308861a8c27282a5208910be3a1842f0fed154e95284c48a7713cc34f914d0aa9100e0ec8da487fb191c95c43118cba169459a920507fa0bae4cd82738e0a2002135c3690f4a4d7a0ffc66b100106461758c6708062f0c2a98aed0df20644643864d2352461c5928c730e5607fc1358c1504e60da43d492fd04ba23444679117116a47b4351838316a23112139c2eb18ce0644643864d22aa2d7a135c191190e0bac8ab8c6683ff10443fa4191a7222b9c1758c670322192c60a8647188a18cc2a98aed0df207fc135827308062f0cab895ba84e7100cadf8bc284d730bc277859d0e5a1e8c2018bc30fbe193c48a8c8911720e8c3a88c81133e266c41587ed0822106c20e8b5f164a1ce42d6827318e507fe9c882eb18ce06443238c450f4618cc2a98aed0df2100c5e1947d036606b43da87b918f62e54348957123c2106c1dd839116bd06469c8831102ee100c5e1855315da1be40c88b2512e2233c45f82eb18ce193c43c87b9172a1edc62d812f257230bc33481ff17e2100c5e1836d090e0e920c8ca8b151e0bac6338311032219cc5af826b0a764cc464092b9117119ce18881770aa62bb437c840317860da420d939107ee1ee43db8bf1119e2e5462d88bf0e8d14ee6178a8b151e0bac63383110322154c57688fd0866305413593311902164c45c85811f7e1ee462d9069172a04bc72787eb1cc509ae21987131716551ca6c826b29ca572a188c2eb18ce100c5e1871f09f630541888b5f0ce610cc5f8853b082e1edc3cb92f1024e46740e643118aa62bb41888b2517e21be42018bc325fa233c45f83690a761edc62d87b9172a1d1e09783bd07490c4638f855315da4e443db8c5b17e256ec2018bc308361e941b482eb18ce140427d87170e361c4c37c812f077a0e9445e88b3102e4984640825506b60c449ac87848e3f0bac3178c668df3100cadc8bc28ceb42140e54673964a1cbc2018bc3083a0b042a98aed0cea0bac633840317863f9c315919b185e19643398c151912113c3dd93610d2231ea33ac2eb18ce100c5e182c115da466c315862f182a1404617868b0f721ed45ca8c7b214e1a443a785f48aa70bac633855316be19d48c58c868ceb4e44175891f18cd154e1758c6717e2154c48f8c888aa70bac633818d08062f0c3fd84430a76321c3268675235218b462d8b25185e4bf4266cfdf07450bae2a98c8917e20bac64384cd0e8e3112266c5531912100c5e18bf108861be462d82eb190e1f7c2cf84cd087210dc5928b5f25fa0da43d588cf12ee1a443dd8c7a899b1c7c2a98c890cc230bc3328aed0cb21be462d82eb190e1e5463d84cd0e261fca3cacbf10f2a2e541758c870d2220c42018bc306da167c2a98c8905d6321c3ef883d12ee251c467912310222c94837900319021d0c1ad8c15232631ca418c7a7200631ca3cac6f90f7e316a38fc4031786154c6448bf108861e5438f8c448f2b154c6448bf105d6321c3a3c8110f3a320238fc2eb190e193c416895f182a1d0449d865516be1fdc8c3953d18e51be62a98c8905d6321c327882d0cba1be4592957f087231144af906f18291be65f884031786154c644844305d6321c37c8c810e6a1f7c3ca90e312fe2d7a37cc553151232222a9c2eb190e100c5e187df0df21c7c3a1873b0e6a1d045928c7319023054160868f09e2154c61787b718b620c42d28aed0f723f843a38b9524da20ec1b688d112ee4bf43d38b5f189e31122a9cae70df20bac643873b18e61a3c3a08c1508062f0c3ef8743164a0b0439a8c810cb6154c25f8c268df30bac64386f92145396634092b29063316c2d2864f105a100c5e1817d2b5a188237ccbf108062f0c72c82eb190e1be438384f1182a44a4622859f2a9256ea37cce591fd6100c5e182c10fbe1be46408725200a258c46891232b751be62018bc3082a0b047e287b90d1e1a4437c8b9518e631ec89188310ea540163488c269fd71c0472c8fc588062f0c3db87b918b62e542d295489cb30bac3ca8c868e8f1d1c613c7b518f51e56871891916be1eac62242eb8f2a0bac5768bf10a76309c60a84031786105c3ef88172b7a1f8c64087b70f72316c5ca85a506da48044a8907b0f6a30bc9ae8c7b119e426c89186c926a62c923cac2eb15da2fc429d8c27182a193c416881719021edc62d869f20f630ba175c40317862fc4220817d0a76309c60a84170fbe193c416881719025714ab58c451f8a18cc3f18e59164a0b048d288d1119e0bac6178feb0f2a4d727e2c17d082e401c8024e5988062f0c5f8844102fa14ec6138c1511fa2d7c91288cf116a1e9405e881719021cdc20b87b9172a559c930453b8fc25662175c8a5222e1cdc2018bc3058214ec1758c72984f100c5e195bf0c9e20b472c8c2715d9396631c8e5915ce16947e24e598c7213c4327882d0f1a396430c4fc58c9e) (ReplayFast.packedGroup 6 0x289a322c05d011a29843dc8645152e241e3338a3a8c8b0e3422f805d011a008432c80d109ee23f414794cd066e0b241b2419da4121064a48401f871a017404680210cb2006c9f5819d0c8a007c418c5010de31ef447e401faa5a01243dc801f14e229bc3788a692232201c53646f1aa5a271a00fc7b9152e54b400f80210092199c5248809106244644038a468c8b29843dc8645152d067602e808d0f722a5c0ce8a610c8b1974539419d8cb21ee402e808d071a1ef454b87db0042134c8fa8645146a299453384ef09461ca437891211382067465f89471faa3f74536911b13b5067615e82c1033a27e2378ca6714ca28d428580490b2e1bc453485812b3d19163dc805d011a0e343de8a970042134c285845f00860124333859d148228fc25187a70c8a290c2cb86f10d963ee46958fb50a26173c8ad46458cce28fc2518a410042134c2d58049224226f432285cf120e182c52386f30d9a3eea483c0470092446c4eb825d0ffe3c2a322c4a300921ffc7cf438d80ba02344d9838d00ba0234483864493630da43d5863b0e5a26c24e3c80914dd26d62518fdc920f010c02487b9120e15a43358ae714c2446c7f18fe713be1eac3268a91136a28ac9688809150526d6548863302ee1cb40cb89fd089e0da44d8c41b1ec60fda322c05d011a1ee454b838d0cb21ee402e808d120e140402280490cd6298452a939f0c8a26be0c888071521241e54b866d147522a6aae8fd3131247fa437c43719511b1e21c86c6871b01740468a7300ba02341c685688d8f0b243a1937e8ad31ee454b438d8cca26ca02ec7b900ba2a6a031c05700a61c6c38b834080bb196402e87bf00c6117c995838d146e19740c68a38871b199c531406380c626c433389ae80c719ac3368a3680bb016402b80530cb21d8c0cd8501291a0d0422f89b50cca29d202dd4430a96241a004c0f129f1001e003805d19ed001e02d82d900121b1c1cc804b1aa6013c71783311cba0c8471c800700c20b84713933706de0e1c1c68e471b7a11ac96f405d80b60b64004804b1aa6013c71783311cba0c8471c856900ba018c0309297038e06ec0e085371cd638746de8e5f0b6a11c49e9405b801215a40258d5300b633dc07580990616272c05f405b809e38bc0258d53066239741908e3908e6012c6a9804f1c5e0c8471c800500c222a2004c04f1c5e012c6a983311cba0c8471c800500c2395423389c7001222a467b400990de38740278e2f0096354c1908e39138e0cc472e84670ad2016c02e805f00c6272c94b8309036a389c6de837b0011272e0278e2f0096354c1908e390ad21c5438892a30e8a1cdc7328771139921be0278e2f0096354c1908e39138e0cc472e846710dd271e2b4804b1aa6013c71782d905be0b8c7138cf720621cf494b486f8096354c0278e2f064238e402e805f00c24eda363c04b1aa6013c71783311cba0c8471c805b000e001402e805f00c60184363900b1c4e271c16c89cb1caa0c34233834f0012229c1bd886f1b7a06a40da8e091c3a076c1f781809397271c2b4830b19ee0b640258d53009e38bc1988e5d064238e40028061086622a4238846b1c3a391c0b793fc938f013c71786c72016389c0258d53066239741908e390ad2001c02e89c705c20b7c67b8e55252e14dca7881c70376070472f8e091cd638746de81db29111b1e0278e2f0096354c1908e390ad21c4c96386c51cda1b1c99887370e6640c494b8e2719ee0b844e5869d2a2a397a363d2c7009e38bc3628e6d0096354c19887b51cba0c8471c876d13de2a8c2238a208ad3012c6a9804f1c5e4b1c19683330ad21c7496386c7229153e62b08596a9e749dc9d954f185be06bc72a539583e24e52012c1d7029e0092982c72926093ec67d88fb70a963eca7d8c5510a9e3ec2495c92b22c550a6a14897aa9cb092c038806f113a22444a18285274a0f0436e549586da0c428bad1750261309e86a8859184e02ba935c1df24d5520e26d908ca90321f411c5479830e02d2a2cc2bb24b14ede1209479069d43d624190f4a71b075c9c653498ba64d229c8c1d92aa252029c6c10726ed4d7e15d9032a6bb15848215273852e0b8c45452518f5a1832924c103073e4b7a90bc547185147ce0a6956ca3db227442948738c26175443951e1883a1fb28eac59d0b7147460b19216a37349cc05651af924a458a8d6d25118f9231e0b6860c9137226c4635193829e08e28b1c5f9015217fa8abc7cb0321453617090a381260384056509781ca520a842c513016941ee0738238a00f1b340c8500580a6015c1a04ac7958e4e345d74ac7888a10fc5634feb823e014426f91ae9fc30b049af4fc5a72a3efe425887d046d3b8e57d8bcf2a622dc2643cc8717e9398e15b94fc991f0d245944c7b8f4e31ea617cc8f185e2db2727c21f08193226107900c990f48546454c81a41246e497e4afb95f6109420e8b3c98f71c9ca7c4b0b9616322a45bc163116d31ce0e285c298cf55d44674c5b86d220f2622c1a7081930be12e8b2a916f082c123437f86d21ea4160825d228a22dc1bf4c27801a533a60ac37706f23c1a5f8d45903212f0eacc8bf4972b49c40c84b8b8e2a1c643c04b5f81be2c960aa8236929302a44a44aed81522f72573c0a903212a3e4058c4695172fbc4048bf295131c44a4a4a45831653c2505c0a914a9)) (q (ReplayFast.packedGroup 6 0x25fe00f897e9ccb007ca5f4199803e06624d3c01f134d390e00f8e429c4f007c81544cb803e132a6e6c01f2a1936a600f94e098a7007c6294da7803e531a695c01f217d065600f81949a23007ca3a4d0d803e45421ecc01f07b1338600f90d292f3007c4bc4ca9803e418a644c01f20b9309e00f902097ef007c8144bc3803e406201bc01f006d023600f808c972b054c9a44af783422bda041cb9501063d342888f48810714540414b959a22343c2878d0c95ef069457b80f901f603b4808920f0eb21e1438a8a1b06752bde10281a5201a0e42576c07d048d2b7e3d09036954b093417e8af5294a1ccca554aa3803e42aa54ec15102612a5e29693cb04e212ea548c4e72225295639c8a549473014451c4a05853a2812541c0df184d0096083802494f3037c8c9453b8cb614ea135c41b04d51bfe0ad947e8cc71e8c33142dd8dfe0b723e6c0a90f9929ce3d291a294e31e8c898419d858206721bfc41906fd29be39791e094db1fec90b4a6981da3222533c29515ed29963d395a88bb71d3c2ed4a618e524c0a1fdc41907f5045e0a6811693cb03c44f24281852a0a0217dc0d705f5001e026800694bb05ac0b687d694b71f7ca734a558eb247e2528c4df17ed08f63ee823c949f02a461e4a498fb253a2523c7a922490fee3d483fa948b1e7c97f4a438f3e481a3b3c7dd0ecd290614d92d6947f007c15c90d294774f3c86d89e8822f040c08b4a3981ce520a51bc80f15d928d630185c494631c443898576945f2a4c515c80b143128a60f281e11aa5289e50c8a239016204454988c1150d28864af93072079287e39b84f720fd286e3d7900a8ae315c42b5871c942b17848e04a0fa1b2458a2f5c165076217ac0a34a0b85c6428a051d14f01a616642ca80a30eb24332504c01f280d281617093b1001e09824fed34113f3124c9ef49f783ae04ca4fac0d9272127be24784d9095127ae159838b263a4b2a4f4c1e7047127962b080d293bf16fc0b687d30c1d276e00f94750efa3f424ecc6670cda2b7a4eac15b2521274e5ca8bc2939f036c0708ce0939b00fc91649c7a07609024e2c153026526fe39986e90d5d26ee24b84d2935f007c02a910c929303742a580c6926f17949a1803309a521be1ce9386901b1e8c31b904d2a01150e25c85428ffb204c0c8479586f23a72363c81903210fae3d491f0878b19343f8428f9f6236a46d585491b4d021639a90ee8107144c7a3408186ce26f2024c6370f461cb4826895e808f128c31d8042803f007c50a4043a39a443c7ee401f851e44b4882828f10222a0c5158043010602040428049003e446c39a87f1224254b40238a79138a277c12e93750c9a29ca024c7350fe2193402180490f622982024ca73051e011c32e895f126e42a402443978f4e4162024c7350fe644844f589c508620e5a023c28f14aa012450a8811008d0e5e89189fc809344b414740478f3a2a0a022c04d23e5010e021828f0fc226ba021c0431292273c4a4804313b21b1c4dd40438ffa010c5058aa480870114147819110de0644147880d139a1d041478045072e06441e287a90e561a3c3fe80430092011c16083690caa150c27684f713b61f6c0418081010a1e54504859f0ea24c22023c045072e06440428083078a0dbc1f5825d051e011c4df89c7078e107c77e49c7810a020c3fe808101521e524dfc80f138e27d21e2c3c5145e24ec4f2480d8e82010c024880c90df203c5024397aa5a0e5c147480d89f619242a143c58ffa282a022c9492a5a0a3c0228397953a203c50d404583222034147912113a626fc042808310de0fa41478045008e0f1421b8396878b128c042808307d22754023804904ba3c041e083c513d126fe3fe828f0106020404289bf14b921be3fe8ae710de29724ecc80f051d26fe407879490df54b452d828f0106020404286c72b0621bc4df89f713b21e544edc44329a5273e36389ce93ab203c4ea4949954a1ff44a4828e93af110c97e49d3901e26ea4e6c80f141d2036147880d101e287a406c80d051d272e32e91d287eb0b0420a83f4938f10c451149c1a6aa3f723fec28f135e011402486530b910a3e14787fd152d0e361c68542937b1a3c86e49b385c63be23fec7fd1429241e396916e91fb07cc0f58e1c914335dc0f78d3e90631444a2147fd8f5a1ff40c88653102a2a421e2c3c5078e274a3fec04500921722378ce752466384a147d133051d15a676e95451b990e3627b8598851f2b9c52a412b9c7a3d5c0f08ebc80bb1cbc7f040218122035c8dc82fa803f01740468569120e007c1c6805d011a04ac418802114a21974527402180ba02341c68907025620c43ed80d10ec6117c010804700921964378828f09a623f42ba948d09da13dc19e8a2b0b360d0c890877d0d6626cc39489c5137a277c3fe89c111420b045228fe891431a3c4b288a122892706208841f0832542c4fa49bd808a012488d927b195218341d685cb037e08c2378c45f00421964a66871b0de126ce9258a649063008432c883082570e3448380d1003e117c02e808d0cb204fc0958231008a01240d385c914a9241e3df890700ba023451d866714c1241e02e8569011919163d3915a803f1efc02e808d0f72007c530864514562a5c021804925a2241a322c05d011a0e3400f8a61004219643dc8645146219743338a291062) (ReplayFast.packedGroup 6 0xd341a4888f0da64a7a679c2a306ee0f42678c051009e38b2675cf0305423de2672c05705560232541c3791bde39240f093f2939b012c41b8881108633cc6dd944719c916162c28de50542374a2c2c29f054e375a2c1c58509d2160c69d8dbf24d633aa030c06109d2160c54183791a3e39244e68d9a950734246bf8e29139b077c3a340619506018467889cd1c920a8471049cda52621746a08d9b139a35ea6a0c85910fe33ce0ef823899e30a7c15383bf1c524d2c6bf4a83807a011454183791c8a35146799447009643da541c045007a33c46a08e250a26012c54188329b1f363c0f08d449d0b194c3634e379d663a140eb8e36a7130f7c1ee808ca6ff194c9aac7ad0d8d4d2e0ef9284a6931c5416782c929494cbe3fe8aee8d9f1b3c0c8532181224f3a98ec15702aa0534707530789c212a2887c053221d2dfe47e8b7f03ca078469e501fa03e51c2439c1ef10e54c0e3b58e3a9a1f4c0c06f80e71a1d4c0e67e80e31d6518f6309863ca5bf2b2440b8aeea5af3acc75d8e0d09d201126c5c1df03c6362a968cf3b08da3d126dbc15b029e36da922cc4f247f1b1c3d68c869b0f014c075808c995f491491f8d868d9f1b3c6574dd99d661dac75d49c782aa271a68acddd0ed637625fdcd651c1a07e475c46b59d76377435a8d1497d3142ca214bd79432205c54946c78ffa1b1c5f945db97ae2fec2ed8be8a58f2f4431c8be6a52302840e4438d871a166a946c47f1e653d6e15183d0990f1d947ad8c86918b2fcc20e8b0e87a3055c9f483d0814b0b4c052833a869f23141a7528381b635c293dc52d27a13ea66af8e0583be3812697cdf91a5e399c7d481e10d693f2e6fc8fcb281e399a7f5c03d054a03940aa8fea816b0b8405a52338f724702682cd0501c248ca91bc3ad066d48d632891baa4673a9470f8d05053a0b849468044972b01345ca522d83ce077c7364dbd83ce077c6de521783be33da909cfbf01891ad60aa86b516bd40ee0aa811f2076440a369c6d304c9481e0868144a3ff03dc2cd49c7938e047a8fcc5e9029147d68ce85c4a3e71dc46fc51f188d623260ab88c9023d478639b958496d32da45b151b98c1a183c2e685ab234725ec91a92929e4f142c2d594189e470bf4a924f1f9e463c7c15282971e4d3c7e7918f1f05363cea791c299054e0a8c7915193a54602fa880d2ad13dd378e2e993b50af6131a5dfc4f11bc52dfe7018e7503be357247ec8fd03e2076c0f68d3e91fb1bc40ec81d71a91228642488fd03ae07746a94849909223f445048499aae37f40fc8e7c802b44042d9800d002a21223a5c5a50e961a7a5bcc17d29292dd60b780fb14111bf6164873f0e3907fe3328637232607fc4168993134245947d88bed0fc21fec54589d30dce4d4c58741ff8cca464c2cf8637100e1e8c8f7861902ee05f437e87030fda26244cb8fb103fe40045ba8b7f0f622de25bad22316ea2efa8c9c7e10ff6274c22891758f662dea00fc053003d45be26d93f085ef0bdc8adc24f04e945462a5934b25ca130a009c15706f2004a8a4c0f7282d254e0ae8952a06303c4029817314113226126832300ae1aa4818825919124f8a89dc0e703c6144c53c887d10fe218c86a928127b544ce08193daa263174c0819282a25b1404737c6470c5123f60ec88fc9ab3356473781df1bfd434e34783690fbe544486948a384ba45144519228a24b19744af512186ce252a88dcfdf29953a5674a8b1ea22708a411680d10d052dce1b48b72a21f03bc04640ab81562bc462f865f18d53c6e35493009e2b3c542898f1a94db1fec2a38a6d0d1244ea5b9c36716e5401602b82af01193a5632e8b1c9a0f1c4c388805300b215f25b4cb570cba2d4a570c7a70f562da2055cae101562b92570c66515c126ce99782e593660b7c1728d12936726cc68349c1883227024a5c3eb12963f72744ce890ee21db474a4e899d0a1dac7444ac781a24d1a55ccab9158e2e6255ccab9089a114455f4ab996e6113c55c4c818e2a1c4480249c186d2320497e86c911a2233c3eb9117116a0eec4e050e9a1d643a2886c5bb0975441e70481df1ac53ebe04586089e1b3e847d7869d1e1937be6f783791ecd43d6197914f0e3943be15190f4a1bb021c1f050d9888a0d9c3ee85a5025e25d445e9212a1a71b2c90450cd8d721b7c4ac88eb112a130c00b82848dc740c4371900aa1830ad415d83928487163c1af80cd14621e12119c22f0466090c0a250bf86d226f27adc81115151b8e3718f5aa157197463450a38aba1a0a831c38704e9417639a87550efd41660819388a09b14b425a503780760384846502b8ee203a42c5502982a617fc88389c4a0431c0c38093209093504c28888488307041c0f581828c37199430d45f1807a05540728828801f0a5c2f8884f018600340079174a03305b42df8608a02317841068b909fc3041c2e889f69fab153c0634fd3901e06427ddc22d24a608aa7dcc2b1071d349e693899a9f6b1584a324b758f5e1ef45ba4fb18e9a20021b9c68f06f60dcca8886a29f3f027405f4f638d86402a7a4c4f909313d1e374877e9e171bf430c4f018dd2473a76ec2b307c11c8e01d80410c6a13c4391952f1db93be622383a293971e944e542e786d200ec01f803d13ae234446788a5116a0b9c242837c9dbb167caa74e9d873e48da00fc01f2181))) (q (q (ReplayFast.packedGroup 6 0x1eb49f78de51a99160e1a6809b0dde06c469780450f6a1d946a28d5f0f5a160c80a86ce8b071eb41a68ce70dde1d94369932f060a0c043f9409b9a5e1d943d680450f6a026c6e08ce70dde3514303912922b2160a04dc75f0f5a0d343778d2f19ce01143b288fd0135246e94b8987017d026e07a80450f6a1d946a2959b0c0e4b0c367809b035e3744791907325b6160a47ecde51a291ff68ae831b28c51d7e67387ad069a181c3af81af20e64cba3afcd2f0eca1bbc3d68e0a8ddf34bc673834d0eca1eb43af87fd12ce01143da876511fa49a4a5393ef065e4b8c0d892971bba1bbc2dd8d7e91fb06c46a147fd8f5a0d343fe891b0ffa1eb43b28de48ffb0d343d68d2f0ebe1ed43b28607258637740d79073247d1d7e3d6875f19ce181c329932e8ebf1eb41a680450f6a23f43af87fd123714b42e486068ffb1ff4879475f91fa0d343d68ce70eca379402292b90f6a1d943af92c3252e35648d48b7e91fb1eb467388fd1c0a181a47ec7ad257e1d942cb834d19ce49a402287b50f5a34bc3b288fd0c0e4b0c56c85ab1bae246c7e549678a623792377c96723561bba6afc5310b2534be673834d01e64e1268ac7b51a9a4fba3fecd2f0c0d1dae946876a869b1eb41a68d148b071ff499785831aab35546bc4d4d864a1d7a68ac7ad0c0e1eb47428d149a8b0c948ae4cfd99fa370a68acd150f5a01143038ce70396421c2e48d451c5934563d6919c99cf01149594c8d81e2165a5fdc54922dd273629481d2938f2fec6c595191c711dae70f8f328d9f21246a6876b19f90c0e1819522808b231c0224677a2b61c72022c0450f5a357c30381af1c41011602287ad069b35c430340459bf21d943d68de51abe181c95f92c10b56491464693552afe194c6da941f0da6461c1a6948504fa375c022843d1a2a064440c8beb138e42245d2404599ce1d948c394851bae16ac9eb87b51c621b3c6df89cd0cee0112646c7ad0c0e4b043b28d5f043e08749aa957f0da63232718d18726e537e63d686071d0a357c3d68df903a610c43634e2d896e461c3634df9a57e36d26e0cd7f0dea0ad4a224c8d8f6a1ee464645858b0a37026afcdf91abd38365f98bd517ce29c45ee4dc19c1a3ab47538e9d1b813816894932e9bf337e43d68d7086271d141894d71a2521b1a53cc711262923f647e8a789abf1eb43034d4d9ae235340ec8e049a9b357c0eb8d4c9c530a64796491b92360642712cb0f084a2cfa710d0730d8d387e240847b1d5937766eb8e8903ae37743b893029bbb375c71b876d1bb937e66fc88c78f5a231a6fccdf90f5a4dfc3034e0ba582072c35a95889bff15ac9dc4df98f5a181c3d69355230e1fc43a1919d257e1724a5681ca9bdf49a40e54de5a36e183268acd150eda47ca6b2c2a3211d35666f78de49a87350c6fc8d591aca3ea26f7c7711bdd37766ee8e889bf31dc46a14df59ff24e126f7c76b1ea937967a6876d1f9135960ec81d70ee235326acc7711ae1350e6ac8d6503b2075c6a14d659aca07ac7064d719c2e35c40f58e789bbb075c7334dd988ea121c79a4dd7a02e37626e9ce9903ae39aa6d9ce1b03ee35d26aad22d1b663552007c151001d374604d80be9b933d0475781e31c65370e70f8ef703de39fa12bc10904ad36ee5e88bf30c762f7256ccad10b022b62007c39f001d36d60b893fa9b67078c6d94d7f8dea022c3054d45a9ba36fa69dc167240d0c0e6bf81e303ae3a1a179c30305e50f9e0b983e69a5f3ffc2e44d0f8572443a684d47920713416a6e864326e5340617a83050e390ece1d9829099d31c4c8e24c958e223fca030cd4500c127364e692d09923324423584831db132467a1846d1d712c4e160937895ff2bfc5894b05857253d257fcaff02fe2c1200dd3eb0036067a4bec97d2b3a2fca646c76122e52d9e71e8f5707423c925b2c30928812c063b28b670da22d92541c155211d1e5624c80368d6b072c18081cc8b0b37043ca8eac8b07324464a8c8c8aff00f4020803b19d10d362bf834c80c34c746da81511b85011668085850afe01142ee92bf29321ad403085828d6b1d945804045808a16142bf8ce70d6a340454182a31a1134066fc8d2f1ee60de478b4a83a22a1d9451c8b011bea2a0c78946b58d6a3d140f08e3a939b11c42418f668db34aaca7e46d39fa218322c2cdbb029e056c718876f1c91002e28a800a8aff0394687434d9a1e03a40708d00808b15fc81a86d31a0a1dbc6808ec51c2e03841a686d90089160e2c28583139a34ea35ad2d10d6a3cec77d83791bb9339e01e803f0076339a682cea51d963aec6e883791a0936fe017918099fb33f40eb81dd1cd933f670581e31d3515fe81a86d31d6615fc67e4ceb99d60a7c1538f1c804b0e740124b7f95a236fc57246f196fe1bc26dfc63915dd36ee0a7815b1c8136de04b92129b37039c026814f287e50b2678c1e71a791d7e3af857909ff15d427f84d2995f013467848fd81ca32ba378c6f111fa355c0fb8dfc8da71b4c6e44a7994f232ba6bfcdff03ba38e26bdc1d703c2078c7494d4582aa36da68fc17327d929e607492828023078c53c400b8016347c0208837108614549f38011231135069638bf29a3f210c96c457f8afe038c96b4d09853a3c12369cdc10ede37421e8c29f06f20f421a6ceb3206a385c6e48eef1d3e0de4a4583d110ba) (ReplayFast.packedGroup 6 0x236662e8c8b215631a42d28bf3019211a450f8c3109e6175c4cd905f0c4205dc9708da729611d4e6438c828c2f13cc49785d6884f46d410f84268623107c598423d859a10347a7817709da1882064c9d3019208f430b83111f2a3b440ae875318ba2f146348c8b0b4a1974221922b1f363e0c49a8687044e05f46cf80d92aa24902433c80b178d1d4e064823d06223b444e98617242a12242438f3f1eba0adc1af87528623274c064861710ce31745e28c691916197422187b3172e0db41888177039e23646a192ef0f5e448c7ef8e6c90cf274c0648617101631ac31b91bb18911d4e1ef808c8c2f2f8c5d28bf321ce185c7cd86870f662dec2a095711f062f7410f88d88c2f2fcc5fa8ba517ce18dc5ee8127241e07345bd854102ee2cd48e1423d8192185c667823d0df60324667823d1f2a3b440ae84751f061d4c62e8c691916197449a8f9b1e3e089c4fa8d9e8ea7202c7b98c5f16c616941b487a5134908f66368be317ce2e945f98b3f21ce16941b487a512d208f44168f0b0fd9185e06489d310ce185c37dcebb178d185e64389bd18ba2d846348c8b190616941b48443062205dc30b81cf039a2a2c6238d430f564bbc78e86fb0582270446886d718ea22943a98c7c9517029c5b081251516305c70d8b271e3a0b044e0873111a231d44529183137d386e05c897f0fae1ecc8c683e0951702f497d8b27138231d24ded21510163dcc5b18b0b0c6e312497d90c3137a270483a8b28937b11d423784731d5e0dfc1ad8b2890cf31b45f18be7174a2fd45f98b3f21ce350431b85a506d22f746438a8b25f6430c4de899d0f5e2fb47d887e58f661502064c9d3190e1ecc7a887e509023da42348ef11dea3b5c3438683043e089411381d50a8e39ec70d8d75020e025c064884f10aa219c48693b51dca428c77584e701ba16223f2cc871ece31b45f18be7174a2fd45f990e717de2dec2a085a50fca10741b69021161e2004780899d2406430a7a8cf671ea21fac2348c5d178a31a46458b97082a0db459383111f5205dc0938d43039d3ea690781cd172e05dca4a4f519ece2f9c5f986371ea13de605491bb188d3da67b4841710813d466a08ba517ba2fcc20e81271ea22c3a7b9c80b18d53da67f48bc69ecf3da47b38ba508362cfa7b4cbc516c2104c5f94f67882e108459d4f5795922afc20b8aee9eab35dc0fb8e1c9e9f1ce4832417f96f605fc5d24f4da5461e125a8cfdd16a20e0a051c0f101453d1640a8aee9e77320c40a8bee9e6b2f045f7844319093cce73595631d313cb607b91929e4b1d6484f87809e3f31a40be8aee9e3b2d8497e8b269e2f3c5c0f081df1b453c5e72d81e51aa13c4e3ab857c9a27039406f8d1299d733ac99b8f1e9e0b05b42df860e85130a2419d4efb95ce311a52cca5914f6128c5164047961e2cfc5e8804717d53bbe01c8ed89d9752bc5ee4ebb90162f12759c05300b215d2515ca2b15353a9e6d881d91d313a961ae835f01193a7e1b0836301192df62268b7c87b70f6c79c84871d713a762518c749d373ec45f64e958e261c5c3c24e898e9a459a743c80b17cd3a164058aee91531e8c31b844111512a3e5478bdc9cff1e945a64e6d972e31f42238fb09ccf4ac43c14e618946446463b4a8ba41a2a2a724c73109e2167c36b48d58ea2235497e49fb8c7630624eec69d28dd270e8a393b88a834e3c5fa44f989f21502173ca9513f6270c17389dc9c831ad4a9a4e3b82e223fa5c2c3bd170913e627c95389c6f3f8c32b4e3186360c9c38e4dc3aa36370c73581df1b6138be0f98d6a9c5b136ca144e2789b64542710c0971475387e24784d9098936fe4088b2899e336fc56448a191d61312424c8a11092441c0f18cf09c1721fc5af4d6990fa21fc43190d5250204ca4fbc10713ed27a606c89e89477039c51d405b89b6016a3a3c1550e8d29560168a549a8f351c6b44e0581c6421205ac0e1016922860bb88a096f311345bc4df981ba3f526f2c15d1fc1090e3ac824285cf107c17349f7829e27da4ecc66113b10a5614a92749a3f1f5468f4ddd852a5282455c7571155375e15990628007054c001405b81c6016a4dcc7a513711d1e06f87469ba71d147134da78e36369a37fc8810dfd370e0f181e71aa13706ad78ef49b7f20445784db583ba079c6b04dad8c5e1c4c3f84d8b97ea2f543308be69aff0a2419c4d799a2a06426b8c7b70f62357a3e6c1910f9a2fc26afc191146e2fc26acd0e517e535360c88ae710322f726a2c67d0ae91ae67308e6d0d7238ba428c86910a20bea0c1c0970305350e8d480bd181534be3e7860a9a531a1c68bd3a70d15345640c936a99cf3a5459448c7918e3f1c69885111f79066e9f195150335324676484771da52dfe6488f391eca11c47644ad998aa492c63b4987866a0cbc29246e5aa2a1b947ff496782b6053c72348fd9a2e144c28a8f68918f231c694850f1a59231e28985151f6d1ff63fe80e701ca3d3a3feceb901d23bb21abc35906ae02323afc0e701b236b2377c18b032e1a1a369c0d901be337a2c1c2b10b0509c613892da8d9f00f48224583872209f2293c5270a73374c0ee81e31c0d149e73d8e1b03de3bd21a6ccf919de07bc6814045918e011204dc52d0b2d0116022809b256648ca04dc34d0136160c29c86ef008a149c3fe45838dde01143da87650b06)) (q (ReplayFast.packedGroup 6 0x73c05384a50596317c6458b291866312439782c122ca0fc43d1859d1322463caa488a522322e641768c7704aa09748fe8b628597202c62e82cb18610fc67c687af21d90d8e1fc86fb047a03240c681cd0c5a44e40cc83f906c63e544e984690cce394c1f8880b18be306462485d31f1a463c7308f8687e3317460b8c470ba63e348c78f8722323a721b1c23d01920fe47b3841706c508f61fc86fb03320fe41f8863f13a6032411e8af10882146c7c1423d901618fc62e8c8b15de13bc3358f9a83330fe437d819908f608f41fc80c9086a202c0c681cf094a3124ad589fa894b0634797862f0e261c5c28385212a4a1e1221acc5d19160b2c9dd8c3085972c9c22187510746267c4cd88cd0e124694891843502ee2e5c60b9095188e1ecc573419987f21bec064847b0a320664165908307f2129440587e8894b032423d851903320b2c84184a48a330fe437d847b019219e428c87310fd311ec064913913f6312423489d28e63146440583f88ccf1ecc12b451988f6032433c84a598ba0fe4645844318620e8c4cf91170e7211ec064818d2272073c60b8519188e3bec3ac835b05920c3c12a922918ea1ba488c91490949146623d80c9031a07340888c5d07f2322c2218c310746267445a823d08d24bc40c88b6106d20f1c3cf838088f70fe437d83f908f6135e7428af088f7146411e83f90192199c40594dd18be11043988c330cd23e1423187bd09ae11ec63f4731a25a312461589fa8ccf0fe4220851907e208f40648c5d19162c9c33582c119a23e5c3ac8da9059e407460b873126c230c4896953b188e1ccc2d784bb1f1114661fc86fb07e20fe406484ef221234a41fc823d07e2110406484ef101620540c885190a371ecc23145198d163b3428c8b910352392cac78d2103be30642898d9d0aca3dfa28ccf811bce17142d88c4889df322c59386591a2e110c0bb91a52152268c4078fb103221ebc63e43f1819226146d482cb2106295416584630eb20d6c3f491fa847b0fe40648f670c7e08f4277836387e20d8c0cc44efa27246ec28d43f1819219e41fc863f1ece31745e28c8b1ef230c43ef844303221d441d18f01133e267489c846918ea305c623868f0f4e13bc394859d07e2258a11ec3f90c7e3d9c06485190c7e1ce411e8da88a37105c5db863b17610fe60648be317ea0fe428d89d31082244c7cd866717aa0634ab9491397c619e45ea87af17da12fc26a8f8c90832fd45d28be3159219ac7cd851913822c3a28dcbf3174a2f8c7b3841d161e46ec5ee8ae70f463c045f587271082063489c862d039e07345e88bd5014e044427784a30a36244c8ea484197ea2f8c5d28f57089e19ac3d98b7b08c604bc7d68e5b0d1641a49d343f9819225a41fc92b517ea2f8c5d28ac9089e19ac5968f8508c61d641ad82c923f636a484187e9a4d253ea1fcc0c912d22fcc5fa865912e60fe45968ac9100e06440c681cf10821fa2596cb0f174a27065fa89d30582270485391749383113c4e04a919f622a2e3d78bec87f32e9458782c112d20fe40c681cf0a4218ba1fcc65917ea2b24227848102ee0fe44e989c1a1521ebc4d18e9a92e72614064867917ea2fcc4b989bd900e06424c2c519019125ce064913908d236ea4b4cbf3174a3d9c20e8b0f237636ec89c91910d163dd21eec6ed07ba1f5a49acc911d7124be2c8808c91b30a9459648418b8618bc82087130e2e03d497c86e90f051fa68cd8dba8ddf0ac4a52451999ae1a2a240cd290c5511a62e28125031a073c31780b90e2e1ce44bf85c322920d6c3c143638e7208f61ad919481930d8411e80c90eca0d8c2408f951da211a43f486590d0e1a0c0ea854710822f8c5f38bf317a22a442d2872d0a32029c37781ce90833b4423a84591f051fa67cd80ab0316073c0e69067252e095c115446988d21fa47cd446988d21a1a3f4c0ab20a643a2240c363047a03243f4884113a624bc2408ef50d0e2364341492f90822f8c5f38bf517e62f4486f882d13421ebc5f68fb1087a45c246cc7572b3a1bbc4ab81cf0e2a0b5c7cf9525226d21068738ce7084621023f4c23d0192274c166840d232e05dc21e87e9090211fc1ad8eb68fd31ce45f18be717ea25cc3a6835b22562fb23a9c0d91b6d188607b8f9e88d30b34206821f232d0d8e11e80c918da287c87486831dea336c7cd848117aa2f8c5f38bf517e61a7c27987510b4a1fa4499922b12c610f415e8406847b08f41b0cc87247508f61b0823d1616202c6a0423d86c208f406483630fce287c23485ab0c6e3dcc706446981920d8c11e8a1f0d063e5c76989d30f82142c1b08765130a3e4c2c8846917c62f543d78bed09aa11ee25f8f8e88d33b4c4058487091231247af8f41056e40cc2e24363943e43a21b0c23d019231746348c8b06c2302c4e9836308d2541c34344698cba2fcc769848709123d7c7a08dcd024a049c3d9890286c7032411e8c5d18d20b341b186ef08190d8e645865d17e63b4c244835b1e810d866458c5d18d219742d28bf3047a032450f868318623b4c7cb84f308ea00e4244815d0bae3d044cd832520be36844fa8620847b1fac3a987eb019231746348bf31916169485588d91816305c278892f13a6120423d846908fe24d411e86210d0605dc75c8ec9039a0d841b19032926b20b44d087af1f6231f2497d1bb2b39) (q (ReplayFast.packedGroup 6 0x19947444ad7a3da0bea56acdd915aa11bc2398eac95ab376475f84851d6114ae295851d0e392706726833a8ccf10fc6ce44038cce100c4e049d995c62b5c57189d90cba199456a4eff8ce64c4c1c84efd8d1e1ea486c4efb885a47ec0d891b49de355045d7842116793bae7d58fa10b6637b2538c42314e13b9649a8ed1a662453c85d4e79a30a3ec26a1cd4321a139de2148390923b05f43d1836908361fb440689890e1a247273ad11b1f6109a637489bf141609a473f4da5a22e26d26cec4172ae124066ce89011b492b5e4ec8ad69c5f0cd487a4e1781e2457a70ac17d201107fe40581fe9af71cdc98d4d57891e1312300c4e70c0243fc949456b8eae1c5438d856a9a9f05240a3802b010e034a611c4b104ed2f964a294548aef00cc25a456b8ad615da0f2c1e51c7d176e2ed8be48f071ccc3c14ad7984619ac56b4cf99cee39e42888cf899df33bc70b85111c2921064208d34938703bc4e14b4f969e547c0f381e31a9d2d3e8d98ef292e725cc0ee81e31c01270633389c1169e35ec701440383d22d3a0f8ce2f03e207d40f481fd1aad07c671784031cfa07c46bb4e2f9da23b947178e749dcb07740f38d5c9da3100c76c458b89d2162a48fc91f0ae9211e0bb884693f727ec3c343f18f520fc228cd13d0a3127060ee89c09bb312246ec4ecf8a3a54221b9c7a906e5283e0ae8a0e9d9b0a8c8f84ec78f52434a552c2ab15492e5626e8b9494b7112c52d4cf388ee33ca761c0e70481378e26e8de280270a7c0094ebd89ba44c2596c4df1659228645088289d7703f4695441d85820e5a02ec41d00b938de71b8594918b23145d245e98bd2051a00ac4e100293ade15a838e9baf0c1c6eb4eb580f6166a757d3471e493aa63aa8ea89c1b06446a68e0c8ad715ac3ab85651d534ee43c24e9d8e661cdc25b43b588c60ed417f4e9b9fda1a2274bcac91e8a0642546ca8d1d793a4e29893589d0b1e1c96487849cff41548bf8275006a12d2739c2a3053a3bf2736c6850f6e1a22734d2c107cd15c619785709ccf24348154e6185a242e2727ce4f080d394e3e485fe99b714b4a0c4b678d8e336a1cec39d16ce392c1cf8f289ca32c9c4de8b289c9b1c5488e4a898eae2a243c24e2ba6460642714c5512481386e1538e28873b2d9c1ce839b1c550f060c8936f07822cfa70cc16b1dfd3846025835485f30be4185871c800701340014e0d8152310a6f4c0f11bd1162e3b7858a9bfb0b841304de98ac216626f3c03d008237c26e2cbf517ce48ac5ea4db79b6e37140ac8ece9b6f05740aa8de887830f045bd4db389ce17fa5edcbdb08de12147a14da59f2e174c72a4b6b96d6064269cc5d31d85342604490dc8cef4c0415a873d0ced32fe29285ca97b73d942398f3885db097439582ec93730b043ef8cbe92ab1ccc7a349018b9e175472846bd80a60164789464f8b4a167c5ed447588ea3ae22aac74f097e24044aa85550c9e1af232dc3bd0e5a26e2060c65b0fba1d3c060453b8e9214ea4eac4430746320c4cd453b8cba459a15ec87d13a9030625f86910b4a418429d8d391266030415e89551a120d026cfc80b100e2eaa6cecf8f1f1617447264d89902e2eba2fac5f52245354e5738bdc8e97169432d84bf20c21d2c49989550f8a426a6a1cff51f6134e627990510d3d241e3d2890694171ba44df8a0b0fad348606e8fd92481320e2ce8c829a2f2f7468ac811188532466488190958f03445638f249a1309fc35e4ce38f4639fa66dcf3b0321335e40a8ba499233454642880f17dd320e3d5836292ef0db44bb49358eb20d6ca76434f85460d3a23cc4791269192632494e289ff13fc83c400f81b6003a612c7130e2e1dfa48fc91f2a2525ce73981ef1c21199e33389731db111e623c8f5f09063d025a7c9c11cea07ec6fe402588da00921a9c47f0ee20d4a59ac09124e52cb614d90cc960b049409383e095db124c9e84ac5aa2a09c45e14a0b856609d2489c0870b3122be03d8aec847b244c11e841708422ab2423cac5156607b46a946fd8ef22c12353c6fd059240fa252c76322b61a9c2b884a486a7038450582e3108e22bc1a9410fa5c20b5c0878036961b453c566c77b27712b160f88ab28af31d5c2bc94970dce13fa55ec0fb2019129699b84a48ccf25cc3334ab39b4a3a4c0f58e5c955f3eac73481ed1d2d295639b8e6693f716343ab93f7096d11f64f2802f287511e623e84791e71100e4fd81db080527ee74981e51ac525ce4b98d7b1c1207a4701474783ce1d1a4e0c1ef03ea384a4c2cf2305fa00b4a54497383b6075c72e475383b21d4a0c1c18326324f224b4c0f51a023e7a489caaf159a106c55e48419b7a34e23f4cd03242e338a3b3cda51cba077c76c4519a7c61462334cc2518be2bc43348c328e63436c92046fb9e2e36ccac5467996ae18e45a3458384b2160a23dc47b1d6a35cc7638e19001e3aa2333ce7d03da387231fc58f206518b60a782368a37037c6844519aa2a3c4a277c7630df912968ad833a88f711ec07280d91b1111ee75a80db1ae511a607b8dd0886b1e8c3d087a5169d0a26167828887f30b743b340c98fea03221f8c68f0fbe0da4a888fdc86c70da4209920085971f7c85f40c981920d8211ecac508262aca0cccb0d083a2e8a064c0c921260fe437d819907f20d8c31f823d0192274c667818d0c5a) (ReplayFast.packedGroup 6 0x1fc3da86f320b915d602c80530cb215d451e44398f7227c2013d0e3004e00a48019187087219549994bbfa74a49e41404bb78c7603025d8c7b10d0d2e262808629034e3f5a5b8cd6d03ce078c6a54b4d81ee02fa3fcc18b0ff12d1e40a8b7a95e31eb45b34aefa58255ba2bec57d00a61e523c9c7ab0f250f860b783e08cf7191c33d92b495d73bc45e7841318012ba67788b7095cb3b5c0d18d2495bb19448c84ad18ce607422b5c65523c246842c68c2b267e15aa564cedf1b56077c72f4abf81ca43ba558c1f503de392a555c65311821edc55f4a8f81e6091a3f9c0a501a51fbe21887f48aef0b042278419177d0fee72a81d71da504f609e87f109ae100c54786530caa03042d387ad07f61fbc21887b101561ecc55c8149238215dc77547ef827a1fca1fdc13d038a1fca09ec4d703e2100c3a08743252e04f432987ef0b4e07243d98672827b135c0f887410e864a5c39d8403151e1fe40e581cf02222e4421b813d161e2f9c5f58ba5167e05f41fd413d95aa135c5558763080604f438987350e8242842f68572827b135c0f88403277213dc5588109027204f472086532b4e169a558c4d703e24ee427b831d0642100c02a8ca915924a5c3df84d7080619cc55881ca959355fc21c94d9209607244c282529557135c20181f124d22a3c5558ab1039619cc3dc8c2916fe270c39a8abf8f623242558c6531ae12aae9348b91039607243f789c315a92a3e326862a94ef179c8e044d789ae2afc56e8a77151e2bac84c88c10f5e10dc21c86530caa19345748ab1155603042058ad115ca0da43d582c11c922bc2547ca77151e20445644a7795922b740c885a70ca623047b844d795922bbc53b8aeb18ae1eb426b4a77a5be564453b4b1b8862552a577ca772b223a5a56ecaef15923a5c4058a8f8f5a2bc253bc5a70f5a29dc6788aea94ef315c8858aee94e304348d845fb821217ea52fd1010231295e26d942e94a7040cabd4a4f89ce057c41a4a33a6b61d5c9ac4a1d87164cda42fc37710be4162508d2e7248128362bd89f6940f05949ff496b873e053c9234873812621ca42dc15d09d650ba353c56501450c361868c9519d21a9a398c0d90e6227a22c3c1551c41132e289858710b60462146d227288d06260508561208627948c7821b03120a3426549638aba463a41dcf9f0e6652b229fd14f26624a5a257cec119fe1444762426d84da12bc21692e1031641dc05e86510a7e068471d85c48a7f55fc0e981251d3e2832136c42d095e0b344b5826d25c2062c3a289630e3a416c29f883b017a281c27c4a0d96ce1eb41b0483ba0b641dc05e842d0a3e4d3c0e9925f25ea20ea503c655085a12bc99a845b20ea0d8229fc42d25c241dc166896b04da02f429f81ad025205ac9d795030a7a4d3c41d49d781be035c6bb4963885a12bc83b8327266920ee3eb85a6895f12bc29fc18f236912be2168da720ee1d142578e31215d12be05e842d059a49946d390770e8a064c01b907525d212bc9a6853e8e5f1cbc53847e18c76475a21ac72d086a1fb23e1ca3314be29dc5108a9e8e8f28745088a0d1442281a147c28f1be616cc6d7461d820e0e8409845d98096037c01d942e8b53023415d9532874b0e943e185d88b4f064405480c089eb040c217c5b5023110ae2a78746881703041c0c0a90e1d0b0e22e818b08621022060c0c1176e293c623842b169a2f74161841f16360e0477d842e87032f743f089d6858710ac5a680c1176e293c623843105861ea461f42c38fc20b0c62087af1abd0b0e2158b4d01822edc5278c472b062e245ee83bd08162b743f08c4908a20d9c1e48c3d0cca1f6ca5a8a5314ae1a443a691db1f62169c2d4899f133a266c45a88bf20be49841c0883b074a092c9498857103e05ec27a89630c3a0b0c3198bb0949f1f8487e440b8fc231240608bb705a211642058a8e8fc303045db87e111bb062c83e47e197ba03045db845b0fc2237462347e181822edc52781970fc230f2527c0c120fa2eda3f0c7e10f6a31023f0c42b169a338c56e87b917121a4486c8b46885710aca5c842b01822edcabc8d5e885703045db8bdd1d961eb4215909913ad03063f087ad0182353462149d7a98a310a3f0cc4917ba030468a470f8f5a0642060c0c10fc252e4a6090fb0183311c0609211169903063878c4317ba275c62480c1102e311a4ebcd170e1f2f743ef94b5149e030439a8c4918222c6c4eb82c1215230843f887af18821a443a691050c9a1c3c60284f11879308652780c11abd30463508a4f988e2f7440594c3189103065ee80c10f5a06445278adc976346a458d4b478f6e30e2527c79f0882104c1b487b718721ee45c4921d117a233490092fd0b4a2c6c6518c3c81831eb40c88d4d1886030472c8c2081831d543db8c39296a118495987b50cf623046208a4f0c660302589d4bb0c963a6a537c81118c919fe33f8a378f62064233fcb470cfe26e651b87c10f3a324230ac74f0d2213cc3ef872f05822c4c4dc9309131218545374b478f8219fc4e94a37815228dc6244ab797a2204455b4b178862400a55bcab7086242646094ab797622adc40890e30e6a304a55bcb47156e30244088d9d272630444678b1698230da43fd87db1abe30142ce87ab0f5e472c6084d9d8f3a304a55bc447088611245d884312a0e560c55b4ae3889e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x288481e8645128e253449689151ed62994049811305b6197c2e78491107a0da41b58a9924610b6e5b18181189202a43ee859f14c2288431a86450f5213c498280e309ce40f44a3892d1ed6253448a8a651296128c2a6811301261604391868f0bfe24a4490892312da23ac49f90d50cde02b4aab81f506e620f41b3836b06e20b6c2638491103e2a843de89f285b740f44a7882f128e1c84a3082db0916206a1b9c72106e51536251872106e631ea0c0cc490302306215fcc9d239906062cf8b630f521a3c3ee84f1094618d43948a61144240f43229305128e2534273892d122a3dac532894b0126044c54c82bf124e21d48b1865f18b6060215fc0e30076242c4228589015a15342a4896509220afc412494b8b3e18d42518a6502b216da451c2c106d2128c4da88a31296251c2358c62943310c483980c0941313dc5f047f98ca61fe2501c66509ad1e0e374878293db1eb44f64a018c6a03024e0c58f0ec1090e2cd858f019a090c80d89c093db27b45e281910b4e2e943ce906c93ff193495c49f1972247042e249ed99ae06424f3c7b915dd278e4f18acb089e2eaa4f1c44908862b0a4edcab71831274680582c9205a536a4e4cb01032126de8f780c083a3073c0e8816925e526b60b188fe935749bc97949a997220ec41c840b9817216524d3c64d277525fe55b8bd292f32adc60e49719c9a1f0c5c5492f88aa42c235dc14f0d7604da48fcd131d72038468148af82ce1af22d4c4831ac9006e00d85a884db006c13647cd80363aea3e1c01b16e9043e00d810e8f2b006c8ef463f803618fa3b0c01b2711032600d80c88e8f006c497474380363a9239ac01b1d3d0d5e00d83568df7006c3ca46f38036516235ec01b15451a8600d8a3e8cfb006c4ed46238036282230ac01b26bd166e00d897e8ac7006c73245098036269a25ac01b1c85117e00d8dd2888f006c8b44439803636a21ecc01b1b4d0e3600d8d2a8683006c9e0419580360652114c01b1a21087e00d9258811b006c1ec407d8036338203dc01b12f1018e00d8ca880af006c8194037803600da02ac01b0119014e0fb8e088053078c6b540278eaa1c72011c59f0181006e1a0801b0f3a0d0400d802300f644a42cd401b81820154013801b0682014c32a864d00463ad401484b50ff61f3453a86a1213244642cf89c9086e296453d83f113c5015622389fe80a7289c013401b9432018c03e802300ae4bcc1a0801b004e1fec029805509ae112442486591f62266c82f821f018208a432a864d145a257c53a42299446009a10fc653155634a2031c7bd14fd015e22f801b00a6015411483410036008c99580630ac6015c75a88c1037e4262031c02300f6018a00dc01b0c660d0410f84390e82008c03d8029230e44a483784b9035e0e3221cc07f0681087e1a085090045016682f932480372864013801b10162a4a00dc01b00b2087c0c680270ff6008c21c86830ac6015c284c07f1d6910e602c801b004601ec33e806280ff23040d9909880af008c2c6805680c744142ca401b89ae01f403d81d5048e075402c865902ee009c3fd805300aa006c31181970df6118c21e87bd004e27fc50c8a7f10163ec4549899b119a48948d289e31692272200dc1d500fa01ec03f801a80b301f403d805300aa01fc02c81d500c6370c21c801b8036111e0138a191022202c5438c571525018e02c81d5115d016603e807b00c608d40d081a7088e51ec02c805300aa2b946f58fad1cb63e8c6d1809101ae040c0a685d50aa2496c062444780c6069401384470316286422189fe888f26b422384431352542c4d54439804601ec32586250b2a1af475a406389ae062c4ff818d02ee008c03181b30682195484c8eb4868328bc0134063804e018c517802714ea234c41694b7147a341c3f84063a9fe10f40138a2f22aa286491289e280af015c029807f066e0d0416494fc804f009c54d802300f610e42cd912900c5140620d89a488731e743d68bdc804f009c2d3419d8f621822031cbd7150d009e3d68a9a8047008c0138a871432204454d402780462a1c5eb80271232102a013c76100f601fc38a874306ca43c2011c023004e01640298062804f009c51e406380c6544a013c0230a02009c54985090e6a01f403d805900a6015403f90990fe219340df81b304521bc453689b6804f018c640907f004e28945008615087e10e4554402799021d643bf86c900a6015c19b834300c641fc49a879d21c6009c379819d0a131eb4284419d9406279c4e8819d153d1bce36487ff0f3a009c88287f10c9a1f0a30aca2508862802280ca2b0f5a27c2011c0230a0227c22bac6391c2914062ba875512aa1ed4011850114fe286453d87a10e9e1a443aa805700a6116c49a89c106361ee423089ff139227b426b84170582471c1b688d10c2a292453a901d145915d651580228a131e7439a80270de5008e54985010a8e1d6439a8785004600a488288c10c9a14247184501947a15d43a3805300b23acc48f86c90dd2544c2808a310f5a25c43d7843d1762351453f8a9b14ea2a4c5168e7914c528c64b8879d0f87030453d8a75144228b23a3c57500b2014c51e891f146225c4a8986c90a021d1c5ee879d004e1bcc3e14bdd952627c60c8881514311d1e02980592a2614044b88a31123e1fec71586c90f3a009c7e987468de7) (ReplayFast.packedGroup 6 0x5742fd8ccc80370dfc00d805f194e05340d08ca480bf0804538401b86fe01b403a8693195a006c65d815f02ae05446668ca5194e4044339825719a2075410485cd0bca328466480218aa2284200dccad004232940a68ca702b23334082837f00ce017c03a807302961a5434986910d1e02b41b78a7704120914650801b012e334c410881f12b6215c36e80a9023902b66568021194a0564666810500ce017c03986950d2602b44ac8895103e025c650831106e232da056c37f2846334c03a80730d221a3c36e86db0f82106c1f3402186fe01b4033805f02961a5434981b9036a333c64f8093015a00846538153020e333440f883f27ce277c6634021836a327c33981d5041232844818edd197232d41708020815b06d464f809306fe01b4033805f00e6052c34a869307160ebc65a8889111a207c4218107015a329c170825719721ec4a87441b856e54fa1d7c6950d1e0dbc1c5841a86ff0e64033805f00e61a54349869106fe329c0a68ca5075e32dc1428897034212721d7c37f194e05441d78cba893b32b408388210917024c235c1b5193d10d604b8425834232b220dc26319690dfe1cc806d00e61a54348837f03aa08041048cad1942025c1dc8cb7050a47b4061437f82963ba40848ca502ae0dce1d88cba86e31a543488282862303b45fb42e985d2111426b42e989ae11445fa425b97c619ac5fa4187956605ee0bd81f303de35220bdcd5d03f2380a08ac449088211145e392231731044e5fa844f08a22e949118b7a810b2044591407f830e41ea02ec5b12525008e34b802300ba01fc2b5802300ba01fc0428a1f1892135c5b18c8b178e1c9c08940858046017403f8a1f0d2e008c02e8c4905d201fc0428ae10fba0dfc5b18c8b178e2fd439387ed06d2263c9ab867f18be199c3c9945e80ff017401180850046312402e82e900fe045434b8ae119161c9c3f6817b165209b41bf417ba39a2d8a0bcc35b05923d6208ac98f131224b42cf8c332a522d8c0bb94ef05962f1a03fcc4900ba0ba42cf869715c2008c2858611185201fc188825b1696293456d8a4b186e05f40bd81790e4e2ed41368b19084a473412e82bf008626444c789890942127445288b5125a186438682ed228a56c405782a5108620dc41181152479096e1888c4900ba0ba43088c29004642dc416899304b50c4602e808500450ba631986371182322a03fc05d1892008c174807f16c6184461491ef105a264c34b8ae119161c9c3f691cd08362f1c1368b2884b72d8c12d837f04da0dc41888c0086e347341b842e98c221a24614805d1892008c74c865506e609b4174837f95d62ba21b9c61118521a2474c865505d2104477192e107b252c21b8c42116290ba63088c2923de20b44c9825b95be322a02ec023220a017412d8bcf1b122f2212dc02304da322c393825b16c63124174817706e60dc458c437382ee18dc3938425239a20344c8870d09e622948a28c3506922f62174cc49191618dc393825b16c61a5c570922305d21fb44c788b5165209741b98b8724c22f621b9cb631892322c594869715c21c9c31b82e90cc6097439387ed131e22d491194ef15764984567437189e62034174c4251651096e64587dd1892167c5b1825b00460ba431b91cd131e02045cc42e9a5d22ca212dc7b300464ba45b1869718922b8417483730f7a096c40988191801096e5978c9b04b60dc21b9c59f0d1e1f741b98b2f19362e7412e842506ce4bfc89a43738b3e1a3c3ee86d106e629144a3881324122cc21b9cb03173e0dc631b82be85d3167c34787dd165632640c88637239a0afc366898f1926290c3de8b9a80bb2fd41b58c4900460ba46478b63004631241b5805d06e244145984371804631241b582e9261a11bc1bf42e980ba441464c405d87da1a5c57087270c6e2bec3f68991114a205c5b68b2b185e0da41608a7300ba11ac174436ba7260d82089c63712390256a5895d105a2488c3ac845309fa063c6f08036804731241b580232726322a011c36b004602545b1859f0c6a044c7b581772369096e8038c968047008c5e3411389461ea434b8933126220b488b8911132648a42dc837b08690256011836b02262d8c5d98371012a1a7434c83710f524e4c60f8373105a264c12d4373a726307c1b882cd0f522f4c21087ed131e22d49308b83125e46d456981772ab2203460184ed0f7a3d3c60d86cb18390dc631b8372812b008c5d9836b16c61ea404a8911131e0dc49c9825b183d0dc63939219183d02563d49393183e1c9c04a86a3127a263c12dc7ed08422f4a04ac59f0f5216e41bd9393085a1a5c30884bb0cae3e1a011c36b02262d8c3d4861100461a6c1b88989012a301c9c98c1f181a106c3f6409586e2262448788f70226008c34e8b6304b61a6c01f836906d60b643d4869709e2122c624859f0c6a4884532894b0b6e145c071837b09d6131c41990d526fa02b404a94b2898f4e4c553437196c60da43d4837118911246412938086e31a3c3ee859f1079008e0118b6306d21ea434787dd107a0dac5b1894706e248a4624448b8c72106c21a4371980e0dc41b9d393183d0dc61b4841b22690dae60c80c117ea2ca45b187a904ba26d420f894f117649845f882db8f662e62089c1131831060632f95b4822706045b187a90d1e1f742788c490b3e1c8c251863514c2)) (q (ReplayFast.packedGroup 6 0x8a402a8ce51976334c14982b1196e32d41888ccd01df1f2c2758be5027d01f60778cbb00fa087c0ed85cd1962332c66684e701ce08066668cb10036458c49286fe83b701f46588ccb01ce003400d86950d26095c652803d03b63284025820102020434656809703b208ea100c1db1942012c0068257194a00f403e8cb11996087c66684e701ce03bc65d801b0292075486b801b290e20dc669829f053232d46448cb683b7003412b8ca500fa32c4665821f199a139c07380ef19760c9466281db0292080466480d1231d076e236803d021a0c846568cb703b6013c14c8a8286b3029ca1843178d2a1a4c0a281470202075411dc81f2901087e03e8cb101de32ec665800d00361a5434981670476334c15c8d0f043e328407a804b193e00ec0488317028a095c08087cf194a12442d5860a862f1a4c2e685e10bca3344664932125ca503211dc16701ce003400d86950d260a9c274823b196a0ac402a910f01ea328464f804b00764b540488075103e04040a2423b854e003401f80751a76095c6568ca5023b53cc0ae407d81de32ec00686910d1e08ec66686a100fa04746698e1b056232dc65a831104ae3294189c37928dd0c4601f86910d1e054c03a94e511e508ee07c816301de32ec34a869119ca015465b82930572334c09f929912b103be15b80ef135d08066668ccb01ce07541118cd102bf173c50740ef9996003400d86950d26035407c80ef01ea32c46508c9f0096024401d8201199a139c0af8829103e04042ec81d522f508060068201046f17ec652420180760244025800d00361a5434986911476334450a93d7044a32b466281051c4e124466485ab0fa64d020afc07701ea327c0778ca1012203e465880d502ca332c006815f194a10ac668890306de17ac0ea8219267632b20afc00d0d261a44339825703aa17342f68cc9098a4b949e6414f81fa26ba009c88b21aa1a3c66d9419193e142c502400d87620ee465b8013199a0e6434a869119760a64142889711c2053c652800d198e02ce2718066801b32ec1dc8cb705320e6434a8691050a225c445814f194a057465a83910026333444f8961027e334c42c90d500363c6c354949305b200d425c93d10b56142c05e8119193e0034059415d8d2a1a3c1bc8262829f004c6668cbb07321a5434883b9196e0a64142889f12c204fc669889510fa225c86a8161029e331c1db8cc502ba32c40d081b5195a327c01d815f05720ad465c914d1969057e1cc86950d220ee465b8299050a22740278013199a015462980d5149e332a0aec01b08da440c1208cb901aa0ae410f4155871e0ad435487b3284d053e1cc86950d220ee465b8285112e238444a804f0026333400d86930d1e01042718829095216bc66781b9038632c406f8c9e827f1a4434787cb054e13ac36e40678d261a3c2d984a88027059c0338013027e32dc1d68cbb07220a9c14f82a319a632d465c900506b24cda09fc01305320dca009c3990d2a1a441dc8cb7050a227c47a8693002617342f0813f0bca3344664940d0992332c2a3855101463282009c01302ce1ecc305411d855601f203ac5e51992014400d815309be50da039c0e701ca332c65c82ab0d79004e0338ca507321a5434885ab002632c403a83b1076e32ec1c88cc500e611b44648379196a0474142815d196e53dc669411d912e225442c887d013e32b49eb8cd103d208ea03ac013196216ac0338ca507321a54348868f198e047403a83ad02aa32dc0a78285112e216447094cf13de040437b8cc880eb32ec6638073002632c42d583990d2a1a441db8cc508da01d40b3801b0d1e225c44a88e1118627bc1e78cc90f820c5a0aac11d03aa004c65885ab00ce32941cc86950d261a4434783ad196e053c142889711322164470884f013e533c2548cad001a01c410a80c31941053e14d8d1f19a504762d58067194a0e6400d86950d261a44347836f07220eb465b811f10ae217444a88e5050a01dc254401380ce004c907811c802716ac0338ca50732006c34a868f02aa334c3508cb9002623a40568cc7029e0ec41db8cb51ce632ec662837904c656944c1401382aa334c2d58067194a1a3c430889302be32b41008cc7029e0ec465a80131975080608682010dee33248e885cd0d261a4405684d90aa505560aa815c82bf006c945415d87321a5434883b119760a9c03a41558b56019c652801b0d1e225c44f88591116238447a80ad198e0ec465d8013196a053c669815323a24a2c65641538d261a442e685e51992137c262414f8d42524c78d82b5006a093c1a0831327a1053614b829b19721a8466940ad82ce1a4c34784a909564c1c4f784e50a16332c6648cd301f651cc2f2859b2339019e1cc86950d261a4434780ad00ce32c40dc8ccf029a412c1dc81b50b5616fc65b8c9f198e0a1428a889711c212aa0a6c0ad00ce32c41d88cbb0732006c34a869106de0ee465b8285112a230c1e687c1023b1efc8ce40ad876232ec039c29900e5019e1d88cbb02120e6400d86950d261a443478067209616ac2df83b7198e331423683b9196e0a1444b889511c221f425489ef00e2332411b81d50ded019e1cc86950d22019c44a8075850a01ce1dc8cb680cf0ec41b78cbb0732006c46183cb08da0edc662401b803632c40ad814f1976329c1d8801b1962053c6538155194a) (ReplayFast.packedGroup 6 0x333c2d594190a6a0722015c00d000a19cc652803d00fa32e40008ccb01d2006c02f917d21c241a46588cbb199a173415184e7047624a44938891128628e4846815d027e33240278cb519a632dc1269420800b01f465c8001199603a4006801b03aa001402f8215042e08646588ca1198a33442388fbf1bf100160ea807d1972000466580e9003632b40028cd1041a088c1128cb1194233142388fc4800b32b40008ccb000a333427381d500fa32e4074801b0056332424980c3041232842a78df91a42213c42a850b124a2434a0c85890b561dbc2fc8cd30b9a1b0426940c3995a00ac664800119960014666865909ce075403e8cb901d2003400d8cb10186088465085870a9e025c65280c504ae213c2e691ae8187332c27381d5197203a400d8cc508e208fc440892522c61734985918e805700046658005199a139c00d86930982173c475892122c50016006802b195a001411b402b83aa0004665800d0d264f5c0868d3b042a33449a185cd19423324a0692e51291001601e802b1962059c0ea807d1972000466580e90036041408e8005012e024c6508c9f0442361c662829308e2423c9cd84db0b56030a08ec105005632c401e81d500fa32e40008ccb01d2006c34a869320f64e6c43e85ab103e0144061c9fd199100ae0ea80011996003434a86930d22017c105820d041232b46628cd11942389c0258097199237e49a1884d02020424410803d1949000603e8cb9001a0004666802b1962314c02f8293195a29dc0ea82091942036c04b80c3109e236c446889906e232dc15682a9055e32ec65a8cd302ba054c12b8ca480570004666800d14ee0004666800d046e07540158cc900a201f465c80e5000233340b3800d003600f411c887d11d6225408e85ab27aa334409d8145240e0c5c0198cad209a024c64f413b82ce1a4c34885cd02a613142648cd300ee15441b88ca1196e0abc00f411d8036075411c887f10b221f44758167001a1a4c348939b013e0404656814527ae08542e68cd119421544264402b800233340b3800d0bca4a7449b400180fa32e4006801b023a32c4072802b027600043398ca50282059465d82a30906076c296821f1992336c2d5831127a632d42758aed19a5087e072805109ba43ba0edc07d19720474015813b000205040b28cbb054632c4072801b03b6328410f8cc900a205842e786a719a1087e0ed8ca1023a0034015813b000219cc94889e483b7327c03e8cb9023a00ac09d80010282059465d82a31962003433980e50036012c1ac81490b9a05846648493251233440f384d682c31a4c34884dd11410506006867300aa411c07b81c8827700f401d8ca5193e058407b80548003000466984eb00fa32e415281d50056047465880e503b633242498141027601540788ca10096216a0a0c01b28763284025942e80030474658807d197200340a08001196e04e4664821f03b60a74128cf631969087e34886c314f9076e02881d501ca003400d86930d224234414888311d613142e685cf04ae33446528225198a11c4592413989261afc352813880030a5c000414183aa01f465c811d19620394006801b00ee137466484930d7e1a9409c8cb706e22254a404139a8421b14128914b0e3900ae03e8cb9023a32c4072801b0d2a1a44044808b052600ac0ea814119a60aec8028cbb196e120c09c414183aa0a4c072801b09d6000465b82ad1976120c09f88ef267100060ea80e500361a54348800119420884662847102730a0caaf823e8003013c34a86910506225444c8829109e0004061402b8526022c044811d196201f465c800d0d2a1a4c8238141028e19cc656802b020217346528139007a32ec3798c2719a632dc275804f03b617c46508201812e207a08ec07d1972003400d86950d26058c629805f01f60a4c656811d247246c433985cd00560404652803d027232ec3798c2719a632dc275804f03b6328406d80971ff9076e34a89e514a2332209ccca50d221a3c09c8cd3056a401465a8313196d04e62e686930d2213ac09f895911d613144848cc8823b003402f8cad0526058c03e8cb90d2a1a441058209198a328406d9395109e22644778283196e0ab48028cbb027e334a03ec00d0d2a1a4403e80fd029e32ec08e8cb102c6314c1148ce505260ac46698cb7196a04e4666813f12b2256c44a888b050a05741cd8ca5198a082c339413998a60ac465a800d03b6470412b919d0416505465287c1198a16ac23783d0823b01f40a78cbb001a04e412b8ca5040233344578d3b05260ac4656811d1969080603e814f001a04e412b8ca50402333c2d885ef043d0c4614f815d24ee522a10fc2570b8a0302100c5ef197614a4a3b8cd30fae455a09cc07d029e32ec0ed81391999076e07e8167115e08a467282930562334c65b83111969053e15b814e827301f40ed85cd040208ec2758cd3045204ec09c821e8477006c8b1421f8776329403e800d00361a54347807709ba33248fc849319a21a9410f8cb502ba0de4445927f10fe16ac4f48ecf2772328210fc4930d7e1aa49e8851d0b0508062f7807d03b632942e68929124222444a188eb027e334c114877d040201dc26e815d199232d424986bf27a24f742954201994a08d403e86930d220804262806f01be33240ae8c9f092649ec65a41db8b9a03f400d81610f2a))) (q (q (ReplayFast.packedGroup 6 0x18548028cbb0df232da033c001194e4e1c08b8b2507320dbc1de94231975012e00c8cb111be218c47480410002329c0258ccd015a030c652816d00ce0394073807300ea32e46658cb7195a1f344b58cba80cf030c652804111d2012c6668001194e013400d80790526019c65c82a3054a0a7465d8cd3196a1f541c5936680cf0004653804d003623a402080790526012c66680c3194a05b435e8ccb00ce443c6504067809633340618ca502da238c42188df11d601040848cc900ce03d44188c9e82131a4c348811a818701044748019196202b40258ccd11be218c0008ca7009a006c34a86930206207c9c38399021201e406180b1194232e40488c9f01ea04341c68cba8237152c261410d8002329c14c886f196e0c7c6624109803232c4474886111ce22440008ca7003601bc07280df01ce32e464f8ccb0f9a045c27a8cbb06de333c0ae8531130a32d2061c001194e02b49c38399009a006c03c80b11972030c1928cc481870004653938707420c8465b40b1852e0a9414e8cb704a2334a056c001194e013400d81df03c2328466283251972039403c8297066232da025c019196223a44308001194e012c65281030b66533a03ec5d31c3d01d606f81a9193d012e02088df11d200646588075195a006465888e312722384491887f0036012c0d681a9199e327c28a80df0482190440a90f880eb218c0008ca7009a006c34a869313ee075c0838de50b9a174c098881f19a233241cc80970126328464f856d24d2089c662861d196e0c8480d8cb919a6039415280788097237c0208001194e013434a86930b5e333c0d68cad020e207c04981c3193d006646f80410032012c66685b3001a3292025c8e7113a0144471884311d2237c0208001194e013400d86950d26012c665807501aa03e407680f300f232e46508c9f029a0a8c14e80b1012232dc65d8cb505b2207c50e8103194901d60258ccb02e2239c44e805111be23ac0208001194e019c664945719a200149c2406791d2239c0008ca7009a006c348868f17860a4c03c80dd01d2328465c8d0f19ca0e341588cd3196e32eca728cb4809705c4473889d00a200642d588df11d6250c0008ca70d221a3c07d80550c1e505414987c10b9a1b7470f8cd300963322028c001194e1a4427184e109ca13646668ccb19a633240b880fb009740143e18879004332dc65d82951969006647488610002329c00c92931949006646f8041001b0004653804d0d2a1a4c0da81a1193e32b40498107103d00160008ca7009a1a543498207042232b465081070401000600d86930d1e00340008cc70032329408482570b9a00846649343199a138c002933d0951001600c8ca5021200340108cc9268633340028001198e16bc015c1b9199d0086002800d0032329433982091942095c2e681d50056334402f8cad0002331c34984d90042035c2354019801a001402f8cad0002331c02086950d26041402882091942012c04b881f11be02cc66680ad0b5650540008cc70d260104006800500be32b40828051041232840258695012e207c46f80b3199a006447a86910b9a179470f8cc880a30034002805f195a04140008cc700361a4491c85cd00a223b470f8cc90bca33342d992b701650146006800500be32b40828001198e010434a869311c202cc66685e5015a33242da8051199e2084027c093037a327a015c00502c60004663800d0d2208342f48673247228546648ca50b9a333426e8d57254a019a002c005001a01d4656821919a2013c652825700fa17340158cc8809f001403a8cad0432334410a8ca10002331c0278ccd09c632c400d806711c221fc4f440758002331c0278ccd09c632c403a8ca50b66019c956809e80eb0004663804f199a138c006801b0d22095c2e6807500fb00342f6825680eb458c664892111d6355a027c005196200046638041001a006c0b3804f240e32b403a8cd10446328402580d9012e0c5a03ac167001a013c9038cad1962095c6528145020200140ea8001198e006c03a8cc90236151c39880d1194101d600d868f14be16ac304404f800a07546588001198e1a4c348868f0b9a17842f28cd1199213646ab88ed11b623844278941094e142c0158cad009e32841108cc500ea1ffc33740759992151c2a494651995013e06c8e288057000466384d90d22355c46d80051962085410b8ca1198a15447f84005996200340028ccd21c228546568cd103ba135a002c00d0ce632940008cc70036138c2d9806711c223a449188610bf2027c2e690691959000600680050ce60004665807d19721a44347804f02c648e48d8802b128a223c03a8cd3054a13a43b786da80eb00c465280c319760e44151815d292632d2015c005001a013c8d880312472058c0158cad0ce6329442e807519a6030c65d839129264ecc65a40c38fa24d441ca87bb284901d64938005001a013c91c85cd0ce6329401e807d1972000466580e900360a9403a8ccd0f8a36ca027c07d1972006c658804f1106425a027c0050002332c006869311e2013c8e08a150b9a1794668940d1991013e478800d000a19cc6528cb1007a0004665807d1972006c3498691199a139c0278cc9043e131465d85cd2625013e0008ccb199a139c485802b001a0014339807d1972013c2e6918f0a8e2602027cccd194a32b408293ab2752) (ReplayFast.packedGroup 6 0x327a033c02b1962332c0338ca50002329c03e8107084901f6665802b1962019c652807d1942014406281a1091632b2028c001194e17440288cd0818b0004653804d0d2a1a4c4e28865018a208203ecccb005632c40338ca500fa02cc062c03b08d502ce06e8019198e0004653804d00361a543498821015a21942a3854b026633242e6918e80fb019c21a8ca480cf00646638001194e013401e810300fa334403385cd0ba601446648ca1231e03742a380ad0122025c64f81a3195902b634a86931055019e0008ca709ce019a03ec001194e040c2738019198e1a4c34885d126ee25ec81494290b5621a466494191216142ca258ca10f9201e63e28cbb1896334a015cccb09ce000465380e70056329403c8cd10ba2078c0564079807a00646638001194e01e464f807d015a174c66480b30b5616c4a0c8535199d02ce00093f3194d02b60008ca700cf25ec033886c80fb000465381d503be02b465088f524d201042b68cc880f30004653803d00f201f40ef8ca100a2019a03ec001194e040c01e804d00361a54349823910fa218c40f897b0122014465040798036221c056823880cf006c495402b9996139c0008ca70056075c0ef81e1195a328466281ad064a333c65c81a9193e00ec2898e670159014600c8cc70002329c2e685d327323322015c02b1995010634986910ba61312015c0e709ce00ac02080c1015206445078019198e000465385d313f23322020c4d7046a17bc00c8cc70002329c2d585c112a617342e980c919921a048c7402b81ce139c0008ca719a2174450740198d261a3c00c802b199a138c05984a7194a03140158ccd0d1e1a4c00c84e3095216bc66780b3194a00046538691035a32b408381b91962012c0288041199101469da857b00f901060288019005633340598ca50d261a3c27184a70a1612a42d78ccf037232c40258001194e06b465681070082013434a8fb51d26328464f80971042213417d4051803200ac66680b3194a1a4c34784e3094e142c25485af199e06e4658804b0002329c0d68cad020e1a442a38de319923ed42ae8ca119a2174492e402b80321a4c347802b194a019c6658079196205c407d8051094e12a428585ab0b6a51cc3048ccf2132069c71b405180ce332c03c8cb102e203ec02a82930056329427284d900a2334c66488970f8621e444580d99976057465a407980ce332c03c804b8002012c6534079805632940338ccb00820004653804d00361a3c03c8cbb02e61f348dc8cb90f821f540728cd30eda139446c40798056329400c8001194e1a4c3478079199e16d425489ef250a468c2728cc907320e7c2e68cd3203632da03cc0671996036464f80790a5e147c07a848308da32e47188cc481eb1a4c347801901b2327c03c850b094e136466484e519a6019c665851f01be00ac6528001194e040c00d8b5f2836146c43f836f06f20b6424f8cb50cee32843b98de880f3037c0338ccb0002329c0158ca50206010403c84e509b2334c66494771f6a32e46508483093e382a06cc3bb005632940338ccb046a010400d81b1257a14c47498cad0a8e036403c84e509b2334c6648fb528ee32843b5875280f30004653804d003616a403c8cb9054e51dc66940d98eae039406c8cb919421dec2ad896880f30004653804d090e2a0a033c02b194a0064349868f09c24c1c25385b50a22333c64f8067197606f465880790002329c0eb81b1195901e607386930d1e006427084a70a22327c98385b5199e000465381b1195a4cec9d683bf1b3501d60008ca701ce1734a0440678d261a3c00c84e1094e144464f802b194a4c1c2da8ccf00ce06f4658406782e61a4c3478019260e16ac033928f19a5019e07386930d1e006427084a70a22327c98385ab0082126c0008ca7009a006c34886c922f21f04a24829b054a0a8465b8cb9154a32d2015c01900821a4c347806719a61394253802b196201d465d80c50002329c026801b0d221a3c3e68cb9054a039403c896101871db436d4075805632c4349868f0032019c66984e5094e05b40208001194e1a44153811d1972030c66580fd0d7a33941588cb7196a1f1c14a86dd12c2227a015c68f0d2600640338cd309ca129c0da8c9f0a2a00aa033c16d00320104349868f00ce129c254850b0b5603d466582291972043465d811d196203ec03a9472823b0004653804d00362afa08dc1ad1959043607a8ccb0d261a3c00c8067094e05b43ea862326f603dc6678515193d03d634786930032019c06184a6818b332c061c5110a1e327c0e18cce80eb166c307406782da1a54347807700e2138426c8ccb199208a465c800f1962014407d889710f2222c65a826105c211aa007c001194e003c025c1d703be078c6568ca129363342007c00f194240c40788cbb00e6225415e400f82da08a465c8001194e012c30a90051976003c65b404b8d2a1a4407b8c9f009632dc56b8282809703dc64f80910002329c00d86c50096151c2c780c52552212c15e8cba80971b14a4e84d5006a1734a10839910a204da00cc0410002329c47388df11c223a444e884b10fe218400c8cb1009601dc03884e309c2139426c8ccd1996334c6648067194a01cc07880f71942327c0ef82fa80cf218c0008ca7009a1a54349810300ce207c0ea81df011e279465040738002329c34a869102da)) (q (ReplayFast.packedGroup 6 0x4e465b4013809e00ac0018019198e00140008ca7009a006c0b587c30c2a08a465880d51972012c0b082391992004c43f404f8056001400c8cc70002329c00d86950d221a3c2d58051193e015c658804b01be013c4a986bb0472332403b84eb073221f443f88811ad2124c6698139112a222c492850b27a232dc2fb8cb5052a1f041318cbb06de386202bc051193e10940158003000a0004653804d0d2a1a4c0838093104221944e281d503de07ac66886a7194101462d5802b0002329c0d48cad00a206d4658402b8b9a00aa028d40900e24e32027c4dd268a010201fc0f70a5a124c8c7946d0abe155c5b28f9e8057001400c8cc70002013c6534003800a00646638001194e00f401f803b00d201ac0328ca5196a327c0da8cb100960094666802b0b56000c2e6804f8ba2174c6688963199100ae00c8cc7000a00f4652803f196a00ec64f8025199a03dc296869114fa00046538cdb152e495c66480570f76334c2e98cbb0f5e1f2c535402581ee05b42df8a9700a9001600c8cc70d2200ac6668005007a29f4652816d0b7e1ebc3dd860a800b332c0028cb101ce00ac6668019198e0004653801b0d2601d40278cd1004a3294081939b047216ac43e887f110623ac431888b12162fec9b48cc90b9a016a012cccb000a32c40278cd100a2327c0128019198e00ac6668001194e06b4667913b00fb173480c404f809e009410e84d700eb013c0028cb1005633346658019198e000465387010f161e440f081e3198a0c9465c8075199e16ec3b884890b4e030403e87c10b6e2214487896d132e200440e407d800a32c400d909680eb013c0028cb10002329c0f08cc5064a32e40f18cd100a2327c665801b0a2601d465290970056333400c8cc70b7e05b466580051962039c441890b0b16334c2ef8d2e80eb00146588c9f1996144c0738019198e0004653801b09123b0c43f888321aa21644858e05016a045c2c582d9196a0dbc78d8cd280a300940278ccb000a32c40738019198e0004653804d035203ac652805103aa07840f19269198a33441988325130e15c49d08cb71972374439f8cc9052e12ec26d85ab14a5014666580051962009400c8cc7009e00ac66681a9194a0004653810301ce006c83d939b10fa21fc44185ab10c6222c4859369270e17340288cc900b7124c8c794190a8e142c888956900ee334c94a937101b1013e0128ca1009e32940008ca7020600146588ca103be332c0738019198e00ac666801b20f64e6c43e85ab11d6218c9b485cd00ea332402d860680eb136c084405b8f5e3ffa027c0051962000465381df1996006c0d481ad193e333c03f9446804b00146588001194e32b466580e70056333400c8cc700b6024c64f804f10b221c401286332812173480c81cc80a3332c0028cb100360e64073802b199a0004653804d14ae0a4c0588d87197205cc1928321073900960028cb10002329c0eb8ccb01ce0064663802b199a1c1c3c58791199e16ec29a81c328323294664809f00a216dc03a85d5121e24b47fb8619283a061465d80250e11016e0008ca7020e013434a86931042013e43f80051962000465381d71996006c83d40058032331c0158ccd19960004653804d00361a543498171009e32b40838005193e00ec07180931042207c42b883f00fa328407680550526016c4198ca509b650449458f27199101f60008ca7020e07ac059405b8d261a540008ca7009e32b40838005193e00ec02680931042225c66580e30056333400d8089052620cc03984e919a5001600281b51949001600c8cc7005633340de8ccf068203cc0008ca7009e32b4083804d00361a54349803d00b616ac08c849110ae2184047809711ae328403c85cd000a33442ea863d1992142ca8a80bf0dca09c2002c005280501e60008ca7009a006c34a8107007a1a4c24880971942046442b88eb011e1a448d1928703aa334422b943900cf151c2648cc880b7006466381bd199e013c02d95090976516c3178c0a80b70064663802b199a06f4667804f02e21a4429b860f1fda1fdc3d791ac809f01f40158ccd0032331c02785bb199e16ac0008ca70342329408181711996013400d86950d22038c14681191942215c076889500aa0a4c14192d3196e13a48028cd2809f00ac666804f0b9a5052027c001194e006466381a1194a040c01e8ccb009a1a54349804f12f6219441081a700a2332499f94190e7a068c64f95270122080c65040518d261a44716404f834e333c0278019198e00046538cd103f207ec6508cc504060cbc3b1902528a6124c879404f8056333466586930d2250540d185dd193e3324071851309b6016c2628ca111d6080c48293f480570004653802b1962013c0818107084a3292027c02b1962019c0628ccb09ce0004653804d0d2a1a4c028804f195a01e4650823b1242207c048807c80f3332c0158cb100ce01440278cad00f2329400d81a30406327c2a380e5034e333a072c0e309ce16c4265404f80f2329406284e70002329c0f681eb198a328402793ab199d013e2738001194e013400d86950d2629a465d8e531242013c40f4079818a139c00c8cc70002329c00d81a1195a07ac650800d124236cc7298078818b00f401d846b19490146033802b1962332c0008ca700a232840f58cad034e333c00d81a1194a16c4146807d8346) (q (ReplayFast.packedGroup 6 0x135a015cb97137a2e62012cc7918fe202463e40218042395474881ed1f0900865588e8f03f6380200ec4dd02bd006e1cd82ef11360a0200cd451096d004e33e947725d24d3a008c1730ec21832007c5292141003601a8c22800b14b407b8a3310764d6a001c5cb01810006002800d194a003c666802b0022012c6588013199e16c40008c9f034601e46564001801e33340068ca50026333c2d880050022012c65880fb003a00ac0008ca70206000c026801b0d2a1a4c348805d0922215c047809111d632844f2806701a5004e0028019198e00440258cb10a5203ec2ca8547001e33340158001194e003465281030006013434a86930d2206f464f80131992132447688210126069c6564013800a15740098cd0803b0754008c6930d2a0004653800d194a040c001804d001e333401589c510ca208400c8cc7000a1a4400885471bc633242ae856119a232840098097193e32b466d81b10b89004634986950002329c0068ca50206000c026882110b2003c6668019198e00148a48c9f00ba02446678ca10a525192007c00d000a0044010801d1942003c00c8cc7139a5192008c021003a32840088cc9001e327c00c8cc7000a0004653801b27ca080c0518529195a0844667887319a10086002801d194203c40088cc90002329c0068ca50d2a1a4c34885470aca33442ea84c911e623d444e886d12f644cc0fd8cb1198a05c419880552aca32da00ec0111992003c64f8001194e003465281030006001402686950d261a4406b8091104e208444e88ed003a151c05684c90042130c025812f19a601dc658828502e203ec8028cb6803b1a4c34a8001194e00346528103000601340078c9f0122208442682fb000a00046538003001a3294081800f193e013434986950122208c421804b19622fa49f24011801e327c0008ca7001a32940818003000a0064663804d0d2a1a4c24993e119a2004c26785cd0022328404881f92195004600e8019198e124c0078c9f000a4f846688013099e17340008ca701e21654285801103aa07bc70b8cac803b003c64f80050032331c24993e119a2004c06a80df01c2035c2ca8cb11972328428e8acd216500460068ca50002329c00d897b1ad2219400890d5196250441018cac80270004653800d194a040c0018005009a151c2b08ca101ae02440fc80ac801f0004653800d194a040c00c8cc7000a006c29680f7002616ac00e85cd229247fc5198547107602dc39c8119001e215c66988eb00423324a8a803f0d5d0086349869109be130a00ec0130b56001407b8019198e14b40008ca7001a3294081801b0d261a448a491ff1466151c41d80b70232468c0078857009623ac65884c902e22b146644013800a0064663904d005e003c29684bb289e1cfc7678a3316ca1aba007c0050032331ca2782d901ee00346528001194e4f6465a800f111e217408b8379197605cc311400f801a329434a868f1bba4bac65b8bf71975003600c8cc7000a1a54347801302da16fc00e800d193e14b407b8025209a12ec02a8cb500664f2ca8182d9239e098493c8072801b006466380130b7e05b40028001194e006c347800d19721f3407e86bd19ca0ac40108cbb196e32d444b889d073e222c43593a50c120dbc2e68129020204d2006c00f00e2006466380130b7e000c0028001194e0d0c0208cd309be3324249941927c2142c668804f107e4354006887f002232c2027c0050032331c0579443012632840c48cac80830074009816d0d2a1a3c0208853009e015403982b5112e32d44458dfc8083003c038801d0032331c00985bf000600140008ca7009a1a54349889d112201cc07d80f1196232840258091008221f4027884f10460404a8183af1976120c316404f800a03ec658804b01e20bec6504041800a0074009889d00e603c465080fb1962012c42582fa801f007400980030032331c0028001194e013400d86930d2201044758895004232e407088351286013c669807301f632c40078cc900fa1312027c01d0d221a3c0614021802605b40028001194e1a443e680fd0d7a339415880208083007400980030032331c0008ca7009a006c348868f12b220a406f80e1196232e43508f0519a61f0436e401d8032331c00985bf02da001414986bd19720a8c152829d1976334c65a86a913d5004e0028019198e00046538ccd0056007464f8013199e4e5c66484dd008206e447a8cb110da27dc08d401d809e00ac0028019198e00046538cdb036a06a46648cb1195a13745068040802718cc0278005014e004c65a805105660072028c04f0c66029c0098cb500a200646638001194e1a543488cbb00ae016c66992950d5200d424982791992055426e80411ec623cc65b889d0df1016e015801b01dd015e02780030032331c0008ca7009a1a5434980330202042c94a8cad19a6024ca90813e80a3001400c8cc70526007465d82a705460a646698cb9196e4a540198c88803b05ac965810b003a073a009c00500260a7414f8cb9197603f43ca40138056006c0098cd309d603bc65d8051124e50d2028c0030002329c026801b211a40dc06a87951971004e00180050002329c02686950d261a440098cbb00a232c407d8169034240146568cb7020e024caa6829480a300ac00180050032331c0008ca7009a006c02580df02c21aec6648399073e) (ReplayFast.packedGroup 6 0x1b405f843d0036361c09c8eab01b2035494b850b000a3b7c0388de91dce15142478697094e239c44e8281189a3a8c35b80b302461bd43b08ec882774b349df859882730264199832d1e59048e6c392970a623bd475c843d000a3b7c059836f0246373c2da8ecd07320e6c7559049065a1b8c95d40b3a66e0bdc05988f92102244a00dced9055e0aec15a8eab1d922dfc75180dd003504d604c8335065e3cb206ecea31d920dd46fb81c11da503661d0839b1c3a059476440d79d4651bc09a8ed312ba07046fb40bf80c6035405f89d71aee340c06d8eb905ea0c1417e877d0b3247fc9ad902701ad02fe03180d5059202fc974855b259d02fe05f891f017a02fc48f935900c502fe03180bf0e8a0b249df934e817f51dc031c06d1dda1ff406e80e31a060c841928eab1db2036417e83011d463b4c0318ec906ea119400d40638ffa03741948d0106020c1405f93931ece0c94a8390af031e4cd403189c281b303743fe831d06520c9477680e31a06035494b852525c63b7c77a80d9017e0e3477985af0182172c0e084071da64c444be40d981ba1ff477680e31a060c7494b83251db20c8475582b91d920e6ca7a86fd2342270c2378b7b0f66036209ac37b06ea373c0b58ec881cf3aac12580db1aee0d0c3fe806f1dee039c76f8135026f0d0c48f87fd01b635dc04c944f05b214b403880d5112e227c44588f51bba1a5c25b951527c6123477388b90986151c9988596826b4b741418ee70d6e4d72073cef71d56036c6bb8343123e01b4038869d01be0b6416f92971da607040e381af0a16373c77a8e7d020a16d495b84ac81bf3bdc34e849b0496095406d8d770686247c3fe807100de0354a5188891126225447492dd05063b9c35b914b0ac21344359848d1642129c95082c92662142c38f40dd8ebe3bb406e8d76817f1ff405f80df06b604d206fc7fd017e039c0718d0312ba03746bb8325026d02fe3fe8eed0ebe037c1928d2d017e257409bd15d056e53d49058360817f3bb43af80df1a5a02643fe832501aa0d6c05f893b245e3e9c8ae803913a60f5c2a041358ffa0adc06a83650eb2039c06e80e31aee340c1928099017e24ec39b915d0efe274c1ef8056820706ac0814133a602431c3c0413183c633b2094c8a5222e1a3c16084191fba48248a282ed0ed21434936411d8946167c1f840a58eb20292032c41700c9046e20781af080d045e1c782bb29b5043e3ac811b006e043c08b808b262e3a143da89d28237045c2d3811b022e4c5c4e9411b806e043c3c3811b022e1ee408e411b8112046c860411d87d2478a08dc0550c2a3ada08bc037021e1e1c3e787b1022d04665f58bd126ea2f9a08bc037021e393420681970eb21e1439b8787262e1eb43e880c923c6195a087c10f02461d0a087d21b07224c5c4e983df0e8500de98b921b006d04368a7907e820706b40644037806e274a07ec10b072a0acc1c84037806e03de1ef809382460e4201bc03707ba024a078cf9b1ea611dc7bb40938f621af43d68747213200dc07e80f125e6466406481b1012603dc1c581970cae1f442e3800d13f63a743ac946881ef00dc3d680c9233206b41ca40f181fa03c43d68747213200dca7580f729aa0e544df863f21d204240648127201e302c4d98b210f8612ec89f40f781fa0e2c07b859b1716255a07bc0fb01ee062c0e440fd8f5a00dc1c880fd01f6040c0644109824e195a081c1ad23d103f601b859b0fad03c602a858f01fa03c43d6838f0d16393c213871905aa4fe413b410188f634e470740f58f5a1a0a078c7d10f5a2e2c727868a806f03d41c8839502e61f34159801f006e483c3ea8b8b1436262a01bc0f5072205cc1ca82b300aa163c07b80fb003e1f34078860f0c1a177c2f385e30f6e024c84c81010e360b5c16a810300a200dc0c784088207003424c4101812610340cb8c292816351c4e387e905c6394207ac16d01ea0404093860e81eb03d435e41018f661f4c1c78a1b0f621f3c0b680f117160bc4206810b0eb2561c19d94670142385c4f2801f04ce40642be40f1a3ca11540c5810101e203dc12281c8820305b4093819d0c1d03d615b8fb881e30e441ca82b30ec255ba077c3d307aa0152075c59b0f0d039626b80d99aa6064406c8bf50f6e39643ce8be317aa03940759595174903ae3ce8bf30f3219ec5f387dd0f6e2f8c2d287b916f639645ea836d01d62facabe915917da1b24348929b213503ae3cc87dd0b4a1a3c4ba89512b6e32ca072c1911aa619ec5f38d410e9632ca06cc79d24e1035e8d590bc814b0b4c052949f067903160bd81fb03fa07d469e40c383fa07ec6a840b79ac207e470340b59f5a07e46d140b3866e529c19c40b1982a3c0c1bd8f5c815f45dc0d18092815b39ac798839f1eed029e0cb93288127024c1668d1b06d5027e15182991e41002e2da84e50015025e4e48b6a81270b3468d87ad27262d9a02fc05f0ce6074a048cd351b7a34cc0f18840811f12147a5407f8fb6349c800407d8e6a4d9203cc47308e901de4d48efe80eb113473a4073937e1e0c1278259295101ae1b4879280d32ea45be8bfc80cf019c06d8d0a80cf36140708cde80cb1cb4278857480bb1f7c4bb405187fe014202dc45f04d9015e15c859b06c90146202810e809f181402a404d8d0e012e20184d68083351c26b403f9092))))) (q (q (q (ReplayFast.packedGroup 6 0x79200bc0171ab63a340f38e70802f005c6b381dd1b31005e0ec81f31d91003e0f781f31aa100266cb8f7703f23912001c0690592003c0018eab004a006c77b80d5017a0024180830b086606bc1838eb91d46036c6bb833106664ef4068822d05f2026c503802b2aaa03745bf8b40801301a401280bd05b2000c755801b1dee01b40378ed3012e06c40d48ef51b9e002475c82fd060a0c8c751896900560dec132888f10ba047c2d585b500c5002604c8025012e06a46e781b11dea3b4c03480bd05920b6400780031d56006c77b806d00e201bc06d8d770662002493493bd229e3b64773854709de0c242338ea306f6005c08f85ab0b6a12ec76f401790ae217447588ad111e0d4412f8265002e1b2c2614099804a01a405e800f0132009404b81a91b9e06c47698069017a0b640018eab00363bdc036806f05560c8417e8305063e0c8c7518969046200ac1bd88af04ca547493e409780063aac04b809d06420c7c117409d812e01a401280bd001e026675c80db1aee03442c940979cfa3b4c01280690592003c0018eab00363bdc04b8eb901b635dc1989269277a453c76c8fdb09de0c249ad83ef1d463b7c34e8bbc812f000c75583231cfa3b4c0349393004a02f40018eab00363bdc680832105fa0c7c7518ed91fb607c411e802b07de2b02034c0691aee036c75c80031d560094007832306324aea034c0031d5604e4012400f80063aac012800f1d72036c6bb813900364d4a007c0031d5600941ad800e80571a5c34e93e31dbd003e3bd8775013a0c64796400380d235dc06d8eb9004a0354001800f0ef61dd41ad809d0a423cb4a278e31059e3b6404b80b2801f000c764809900d235dc06d8eb900363bdc036806f001e0c9c76c839b00560a1a007c0691aee036c75c80250006026400d800f1dbe02fc1589349257502fe012801b1dee3a8c06e89dc801f01a46bb80db1d720094001809901aa14b404d819b0d2e003c7cf86ab1d460374a37400f85fa035c1ab4003813201a46bb80db1d72009406a82b7017e000c76f852d0f2a015406c895d0136003c0cd8dcd0d2e0bf406b40d986b620ea001c0691aee036c75c8025017e1f3477980d5093603643bd835b0c4214c477a87950b5e000a06cc0691aee036c75c87cd1de60adc04c806f01aa0364141889710b21e544d78dcf1c3a16cc94940d980d235dc06d8eb9004a092c75182fd1cc502fe3ac876301aa166204cc01b01aa22e404c855f0eb21662059cedf004a006c77b86ef1d461a7405940998d6e006c45c914b00d235dc06d8eb9004a0264169932d257502ce75180dd177d02660348d7701b63ae435b801b1172452c0128d011dee03545a6944f1e5a14cc2988edf059e0c6c3568ed915ea3a8c34e8097171e2efc06e838d0f2a02342e585a6812f0e6c06c8ec9056e0152034c0250036026403486b71172452c04b8eb906520c746808f2c812f01a400d88b9012e1d646f440978686009400d806911721adc8a5809724aa1e046f44097a3ee4cc4004406980d23b2404b8025013202cc75c831d064a3cb476c82d905fa0e6c75180dd14cd02ce0348ec9012e009404c827f00de0d0c0598f2d06720b6405f93bd06123a8c06e824b258a097a05fc21b0442075473e8e1d073e041c626955b153902ce1a180691d92006c77b806d00de0cbc76c8b7f0736313444a88c30f8e0f3a034c097004a01a40598099063a0d6c79640b380d2009406a8e63060a0bd405e883880d3025c13f8eb900d23b640598097004a006c77b806f026a0b6405f8ea304960a0c44b81371116528c76f40bf865e4a8c04c9023277e3232059ceb9004a026400d80e71d46408c3c040699d72009404c827f003610f403480e71d460acc5a19081289e4d22034c097004a026475c843d04fe009400d833905920b3c168944f1dbe01a41a3846701be3b4c6eb8ea280d302cc3da87af0f7a2bfc1a5806881672fe41a58b10812f0ca475c87590eba006c77b876d18f1018e7678ede80572254461806308de0f3a012c02b016600946488d0301c63bb448f802b0166006c4eb80250f6a4d3477b855b0ace096417987b925b6025c15b8b6e812f3b4c7518ec9071e0dd404b40258f5a00ac9c9802b0166006c68189d701c63bb46f480bf1d5622e43d78024817f340c4eb8321123d02ce1ad891e8057340c0718eed13ae247c00d8ef700561c4c38d83211d560c9476c80b30eca018c05f914b092e3ed43dd875a817f340c0718eed123e006c77b807100de22e436f8959112a0a1c1cd83a11d92053c70e40b39a06275c01580e31dda156c36c891e80c71f1c3e28ec90f9a3bca015cd0301c63bb44eb891f06420ca418e8eab265a428468180e31dda142c2958edf1a06275c0718eed1bd23b9c247801b123e3bdc9a68547278a23b4470948f19863a8a00dc0630036340c48f89d70efa0ae49a7947706520c742ad90570a89006e05f806300363b640158eb901b604d46bb402b8a4251dc2998e308037006c05f867d00c5006e06a8063017e148475c80db1aee495409d92970a623bd421e80051dbe01b4037801b1b0e04e475580d9059e04fc3b2807900563a8c1408897112a2164453835105be3b4c0d781c11cfa373c082842e805710f48358d8702723aac06c92970166048c13b893b1d921ba41ea802a827f018c75c80db1aee) (ReplayFast.packedGroup 6 0x3f440b28ad481af021420540bd810a025c2d387ad086e426449d80c10b9a4e4c01689db017a035c6358b2914020d2487190030e2631dc25180df0cb243a405580dd097603645e384151e79037e4af893311f6128c1fc937481bb00b421b95070155035e40880bd8b9a24ec4ed85a7086e42643e080c1272600b45918a8515023194642865d1402449449988fb200631c4251839705ba4dd2042cc4f0ca602f4460809727261eb406b80851651035e06e86531182035cac88bc081af025c05e80d701ba1eb4408841f005a31ac5e387dd0b4a10c458d800118ee542c03c8b9881bb025c05e87ad01ae194c4609393005a0fb406e8f35087e110c6358b29173216948c38c771d8e517206ec097017a1eb406b86531182461c3d980dd18e2204463b40dd88261f7c9c9802d0d1e1ea406e8c65243e2e4c2d291bc81bb4e4c9868dbe81af1eb432988c1020a2d7205ec79d00e2064404c8c4f16b9025e03680970b4e49149264097805a2f9c036893b17a210dc84c8bef248a030404b8bf50a7610f4a5e87e4812f01b421b909917de491420540798f521e22034c0791ddd00b6016818d01bd00b601680bd23162cfa016c64d1182462c04b802d16ba20445b1402d812e19341e4939309ae00b4034918701ae204408e8bc681af2c8c6428bc1185a19b446a4097a3161eb404b819101322d7204bc7ad00e100b61e4802d0f5a330421b809709ae0f24220844501ba1ee459940978c9a230466080bd00e21b52016c02d00d21a2c3df8ab880db02f459f402d80da10f403483c9012e2ae432684390fee00b414582cf0e22427204bc06d087a550a036ccd90e2610f40368123264d01b638b806d087a201455c406d8f7210c426b812900da10dc04b80d7022904a63d684310f662ae2091c6250fe1047e2228b98822b02f45a240698c9a01a2089c115022504663e9839081b3428483c406981b201a48aa8b3e80bb16743d3805c81b327fc460806901b20416408915516c50366034915516b901a632692b911823f9c1e49393134e01a405e9105230e1fd44bc841101be05dc5e0836909ae32145918c71020a228c3d488cf01b2030206fc64d1b5901a632692b9023219344d39393017a037c6789187165201a463b411d96524c3463b41198c9a0f2406f92b9178d037e40880bc81af113c59c4097812e2ad42208b3c80db026403689e315e611242208bcc817f0634a0240bd81ba1eb4036c0d7023a135c5fa80df023e01b4308864d118202fc8938bef17a202f45f540bf8c9a53743a0906f0c9213ec32181af0a8501b6882811f01be2fd408e84d7017e2f9c3328bd117d609749ba80c100da56445d2406d823e037c5fa811d09ae01b4a1940bf97ce2fbc08e84d717ea199408f80df18ae230484c86330ca6104405f8ba302322e9a06fd393161e441406f873b1232047426b8bf50cca2f44060859f0aee048a08ec11d01ae2f9c32692b4823b04a406e811d026a2fb409b81398f622f8a09bd393161e194c4608bef0b4a3b1c8d341358f5e037208ec0c1023a2fd40949393161e2fbc392813527262c3c160859f0f560da406e84f10dae2a2a09ad10517a1047609a811d023d04d606e836f020e2faa08ec0dd0f661ea434781290582037484c8411118219545fa87b10c9e25fc7fd811d16ed04a65d284312a0d046612e93750251035e5fa80d7023104a68828ba08233196406e9393161e2fac12e8119174a2a2c9c98b0f0132285c50985ad01ba3ec43d9938a82330f2483881191431035e06b8122820f230432a810682472c5c5d240d78e762fd406e836f06d2037c30880d70d06047c16081230f5e2fbc5f18bed0e4a16948828ab709e21b5c3d589190181048e37485f3020d047e9c98b0e81af19fc06b4107a7262304374865304d21ec4071cfaf1cfd037e9b18be681af2fd406e80d707922ec206bc0df01c6135c5d28659020e01b63a493930132233c85489a32002285c5878beb01ae01b2083d39328662c3a082c369089e0fda071c0e301cf1ec406e40e38e760f1434340df81ba2fbc460864d1761037604c819081af097439587a9058210641b488d1119e445c45288b51fba4514ad883eb0706139415186ce813302644dc80d701ba037c3e080e300e22ea2071c45d0ff2169a06fc0dd01ae26e404c82c320d903764dc879d0815035e04c81d50f82035c07287c100e22fbc06bc9b90f6e1f042d38653230e02643e085a71372194c460867b078e037420c83690fbe035c038879f18b231c42d291be81bb1f042d3939301b7194c46080711645036612e893d116a2d4204cc7c10b4e194c3f787c10b4e194c460809917de4e4c59184d717821104a69861e8037006c7078d6703ee3afa06bcbe7032202a4060865311823cda015c7dd005502663e080708103167c3ee895f26ea24c43d9825d01020b2c04c40bf82fa19944c690ad136d02f6a19812911a102ce3d991c0814b2c34052942a813b23f468e8f6c81371124332916681334e4c57e409788861124556406380c615a476d85b11b8d01c63b286c7032220646488e0d20e6194c6279393082210c48c38b3f161e2e945f583690da2291c3dc83c080db24f4904406988824c3202fc05f15a1018e2b485af0b6a372a029d0b509a500ae1b6844b0b4a189c0c085a529bd0096423818700a6358a00dcd8f03be)) (q (ReplayFast.packedGroup 6 0x60eac683e2830320545f141758f6e2f8c3d68797013b1edc06e40638eb21ce41ad893500c63b92041c3672ac101563d690e8808b05a430681750b7a015407980fb0b7e14f407c8089036e0604016804517de304c041847308fe12147bd809d07562c120c0c05501f603e43e7878682f72fac59f82bf161d05d67fc805582d2183402a94148247048c071412197a2306440580d880ab05a409081b5034206e49c2805520321eb40bd802d0b361ecc119874302ea0bc4068939c82f705a402a87ad0f5e1ecc016938504221d0c757406da1260532033cc19176e038a02ac1b700ce05ec1ae816900a9019e0b49251270a06e40bd8181036a08141078213116e01b42848faf024e060c22c806683074b04376875726c9019e80c92c122321d5c2a381d500f2019c0c28ad919ce2da412e828904f63c1c7118e811afa184c0c141859a463e6c7c4943d1b4101b60b481b902f606d480c806d14f216540ba406d82d205ec0ba919d00da4f920c0c20504265414a0a417ba70a084c959802c82eb03ac306402983f200a20b8c0eb0b36240c3eb416b8b66030200ac0151fdd05965b88ac882a752c4231410992e60fec748405b82a6016c583842301bd016e20b805a802b00540844161802a2bc20afc0151611057600a8d5882ab00542ed4153802a23120a7c01516cd053600a8f66828b00546a04141802a2c2a09fc0151b7504f600a8c86827700548554137802a567209ac015181d04ce00a8c0a826300549774129802a31b2091c0152281047600a8b368237005463a4115802a2f2a083c01517e5041600a8c68820300545cb40ff802a2d82073c01518f9038e00a8c8a81bf00545e240dd802a317206dc0151759036600a8c1681af005461840cb802a2f3a05ec015087502ee00a8656816300545934099802a2f7a04acd090b29023e1a6808f03ba04c2047ccf703ae33ea031ce2f0769017e7e78b2d1f81016e00a8b27082a2fca01fc01516122ffa01cc98f0fc1002e09385c8800700548f087590e6e0b44ae8907f09fa000c3bf853d0f0a24d405d835d2b2a025408d80d3063e002c20683d90346094c08793012232274a005d1e1203a1a2429e8401085206ec0e084d7109225bc00a91e1203a30a4344853d0e6e1dfc4e98d7b0f9e134465f80c100c6377c147848717a9000e39b875905a2407404b91e10b224a8c001845908b643d43448c2900b6002c2008039039619cc01f4039880216449c288b7157a06dc00a85cb23c230a434489d309ae1f5c79980131ab203040478dde801700541688759081a00dc02f800b157a068497993850296172c4e987c122321f5c099801313664bbc7a98f771bf602c407889cf069d002e00a81d30eb2274c26b9119013229746a38dc30266049400982e525dd000e168875925461cdc83f84fd203a025c8f0840f22e2565416887591da239b4051909d20d60cf461487430efa052c0d2922f03564cdc35884d71b8200e4001800b1a0500e601c8beb16f60ba4786400b9dee3b7c6e78ea30542002a04cc7590b361d0c3c04097802a1ee43d989d2812b116c08d4085ab2a0252040c015191600543358c5c80f300544be406d8b36561a035c01513a500b61b08015805a00549c98b1d005a4e4c3d880db0b4d00b6016806b189e0302035c015005a01ac03680c118be1ec46bc80790f3a2db203cc0e718bd01b603680150f6e1eb432988c100f201c40c8809916a901e69228c5880db00b4060406b80d600b400a80c1189e0304329806d11822d72036c099032223043d88c5880d700b4060924500d900b6882802c80c31ecc2d3402d805a16ac00a85a700c20e043d8806a80db2044036406b80da16ac2d38c5f16a6204420f8c5918ae041c5dc88a318a9018600a806b00c22f8a035c5ab0b4e10dc84c8015070201ac3d8881118b101ae62f80618b5635c2016cae7002a1ec460440238d1e01e200ac0970b9a4e4c01680850b4e03043e080bd01ae005401180cb0eca315c84c910500c210444ed80d900d62c7c63088a3177501ae2e680850182169c3e080bd01ae0054011809701961d9462b8061220a276c06c87af0fb61974892808112622ef40358c6e81b34e4c01689e115f22d5c5ac8b69083a2cea065c0cb10222d72065c5cd005a44144ed8a6f272644944088933164636946384023805a31ac0118c7680c34e4c173401581ae02f404285a70b9a00b48829187200615bc21881bf0f66037400a81d50d0e118c09e4015810a169c2e680bd220a03749c9873b21221ebc3d99187200606fc016856f020e035c04b84d701b200541128221028a3f448db83db09fe43a200ac0850b4e400c06b85cd012e02f4083802d230e44142b781bf27261cec84884d701b2037406f87cf0dd61ebc0e381c513b61f04030817500aa0354065822b01c61a0c718831f2142151c4dd9509195e15fc00a8ee1095e33e467780ff018e0cfc42783c3106d03fe6b985d31add0056243823910fa212c0638d911a6e33746c980151b29038e042802d230e44142b79003037e135c2d380d70b9a025c05e810727261cec84880d901ba037c37581c50f9e05d402a80cb0456071c07f85930ec612942ac855d0e3a0cac0718489090a0402071c0610b0a121c74189f51b05037e9c980e30fad037639d93930fa24e8c73f40d98f6600b48899393028a) (q (ReplayFast.packedGroup 6 0x1f441f14019802a135c72c925304da00ec01383e3003201ec0b782d927fa23e200cc4d7219e1ec43e080bd00f2396410585471f7603242348103017636dc2d585c70f5e0a642588fff00321a5c15589011436092401f806f1daa3e447ce86d3003901be27585fd125224844a1884b0dc201bc14d80c71b0100fe7958f8b14823e6201dc20d02e61f34613827b11f1009e00a84d71cb20b7c0354015841a082c0ea803b01de0b7c55e80151092055c03587b715de2d3c0138d5504da1f1407e803f1a8d009e0ea8abd00d61ed4424815704524db44e38447109203f408b8d4728d611fc01f91c90152026200ac1d503fa156c0ea820d00762af416f80ef0142104401b8463065e033c1368027042a029c105929728fa00540e840a18ab615840ea820d00762af416f80ef06de082c050810919fa01ac1c383890f6e053ca3e901f053e0b2c577815104320c0c04785ab032207e43e282e11baa3a847f58f0e8143156c0ea820d00760b7c07780a102ae0c94136846305ba1edc10a8aef01c203f60d991bb0b4d03860ea80a7814e0acc13b803103ae169a053d4db072a03f40cf81ad257100ee1d581d5157a0f8c3d6803b1092467c6a387d104da04da01dc3ab03aa0f8c3d6846305a22af410e820b07760a7c2b0855b066207f4165823f0f5e0a3498f87b10fa600ec8cf80a7136607e201dc1d519fa0c0c047863123320a940a880ab0822062c24d81350c6616ac070803b03f206bc17086b91e322e5478841358a4e04d40fc81fb224207ba0abc401006d054605d81330a4d030e0ad815102ae38740af8dce816b02d40618db103ee39aa0fec2231c5d07a601481e903fa34fa0f5ce3d1d1607ac6c642e784aa0a1463b419d833a2cfa021c0e316c62ca40218c7685cb4bc4a8285df031109060cb864b1626422c12042e3842e2824042406d8822191c03641db8e5a570206dc36703b500b606d802c85bf2704016417182e200b20a9c153005905d60ba802c80c7018c0164085810a00b2001c00300590b76897802c814b029401642d992e200b201bc03700590396072802c804f009c01642d7931600b2075c0eb00590436086802c80fb01f4016407380e600b200cc0190059090e121802c85a71e0c016417982f200b2167cadd00590b2e29f802c85873b9401642bfa10200b215ed5b300590aee6bd802c857324d401642b79d5200b215aca8900590ac6730802c855f255401642ad984a00b2155ca0b00590aa69ab802c854f2b1c01642a18af200b214fcb0d00590a7652a802c8533146401642979d2a00b214ad08300590a367a7802c85171d0c01641e583ca00b2144d3c700590a1e455802c850b26fc0164283a96200b2140caf7005909ee5c5802c84f3166c0164273aba200b2138d469005909b69a9802c84d347ec01642678be600b2132d5870059098e97b802c84c32d0c016425fa0fe00b212ccc2b005909468c8802c849b564c016424ba03a00b2122d331005909068d0802c847f4fe4016423da5f600b211dc8cb005908e68a1802c846f44640164233a25600b2118d06b005908be374802c845b1b9c016422b86be00b2114c77d005908963bc802c84471ddc01642218ee600b210fc759005908763ab802c84371d5401642198e7200b210bc73700590856399802c84231bb4016420f86b600b2106c58f0059082e2c6802c84130d7401642078f0a00b2102c77f005908063c3802c83f72e045c68639020107ce082810101ba07cc07f41f98162043c58741f58f6205220f9cefd023505860ea8f411c6637240fc9400805b058401641998cc2185a032c44100c902660cc809883c311340f041ef8cf203fa014c1fb005103de21480f6808f011c08341ed93861fca0f2c7371e9900b60168c8483c7065c0c441e1917a22fc466899d04e6413a0efc6470c5e049c97884330b9247d433a41dd815e22a20edc44d0a0100b63fd802c83b31144385887b10ee1c14a6b40598cd61c2c43d88770e0601620ebce6f033d07363d687b7258101268e980491875012e116804a8393351ca6483770121057e1db8672807f00fc0af924e838f07340e3844909ad071e0e481c709ae111416d41cd83921eb4aca81d3101607320e9c0df0886038a0e7c0bd039d07365e3843f05b5072603581c7829e1ee43d68191030e205421f80de838719447f741bb833a03fa011c5a5004506d66ff89c2835f039c5ad804318dd062e63985c6822b1c543888d7e813f3ce46ed8e391e823c8404f83772491029e32c80a70155036e07d81ae8197036c0c580cb101e045206dc0db1b3e2eba0d7c0f901da2a220d4c59d1979040e0d0810283070b040c140b5816a396a0d1c17b020d066e7358fad03c23bd20c4c6470901043e087880b1651043e3d68796815f066c90a81a30336062421184111016043c0578b288347066c210819d90162d8a057c35b015d066e0a781899016062420b8bc6831720544058bcc8313105c4f64143832e02ea05bc14301a5003e799800f016d06160c28e7b1aea07cc77a41859b6a3a9a02ec68f00b9060e22684cd209d04de09b8e25020d05d6214810e829f23743dc87ad0322061c0a7845b030605d426b812f20d606143dc87ad0f6e486c83e8197036656343428a1f078238fc72284450289060e3dc87ad0305061e5a38100830b1ee43db906920f9) (ReplayFast.packedGroup 6 0x41a40f840158026053c343801b002a1ecc01285c6802b006c0098015029e1a1c00c87b30042009633981030095008695785c523ba05d410e871b00e6038200fc2d523b9006e00a814f0d0e006400d80cd04560a8200dc453002a053c3438019043a004c0ba82af0f5e05c401081250b8d00560a7801909ae004c343801f003608a43eb87b326260054008401b803e02ac34385ab09ae004c3e08025003621244e380150802040ca6481c908f23d6c048401b803208743d9814702920b4419d87af0116006a012c0190561007e05586870032082c06c8013011a043414f817504461f5c3d99313002a01a409b811e8027006402a821d004a1eb4aca84d7007e1814059868701560964009818f032600b404c828b009a043400f8fb5229e08fc0348115028a1bec886819a809b006406680ea805b0064016403fab2a37d4aca802500aa006401f93c309ae1eb434380ab04b2050c099819a807f5654012803f2446470201fc7ad00990096aca8024805b4bd447f9403054100960388055003200fc105820d005a135c046806f004a1824099816d02ce149c2008d0c804b01bc02a8019007e1eb4055820b041a00b42a387c1011a181405b80b304f2055c012801507b60cc40a28f31015a017a037c055003200fc3d680ab0416083401684d7043a1f0404680bb0b5618142de804f0b7602cc13c81571bce0a4c3d78015000e246c03783db123e02dc19880250186100404f83550196139426c8fc281973e247b78cf31be1030e0038cfd06060d5426f84e51f6502de05984d7026a212201fc01900aa087404682af00e21eb412c80d9015602dc06188c7017618143d9803f0279030e10e92970a060ad205bc21d0f5e0082016c02d00e3053c343402d80320154016938480ab0064aca80b70c0a04ac0469595016e006407a8055019601c405984d702ea212419280c30146080414486c9045a347c1ed8155011a0064141814502f501c600c8135064a385c038413588020064059860509ae04d40ba81371a8d055e00c828a827b0a2c1004135803204aa065c019016e03d4aca80b30c0a135c0658011025723fc97a807081975654059801901ea1eb40098055011a0b441018e1722c2030c8f38201051201a406586c9028a068a05bd59509ae04ac3d6868d1ff237d409093c302ce02dc0f8412bab2a04ac22991c082570064aca8df502ea3fe407a808d0256063c2009503026a02ec6864135ab2a006407a8df51ff204ac2028019042e087c14187cf040a3b3c07780028257135c0a88849042e0cd419881ec8243012c8af8098804704a46358c771732317c594802316c5047e5fa810717c62cfc4e58be6811b565400c808c822f0df43c78384821707745e340a58f72029206cc0d902421eb43cb8bd0821306c4424408d841e10b412292a72a160b3403d808d14360b5a07ec2070402085498040ef842e147c38e40cf819e11442248b7a819f047c5fa4027804e4f0a065c13d0505031e5c88dee818b085425b40a790162e62052c7ad030e0642049c7b9020100fe14582428057197c0be85a506da00ac097844b240a22f448b83a48053083c17f401b80620eca008c029007d0036205867b001a200c32187b50f6e1eb43dc821b0022006c0a38647257218ac31485c50b861c4c38d810b04e212d4a1281270356094c19880c48037004432392428023135c00688030c861ed43db87ad0f72467491992bf13ce18340b68647257218ac31485c90b2a457c156942529920e4c1e0400d80361edc3d6821b0c8e049c97885c9039a4afc00891e3072610cc0ef800d032a09bc127824b096d006e3db87ad0c8e029400d919d24ce031c053401b803619ec26b87b70f72191c4f887ad00da0f8c1e0812a8037029433d84d70f6e1ee432389f107fa1eb406580cf012606ac2e292bf1cd2526400d409389ae501404986f0819f467493381a5014d032e323862b03563412052c231042a053c33d87b70f72191c4f887ad058602f406280a501260ada062c4d70c8e01b41f183c1018a07ac063c1a123e9031626b89f107c60f04546401b8782006a054c1cb0d6a5492053d2f92809024e38981b50185004e00984d680f3202c06e40258ac2028a009c04b00260092010cfff0ae60a1c9f1401381da135c8ae809325ea029c0df81b9037a4034035951700421f5c1c88013061a01e2053d15d00d6135c04992f501da45740538aaf0f821ec423e8247022605a472e8ded1f4a0c5475e40a780d61ec40544093a806457426b811322ba01ac053915d01da1f043d88247201a052c054809302d23eac7d38ded037e0c54300409389ae545c01080930299029e07680a702d2091a053d15d09ae031406380a7037e06f4a8b80210196033c67a40e1aa2a0af2067ce5705720d4c03c8e3524be0e42065cab907de1ecc06540a7a2ba135c05381131cb9029e8ae806b0f62029a063d15d09ae044c70140c5a2ba04f2061d14f052d02a632c80ab171219a2053c65901563f9433440a1a47226b41d49236805307a40148d4903ce384a012c0c50049026626b80ab0d0e00fe01f8766811b086408682b880f7053c03540718f9e0802037c0c312ce3b2201fca291ea9009e3df8a76802b005400cc0710f5a04f200ac01509ae39641068019011a01aa00cc01509ae116400c401d833a03fa00cc019004e)))) (q (q (ReplayFast.packedGroup 6 0x2f1c3d78c7f0d220b6c00582c1015e448caa488d10f422b6410a8237050a08bc24d82550475001600580e317ea043c0608c6b18be1694aca8bc7000a08f463b868f0f42552416d4005801631ac62f80e3015e03640a091d3000a1e3c0e383f48007002c0c88a3701561a1c007808d002600440018a9901c631ac54a8bf518be043c057800916c61e948e980d9003e030411e87b30045007e00580e30e5e00846194009815e135c0c8842901ee00dc03b8f931caa3e5c47f816101d2139c0968345218a1cbc8644003946e06440048e87032228dc004800f011a135c001813703fe202c0058191146e003c04680c103f204dc008944d00261a1c0558b3f023e0364328823d17d609f412e8f09036e1712001c00b0012003c00880130d0e10a407b8037048e2a3c47f80ed0542202c0018633028a085c95882068013002c00780110d0e02ac26b810501ba041c2d28449004a007c21480f7006e091c54788ff01da0a8406b922b0c66002200fc0250182135c07f801f0055009606e8235004a1ecc07f810701ba513426b810107c248e409783bd1c8d009626b8d1908520f5c8cc810102ee0162007c4d7004a00b408280dd01be2de4007402d804a00b426b40258016009406080ab09ae038c6358bf518be2f1c057806501b208f463b868f0f42296c3d980a6804b002c26b802501c631ac0858bf4804b135c012802d9d0e202c5f18ba50f662de45bd4025801602ac26b810501ba037c0128b7901ce1ef4080402b8f5e039a012c0df02fa041c224859f0e9a2b8c7d880d922da06644cd805b01ae417c12886330c35007e083859f0d221d3403f809b02020b8c06c401b8f5e005e7d880e6802b2e94006c80b01bd002e38780a500320034005801b0209002e00584d7003e00ac00a814f19ad005600584d7003e00ac00b400b8f8200640ea80e5102a007c00c800d020a169420581070f72053c3da810101be039c3488e5901ae1d3c00a80b12a9217d43cf879b01b203fc005811a802b006423087b50f721f0410c8261002a10cc4e84015820e03fc0498019001a04143e0807b01be1e7c00f85a5087e0d8c45e911f04fe005200fc09d0f6e060200dc81517cd005e0a780de802b1184130400b8ca212cc005400f8f660402003c05b16f62f8c5d28b0f17aa060c5fa400591a642a4416899521a21e342d281db01b9000ea2684d7011a03d43d680ab000a000c003900d01e603b4050800f037e069c97091e90029003e00c8f531a6236c400780b5034a0a047cd83e1166a0e9c798400381f2000a002c0fb0009001e07a87ad09ae001c12380d501da005c5c881b90206003a00bc0ab289a006473b80171f9a37ec7bb8f531f8e36c401e81590546139c7084007803203d43d680ab289a052c07b816302d2001c00b8fcd1bf63ddc7a98fc7007a0a8c07484e706a9005e04681bf034e06f4970801584ea26cc58740098266085c27c822f0539000e002801300221eb4055824702d2403404682d100321f5c1128003037e3112001c019043e0abc2e2800301b23e7c25d88c68007006413984b90005001600c80130022403400282290fad00160098011201a1f5c26b80110032004c806824702c61eb405580a3011a26ac9c180150012005c0b480f7045e088498092ed17b61714098801b136607940028f4900a1006e00c83ff0a56000a00bc0f1034a003a004c08d0026004400c87ad015626ac1239383002a028c0b4816301ee052c80684d700121b24116822f02aa17140ae817a80131f0404685c502ba02d40048e6b1bf6003c675840110be3e6a00ac0190a3e097a008c0130032005401287ad005e00840428025007e00445c88019002a004c3d6802f004202ac06084d7011a033c834814900364c4c0a391e92332005c019803107fe054c0458275205e0a1425c801f006a05740168022803f00643d68c510c66007c6e2828f170a06ea01fc019002a009400987ad005e008410b89c3021a087c103403589ae032477a8035030a031c29c403589ae00642008fad010a033a017c0ab0182135c04680d9017604cc06484110852047c0dd87ab005e10047d6844918d60124071402f826602ec26b8151030a2e44a9a40258f5a1a1a010c2171411007e07782210fad00463d6801509ae004c4248b4f02060244008816b02c9004600c87ad09ae212400980110802032400a80bb0206351c046852302a6483c09b401589ae004c0468019002a03d43d689d9003e008401292af0b8a00fc0179297021100be00c801501ea023400987ad13b2007c0108025255e00fc26b802f1092064c24a801904be085426b884908024abc0208043006a12da021c01904be08544248401011a498c09b403f8f6607d40199153018a097a017c019003e0234009801501ea1eb44ec87b3043e0c9401080a305a6009495784b7005e00d40698089010e09dc01f8401202626cc23c8b0e807f006400f808d0026005407a87ad13b21ecc10f83250042028c1698025255e171431980d9093647a40e1841109ae010c08f802d901607ca012c0190f5a1ecc10f84d7024e19cc08185c110920c949348303011e07e417080a3040e03f410b8f1501b100863d680130b8e170c08181c52331007e00c8015002603d43d687af09ae1ecc00d801100960484168916101120afc1488103003e171200dc4d71a9e) (ReplayFast.packedGroup 6 0xcabb8463001a00040c492f10c0a0a2c00481a50fa62b52004c1270231001e0058001077a0d9c009801907d60b9c9304005801a004c3d9800b000e0004aca8867000a001e00595950026000407181d301ba025c08080070746035c3d7800e800f0064aca80df0012001c0608001133a266c02e88cd0236448c13180b0801f002c04b80dd0202039c348800f2016038c00c959501be0344008805b016201d4867813a8023087c014400f800e03042ce80192b2a037c004801300020a1408d87a72a9202c410c820f059210cc18740098016001c060959500260004006800f01c6037c0e980ff01ba275464180d713361ebc8678008800b0004405800b000e03040098001003200145cc8c5f031a199c8cd8066801f002c3ec800d003256540a680070182004c3d7800f003e00145b18c5f18fe06341b4919b0f2600e406c400f801656544338000801b1ec4009400780261ec400c959500220534009800f047a025c00e8021087a0004002800d1016041408080ff023a046c06e80070d1e1ea42d2920105d63fea008c0190026003c3288097003a0084aca8001024e093451a805b000a0034008880b0049004600580190cb20aa4874400f8026025c00e802100320044007863301b2004c04b801d004210f4000880b020a1ec406e80070b4a434441689a1003500463d88004801f002c06c8013012e0074010843d2b2a000400a802302220494093814d004e2dcc00780e31732050432d400f8026006400f81050202004445889970bae003c06b401180020ef400980190106045c3d482550021009e00581ba8047005404b80130032083c10c821f0b8a0ae413682330c0a266413c40158026025c00e802100325654000805b004628d400280151016001c012c101016201d401540238046025c00980192b2a00040928127017a009410893510ac61daa012d595024e02f40118013012e00040128603008a1dac00c8d09040200ec2ca4025ab2a049c05e805b00261ec400580130f5e025c00e80210032000400282570192014c109890100f1008e00c8013012e0824115804f0046049458280570fad008e0098019041208ac02785c480430064aca821f0c8e3cbc0c680bf0f5e18ac38d85070a0a089c1098021004a0b5c011900b050900960549525024e073a011c5050e26191c00c84b70b920a5c0938621039d008610f820f05fe402c1428179254e12dc0e085c8803f202c000401d8016025c00c95950026000400e81270f621ebc00f92f10b8a48d4002863301b2202c06e800703a6041407385a51a85007e3d7821f0c0a1f4c3e7828b15aa099410082a727c9007600987b10016000400c9595029a071c00e80970026007c3238f2f277602fc3d792b509aa13b438d8659004231fc5cc8c5f18660ef425f8f7d1ec202f404a82b88043000400c821f1016037406b810101ce3be42aa899e803f002c00080192b2a05340e3801d012e004c002880b001a001c08081e1223e09fc3d78261002f039c03a80b0800f002c06e8659027644b40914001801601ac09c800b020e005c06c8001000e2f9c5fa865d21be20b44d08a90802f002c00080190f82000c00b80d1000e2fd410f84f70416099c15d86c9097a2fb200bc00b003200043e080032b2a2e940038be7020e1f645fa8d8b17aa1d4427985d71336417c3d88be30b4a1a7c99287eb0fce1f8c1f983e4800f002c0038ba50a8200645fa844f003d001e005843d00022f9c5fa810700320234aca922f026e135c5018b3f0226033c0bb82e3120e0362000c00b17ea001c26b8001089e044c0cb8ba48003002c00380170032087c01085a701820004655824105a2011c10a822f2a7609c2000c00b002e2cfc5d2814d0042030400384d7020e1e945fa801900462dec23182c3161e02f416091c7214a00048548633027e3fec4d184fb0b3a47643148be30ce22f52011c0610043025c005800717ea041c01081e3100e28da010c00b16f6005c0368647000e135c00c817f08c606443d882c313e22f8c05e930e800f002c00b8b3f0c222fd45098a17020e006410f81d5031a5654072919b174a03640108b7b0a82008c06086472776335405f80070f5e1c4c8b582b880471cb43d2863b1362036c13585a30b420b1c16294d0804300640ea801f8f66039200bc00b003255dc00b81d501ca1f9400c801703aa03943d9800b002e00640ea80e50f6255dc5d28b7b06da007c060864727764bc400387cf04d9007e00b818d0032075407287b117c6466c06c9577174a041c3d181a90822016c13490cf01720ae200bc0170b4e1ec400b85a70f66002c00b80c117c616745fa84d704b6041c3d185a72aee2e945bd836d23b62a2a00bc00b2aee2e945fa84d7089e0dbc00c85ab0c8e0b94978812702ee009c0098605146a1ecc1458be316f6118c097836d03b236e481d8e348027002c0354011850a046a007c21d047209e403e40098276005a002c00b000a56545e34005801631ac07180050c6e317c5fa866705b500160058c6b18be16940718bf5015e04a40608005011a2f1c3d98b9906da10fc0048141134a002c07187a50f422d8c8f58c768013002c1b68c5f0b4a038c11e82cf18ee30cc34787a10f5e25d463f89512136087c10786c904c900160058c6b18be16940718bf5021e001432c90eb055203640a084f12b2a)) (q (ReplayFast.packedGroup 2 0x46000880b001f002c004800d000a135c06780130002038c04080dd020203fc90e88bf133a006a004c00b0012030400987c1003200140019577001a135c00080630f5e016c007810f014e002c00284d70002202c5e38c5f18fe471c1b68c66801f002c07180810202005c06f40098016001400987c10032) (q (ReplayFast.packedGroup 1 0x2c000800f015e002400680130f820064002800309ae087c0088b6318be1e9490e88bd1166001c930810f04aa32ac10782c902f2118c19e829524d1) (ReplayFast.packedGroup 0 0x130f66002c000800f014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32443 : (runProg 6 (evenMask 217) (s32443,get4 s32443 0) p32443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h96 h100 h112 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32443 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3237 u59 59),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z732,Z4416,Z732,Z732⟩,⟨Z1476,(R Z5652 u96 96),Z1476,Z1476⟩,⟨(R Z2268 u48 48),Z7178,(R Z2268 u48 48),(R Z2268 u48 48)⟩⟩,⟨⟨(R u68 Z164 68),Z3471,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z938 u23 23),(R (R Z4657 u48 48) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u64 Z1622 64),(R (R Z5847 u48 48) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2447,Z7310,Z2447,Z2447⟩⟩,⟨⟨Z387,Z3684,Z387,Z387⟩,⟨Z1116,(R (R Z5095 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u117 Z1911 117),Z6787,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2726 53),Z7514,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3860,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1311,(R (R Z5447 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2033,Z6961,Z2033,Z2033⟩,⟨(R Z2907 u128 128),Z7736,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z748,(R Z4455 u96 96),Z748,Z748⟩,⟨Z1513,(R (R Z5710 u48 48) u112 112),Z1513,Z1513⟩,⟨Z2321,Z7204,Z2321,Z2321⟩⟩,⟨⟨(R u65 Z212 65),Z3527,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z986 4),Z4707,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1726,Z6061,Z1726,Z1726⟩,⟨Z2582,Z7406,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z473 78),Z3725,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u87 Z1161 87),(R (R Z5172 u48 48) u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1954,Z6839,Z1954,Z1954⟩,⟨(R u53 Z2754 53),Z7575,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3885,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1358,(R Z5509 u96 96),Z1358,Z1358⟩,⟨(R u57 Z2091 57),Z6998,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2951 57),Z7773,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3373,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z784 u14 14) u48 48),Z4534,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1556,(R (R Z5769 u48 48) u112 112),Z1556,Z1556⟩,⟨(R (R Z2374 u14 14) u48 48),Z7242,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨Z281,Z3579,Z281,Z281⟩,⟨(R u53 Z1032 53),Z4973,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z6517,Z1787,Z1787⟩,⟨(R u123 Z2647 123),Z7436,(R u123 Z2647 123),(R u123 Z2647 123)⟩⟩,⟨⟨Z540,Z3753,Z540,Z540⟩,⟨(R u87 Z1181 87),(R Z5346 u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1974,Z6903,Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z7649,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z695 78),Z4154,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1398,(R (R Z5568 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2180,Z7070,Z2180,Z2180⟩,⟨Z3052,Z7827,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3420,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z887,(R (R Z4594 u48 48) u112 112),Z887,Z887⟩,⟨(R u87 Z1599 87),(R (R Z5817 u48 48) u112 112),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2415,Z7275,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z346 4),Z3633,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1088,(R (R Z5022 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u4 Z1831 4),Z6727,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,Z7468,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z574 68),Z3799,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1221,(R (R Z5401 u48 48) u112 112),Z1221,Z1221⟩,⟨Z2010,Z6928,Z2010,Z2010⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7698,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z711,(R (R Z4287 u48 48) u112 112),Z711,Z711⟩,⟨(R Z1441 u96 96),(R Z5616 u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2222,Z7123,Z2222,Z2222⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3266 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z736,(R Z4426 u96 96),Z736,Z736⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5673 u48 48) u112 112),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7185,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3488,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z944 87),(R (R Z4661 u48 48) u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u64 Z1626 64),(R (R Z5851 u48 48) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2451 u112 112),Z7341,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3691,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1121,Z5112,Z1121,Z1121⟩,⟨Z1919,Z6804,Z1919,Z1919⟩,⟨(R u53 Z2732 53),Z7528,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z626 78),Z3873,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1326,(R (R Z5466 u48 48) u112 112),Z1326,Z1326⟩,⟨(R Z2055 u48 48),Z6977,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z2911 u128 128),Z7745,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z752,Z4482,Z752,Z752⟩,⟨(R u78 Z1532 78),(R (R Z5725 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7213,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨Z238,Z3546,Z238,Z238⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1736,Z6213,Z1736,Z1736⟩,⟨Z2602,Z7418,Z2602,Z2602⟩⟩,⟨⟨Z490,Z3730,Z490,Z490⟩,⟨(R u87 Z1165 87),(R (R Z5177 u48 48) u112 112),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1961,Z6860,Z1961,Z1961⟩,⟨(R u53 Z2759 53),Z7588,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z683 78),Z4064,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1373,(R Z5517 u96 96),Z1373,Z1373⟩,⟨(R u57 Z2102 57),Z7010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2955 57),Z7785,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3380,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z811,Z4546,Z811,Z811⟩,⟨Z1563,(R (R Z5773 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2382,Z7246,Z2382,Z2382⟩⟩,⟨⟨(R Z307 u23 23),Z3586,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4984 u48 48) u96 96) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1791,Z6541,Z1791,Z1791⟩,⟨Z2666,Z7441,Z2666,Z2666⟩⟩,⟨⟨Z545,Z3778,Z545,Z545⟩,⟨Z1197,(R (R Z5366 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1982,Z6908,Z1982,Z1982⟩,⟨(R u53 Z2808 53),Z7663,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4164 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1410,Z5583,Z1410,Z1410⟩,⟨(R (R Z2187 u105 105) u122 122),Z7076,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨(R u64 Z3071 64),Z7838,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3427,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z894,Z4606,Z894,Z894⟩,⟨(R u64 Z1610 64),(R (R Z5821 u48 48) u112 112),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2419,Z7284,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z353 4),Z3641,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1098,(R (R Z5037 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u4 Z1837 4),Z6740,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2703,Z7474,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z583 68),Z3805,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u57 Z1242 57),Z5407,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,Z6936,Z2016,Z2016⟩,⟨Z2866,Z7706,Z2866,Z2866⟩⟩,⟨⟨Z715,(R Z4318 u96 96),Z715,Z715⟩,⟨(R Z1445 u96 96),(R Z5630 u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2233,Z7132,Z2233,Z2233⟩,(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3273 64),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z740,(R Z4440 u96 96),Z740,Z740⟩,⟨Z1500,(R (R Z5688 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2295,Z7192,Z2295,Z2295⟩⟩,⟨⟨(R u1 Z176 1),Z3495,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z967,(R (R Z4666 u48 48) u112 112),Z967,Z967⟩,⟨Z1680,Z5860,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7359,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,⟨Z1125,(R Z5122 u96 96),Z1125,Z1125⟩,⟨Z1937,Z6825,Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z7549,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3877,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z5489 u48 48) u112 112),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2072,Z6984,Z2072,Z2072⟩,⟨(R u57 Z2926 57),Z7752,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z756,Z4510,Z756,Z756⟩,⟨(R u78 Z1536 78),(R (R Z5736 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7227,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨Z251,Z3563,Z251,Z251⟩,⟨(R u68 Z1008 68),(R (R Z4945 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1746,Z6309,Z1746,Z1746⟩,⟨(R Z2609 u113 113),Z7425,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨Z514,Z3737,Z514,Z514⟩,⟨(R u87 Z1172 87),Z5192,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1965,Z6878,Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z7627,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z687 78),Z4088,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u123 Z1377 123),(R (R Z5525 u48 48) u112 112),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2149,Z7031,Z2149,Z2149⟩,⟨(R u123 (R u121 Z3028 121) 123),Z7797,(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3386,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z849 65),Z4558,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1572,(R (R Z5789 u48 48) u112 112),Z1572,Z1572⟩,⟨(R u78 Z2392 78),Z7252,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u87 Z327 87),Z3594,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4995 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1814 u100 100),Z6557,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2677,Z7449,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z554 4),Z3786,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1204 u23 23),Z5381,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z1995,Z6913,Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z7679,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z703 78),Z4188,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1420,(R (R (R Z5591 u48 48) u96 96) u112 112),Z1420,Z1420⟩,⟨Z2196,Z7080,Z2196,Z2196⟩,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3443,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z903,Z4618,Z903,Z903⟩,⟨Z1614,(R (R Z5839 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2438,Z7296,Z2438,Z2438⟩⟩,⟨⟨(R u68 Z367 68),Z3647,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1103,(R (R Z5041 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u53 Z1879 53),Z6750,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2715 u100 100),Z7479,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u68 Z590 68),Z3830,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1291,Z5417,Z1291,Z1291⟩,⟨Z2023,Z6940,Z2023,Z2023⟩,⟨(R u64 Z2879 64),Z7719,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z719,Z4364,Z719,Z719⟩,⟨Z1452,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1452,Z1452⟩,⟨Z2244,Z7149,Z2244,Z2244⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3282 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z744,(R (R (R Z4444 u48 48) u96 96) u112 112),Z744,Z744⟩,⟨Z1505,(R (R Z5692 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2316,Z7197,Z2316,Z2316⟩⟩,⟨⟨(R u65 Z202 65),Z3501,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z978 4),(R (R Z4671 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5871,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2572,Z7392,Z2572,Z2572⟩⟩,⟨⟨(R Z462 u14 14),Z3719,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1156 87),Z5147,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1948,Z6833,Z1948,Z1948⟩,⟨(R u117 Z2745 117),Z7558,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z638,Z3881,Z638,Z638⟩,⟨Z1341,(R (R Z5493 u48 48) u112 112),Z1341,Z1341⟩,⟨(R (R Z2081 u100 100) u112 112),Z6989,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u57 Z2947 57),Z7761,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z35,Z3355,Z35,Z35⟩,⟨(R (R Z780 u14 14) u48 48),Z4524,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u78 Z1546 78),(R (R Z5754 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2356,Z7235,Z2356,Z2356⟩⟩,⟨⟨(R u78 Z268 78),Z3569,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1015 68),(R (R Z4959 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1762 u100 100),Z6453,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2623,Z7431,Z2623,Z2623⟩⟩,⟨⟨Z523,Z3745,Z523,Z523⟩,⟨(R u87 Z1177 87),(R Z5327 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1970,Z6898,Z1970,Z1970⟩,⟨(R u117 Z2783 117),Z7640,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z691 78),Z4120,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u123 Z1387 123),(R (R Z5552 u48 48) u112 112),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2161,Z7044,Z2161,Z2161⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7806,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3413,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z875,(R (R Z4564 u48 48) u112 112),Z875,Z875⟩,⟨(R u87 Z1593 87),(R (R Z5798 u48 48) u112 112),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2401,Z7260,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z339 4),Z3619,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1076,(R (R Z5005 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z6673,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2683,Z7458,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z561 4),Z3793,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u87 Z1211 87),(R (R Z5397 u48 48) u112 112),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2005,Z6920,Z2005,Z2005⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7689,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z707,Z4274,Z707,Z707⟩,⟨Z1429,(R Z5607 u96 96),Z1429,Z1429⟩,⟨(R Z2212 u59 59),Z7112,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3465,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z914,(R (R Z4650 u48 48) u112 112),Z914,Z914⟩,⟨Z1618,(R (R Z5843 u48 48) u112 112),Z1618,Z1618⟩,⟨Z2442,Z7301,Z2442,Z2442⟩⟩,⟨⟨(R u68 Z377 68),Z3674,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1110,(R (R Z5081 u48 48) u112 112),Z1110,Z1110⟩,⟨(R u117 Z1903 117),Z6764,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z7509,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,⟨Z1302,(R Z5434 u96 96),Z1302,Z1302⟩,⟨Z2027,Z6944,Z2027,Z2027⟩,⟨Z2898,Z7728,Z2898,Z2898⟩⟩,⟨⟨Z723,Z4386,Z723,Z723⟩,⟨Z1471,(R Z5643 u96 96),Z1471,Z1471⟩,⟨(R Z2264 u48 48),Z7161,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u123 Z3256 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z733,Z4420,Z733,Z733⟩,⟨Z1481,Z5662,Z1481,Z1481⟩,⟨Z2271,Z7179,Z2271,Z2271⟩⟩,⟨⟨(R u68 Z165 68),Z3472,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z940 u23 23),(R (R Z4658 u48 48) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1623,(R (R Z5848 u48 48) u112 112),Z1623,Z1623⟩,⟨(R Z2448 u112 112),Z7332,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3686,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1117,Z5101,Z1117,Z1117⟩,⟨(R u117 Z1913 117),Z6790,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2728 53),Z7518,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3861,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1313,Z5453,Z1313,Z1313⟩,⟨Z2036,Z6971,Z2036,Z2036⟩,⟨Z2908,Z7737,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3321,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z749,(R Z4462 u96 96),Z749,Z749⟩,⟨Z1515,Z5717,Z1515,Z1515⟩,⟨Z2325,Z7205,Z2325,Z2325⟩⟩,⟨⟨(R u65 Z213 65),Z3530,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z987 4),Z4719,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1729,Z6125,Z1729,Z1729⟩,⟨Z2585,Z7408,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z478 78),Z3726,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u87 Z1162 87),(R (R Z5174 u48 48) u112 112),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1955,Z6845,Z1955,Z1955⟩,⟨(R u53 Z2756 53),Z7576,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3886,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1363 u59 59),(R Z5511 u96 96),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u57 Z2093 57),Z7005,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2952 57),Z7778,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3375,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u78 Z785 78),Z4538,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1557,(R (R Z5770 u48 48) u112 112),Z1557,Z1557⟩,⟨Z2379,Z7243,Z2379,Z2379⟩⟩,⟨⟨(R Z302 u23 23),Z3581,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u53 Z1033 53),Z4976,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1788,Z6519,Z1788,Z1788⟩,⟨(R u123 Z2648 123),Z7437,(R u123 Z2648 123),(R u123 Z2648 123)⟩⟩,⟨⟨Z541,Z3756,Z541,Z541⟩,⟨Z1182,(R Z5348 u96 96),Z1182,Z1182⟩,⟨Z1975,Z6905,Z1975,Z1975⟩,⟨(R u117 Z2788 117),Z7657,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4161 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1399,(R (R Z5569 u48 48) u112 112),Z1399,Z1399⟩,⟨(R (R Z2183 u105 105) u122 122),Z7071,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3068,Z7830,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3422,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z888,(R (R Z4596 u48 48) u112 112),Z888,Z888⟩,⟨(R Z1602 u96 96),(R (R Z5818 u48 48) u112 112),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2416,Z7279,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z347 4),Z3635,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1090,Z5028,Z1090,Z1090⟩,⟨(R u4 Z1833 4),Z6728,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2693,Z7469,Z2693,Z2693⟩⟩,⟨⟨(R u68 Z577 68),Z3800,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1224,(R (R Z5402 u48 48) u112 112),Z1224,Z1224⟩,⟨Z2011,Z6929,Z2011,Z2011⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7700,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z712,(R (R Z4288 u48 48) u112 112),Z712,Z712⟩,⟨(R Z1442 u96 96),(R (R (R Z5618 u48 48) u96 96) u112 112),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u123 Z2223 123),Z7124,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3268 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z737,(R Z4430 u96 96),Z737,Z737⟩,⟨(R Z1497 u125 125),(R (R Z5680 u48 48) u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2292 u100 100),Z7186,(R Z2292 u100 100),(R Z2292 u100 100)⟩⟩,⟨⟨(R u68 Z171 68),Z3489,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z954 87),(R (R Z4662 u48 48) u112 112),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1627,(R (R Z5852 u48 48) u112 112),Z1627,Z1627⟩,⟨(R Z2452 u112 112),Z7343,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u65 Z418 65),Z3692,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1122,Z5114,Z1122,Z1122⟩,⟨Z1924,Z6819,Z1924,Z1924⟩,⟨(R u53 Z2734 53),Z7531,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u78 Z628 78),Z3874,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1328,(R (R Z5474 u48 48) u112 112),Z1328,Z1328⟩,⟨(R Z2056 u48 48),Z6979,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2916 57),Z7749,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z753,(R (R Z4486 u48 48) u112 112),Z753,Z753⟩,⟨Z1533,Z5731,Z1533,Z1533⟩,⟨(R (R Z2344 u105 105) u125 125),Z7217,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨Z244,Z3547,Z244,Z244⟩,⟨(R u68 Z1002 68),(R (R Z4914 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1737,Z6249,Z1737,Z1737⟩,⟨Z2605,Z7420,Z2605,Z2605⟩⟩,⟨⟨Z493,Z3732,Z493,Z493⟩,⟨(R u87 Z1166 87),Z5189,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1962,Z6861,Z1962,Z1962⟩,⟨(R u53 Z2760 53),Z7592,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z684 78),Z4068,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u123 Z1374 123),(R Z5518 u96 96),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2136,Z7013,Z2136,Z2136⟩,⟨(R u57 Z2956 57),Z7788,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3382,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z814 1),Z4549,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1565,Z5785,Z1565,Z1565⟩,⟨(R u78 Z2383 78),Z7248,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u87 Z315 87),Z3589,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u117 Z1056 117),(R Z4988 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z6545,Z1805,Z1805⟩,⟨Z2667,Z7442,Z2667,Z2667⟩⟩,⟨⟨Z546,Z3780,Z546,Z546⟩,⟨Z1198,Z5372,Z1198,Z1198⟩,⟨Z1984,Z6909,Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z7664,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z700 78),Z4167,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1415,Z5584,Z1415,Z1415⟩,⟨(R Z2188 u122 122),Z7077,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3072,Z7840,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3428,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z895,Z4609,Z895,Z895⟩,⟨Z1611,(R (R Z5822 u48 48) u112 112),Z1611,Z1611⟩,⟨Z2420,Z7287,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z361 68),Z3642,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1100,(R (R Z5038 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u4 Z1838 4),Z6746,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,Z7475,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z586 68),Z3806,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u57 Z1244 57),Z5408,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2018,Z6937,Z2018,Z2018⟩,⟨(R u64 Z2876 64),Z7707,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z716,(R (R Z4342 u48 48) u112 112),Z716,Z716⟩,⟨(R Z1446 u96 96),(R (R (R Z5632 u48 48) u96 96) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u123 Z2234 123),Z7141,(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3275 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z741,(R (R (R Z4441 u48 48) u96 96) u112 112),Z741,Z741⟩,⟨Z1501,(R (R Z5689 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2299,Z7193,Z2299,Z2299⟩⟩,⟨⟨(R u1 Z180 1),Z3496,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z970,(R (R Z4668 u48 48) u112 112),Z970,Z970⟩,⟨(R u65 Z1689 65),Z5865,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7367,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z450,Z3712,Z450,Z450⟩,⟨Z1126,(R Z5124 u96 96),Z1126,Z1126⟩,⟨Z1939,Z6826,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z7550,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3878,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z5490 u48 48) u112 112),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6986,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u57 Z2927 57),Z7756,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z757,Z4512,Z757,Z757⟩,⟨(R u78 Z1543 78),(R (R Z5737 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2348,Z7228,Z2348,Z2348⟩⟩,⟨⟨(R Z253 u14 14),Z3564,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u68 Z1010 68),Z4950,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1755,Z6329,Z1755,Z1755⟩,⟨(R (R Z2610 u113 113) u122 122),Z7428,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨Z515,Z3738,Z515,Z515⟩,⟨(R u87 Z1174 87),Z5313,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1966,Z6884,Z1966,Z1966⟩,⟨(R u117 Z2780 117),Z7633,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4094 u48 48) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1384,Z5531,Z1384,Z1384⟩,⟨Z2151,Z7034,Z2151,Z2151⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7800,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3388,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z4561 u48 48) u112 112),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u87 Z1590 87),Z5795,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u78 Z2393 78),Z7253,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨Z329,Z3595,Z329,Z329⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5001,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1815 u100 100),Z6561,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z7450,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z555 4),Z3787,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1206 u23 23),(R (R Z5383 u48 48) u112 112),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z1998,Z6914,Z1998,Z1998⟩,⟨(R u117 Z2833 117),Z7682,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z704 78),Z4254,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1422,(R Z5597 u96 96),Z1422,Z1422⟩,⟨Z2198,Z7084,Z2198,Z2198⟩,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3445,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z908,(R (R Z4622 u48 48) u112 112),Z908,Z908⟩,⟨(R u64 Z1615 64),(R (R Z5840 u48 48) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2439,Z7297,Z2439,Z2439⟩⟩,⟨⟨(R u68 Z371 68),Z3649,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1104,Z5055,Z1104,Z1104⟩,⟨(R u53 Z1885 53),Z6753,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2716 u100 100),Z7480,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u68 Z592 68),Z3833,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1294,(R (R Z5424 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2024,Z6941,Z2024,Z2024⟩,⟨Z2891,Z7721,Z2891,Z2891⟩⟩,⟨⟨Z720,Z4367,Z720,Z720⟩,⟨Z1464,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1464,Z1464⟩,⟨Z2245,Z7155,Z2245,Z2245⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R Z3287 u48 48) 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z745,(R Z4446 u96 96),Z745,Z745⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨Z2318,Z7198,Z2318,Z2318⟩⟩,⟨⟨(R u65 Z206 65),Z3503,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u4 Z980 4),(R (R Z4672 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,⟨Z2573,Z7395,Z2573,Z2573⟩⟩,⟨⟨Z464,Z3721,Z464,Z464⟩,⟨(R u87 Z1157 87),(R (R Z5150 u48 48) u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1949,Z6834,Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z7561,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z640,Z3882,Z640,Z640⟩,⟨Z1346,Z5505,Z1346,Z1346⟩,⟨(R (R Z2082 u100 100) u112 112),Z6990,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u57 Z2948 57),Z7763,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3357,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z781 u14 14) u48 48),(R (R Z4526 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R Z1548 u96 96),Z5760,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2365,Z7236,Z2365,Z2365⟩⟩,⟨⟨(R u78 Z269 78),Z3570,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u68 Z1016 68),Z4965,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1764 u100 100),Z6493,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2634 u59 59),Z7432,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨Z526,Z3746,Z526,Z526⟩,⟨(R u87 Z1178 87),(R (R Z5333 u48 48) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1971,Z6899,Z1971,Z1971⟩,⟨(R u117 Z2784 117),Z7641,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4138 u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1394,(R (R Z5559 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2173,Z7049,Z2173,Z2173⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7810,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3415,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z879,Z4566,Z879,Z879⟩,⟨(R u87 Z1594 87),(R (R Z5799 u48 48) u112 112),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2412,Z7261,Z2412,Z2412⟩⟩,⟨⟨(R u4 Z340 4),Z3620,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1079,Z5011,Z1079,Z1079⟩,⟨(R u4 Z1825 4),Z6689,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2689,Z7463,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z563 4),Z3794,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u87 Z1212 87),(R (R Z5398 u48 48) u112 112),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2007,Z6921,Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z7692,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z708,Z4278,Z708,Z708⟩,⟨Z1430,(R Z5608 u96 96),Z1430,Z1430⟩,⟨(R Z2215 u59 59),Z7115,(R Z2215 u59 59),(R Z2215 u59 59)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3467,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z915,(R (R Z4652 u48 48) u112 112),Z915,Z915⟩,⟨(R u64 Z1619 64),(R (R Z5844 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2443,Z7303,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z378 68),Z3675,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1113,Z5087,Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z6776,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2723 53),Z7510,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z614,Z3840,Z614,Z614⟩,⟨Z1305,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1305,Z1305⟩,⟨Z2028,Z6948,Z2028,Z2028⟩,⟨Z2901,Z7733,Z2901,Z2901⟩⟩,⟨⟨Z724,(R (R Z4393 u48 48) u112 112),Z724,Z724⟩,⟨Z1472,(R Z5645 u96 96),Z1472,Z1472⟩,⟨(R Z2265 u48 48),Z7167,(R Z2265 u48 48),(R Z2265 u48 48)⟩,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3261 u125 125) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z734,(R Z4422 u96 96),Z734,Z734⟩,⟨Z1487,(R (R Z5665 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2284,Z7182,Z2284,Z2284⟩⟩,⟨⟨(R u68 Z166 68),Z3473,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z941,(R (R Z4659 u48 48) u112 112),Z941,Z941⟩,⟨(R u64 Z1624 64),(R (R Z5849 u48 48) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2449 u112 112),Z7337,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u1 Z392 1),Z3689,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1118,(R Z5102 u96 96),Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z6791,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),Z7520,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z622 u14 14),Z3866,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1314,(R (R Z5457 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2042,Z6972,Z2042,Z2042⟩,⟨(R Z2909 u128 128),Z7738,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z750,(R Z4464 u96 96),Z750,Z750⟩,⟨Z1518,(R (R Z5718 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2330,Z7211,Z2330,Z2330⟩⟩,⟨⟨(R u65 Z214 65),Z3531,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z989 4),Z4722,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1734,Z6129,Z1734,Z1734⟩,⟨Z2598,Z7409,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z479 78),Z3727,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u87 Z1163 87),(R (R Z5175 u48 48) u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1957,Z6852,Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z7578,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3891,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1364 u59 59),(R (R (R Z5514 u48 48) u96 96) u112 112),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u57 Z2095 57),Z7006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),Z7779,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3376,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u78 Z786 78),Z4540,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1559,(R (R Z5771 u48 48) u112 112),Z1559,Z1559⟩,⟨Z2380,Z7244,Z2380,Z2380⟩⟩,⟨⟨Z303,Z3583,Z303,Z303⟩,⟨(R u53 Z1041 53),Z4977,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1789,Z6533,Z1789,Z1789⟩,⟨Z2649,Z7438,Z2649,Z2649⟩⟩,⟨⟨Z543,Z3763,Z543,Z543⟩,⟨Z1193,(R Z5351 u96 96),Z1193,Z1193⟩,⟨Z1976,Z6906,Z1976,Z1976⟩,⟨(R u117 Z2789 117),Z7658,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4162 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1401,(R (R Z5570 u48 48) u112 112),Z1401,Z1401⟩,⟨(R (R Z2185 u105 105) u122 122),Z7072,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R u64 Z3069 64),Z7834,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3424,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z890,Z4598,Z890,Z890⟩,⟨Z1607,(R (R Z5819 u48 48) u112 112),Z1607,Z1607⟩,⟨Z2417,Z7280,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z351 4),Z3637,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1093,(R (R Z5029 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u4 Z1834 4),Z6731,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2696,Z7470,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z580 68),Z3801,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1234 u96 96),Z5403,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2012,Z6934,Z2012,Z2012⟩,⟨Z2859,Z7702,Z2859,Z2859⟩⟩,⟨⟨Z713,Z4302,Z713,Z713⟩,⟨(R Z1443 u96 96),(R Z5623 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2224,Z7126,Z2224,Z2224⟩,(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3269 64),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z738,(R Z4432 u96 96),Z738,Z738⟩,⟨(R (R Z1498 u89 89) u125 125),Z5686,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2293 u100 100) u112 112),Z7190,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3491,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u87 Z956 87),(R (R Z4663 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1659,Z5855,Z1659,Z1659⟩,⟨Z2453,Z7350,Z2453,Z2453⟩⟩,⟨⟨(R u65 Z424 65),Z3696,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1123,(R Z5117 u96 96),Z1123,Z1123⟩,⟨Z1931,Z6821,Z1931,Z1931⟩,⟨(R u53 Z2735 53),Z7536,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3875,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1331,(R (R Z5481 u48 48) u112 112),Z1331,Z1331⟩,⟨Z2059,Z6982,Z2059,Z2059⟩,⟨(R u57 Z2917 57),Z7750,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z754,(R (R Z4488 u48 48) u112 112),Z754,Z754⟩,⟨(R u78 Z1534 78),(R (R Z5734 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2345 u125 125),Z7220,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R Z249 u14 14),Z3548,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u68 Z1004 68),Z4938,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1738,Z6253,Z1738,Z1738⟩,⟨(R (R Z2607 u113 113) u122 122),Z7423,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨Z500,Z3733,Z500,Z500⟩,⟨(R u87 Z1167 87),Z5190,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1963,Z6871,Z1963,Z1963⟩,⟨(R u53 Z2761 53),Z7595,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4072 u96 96),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1375,(R Z5519 u96 96),Z1375,Z1375⟩,⟨Z2140,Z7024,Z2140,Z2140⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7791,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3384,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z840 65),Z4551,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1566,Z5787,Z1566,Z1566⟩,⟨(R u78 Z2384 78),Z7250,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u87 Z317 87),Z3591,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 Z1058 117),(R Z4989 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1808,Z6549,Z1808,Z1808⟩,⟨Z2668,Z7444,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z548 4),Z3782,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1202,(R (R Z5375 u48 48) u112 112),Z1202,Z1202⟩,⟨Z1985,Z6911,Z1985,Z1985⟩,⟨(R u53 Z2817 53),Z7674,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z701 78),Z4175,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1418,Z5585,Z1418,Z1418⟩,⟨Z2189,Z7078,Z2189,Z2189⟩,⟨(R Z3076 u59 59),Z7843,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3430,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z897,Z4610,Z897,Z897⟩,⟨Z1612,Z5837,Z1612,Z1612⟩,⟨Z2421,Z7290,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z365 68),Z3644,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1101,(R (R Z5039 u48 48) u112 112),Z1101,Z1101⟩,⟨Z1871,Z6748,Z1871,Z1871⟩,⟨Z2710,Z7476,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z587 68),Z3809,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u57 Z1248 57),Z5414,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2021,Z6938,Z2021,Z2021⟩,⟨(R u64 Z2877 64),Z7708,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z717,(R (R Z4344 u48 48) u112 112),Z717,Z717⟩,⟨Z1447,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1447,Z1447⟩,⟨(R u123 Z2235 123),Z7142,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3277 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z742,(R (R (R Z4442 u48 48) u96 96) u112 112),Z742,Z742⟩,⟨Z1502,(R (R Z5690 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2302,Z7194,Z2302,Z2302⟩⟩,⟨⟨(R u1 Z181 1),Z3498,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z973 4),(R (R Z4669 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),Z5866,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7386,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z456,Z3713,Z456,Z456⟩,⟨Z1127,(R Z5126 u96 96),Z1127,Z1127⟩,⟨Z1942,Z6827,Z1942,Z1942⟩,⟨(R u117 Z2741 117),Z7554,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3879,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5491 u48 48) u112 112),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6987,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2928 57),Z7759,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z758,Z4518,Z758,Z758⟩,⟨Z1544,Z5749,Z1544,Z1544⟩,⟨Z2353,Z7229,Z2353,Z2353⟩⟩,⟨⟨(R Z254 u14 14),Z3566,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u68 Z1012 68),Z4951,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1760 u100 100),Z6361,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7429,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨Z517,Z3739,Z517,Z517⟩,⟨(R u87 Z1175 87),(R (R Z5320 u48 48) u112 112),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1968,Z6886,Z1968,Z1968⟩,⟨(R u117 Z2781 117),Z7634,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4096 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u123 Z1385 123),Z5541,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2154,Z7038,Z2154,Z2154⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7801,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3390,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z864,(R (R Z4562 u48 48) u112 112),Z864,Z864⟩,⟨Z1591,(R (R Z5796 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u78 Z2394 78),Z7254,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z334,Z3596,Z334,Z334⟩,⟨(R u117 Z1067 117),Z5003,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1816 u100 100),Z6581,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2680,Z7451,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z557 4),Z3789,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1207 u23 23),Z5386,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2003,Z6915,Z2003,Z2003⟩,⟨(R u117 Z2834 117),Z7683,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z705,(R Z4262 u96 96),Z705,Z705⟩,⟨Z1423,(R (R (R Z5601 u48 48) u96 96) u112 112),Z1423,Z1423⟩,⟨Z2207,Z7090,Z2207,Z2207⟩,Z3098⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3446,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z911,(R (R Z4624 u48 48) u112 112),Z911,Z911⟩,⟨(R u64 Z1616 64),(R (R Z5841 u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2440,Z7298,Z2440,Z2440⟩⟩,⟨⟨(R u68 Z372 68),Z3651,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1105,Z5074,Z1105,Z1105⟩,⟨(R u53 Z1891 53),Z6755,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2717 u100 100),Z7483,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z595,Z3835,Z595,Z595⟩,⟨Z1299,Z5428,Z1299,Z1299⟩,⟨Z2025,Z6942,Z2025,Z2025⟩,⟨Z2895,Z7723,Z2895,Z2895⟩⟩,⟨⟨Z721,(R Z4370 u96 96),Z721,Z721⟩,⟨Z1469,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1469,Z1469⟩,⟨Z2256,Z7156,Z2256,Z2256⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R Z3289 u48 48) 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z746,(R Z4448 u96 96),Z746,Z746⟩,⟨Z1509,Z5704,Z1509,Z1509⟩,⟨Z2319,Z7199,Z2319,Z2319⟩⟩,⟨⟨(R u65 Z207 65),Z3505,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u4 Z982 4),Z4682,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1720,Z5985,Z1720,Z1720⟩,⟨Z2576,Z7399,Z2576,Z2576⟩⟩,⟨⟨(R Z465 u14 14),Z3722,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u87 Z1158 87),(R (R Z5158 u48 48) u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1951,Z6835,Z1951,Z1951⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7562,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z641,Z3883,Z641,Z641⟩,⟨Z1347,Z5507,Z1347,Z1347⟩,⟨(R u57 Z2086 57),Z6992,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2949 57),Z7766,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3359,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z782 u14 14) u48 48),(R (R Z4528 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1553,(R (R Z5761 u48 48) u112 112),Z1553,Z1553⟩,⟨(R (R Z2370 u14 14) u48 48),Z7238,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3574,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1023,(R Z4966 u96 96),Z1023,Z1023⟩,⟨Z1765,Z6513,Z1765,Z1765⟩,⟨(R Z2639 u59 59),Z7434,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z535,Z3749,Z535,Z535⟩,⟨(R u87 Z1179 87),Z5339,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1972,Z6901,Z1972,Z1972⟩,⟨(R u117 Z2785 117),Z7644,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z693 78),Z4146,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1395,(R (R Z5566 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2175,Z7050,Z2175,Z2175⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7812,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3417,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z882,Z4578,Z882,Z882⟩,⟨Z1595,(R (R Z5800 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2413,Z7262,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z341 4),Z3629,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1082,(R (R Z5014 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u4 Z1827 4),Z6720,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2690,Z7464,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z564 4),Z3795,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u87 Z1215 87),(R (R Z5399 u48 48) u112 112),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2008,Z6923,Z2008,Z2008⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7693,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z709,(R (R Z4285 u48 48) u112 112),Z709,Z709⟩,⟨Z1435,(R (R (R Z5610 u48 48) u96 96) u112 112),Z1435,Z1435⟩,⟨Z2220,Z7116,Z2220,Z2220⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3469,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z916,(R (R Z4653 u48 48) u112 112),Z916,Z916⟩,⟨Z1620,(R (R Z5845 u48 48) u112 112),Z1620,Z1620⟩,⟨Z2445,Z7304,Z2445,Z2445⟩⟩,⟨⟨(R u68 Z379 68),Z3677,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1114,Z5088,Z1114,Z1114⟩,⟨(R u117 Z1907 117),Z6781,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z7512,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z615,Z3841,Z615,Z615⟩,⟨Z1309,(R Z5439 u96 96),Z1309,Z1309⟩,⟨Z2029,Z6949,Z2029,Z2029⟩,⟨Z2904,Z7734,Z2904,Z2904⟩⟩,⟨⟨Z725,(R (R Z4394 u48 48) u112 112),Z725,Z725⟩,⟨Z1473,(R Z5649 u96 96),Z1473,Z1473⟩,⟨Z2266,Z7173,Z2266,Z2266⟩,(R u64 Z3219 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3265 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z735,(R Z4424 u96 96),Z735,Z735⟩,⟨(R (R Z1495 u89 89) u125 125),Z5671,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7184,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3475,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z942 u23 23),(R (R Z4660 u48 48) u112 112),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u64 Z1625 64),(R (R Z5850 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2450 u112 112),Z7340,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3690,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1119,(R (R Z5108 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u117 Z1917 117),Z6803,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2731 53),Z7527,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z623 u14 14),Z3868,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1325,Z5463,Z1325,Z1325⟩,⟨(R Z2052 u48 48),Z6976,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2910 u128 128),Z7744,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z751,Z4470,Z751,Z751⟩,⟨Z1531,Z5724,Z1531,Z1531⟩,⟨Z2336,Z7212,Z2336,Z2336⟩⟩,⟨⟨Z228,Z3545,Z228,Z228⟩,⟨(R u4 Z990 4),Z4731,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1735,Z6193,Z1735,Z1735⟩,⟨Z2599,Z7411,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z485 78),Z3729,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u87 Z1164 87),(R (R Z5176 u48 48) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1959,Z6853,Z1959,Z1959⟩,⟨(R u53 Z2758 53),Z7586,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3951,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1372,(R Z5515 u96 96),Z1372,Z1372⟩,⟨(R u57 Z2100 57),Z7009,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2954 57),Z7784,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3378,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),Z4542,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1560,(R (R Z5772 u48 48) u112 112),Z1560,Z1560⟩,⟨(R u78 Z2381 78),Z7245,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R Z306 u23 23),Z3585,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u53 Z1043 53),Z4978,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1790,Z6537,Z1790,Z1790⟩,⟨(R u123 Z2659 123),Z7439,(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨Z544,Z3775,Z544,Z544⟩,⟨Z1196,(R (R Z5356 u48 48) u112 112),Z1196,Z1196⟩,⟨Z1977,Z6907,Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z7661,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4163 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1407,(R (R Z5571 u48 48) u112 112),Z1407,Z1407⟩,⟨(R (R Z2186 u105 105) u122 122),Z7074,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u64 Z3070 64),Z7837,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3425,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z892,Z4602,Z892,Z892⟩,⟨Z1608,(R (R Z5820 u48 48) u112 112),Z1608,Z1608⟩,⟨Z2418,Z7281,Z2418,Z2418⟩⟩,⟨⟨(R u4 Z352 4),Z3639,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1097,Z5035,Z1097,Z1097⟩,⟨(R u4 Z1836 4),Z6734,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2697,Z7471,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z581 68),Z3803,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u57 Z1239 57),Z5404,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2013,Z6935,Z2013,Z2013⟩,⟨Z2865,Z7703,Z2865,Z2865⟩⟩,⟨⟨Z714,Z4312,Z714,Z714⟩,⟨Z1444,(R (R (R Z5625 u48 48) u96 96) u112 112),Z1444,Z1444⟩,⟨(R u123 Z2225 123),Z7128,(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3271 64),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z739,(R Z4438 u96 96),Z739,Z739⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5687 u48 48) u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R Z2294 u100 100) u112 112),Z7191,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩⟩,⟨⟨Z175,Z3493,Z175,Z175⟩,⟨(R u87 Z961 87),(R (R Z4664 u48 48) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u1 Z1663 1),Z5859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7353,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3707,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1124,(R (R (R Z5120 u48 48) u96 96) u112 112),Z1124,Z1124⟩,⟨Z1935,Z6823,Z1935,Z1935⟩,⟨(R u53 Z2736 53),Z7547,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3876,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R Z5488 u48 48) u112 112),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2066,Z6983,Z2066,Z2066⟩,⟨(R u57 Z2918 57),Z7751,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z755,Z4502,Z755,Z755⟩,⟨Z1535,(R (R Z5735 u48 48) u112 112),Z1535,Z1535⟩,⟨(R (R Z2346 u105 105) u125 125),Z7224,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R Z250 u14 14),Z3550,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u68 Z1006 68),(R Z4939 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,Z6305,Z1744,Z1744⟩,⟨(R (R Z2608 u113 113) u122 122),Z7424,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,⟨(R u87 Z1169 87),Z5191,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1964,Z6872,Z1964,Z1964⟩,⟨(R u53 Z2762 53),Z7602,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z686 78),Z4080,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u123 Z1376 123),(R Z5520 u96 96),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2147,Z7028,Z2147,Z2147⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7794,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3385,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z843 65),Z4554,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1569,Z5788,Z1569,Z1569⟩,⟨Z2391,Z7251,Z2391,Z2391⟩⟩,⟨⟨(R u87 Z323 87),Z3593,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4990 u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1813 u100 100),Z6553,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2671,Z7448,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z551 4),Z3783,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1203 u23 23),Z5376,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1986,Z6912,Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z7675,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z702 78),Z4178,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1419,Z5586,Z1419,Z1419⟩,⟨Z2194,Z7079,Z2194,Z2194⟩,⟨(R u123 Z3086 123),Z7849,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3441,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z899,Z4614,Z899,Z899⟩,⟨(R u64 Z1613 64),(R (R Z5838 u48 48) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2426 u48 48),Z7295,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u68 Z366 68),Z3645,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1102,(R (R Z5040 u48 48) u112 112),Z1102,Z1102⟩,⟨(R u53 Z1874 53),Z6749,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2713 u100 100),Z7477,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u68 Z589 68),Z3823,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1288,Z5416,Z1288,Z1288⟩,⟨Z2022,Z6939,Z2022,Z2022⟩,⟨Z2878,Z7709,Z2878,Z2878⟩⟩,⟨⟨Z718,Z4355,Z718,Z718⟩,⟨Z1450,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1450,Z1450⟩,⟨Z2242,Z7143,Z2242,Z2242⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3279 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z743,(R (R (R Z4443 u48 48) u96 96) u112 112),Z743,Z743⟩,⟨Z1504,(R (R Z5691 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2304,Z7196,Z2304,Z2304⟩⟩,⟨⟨(R u1 Z186 1),Z3500,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z976 4),(R (R Z4670 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),Z5867,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z7389,Z2560,Z2560⟩⟩,⟨⟨(R Z461 u14 14),Z3718,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1128,(R (R Z5131 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1945,Z6831,Z1945,Z1945⟩,⟨(R u117 Z2744 117),Z7555,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3880,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1340 u122 122),(R (R Z5492 u48 48) u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2079 u100 100),Z6988,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u57 Z2929 57) u59 59),Z7760,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z779 u14 14),Z4520,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u78 Z1545 78),Z5752,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2354,Z7232,Z2354,Z2354⟩⟩,⟨⟨(R u78 Z262 78),Z3568,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u68 Z1013 68),Z4954,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1761 u100 100),Z6409,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2613,Z7430,Z2613,Z2613⟩⟩,⟨⟨Z518,Z3741,Z518,Z518⟩,⟨(R u87 Z1176 87),Z5325,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1969,Z6890,Z1969,Z1969⟩,⟨(R u117 Z2782 117),Z7638,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z690 78),Z4118,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u123 Z1386 123),(R (R Z5544 u48 48) u112 112),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2157,Z7042,Z2157,Z2157⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7805,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3412,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z869,(R (R Z4563 u48 48) u112 112),Z869,Z869⟩,⟨Z1592,(R (R Z5797 u48 48) u112 112),Z1592,Z1592⟩,⟨(R Z2395 u112 112),Z7259,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3613,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),Z5004,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z6589,Z1817,Z1817⟩,⟨Z2681,Z7457,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z560 4),Z3791,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u87 Z1209 87),(R (R Z5390 u48 48) u112 112),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2004,Z6917,Z2004,Z2004⟩,⟨(R u117 Z2835 117),Z7688,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z706,Z4270,Z706,Z706⟩,⟨Z1424,(R Z5606 u96 96),Z1424,Z1424⟩,⟨(R Z2210 u59 59),Z7093,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3462,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z913,Z4648,Z913,Z913⟩,⟨Z1617,(R (R Z5842 u48 48) u112 112),Z1617,Z1617⟩,⟨Z2441,Z7299,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z373 68),Z3671,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1108,(R Z5075 u96 96),Z1108,Z1108⟩,⟨(R u117 Z1900 117),Z6761,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2718 u100 100),Z7486,(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,⟨Z1300,(R Z5433 u96 96),Z1300,Z1300⟩,⟨Z2026,Z6943,Z2026,Z2026⟩,⟨Z2897,Z7727,Z2897,Z2897⟩⟩,⟨⟨Z722,Z4382,Z722,Z722⟩,⟨Z1470,(R Z5642 u96 96),Z1470,Z1470⟩,⟨(R Z2263 u48 48),Z7160,(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z747,(R Z4454 u96 96),Z747,Z747⟩,⟨Z1511,Z5707,Z1511,Z1511⟩,⟨Z2320,Z7200,Z2320,Z2320⟩⟩,⟨⟨(R u65 Z208 65),Z3506,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z984 4),Z4692,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1723,Z5989,Z1723,Z1723⟩,⟨Z2581,Z7405,Z2581,Z2581⟩⟩,⟨⟨(R Z466 u14 14),Z3724,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u87 Z1160 87),(R (R Z5165 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1952,Z6837,Z1952,Z1952⟩,⟨Z2753,Z7567,Z2753,Z2753⟩⟩,⟨⟨Z651,Z3884,Z651,Z651⟩,⟨Z1349,Z5508,Z1349,Z1349⟩,⟨(R u57 Z2089 57),Z6997,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2950 57),Z7769,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3372,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z783 u48 48),Z4530,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1554,(R (R Z5768 u48 48) u112 112),Z1554,Z1554⟩,⟨(R (R Z2372 u14 14) u48 48),Z7239,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨(R u53 Z1030 53),(R (R Z4972 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1782,Z6515,Z1782,Z1782⟩,⟨Z2645,Z7435,Z2645,Z2645⟩⟩,⟨⟨Z538,Z3750,Z538,Z538⟩,⟨(R u87 Z1180 87),(R (R (R Z5345 u48 48) u96 96) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1973,Z6902,Z1973,Z1973⟩,⟨(R u117 Z2786 117),Z7648,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z694 78),Z4150,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1396,(R (R Z5567 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2177,Z7051,Z2177,Z2177⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7824,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3418,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z885,Z4588,Z885,Z885⟩,⟨(R u87 Z1596 87),(R (R Z5801 u48 48) u112 112),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2414,Z7269,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z345 4),Z3632,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1087,Z5021,Z1087,Z1087⟩,⟨(R u4 Z1828 4),Z6721,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z7465,Z2691,Z2691⟩⟩,⟨⟨(R u4 Z566 4),Z3797,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u87 Z1218 87),(R (R Z5400 u48 48) u112 112),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2009,Z6926,Z2009,Z2009⟩,⟨(R u117 Z2846 117),Z7694,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z710,(R (R Z4286 u48 48) u112 112),Z710,Z710⟩,⟨Z1436,(R Z5615 u96 96),Z1436,Z1436⟩,⟨(R u123 Z2221 123),Z7120,(R u123 Z2221 123),(R u123 Z2221 123)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3470,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z917,(R (R Z4656 u48 48) u112 112),Z917,Z917⟩,⟨(R u64 Z1621 64),(R (R Z5846 u48 48) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2446,Z7305,Z2446,Z2446⟩⟩,⟨⟨Z384,Z3682,Z384,Z384⟩,⟨Z1115,(R Z5089 u96 96),Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z6782,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),Z7513,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨Z1310,(R Z5440 u96 96),Z1310,Z1310⟩,⟨Z2030,Z6957,Z2030,Z2030⟩,⟨(R Z2906 u128 128),Z7735,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z728,(R (R Z4396 u48 48) u112 112),Z728,Z728⟩,⟨Z1475,(R Z5650 u96 96),Z1475,Z1475⟩,⟨(R Z2267 u48 48),Z7176,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u64 Z3221 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32443 ok32443)
