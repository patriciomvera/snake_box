import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s18098 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9150620983040286703660) (lf 155659) (lf 155659)) (node (lf 34637904994319) (lf 8191075022739054264334) (lf 34637904994319) (lf 34637904994319)) (lf 1080987069898653896) (lf 16712016089)) (node (node (lf 10805715087) (lf 139651667968076) (lf 10805715087) (lf 10805715087)) (node (lf 34638307581975) (lf 7010591498306157215776) (lf 34638307581975) (lf 34638307581975)) (lf 53332690034775) (lf 3244315)) (node (node (lf 12550627467) (lf 1022413881966198798) (lf 12550627467) (lf 12550627467)) (node (lf 12685058221) (lf 8191327250706466537534) (lf 12685058221) (lf 12685058221)) (lf 1117024664621465800) (lf 3441009)) (node (node (lf 1035927981531652258) (lf 1044959919126413348) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 126457260597442) (lf 16175177961) (lf 126456320278586))) (node (node (node (lf 1384593) (lf 9298194936729743179822) (lf 1384593) (lf 1384593)) (node (lf 91882494582086001678942224) (lf 7674566191972782178324) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 52232775721031) (lf 2089087)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8191327234213792120864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1843297) (lf 3309873)) (node (node (lf 846764701211852940) (lf 1022424877485293588) (lf 846764701211852940) (lf 846764701211852940)) (lf 12819325103) (lf 1958115) (lf 3441021)) (node (node (lf 11879653541) (lf 1022431476971077688) (lf 11879653541) (lf 11879653541)) (lf 14027399367) (lf 2007219) (lf 119861129461846))) (node (node (node (lf 11476885643) (lf 8265123228703135580212) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 6493974572352735019030) (lf 12282405043) (lf 12282405043)) (lf 1777753) (lf 2040049)) (node (node (lf 10256777044238889312274) (lf 9298276023513268551766) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 12416622745) (lf 7674674288259443916838) (lf 12416622745) (lf 12416622745)) (lf 15101321377) (lf 3547567)) (node (node (lf 2617548835) (lf 1044959918186889238) (lf 2617548835) (lf 2617548835)) (lf 12685090993) (lf 893005) (lf 119858310889516)) (node (node (lf 12550774955) (lf 1022439174357893188) (lf 12550774955) (lf 12550774955)) (lf 13758980235) (lf 1024117) (lf 138554572243056))) (node (node (node (lf 95667176464522) (lf 117660227125306) (lf 95667176464522) (lf 95667176464522)) (node (lf 93091568025198314593337364) (lf 8191327230915257237530) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6107586635) (lf 3260685)) (node (node (lf 5973155865) (lf 1022408384273760268) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 8191291214212866113584) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13208400242012188368934) (lf 3490145)) (node (node (lf 94569275629730) (lf 1022431475360464928) (lf 94569275629730) (lf 94569275629730)) (lf 13624729795) (lf 1040495) (lf 119858847760436)) (node (node (lf 95119232770189) (lf 5903633720499123699724) (lf 95119232770189) (lf 95119232770189)) (lf 6376005703) (lf 16712130791) (lf 8043699245025388494892)))) (node (node (node (node (lf 1161964990027153418) (lf 8486313017503677579310) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 105015240155279) (lf 8191147080333092323342) (lf 105015240155279) (lf 105015240155279)) (lf 8855446076609772716176) (lf 9187586568371679461560)) (node (node (lf 11879456909) (lf 9298276018015710412876) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 8560118000500578123808) (lf 105015777091751) (lf 105015777091751)) (lf 69825498701911) (lf 3277089)) (node (node (lf 120409073868939) (lf 1022425976594284558) (lf 120409073868939) (lf 120409073868939)) (node (lf 2072765) (lf 8560262135479863541828) (lf 2072765) (lf 2072765)) (lf 9150666052579047833768) (lf 3424627)) (node (node (lf 3825541159) (lf 1130525563401519142) (lf 3825541159) (lf 3825541159)) (lf 1646665) (lf 16175145137) (lf 117661435084876))) (node (node (node (lf 1646761) (lf 8264979113515059462196) (lf 1646761) (lf 1646761)) (node (lf 132503030849709) (lf 6493992585651732906004) (lf 132503030849709) (lf 132503030849709)) (lf 122610110882003) (lf 115457101795695841518534718)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 6936768495413189017636) (lf 66524279136281) (lf 66524279136281)) (lf 53332690018385) (lf 3227961)) (node (node (lf 103364428988556) (lf 1130525562193559572) (lf 103364428988556) (lf 103364428988556)) (lf 17114325167) (lf 1859787) (lf 3383707)) (node (node (lf 15637815465) (lf 1044959920468590648) (lf 15637815465) (lf 15637815465)) (lf 14564270277) (lf 2023603) (lf 139652339056726))) (node (node (node (lf 1207006482650996746) (lf 9150620987438333214772) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12550856883) (lf 6789140491931134230550) (lf 12550856883) (lf 12550856883)) (lf 12691900403601495359512) (lf 3227907)) (node (node (lf 117657945956498) (lf 8855473106447699329120) (lf 117657945956498) (lf 117657945956498)) (node (lf 9150418326558640242840) (lf 7969930279830390702118) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 15101206689) (lf 3162439)) (node (node (lf 11476983971) (lf 1022424877887946778) (lf 11476983971) (lf 11476983971)) (lf 1548449) (lf 16175177933) (lf 102266258800686)) (node (node (lf 11745452171) (lf 1022439174492110918) (lf 11745452171) (lf 11745452171)) (lf 44535388921869) (lf 16712114357) (lf 95669054717996))) (node (node (node (lf 1187857) (lf 9298122885732774887482) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 8191093047033168429088) (lf 134702591025317) (lf 134702591025317)) (lf 120410684874907) (lf 3260687)) (node (node (lf 14563877015) (lf 1022421578413490188) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 7674701319752812838968) (lf 33539064504365) (lf 33539064504365)) (lf 8781695141208057757862) (lf 3457381)) (node (node (lf 1368103) (lf 1130525562998865952) (lf 1368103) (lf 1368103)) (lf 1613893) (lf 16175194287) (lf 102266795671606)) (node (node (lf 103915460010125) (lf 7969714092754625363980) (lf 103915460010125) (lf 103915460010125)) (lf 12322920488879407022094) (lf 17114783959) (lf 119858310889516)))) (node (node (node (node (lf 1597587) (lf 112161863598126) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715651726) (lf 8560289127390813863950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 6107586579) (lf 1007675)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 7674701306558673305632) (lf 105015642841239) (lf 105015642841239)) (lf 8523604055) (lf 3260709)) (node (node (lf 12684894363) (lf 1130525561790906382) (lf 12684894363) (lf 12684894363)) (node (lf 16980091053) (lf 8560289168072744091736) (lf 16980091053) (lf 16980091053)) (lf 909355) (lf 3424633)) (node (node (lf 7046766629) (lf 1022425978875985968) (lf 7046766629) (lf 7046766629)) (lf 7047028807) (lf 974965) (lf 1753174))) (node (node (node (lf 1812045835) (lf 8486421107193269551156) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 7674674278363839266836) (lf 16174686381) (lf 16174686381)) (lf 122610110881943) (lf 2089209)) (node (node (lf 151734215417874) (lf 138554572243056) (lf 151734215417874) (lf 151734215417874)) (node (lf 11511308765289750265880) (lf 8560118002699601379364) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 6510288929) (lf 3391803)) (node (node (lf 1297089471455625232) (lf 1022413882503069718) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 1144019321196298414) (lf 1663147) (lf 3539327)) (node (node (lf 3154485291) (lf 1130525564877914172) (lf 3154485291) (lf 3154485291)) (lf 15638143177) (lf 1859795) (lf 138553095848026))) (node (node (node (lf 13758472331) (lf 112162400469046) (lf 13758472331) (lf 13758472331)) (node (lf 12550824083) (lf 7305739397988488773654) (lf 12550824083) (lf 12550824083)) (lf 136903762043033) (lf 3178761)) (node (node (lf 2214797335) (lf 9372081032898448162936) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 8560289140584953397286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1859747) (lf 3457359)) (node (node (lf 1351717) (lf 1022407286104293408) (lf 1351717) (lf 1351717)) (lf 1450145) (lf 15906480301) (lf 126455514972206)) (node (node (lf 1417261) (lf 1044959922079203408) (lf 1417261) (lf 1417261)) (lf 114912724033677) (lf 8523817079) (lf 8264952087519248678956))) (node (node (node (lf 5435957263) (lf 9372080998813587701818) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424759956) (lf 6789194540624220913696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1126020317460381850) (lf 3293461)) (node (node (lf 12416458905) (lf 1022435872064864268) (lf 12416458905) (lf 12416458905)) (node (lf 1423171021246464044) (lf 8560289150480558047288) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 7584161895) (lf 3457383)) (node (node (lf 10847144912192706764834) (lf 1022418281489170468) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 13691822274) (lf 1974385) (lf 119858981978166)) (node (node (lf 8707709976289488486540) (lf 7674638245168773726220) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7583965257) (lf 16577650871) (lf 138550008840236)))) (node (node (node (node (lf 335889) (lf 131953073193006) (lf 335889) (lf 335889)) (node (lf 62125695688745) (lf 6493974571253223391252) (lf 62125695688745) (lf 62125695688745)) (lf 14698569923) (lf 2056379)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 7674737335355692335136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123160269373654) (lf 3309863)) (node (node (lf 10805747853) (lf 1022407285298987028) (lf 10805747853) (lf 10805747853)) (lf 69823216705583) (lf 1941731) (lf 3219847)) (node (node (lf 11342766245) (lf 1130525564072607792) (lf 11342766245) (lf 11342766245)) (lf 5973352521) (lf 2023669) (lf 1966192))) (node (node (node (lf 11476770955) (lf 131953475846196) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 8191291198819703324692) (lf 3959857203) (lf 3959857203)) (lf 9076798002144061571270) (lf 2072825)) (node (node (lf 12147957909) (lf 8855419057754612645974) (lf 12147957909) (lf 12147957909)) (node (lf 136901614297269) (lf 8191327236412815376420) (lf 136901614297269) (lf 136901614297269)) (lf 123710025179345) (lf 3309885)) (node (node (lf 1319065) (lf 1022431474689376278) (lf 1319065) (lf 1319065)) (lf 12819308705) (lf 8389533805) (lf 102266124582956)) (node (node (lf 3154468875) (lf 1130525565012131902) (lf 3154468875) (lf 3154468875)) (lf 6107521091) (lf 2007157) (lf 139653010145376))) (node (node (node (lf 13758734477) (lf 9150620988537844842550) (lf 13758734477) (lf 13758734477)) (node (lf 33538930286613) (lf 7674701301061115166742) (lf 33538930286613) (lf 33538930286613)) (lf 9150593986187843141784) (lf 3293449)) (node (node (lf 3825410069) (lf 1022399588180606988) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 8191210149419573297200) (lf 103916399648923) (lf 103916399648923)) (lf 1603345246266621988) (lf 3277145)) (node (node (lf 95119098552483) (lf 1022420480244023328) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 925807) (lf 100067638165556)) (node (node (lf 33538124849165) (lf 1044959923018727518) (lf 33538124849165) (lf 33538124849165)) (lf 8707800064226900869260) (lf 8523800679) (lf 102266124582956))) (node (node (node (lf 3288604689) (lf 126457528238156) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 7969786161343779700768) (lf 1499191) (lf 1499191)) (lf 8389353549) (lf 3227927)) (node (node (lf 1269787) (lf 1022398488803180558) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 7674728344649111994430) (lf 1548475) (lf 1548475)) (lf 7584161865) (lf 3457387)) (node (node (lf 127005875364007) (lf 1022431475628900388) (lf 127005875364007) (lf 127005875364007)) (lf 12027736550504451858498) (lf 13577312605488510795824) (lf 112162668904506)) (node (node (lf 26941189349415) (lf 5903633721598635327502) (lf 26941189349415) (lf 26941189349415)) (lf 101553901350691461164236816) (lf 13872496543863466164280) (lf 8265123224305089069100))))) (node (node (node (node (node (lf 286731) (lf 9298276000423524368428) (lf 286731) (lf 286731)) (node (lf 34637770711055) (lf 8560009904213916385294) (lf 34637770711055) (lf 34637770711055)) (lf 1008921229187940496) (lf 16712016057)) (node (node (lf 11879456911) (lf 8486466156383682871372) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855654) (lf 7674674284960909033504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510338139) (lf 3178785)) (node (node (lf 14698111115) (lf 1022418280012775438) (lf 14698111115) (lf 14698111115)) (node (lf 1548469) (lf 7969930296323065118788) (lf 1548469) (lf 1548469)) (lf 1117024664621465768) (lf 3457393)) (node (node (lf 1384489) (lf 1022424878693253158) (lf 1384489) (lf 1384489)) (lf 1035945575462789314) (lf 16175177937) (lf 131953878499386))) (node (node (node (lf 1646737) (lf 9298276001523035996206) (lf 1646737) (lf 1646737)) (node (lf 11216124826914795126800) (lf 7969714097152671875092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 52232775720983) (lf 14093884496544902529118)) (node (node (lf 12013723795) (lf 131956428636256) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8560262115688654241824) (lf 1515577) (lf 1515577)) (lf 6510338137) (lf 3424565)) (node (node (lf 87971266199692) (lf 1022425976996937748) (lf 87971266199692) (lf 87971266199692)) (lf 17114325179) (lf 2056431) (lf 3473789)) (node (node (lf 12416524453) (lf 1022435875017654328) (lf 12416524453) (lf 12416524453)) (lf 14564270279) (lf 2056439) (lf 123159664394326))) (node (node (node (lf 13624369291) (lf 8486511179185817124916) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 6789122477532624715798) (lf 12550840499) (lf 12550840499)) (lf 66526963769431) (lf 2040033)) (node (node (lf 1252047979033067543) (lf 9372081014206750490710) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 8560118003799113007142) (lf 16711622837) (lf 16711622837)) (lf 15101272273) (lf 3195205)) (node (node (lf 11208532131) (lf 1022405086678351898) (lf 11208532131) (lf 11208532131)) (lf 1548473) (lf 892973) (lf 126455380754476)) (node (node (lf 11611234443) (lf 1044959921273897028) (lf 11611234443) (lf 11611234443)) (lf 14698504387) (lf 8389566517) (lf 139654083887216))) (node (node (node (lf 9664848010) (lf 119859250413626) (lf 9664848010) (lf 9664848010)) (node (lf 93091568025196665124454420) (lf 6789140497428692369440) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 104576584825607806998102042) (lf 3162383)) (node (node (lf 10268893333) (lf 1022413881831981068) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 8191327243009885143088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13208400242012120989734) (lf 3375461)) (node (node (lf 98967322140834) (lf 1130517866417356832) (lf 98967322140834) (lf 98967322140834)) (lf 14161600707) (lf 8523735087) (lf 126455917625396)) (node (node (lf 103915728511141) (lf 6493974566855176880140) (lf 103915728511141) (lf 103915728511141)) (lf 5436399631) (lf 16712130775) (lf 8265060173910305767468)))) (node (node (node (node (lf 1204363) (lf 6863008546213539004462) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 8191210130727875624974) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1728595) (lf 1024123)) (node (node (lf 14026940557) (lf 119861129461846) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 7674692299359418548256) (lf 105015777091735) (lf 105015777091735)) (lf 8523620447) (lf 3178789)) (node (node (lf 981886983751221386) (lf 1022431474152505358) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685058221) (lf 8191327255104513048646) (lf 12685058221) (lf 12685058221)) (lf 1117024664621220008) (lf 3252619)) (node (node (lf 7046766631) (lf 1044959919260631078) (lf 7046766631) (lf 7046766631)) (lf 4899528773) (lf 132506789224625) (lf 123158993305676))) (node (node (node (lf 109962438312080) (lf 9297996781644673400884) (lf 109962438312080) (lf 109962438312080)) (node (lf 16174686383) (lf 7674584206371291693076) (lf 16174686383) (lf 16174686383)) (lf 119311441748119) (lf 17114718431)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 8191147092427720228900) (lf 66524279119897) (lf 66524279119897)) (lf 53332690018337) (lf 3277113)) (node (node (lf 103364831641740) (lf 1044959918052671508) (lf 103364831641740) (lf 103364831641740)) (lf 140200551866551) (lf 1859755) (lf 3408255)) (node (node (lf 15637881001) (lf 1022424880169648188) (lf 15637881001) (lf 15637881001)) (lf 15638012101) (lf 2056419) (lf 123159932829786))) (node (node (node (lf 9887797121270329483274) (lf 9150666023434607001652) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388643) (lf 7674593214670058078230) (lf 12282388643) (lf 12282388643)) (lf 12691900407449987383320) (lf 3416479)) (node (node (lf 117659959230615) (lf 9298240003512342544486) (lf 117659959230615) (lf 117659959230615)) (node (lf 1531963) (lf 8191291208715307974694) (lf 1531963) (lf 1531963)) (lf 1013431976446263456) (lf 3260743)) (node (node (lf 12013854883) (lf 1022431474957811738) (lf 12013854883) (lf 12013854883)) (lf 12416589985) (lf 16175177901) (lf 112161863598126)) (node (node (lf 12550758563) (lf 1044959921408114758) (lf 12550758563) (lf 12550758563)) (lf 5436448837) (lf 16980549813) (lf 9297942734051098345516))) (node (node (node (lf 1140973581) (lf 8265123232001670463546) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 6789149504627947126816) (lf 134702322458773) (lf 134702322458773)) (lf 1126021967331868874) (lf 3178773)) (node (node (lf 10805780629) (lf 1022424876948422668) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860085) (lf 7969930289725995352120) (lf 68723570860085) (lf 68723570860085)) (lf 9076843046387410583718) (lf 3359079)) (node (node (lf 56628540203047) (lf 1044959918857977888) (lf 56628540203047) (lf 56628540203047)) (lf 1459208065542299714) (lf 17114718439) (lf 112162400469046)) (node (node (lf 130303739076749) (lf 8191075021639542636556) (lf 130303739076749) (lf 130303739076749)) (lf 1712209) (lf 17114783927) (lf 123156845821996)))) (node (node (node (node (lf 1597603) (lf 117659421818926) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715618958) (lf 5903633724897170210836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14698602707) (lf 2072827)) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 7969849211738563002400) (lf 105015642742935) (lf 105015642742935)) (lf 123710025195735) (lf 3162407)) (node (node (lf 10403094669) (lf 1044959917650018318) (lf 10403094669) (lf 10403094669)) (lf 1564735) (lf 614443) (lf 3449251)) (node (node (lf 3825606697) (lf 1022431476434206768) (lf 3825606697) (lf 3825606697)) (lf 5436416069) (lf 958515) (lf 1785946))) (node (node (node (lf 1812062219) (lf 9150503893848021368884) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 7969822183543728963604) (lf 16174686377) (lf 16174686377)) (lf 119311441649815) (lf 2089201)) (node (node (lf 151736094490645) (lf 139654083887216) (lf 151736094490645) (lf 151736094490645)) (node (lf 11511308765289616048152) (lf 7674692301558441803812) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510223393) (lf 3440955)) (node (node (lf 158336117121048) (lf 1022418280549646358) (lf 158336117121048) (lf 158336117121048)) (lf 12819341473) (lf 9224444023323630321834) (lf 95669054717996)) (node (node (lf 3959791659) (lf 1044959920737026108) (lf 3959791659) (lf 3959791659)) (lf 1663051) (lf 1859763) (lf 139652607492186))) (node (node (node (lf 112711552835723) (lf 126456051843126) (lf 112711552835723) (lf 112711552835723)) (node (lf 6863008549520194945170) (lf 7674674279463350894614) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1117015867454570696) (lf 3211529)) (node (node (lf 3825410071) (lf 124807724097604) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 6936804530807277813808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7046996005) (lf 3244369)) (node (node (lf 3020234789) (lf 1022408385615937568) (lf 3020234789) (lf 3020234789)) (lf 855787295642878112) (lf 1957999) (lf 131953073193006)) (node (node (lf 33538393350181) (lf 1022439175700070488) (lf 33538393350181) (lf 33538393350181)) (lf 130306155323533) (lf 8121147495) (lf 8486313016404165951532))) (node (node (node (lf 2214731789) (lf 117661435084876) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 7231916398394055458848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9224371956382669815962) (lf 3326229)) (node (node (lf 14563942553) (lf 1022439170599796748) (lf 14563942553) (lf 14563942553)) (node (lf 1423205656064065580) (lf 7969930291925018607676) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 8121032807) (lf 3359083)) (node (node (lf 100617059360931) (lf 1022420480512458788) (lf 100617059360931) (lf 100617059360931)) (lf 13691846853) (lf 62129454063665) (lf 131953610063926)) (node (node (lf 8707709974640019669132) (lf 8191147079233580695564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7584096337) (lf 2039929) (lf 139649520484396)))) (node (node (node (node (lf 598033) (lf 136351119769646) (lf 598033) (lf 598033)) (node (lf 62125695688721) (lf 6789122476433113088020) (lf 62125695688721) (lf 62125695688721)) (lf 14698569875) (lf 8389500989)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 7969930276531855818784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1144037465621479638) (lf 3457325)) (node (node (lf 12684894357) (lf 1022413882368851988) (lf 12684894357) (lf 12684894357)) (lf 69823216672815) (lf 2056429) (lf 3375485)) (node (node (lf 11879653543) (lf 1044959919931719728) (lf 11879653543) (lf 11879653543)) (lf 7047094345) (lf 2056437) (lf 2031736))) (node (node (node (lf 13624254603) (lf 136351522422836) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 8191327227616722354196) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061571222) (lf 2072817)) (node (node (lf 98966248267922) (lf 9371927891819419615318) (lf 98966248267922) (lf 98966248267922)) (node (lf 16711622839) (lf 6789194543922755797030) (lf 16711622839) (lf 16711622839)) (lf 15101321433) (lf 3244351)) (node (node (lf 15100813465) (lf 1022435872735952918) (lf 15100813465) (lf 15100813465)) (lf 1564857) (lf 7584194637) (lf 112161729380396)) (node (node (lf 3959775267) (lf 1022425980218163268) (lf 3959775267) (lf 3959775267)) (lf 6107521035) (lf 8389599349) (lf 131956831289446))) (node (node (node (lf 918828891648401546) (lf 9298239977124063477814) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 8191291199919214952470) (lf 31339638464533) (lf 31339638464533)) (lf 1117015867454455960) (lf 3326217)) (node (node (lf 5972893717) (lf 1022401787203895308) (lf 5972893717) (lf 5972893717)) (node (lf 105015911276699) (lf 7305793455477668479024) (lf 105015911276699) (lf 105015911276699)) (lf 1892455) (lf 3391835)) (node (node (lf 99517413499043) (lf 1022421579755667488) (lf 99517413499043) (lf 99517413499043)) (lf 13356277955) (lf 7584210991) (lf 102266661453876)) (node (node (lf 90673421238059478307651620) (lf 5903597691702104670220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1062963875027697804) (lf 8523800663) (lf 8264979109117012951084))) (node (node (node (lf 5436088337) (lf 131955086458956) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 8191147090228696973344) (lf 34638441930791) (lf 34638441930791)) (lf 8389402701) (lf 3277079)) (node (node (lf 1270064574753816586) (lf 1022399588314824718) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 16980091067) (lf 7969930293024530235454) (lf 16980091067) (lf 16980091067)) (lf 66528037642313) (lf 3285391)) (node (node (lf 819750800968704162) (lf 1022435873675477028) (lf 819750800968704162) (lf 819750800968704162)) (lf 127008023060679) (lf 16175194345) (lf 1523770)) (node (node (lf 34637904994343) (lf 6493974567954688507918) (lf 34637904994343) (lf 34637904994343)) (lf 123709085556937) (lf 16712130793) (lf 9298140892434703007788))))) (node (node (node (node (node (lf 548875) (lf 9372080991117006307372) (lf 548875) (lf 548875)) (node (lf 105015240155303) (lf 8191102044336818536462) (lf 105015240155303) (lf 105015240155303)) (lf 1080987069898653840) (lf 16711884985)) (node (node (lf 14026940559) (lf 9298122895628379537484) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 7969822190140798730272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 69825498701915) (lf 3211553)) (node (node (lf 14698373275) (lf 1022420479036063758) (lf 14698373275) (lf 14698373275)) (node (lf 1548461) (lf 8560226106682844512324) (lf 1548461) (lf 1548461)) (lf 1080992019110232232) (lf 3482023)) (node (node (lf 2751782949) (lf 1022431475763118118) (lf 2751782949) (lf 2751782949)) (lf 126458200129735) (lf 16175177905) (lf 138550948364346))) (node (node (node (lf 1384601) (lf 8486322028001467220020) (lf 1384601) (lf 1384601)) (node (lf 11216124826914795094032) (lf 8191075026037589147668) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 48934106488855) (lf 14093884496544902529086)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 8560289137286418513952) (lf 66524279136309) (lf 66524279136309)) (lf 6510338129) (lf 3424567)) (node (node (lf 103364831690900) (lf 1022431474555158548) (lf 103364831690900) (lf 103364831690900)) (lf 12819292335) (lf 1958091) (lf 3506557)) (node (node (lf 15637749925) (lf 1022439173552586808) (lf 15637749925) (lf 15637749925)) (lf 15638012103) (lf 2023651) (lf 126458199326806))) (node (node (node (lf 1155085) (lf 9298167918430513791028) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 7010483406417541988374) (lf 12148170915) (lf 12148170915)) (lf 66526963769369) (lf 1974497)) (node (node (lf 118209782145171) (lf 9298167939321234718810) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 7674701309857208188966) (lf 16711622825) (lf 16711622825)) (lf 123709622460577) (lf 3260741)) (node (node (lf 11476967587) (lf 1022407285701640218) (lf 11476967587) (lf 11476967587)) (lf 12685025441) (lf 8389501005) (lf 138550008840236)) (node (node (lf 11745452195) (lf 1022431477910601798) (lf 11745452195) (lf 11745452195)) (lf 14698504331) (lf 958517) (lf 138555109113976))) (node (node (node (lf 11678122127) (lf 123157785346106) (lf 11678122127) (lf 11678122127)) (node (lf 101716973740197) (lf 6936714450018637217824) (lf 101716973740197) (lf 101716973740197)) (lf 122610245066907) (lf 3211535)) (node (node (lf 10805780631) (lf 1022418279878557708) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 8560289146082511536176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870068535266394310) (lf 3391845)) (node (node (lf 98967590576290) (lf 1022435873407041568) (lf 98967590576290) (lf 98967590576290)) (lf 14161633475) (lf 909359) (lf 138550545711156)) (node (node (lf 97318390243469) (lf 6789122472035066576908) (lf 97318390243469) (lf 97318390243469)) (lf 6376005647) (lf 16712130743) (lf 9298077842039919706156)))) (node (node (node (node (lf 1597579) (lf 100067235512366) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651750) (lf 8191291195521168441358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6107619411) (lf 1040507)) (node (node (lf 14027071633) (lf 123159664394326) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 7969840204539308245024) (lf 101717107859607) (lf 101717107859607)) (lf 6376087639) (lf 3195173)) (node (node (lf 10805797013) (lf 1022435872199081998) (lf 10805797013) (lf 10805797013)) (node (lf 139100905971885) (lf 8191327260602071187536) (lf 139100905971885) (lf 139100905971885)) (lf 909421) (lf 3375481)) (node (node (lf 3288670245) (lf 1022420481317765168) (lf 3288670245) (lf 3288670245)) (lf 5436416071) (lf 16174948529) (lf 131955086458956))) (node (node (node (lf 1138699) (lf 9371783757939645825076) (lf 1138699) (lf 1138699)) (node (lf 11879686313) (lf 6789194534027151147028) (lf 11879686313) (lf 11879686313)) (lf 122610110881991) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 8560081973902582349860) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332689952801) (lf 3309881)) (node (node (lf 1318945) (lf 1022405086409916438) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 2056395) (lf 3441023)) (node (node (lf 8560118009301034123428) (lf 1022431477239513148) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14564335817) (lf 2056403) (lf 126458467762266))) (node (node (node (lf 1207006484530069517) (lf 9298276004821570879540) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12282388627) (lf 6789194535126662774806) (lf 12282388627) (lf 12282388627)) (lf 136904298930391) (lf 3514795)) (node (node (lf 117659959222418) (lf 9298276032309361573990) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638710399027) (lf 8560226090190170095654) (lf 34638710399027) (lf 34638710399027)) (lf 1892579) (lf 3293511)) (node (node (lf 12013887651) (lf 1130525562596212762) (lf 12013887651) (lf 12013887651)) (lf 1515697) (lf 16980484301) (lf 1425454)) (node (node (lf 12550758539) (lf 1022435876628267088) (lf 12550758539) (lf 12550758539)) (lf 5436448781) (lf 138555110105268) (lf 98967589650476))) (node (node (node (lf 2214731791) (lf 9298167921729048674362) (lf 2214731791) (lf 2214731791)) (node (lf 6936804533563976614036) (lf 7010510433512864399392) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1126021967331868826) (lf 3195157)) (node (node (lf 12416393365) (lf 1022425976460066828) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860077) (lf 8191291218610912624696) (lf 68723570860077) (lf 68723570860077)) (lf 9076870067985174806694) (lf 3408231)) (node (node (lf 10846928735012546469922) (lf 1022408385884373028) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 112163609419970) (lf 16040911023) (lf 1490998)) (node (node (lf 6936768500368374268044) (lf 8560009903114404757516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510223437) (lf 16577781975) (lf 131952938975276)))) (node (node (node (node (lf 106663500726410) (lf 119858445107246) (lf 106663500726410) (lf 106663500726410)) (node (lf 1450033) (lf 6789077440436839301140) (lf 1450033) (lf 1450033)) (lf 14430134467) (lf 2089211)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 8191210140623480274976) (lf 135802505322647) (lf 135802505322647)) (lf 140202699612375) (lf 3227943)) (node (node (lf 12684845205) (lf 1022401787740766228) (lf 12684845205) (lf 12684845205)) (lf 34638576148527) (lf 13355992209000642461738) (lf 3473785)) (node (node (lf 7046832169) (lf 1022435874480783408) (lf 7046832169) (lf 7046832169)) (lf 5973286981) (lf 974899) (lf 1835104))) (node (node (node (lf 9597722763) (lf 119858847760436) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 7674692292762348781588) (lf 16174686353) (lf 16174686353)) (lf 122609976631447) (lf 2089185)) (node (node (lf 10268876947) (lf 138555109113976) (lf 10268876947) (lf 10268876947)) (node (lf 12416639157) (lf 8191201135623248773156) (lf 12416639157) (lf 12416639157)) (lf 53332287299617) (lf 3522875)) (node (node (lf 158336117121040) (lf 1022424877619511318) (lf 158336117121040) (lf 158336117121040)) (lf 1564861) (lf 1941613) (lf 98967589650476)) (node (node (lf 3154468899) (lf 1022424880303865918) (lf 3154468899) (lf 3154468899)) (lf 630859) (lf 1728691) (lf 131956428636256))) (node (node (node (lf 11611021453) (lf 131953610063926) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 8191183113528157863958) (lf 1482805) (lf 1482805)) (lf 1008925627905540248) (lf 3227913)) (node (node (lf 5972893719) (lf 1022395190134030348) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 8560118009296671146032) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1603345246266916932) (lf 3178841)) (node (node (lf 3557138469) (lf 1022413883174158368) (lf 3557138469) (lf 3557138469)) (lf 4765294659) (lf 7584211047) (lf 138550143057966)) (node (node (lf 26941055082509) (lf 1130525566756962392) (lf 26941055082509) (lf 26941055082509)) (lf 1062963875027697860) (lf 8121147479) (lf 9297969755648862617644))) (node (node (node (lf 3288473613) (lf 119860458373196) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 7305703374689027883040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510305357) (lf 3162391)) (node (node (lf 14564139161) (lf 1130525561656688652) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 8191291220809935880252) (lf 12685107381) (lf 12685107381)) (lf 66528037642343) (lf 3391851)) (node (node (lf 127005338427555) (lf 1022424878559035428) (lf 127005338427555) (lf 127005338427555)) (lf 1630279) (lf 13577312605488510992464) (lf 138550679928886)) (node (node (lf 8707709976289488437388) (lf 8191201122429109239820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 62128917192781) (lf 66527500640313) (lf 8043744281021662281772)))) (node (node (node (node (lf 1188989886728962064) (lf 138550143057966) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 62125695672337) (lf 6936696429023057936404) (lf 62125695672337) (lf 62125695672337)) (lf 1761367) (lf 14020088513050675347516)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8191291205416773091360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 139653010940122) (lf 3211569)) (node (node (lf 12684894349) (lf 1022418280415428628) (lf 12684894349) (lf 12684894349)) (lf 1432213954964668462) (lf 1941707) (lf 3391869)) (node (node (lf 12416524455) (lf 1022420481854636088) (lf 12416524455) (lf 12416524455)) (lf 7047159881) (lf 2007267) (lf 2064508))) (node (node (node (lf 10403045515) (lf 138550545711156) (lf 10403045515) (lf 10403045515)) (node (lf 3691405347) (lf 6051252714582900473878) (lf 3691405347) (lf 3691405347)) (lf 9076770979996205891734) (lf 2072801)) (node (node (lf 1252030384833749010) (lf 9371954913417183887446) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 136901614297257) (lf 8191147093527231856678) (lf 136901614297257) (lf 136901614297257)) (lf 15101321425) (lf 3277119)) (node (node (lf 1319057) (lf 1022439171270885398) (lf 1319057) (lf 1319057)) (lf 1564849) (lf 7584194605) (lf 1409068)) (node (node (lf 11745468587) (lf 1022431477776384068) (lf 11745468587) (lf 11745468587)) (lf 13758980291) (lf 991349) (lf 138553901154406))) (node (node (node (lf 1171471) (lf 112162668904506) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 8191327228716233981974) (lf 33538661720085) (lf 33538661720085)) (lf 1794139) (lf 3195149)) (node (node (lf 3825475609) (lf 1022405085738827788) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 8560172052492199690288) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 57731273252903) (lf 3277149)) (node (node (lf 99517413531813) (lf 1022424878290599968) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 8523735143) (lf 1474612)) (node (node (lf 90673421238057828838834188) (lf 6493893502061884063756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1062962225558880396) (lf 8523800631) (lf 9371783753541599313964))) (node (node (node (lf 5436219409) (lf 136353133035596) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 8560081971703559094304) (lf 34638441930775) (lf 34638441930775)) (lf 191321466421324) (lf 3293463)) (node (node (lf 12550627475) (lf 1022405085873045518) (lf 12550627475) (lf 12550627475)) (node (lf 12685107381) (lf 8191291221909447508030) (lf 12685107381) (lf 12685107381)) (lf 66528037642281) (lf 3375473)) (node (node (lf 1035923583082487970) (lf 1022439172210409508) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 127008023044291) (lf 16175194321) (lf 119859250413626)) (node (node (lf 26941189316623) (lf 6789122473134578204686) (lf 26941189316623) (lf 26941189316623)) (lf 132505178579145) (lf 16712130777) (lf 9371927868729675431980))))) (node (node (node (node (node (lf 286739) (lf 6715425586424339398702) (lf 286739) (lf 286739)) (node (lf 97318524477583) (lf 7674638246268285353998) (lf 97318524477583) (lf 97318524477583)) (lf 1080987069898621072) (lf 136904835801273)) (node (node (lf 10805715085) (lf 9298194953222417596492) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 8191183119025716002848) (lf 101717107957911) (lf 101717107957911)) (lf 6510338135) (lf 3244321)) (node (node (lf 120409073868947) (lf 1022424877082640398) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091053) (lf 8191327254005001420868) (lf 16980091053) (lf 16980091053)) (lf 1117020816129196200) (lf 3359091)) (node (node (lf 3288670247) (lf 1022435873809694758) (lf 3288670247) (lf 3288670247)) (lf 126458200121538) (lf 16175145169) (lf 1671244))) (node (node (node (lf 1646745) (lf 9371765743541136310324) (lf 1646745) (lf 1646745)) (node (lf 11879702701) (lf 8560009907512451268628) (lf 11879702701) (lf 11879702701)) (lf 52232641372183) (lf 14093884496544902398014)) (node (node (lf 12013756563) (lf 138553498501216) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 6789194542823244169252) (lf 66524279136297) (lf 66524279136297)) (lf 6510338081) (lf 3211577)) (node (node (lf 103364831690892) (lf 1022435872601735188) (lf 103364831690892) (lf 103364831690892)) (lf 17114325175) (lf 1958059) (lf 3359103)) (node (node (lf 12416589993) (lf 1130525564609478712) (lf 12416589993) (lf 12416589993)) (lf 14027399365) (lf 2023635) (lf 138552827412566))) (node (node (node (lf 1206988890464952330) (lf 8855473082258443518004) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12148170899) (lf 8191075027137100775446) (lf 12148170899) (lf 12148170899)) (lf 12691792317210438467608) (lf 1144052860462170336)) (node (node (lf 100065759912082) (lf 9371954915616207143002) (lf 100065759912082) (lf 100065759912082)) (node (lf 16711622809) (lf 8191210143922015158310) (lf 16711622809) (lf 16711622809)) (lf 15101272225) (lf 3342661)) (node (node (lf 12013838499) (lf 1022418280818081818) (lf 12013838499) (lf 12013838499)) (lf 1548465) (lf 8389500973) (lf 98967723868206)) (node (node (lf 12550791339) (lf 1022435875957178438) (lf 12550791339) (lf 12550791339)) (lf 1679437) (lf 16980582645) (lf 6715398563727063498796))) (node (node (node (lf 11678113930) (lf 138550948364346) (lf 11678113930) (lf 11678113930)) (node (lf 101716973625493) (lf 7010501426313609642016) (lf 101716973625493) (lf 101716973625493)) (lf 122610245001371) (lf 3244303)) (node (node (lf 12416393367) (lf 1022420478901846028) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 7674692312553558081592) (lf 1548349) (lf 1548349)) (lf 9076870068535266394278) (lf 3424613)) (node (node (lf 98967590600869) (lf 1022439171941974048) (lf 98967590600869) (lf 98967590600869)) (lf 8338874188302428700867) (lf 16175194343) (lf 139650057355316)) (node (node (lf 103915728511117) (lf 7674566187574735667212) (lf 103915728511117) (lf 103915728511117)) (lf 6375923727) (lf 17114783975) (lf 117659287601196)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 8191327224318187470862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6107586627) (lf 1007707)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 8191201133424225517600) (lf 135802102669463) (lf 135802102669463)) (lf 8523604059) (lf 3227941)) (node (node (lf 10805797005) (lf 1022439170734014478) (lf 10805797005) (lf 10805797005)) (node (lf 16980091061) (lf 8560262142076933308496) (lf 16980091061) (lf 16980091061)) (lf 892971) (lf 3408249)) (node (node (lf 3825541157) (lf 1022424879364341808) (lf 3825541157) (lf 3825541157)) (lf 5973286983) (lf 8892402629997261095088) (lf 136353133035596))) (node (node (node (lf 1006739467) (lf 112162266251316) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 6936768486617095995412) (lf 11879686289) (lf 11879686289)) (lf 135804653084887) (lf 2089213)) (node (node (lf 1243022086067363858) (lf 136355548954736) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 94300641405253634983526424) (lf 7674674287159932289060) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 6510288977) (lf 3359035)) (node (node (lf 158331889188880) (lf 1022407285433204758) (lf 158331889188880) (lf 158331889188880)) (lf 140200551833775) (lf 2056363) (lf 3473791)) (node (node (lf 1400875) (lf 1022439173821022268) (lf 1400875) (lf 1400875)) (lf 15638077641) (lf 2056371) (lf 131956025983066))) (node (node (node (lf 11610988683) (lf 9372080995515052818484) (lf 11610988683) (lf 11610988683)) (node (lf 12550824099) (lf 8560081966206000955414) (lf 12550824099) (lf 12550824099)) (lf 136903762043081) (lf 3383707)) (node (node (lf 1677910037) (lf 9372081023002843512934) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 8191327237512327004198) (lf 34638710399003) (lf 34638710399003)) (lf 1859779) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1044959918455324698) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1515681) (lf 16980484269) (lf 119858445107246)) (node (node (lf 6862972516324592599178) (lf 1130525566220091472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5167947789) (lf 2023543) (lf 8043591158634331406380))) (node (node (node (lf 3288473615) (lf 9298276008120105762874) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759972) (lf 8191102054232423186464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1126021967331803290) (lf 3277077)) (node (node (lf 14563877013) (lf 1022431474018287628) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 8191327247407931654200) (lf 68723570810925) (lf 68723570810925)) (lf 1908841) (lf 3424615)) (node (node (lf 10847144907794660253730) (lf 1022413883442593828) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 13423386818) (lf 17114718383) (lf 117659958689846)) (node (node (lf 8707709976289488486564) (lf 8191093036038052151308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7583965261) (lf 16577781943) (lf 136350985551916)))) (node (node (node (node (lf 204817) (lf 123156980039726) (lf 204817) (lf 204817)) (node (lf 62125695688749) (lf 6051252713483388846100) (lf 62125695688749) (lf 62125695688749)) (lf 14430134419) (lf 2056411)) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 8191237162221244547104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1144037465621479638) (lf 3260711)) (node (node (lf 12684845197) (lf 1022405086275698708) (lf 12684845197) (lf 12684845197)) (lf 69823216705591) (lf 1958125) (lf 3187075)) (node (node (lf 7046897705) (lf 1022439173015715888) (lf 7046897705) (lf 7046897705)) (lf 7047028805) (lf 13651140118578578735154) (lf 1884262))) (node (node (node (lf 10403029131) (lf 123157382692916) (lf 10403029131) (lf 10403029131)) (node (lf 8855234388183685070992) (lf 7969930269934786052116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 135804653068439) (lf 16980582641)) (node (node (lf 12147925139) (lf 8265123247394833252438) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 7674701308757696561188) (lf 101717107974297) (lf 101717107974297)) (lf 12986944728738332016672) (lf 3244349)) (node (node (lf 1297089471455625232) (lf 1022425977131155478) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 12819308721) (lf 925805) (lf 100067101294636)) (node (node (lf 3959808043) (lf 1022431477373730878) (lf 3959808043) (lf 3959808043)) (lf 745547) (lf 9224480056518695862450) (lf 136354475212896))) (node (node (node (lf 13758505101) (lf 138550679928886) (lf 13758505101) (lf 13758505101)) (node (lf 33538930286629) (lf 8560117995003019984918) (lf 33538930286629) (lf 33538930286629)) (lf 1117015867454570648) (lf 3260681)) (node (node (lf 2214797333) (lf 1022398488668962828) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 8191201142220318539824) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1603345246266916900) (lf 3211609)) (node (node (lf 10773132750418941878306) (lf 1022418281220735008) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5033730115) (lf 8523751535) (lf 139649654702126)) (node (node (lf 33538393350157) (lf 1044959922616074328) (lf 33538393350157) (lf 33538393350157)) (lf 936861435992506508) (lf 8121147447) (lf 9371756731943835041836))) (node (node (node (lf 5435957261) (lf 123158993305676) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424645268) (lf 7674638256163890004000) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8389402715) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 1044959917515800588) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 8191327249606954909756) (lf 12685107373) (lf 12685107373)) (lf 8121098345) (lf 3441003)) (node (node (lf 127005875298467) (lf 1022425978070679588) (lf 127005875298467) (lf 127005875298467)) (lf 6912925767) (lf 13577312605488510992432) (lf 139650191573046)) (node (node (lf 1433647) (lf 8191327223218675843084) (lf 1433647) (lf 1433647)) (lf 62128917192777) (lf 13872496543863466164312) (lf 9371909854331165917228)))) (node (node (node (node (lf 1253521) (lf 139649654702126) (lf 1253521) (lf 1253521)) (node (lf 11215841098488869093392) (lf 7010483405318030360596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 52232775721043) (lf 1139548161054703804)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8560226086891635212320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 139653010940118) (lf 3244337)) (node (node (lf 12684796045) (lf 1022420479438716948) (lf 12684796045) (lf 12684796045)) (lf 12819325111) (lf 1941675) (lf 3416479)) (node (node (lf 15637749927) (lf 1022424879901212728) (lf 15637749927) (lf 15637749927)) (lf 13490512069) (lf 2007251) (lf 2080894))) (node (node (node (lf 13624270987) (lf 9298122882434240004148) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 6125039690877872898070) (lf 3691405331) (lf 3691405331)) (lf 9076798001593970114710) (lf 16712081633)) (node (node (lf 1252047977019793426) (lf 9298194958719975735382) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 136901614297241) (lf 8560081975002093977638) (lf 136901614297241) (lf 136901614297241)) (lf 123710025113761) (lf 3350935)) (node (node (lf 1843361) (lf 1130525562327777302) (lf 1843361) (lf 1843361)) (lf 1564833) (lf 1024109) (lf 117659287601196)) (node (node (lf 11611234467) (lf 1022435875822960708) (lf 11611234467) (lf 11611234467)) (lf 14698520779) (lf 8121131061) (lf 136355548954736))) (node (node (node (lf 1215997189231337482) (lf 9150503897146556252218) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 93091568025198314593337380) (lf 8560289131788860375062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6376087579) (lf 3244301)) (node (node (lf 5972959257) (lf 1022407284762116108) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 8560181059691454447664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13208400242012188368966) (lf 3318163)) (node (node (lf 810742502202319010) (lf 1022425977802244128) (lf 810742502202319010) (lf 810742502202319010)) (lf 14161584323) (lf 909415) (lf 117659824472116)) (node (node (lf 97318390292645) (lf 7674485122781442850828) (lf 97318390292645) (lf 97318390292645)) (lf 1062963875027648652) (lf 17114800375) (lf 112161729380396))) (node (node (node (lf 9731956877) (lf 138552156323916) (lf 9731956877) (lf 9731956877)) (node (lf 31339772698647) (lf 6936804522011184791584) (lf 31339772698647) (lf 31339772698647)) (lf 1826911) (lf 3326231)) (node (node (lf 14698111123) (lf 1022407284896333838) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 8560226103384309628990) (lf 12685107373) (lf 12685107373)) (lf 132506789404873) (lf 3408241)) (node (node (lf 1035927981128999074) (lf 1130525563267301412) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 117661167575234) (lf 16175194289) (lf 123157785346106)) (node (node (lf 61026184060967) (lf 7674566188674247294990) (lf 61026184060967) (lf 61026184060967)) (lf 123709085556881) (lf 16712114393) (lf 9298167914032467279916))))))
set_option maxRecDepth 524288 in
private def p18098 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xefc5ea4be78622187a5f2c3090c3d2f8e0e082dc97c3090c2db4bdf83822f625eec15b03dd2f6e1df846a97b30bd45a94bd786421ca25eac55100b20f6a5b6cb6d0c392f4e2b684e497a3041417c8b16979f02845a8401d86d61afc00e470d8dce1c325e6c2a304dd2f2e01e8060979302845e3c0e7018d2f160d58504978716f427985f8977707041714b6985fa0b8a5b3c52705c12d961088213038a05fa58ac6990ca51ca60e382dc80cf00f4033471f8ca61a64112465b8cb60daa38cc03d00c51c5e04280648e2706840b3471183521412385c22f045a00aa383c4430bed1c160db82d68e07185c5b346fb8c2e2c52202c31708091b4630886d08df3152c5dd46f78aa22da2375c31516c9189e30686268dcb1c7c37245978e52165a373c7290dd51b1637d86c48d2f1bec34b46918df61a42330c6fb0cc119a637d86688d971bec36540098e16002234ac70b0d2919e638586788dbf1c1437c46cf8e0a1c0a363c7130e211a8e38986a28d871c4c37346bf8d7e1b1a35cc6bf0d9d1a8636f86b88d331b7c35046938dbe1a6232dc7190d85196638b86928b2f1c1c2cb45158dee145200ec65b0039194e32c801c8ca3194c00e46498ca20072004c649001113660a884d885a3184416842d78c220b5a169c61105a50b5630882d48c53183431444638c1e118a5dec4cf17792e162a88b84973f06f45cf4b538c322d4a5a4c199169114260d585088c5b185431645038c2a140a237c61708dd11b630b846c85cb186417244738c2e11ca235c61708d511c630b8470829f13440a74367899e0d9a276c4cd09d913ae26684ea89d3133427444e7899a139a272c4cd09c90b7630c82dc85bf186416f42e18c320b82171c61905c52c963058b248c3f184c30f4b8f8c2e2e3a5e0c383099e0d8c2db4bbf8a5607340e585b7082b105420b8014917f1574270403f810a00fc03142bf8bb2176c45f42bd857e0af25dec3a307520d9a15ec2bd0055193e305864e96c706dc18c8b62977708c40fa4b638ac61656305859496bb03645ae4b218b8214fc30ec60b0c391a6e382869a8da306dc59045958c3a2d8c2ca46af8e0a1b42327c64f0d5d2ee612985b68e131c4c2058708931706144c54bb3976600725dbc01d17660132374c7050dd11956385865500390816102817c8ceb1c5c33a46578cae00725dac13117532ea433c47dd8dae19b638c866c8fb70bac3ed47d78fae0bac3ee4bb3974e194a5d8c687026d2ebe23b847910ed22f604980be891b120c247848d117922de24888b69177121c45d4bad913e229c23a887e96ab03a4063465d96aa1972352c7130d492eae38987098e12165a331c6830e2e198a5d4c70b0d0d2e9e38c865c974b023401546578cae02c437d866e96b300745ac86d88d1f1c2c3474ba381ea00aa5d0c235046600aa5cfc2290ad208425cec41306c60dfa5cdc18d02ad2e5630b846f08da14945ca4b67971e11c4299841b0832070c0df80148e4f094412783bc8dc3184418b86e08d83023c01546b58d821ad2378c7050de11896308831716cd165639386af0c1a18942ca82d097332cc438d4b978aee08541064b958b4e18b25c9c10516592e462ec855d0c452e3e29485b108e12c660418062962f186458b82e31632093c1288b7a971b1a245c5cb5900392c5e30c85310396073458b46a98d0e1c2c3544b6b84922daa356c6df0d592e262ab86228df31be428a4b798c3216d4127825116f211ca38ec619020a11bc23685310b6a0b92325c64b0e392e1e1f785788c9f193c38d861c965f15445974b8583820bfc597c05903e1042630c8109078a2cbc30c81cd02120b8a370c5dd0c4d193632686e096b700745ad82b288af0284066445388a6009c22b4b838ac618342ee831b0c492e0630685d90aba18925bfc4cd09a205f2379c64f0de614525bec5150e361ca437946db8e3e1b6a5bdc3c516f30f0c00a43bd87820ef400a4b778dde1cb25bac4cf09a200525b9c71d0e3e1bfa5b8cb1b0df92dbe306862496db2d8c39346ef8e261bba37ac6f50a292dae2938523063e0b725b4c05903e52d9e11d82d096cb06dc11d82d68c4718343114b638e521c6a5b0c17b0ada05fa5afc09901752d76158801d16b71aac5acc6fb0cad2d5e1ad838084ef06640a1816284db09b42d0827696ab1c64342409d813e02742db4b5384860b725a8c0c70be203225a7c24105352c4e2f78b12969b16a42da843896972d2c538819714f92d2e0c9819515112d260a18160870b2d14299861702150d861b08385168f0e7c1d083d4968b18640e08532968706740154b4183260ab259fc4670a652cf61df853296770e842034b39874a00aa59bc119023a09d2284c3af0c06161c284468d8e321a3259ac199028605fa364c7170d910b1e1fd802a858b0b14163802a9667007c22a4b318e521aba202c60d0476177416b8b230c491006200802308092cbe2da8472962b2c542394b2d8c32070417b82e0860f153c18381f0963f17142a18b1e9657185c1df84709653184c2a683bf0c3e167c2384b27858609c2592c5c30a8e0bbc30e4b238e561ac638f86b0964308e41684b1f82aa136258ec61905f20b7237ac71f0de92c6e3948726963311c42da82e2962f11c458ac41908360052589c4cd0ada05e4276436186c20e1a281c5eb0c59140628080290a05) (ReplayFast.packedGroup 6 0x100269ac6710d5a0aca0fac0f308b507b60f6851f03e930fe06086d78cfe0de2224c449187e1b5a362c6c5088d34ce07a8607059134c61d283809a5f0f545d64d2d874a0e0a65fccbf025d34ae1d484549a5300c40244bb581a22ed405f4cfd8d5a19f2620c0cf188233f2693cc7301911aa609786a9056104de342813684d30264064426584d209942db4c43974e310a692c0d904b22d04633cc670165348e1e78048995f0eb4657435d86ba0db2690c3550039347e13281629a3b06ac2834039807200ec29943ab87560dba0afc19902bd3136043802a98930eb46244baf8b761872186c30d18992eb65d78bad112e11ec43a4baf975e2eb268dc0950ce5346621280be9a2f025412d80ae99f7062467d4d1581d210c406446538ca61ab415641718d2605c2689c36f002202ea3eec0d1012e2ed405e443581621f7422340a5886a02940644d1181422d52599c023166530f60678c3c9a1f101c2018d0d8a920f72685c395171500ce019805e9a0f00f45ba499d8a56341a4b8c2b91289247e48f8971133a097448e4d0980da242a683c1f319de07c2682c57312c1340e48b80db12c92f9e2a7859d17cd340612c80d9015d33fe0678cfd812602f267dc27b055933a60558b74931733a44e1839313a125b64b6898b130133e612e81568b1316242804cf78c761402493c0df01ae249a671c28d02fd01fe03f8ce299eb2e2c2fa86ab056533ce0398cf18062011a677c4d1185933b6077845a99d701f4037890a9097212c424491f99d6247c12b891899d7096412d897292db06440c5896c99d30e6c1cb89bc99cf01cc03d88ee988719b46214ce584ce2512671c03500c1331e2b98cc699930e8c6644bc58b162f125b8c53716e1338627888aa99bf21f42798878909713c44254cdd89e6211a66dc0470cbb19740984cbf98c21a0a4a2c4d1197d232627984f7119124564a3894504b6245266cc4d312b9335e06880be99ab1334279888e99a716942d884cd099e0e0421e4cd18762141a661cccf19862592667c4b309622732666c4d1034a058a665c4cf06dd332626684cf085a0e0a663c1fd0441331613f892c998712bc4b04409874e0dba1e8c3a701160f442044cc18116100a65fc1a302c522de310848d116d27264ab895104b6245a49ec9c913a6109449e4cbd813632ee01b8b749973009c0128504996f0ebc2c58cb5811e101a659c10301fe0052658c5570ba22dba5accb59088d094e0a58252995f023420146c58d8a1b62656c66d015d2d7e0ce817e95af038c5af415f8286057a127c24f03960b7255ac55103e513562de84d493eb27d455a81d515ad32ae2c6835299530efc2374b798b6a2de2653c5310396073437d4ca58bba2dba651c00f02c5328629f84f31799327e2f2829a993b2db43114c9b892a18b264cc0e70195325e39186cf0ae92de623983c516f132562098438976319545d8473189ee17da17dc2fb18111ad635a873116dd0c06180826e8e1f1c3c26b449389262f6a649c075043e011c5d3869c8e1b17dc38684de99232dbc28882d0991f1b1c3804c8d8bda1392645c24905b932261d58372990f09042db4c8583660b42641c4ef042a15da5b8c5570ba213dc5b88b6e979b1cbc39686e90d8e135c2fc8151179931f663e872e99031b9437f4c2398461cb226ac4f709a91c3e372870e980f1ba46034c7f848e02dc13841c383ea07c40ad81c3002931f6367857698f7169c3044c798b860bac30e44d986d2136263bc41316552dc65b8857498eb1fac3f484770fe131ce05280a30b6d31c62b6820c98df31843244c6d8a2e14941ec45e18a0a178428543df87be14741eb4c6b849e072c1714c69815e0ab4633c6ad0ce119ce1c58355016219cc1b54c6589ba05ba631c0e7033a0a341644c618cea02f262fc51f0a620f6a35cc267017519fe35c867e98bb15ac31642218ca61a641104c5b8116101a62cc0bd000e05b262bc5170a4a0f6a35fc7ef08861f9a339c6bf0ce500860148021080d31561c8865498a709046144c518bde15b40bc84e6989f147429881ee989b153c14fc5cb0c3d0a5e14f85a9052d312e06d8093084a0302624c4c30811309e03f8c26814f029c2db4c47812602c2622c14702c5310e0578001008d0a1e14782870b6d310633b8c3f8cda02c261ec093187702c43358675117930e60b886590d150d6e1ad836e8ccb2e9c33246818b0e101a07dc09701f602fc33c8680986f2e9c0244c35806a01fc0314c338b66169414e4c3196de30be59182d0985b06840b14c2b83460582614c5e50531309e01a805a984b228423b889898471b1c2fc4c218b8a16f441d4c1f95ee2bcc2568a8c983b01bc0368a76983701ec03889fa98330e644e84987938e261c26e89d685170a2c0654c178d8e1cb20abc14102ad07960f28160982b0dd41f44c138d460982608c1911715303e124831f05bd30362e88626981705e41504c0984920c7c16e4c0782a2135a602c1550b8a135a368c2eb0da1300e17b8be29803092c0be4bff837a07c216cc2d90b6d17862f084ec97f70c845fd4bfd81c6031a5fdc1c717b12fe602c8551037a089c0f84b8d971a04ba5fbc029004a116a593c5c9164d2fd629881f097e708ec1694bf1803e10225f7c24304e12d9e5b3862c97770bfc5dd4bed803e116a5f5c32317bd2c5e0828b1697d3)) (q (ReplayFast.packedGroup 6 0x18962868b6c8a231c6c2888b310c4932362b68c8c9be70efc6a74df18d0604ca6f7c0bb004a058a375c0f90dd5367627b8d9c9b7f033422b8dbe9af713dc6bd4ded8d46097a645cc8b09d9315e28b8c5707ba0e9c2034deb803e08da6f4c2311709304e60987209b8f0c6c6e34de7877e35842cf846a96470c5c11d846b08e211fc07c8b230c4d37960d986b4826b0c0c13841338266005c09a4175838a05d26f1c49518b90ed60db83b49bc315a459e4b2396460b5a6d7cd11087d05ae0b58dae9bbf17445c44ddd84721744618c3190ac606dc61846f38a6208422b2c241056a0a621dac565076a1bca394c5690c2e15243944db5876e36d25d4cba90185376e29381f09bb3040c1e28472991313cc45f4b9f8a9607c237cc2310a962e7c0de8c8889b3136437c4dd7820a303e17c8c0e9bab326c2928d4a981706f41138c0a9ba704940958037021537460828bba849b092c1264c89986a07c21b9cc8906e60e9c2c74dcf8bd216da6e6c413092a11ca6e5c53108e1326e2f48c9a9b9316a43164dc78ac62dba20dcb8f083611c26e2c19902f91e8e24887a29923155c29c8b6c8f731acc3968c908f571ee424787aa809700bc035804a98f315a463c4da980b2049a020c04102152d161df8d4a8e530efc5958b8f0837106420d8da90a651c9e12182fd0e511bde185824303822d1437b815b0e4d370e6ca83dc8e530cb439442b7848202e415b82708ad715ac2724dc18bd210e26dfc41b165536f61df83da977f17c45df4d8d87b636341ee4247848e36ee29485b6848f09141234c839aae16da0bac175190531ee2cf8c7a96d3090c5b44db98b4216a43044db7876a1b7a6dac5650dbd1a5e1f084de82db05b434b867a9b0715546c14db385fe2c5a6d8c14302f936be2aa84f50ba613820a7c1c5029d36b617e8b1698e30da463846638cc604c269ec03100e634f26d5c095015d301e27a85d30bf10cae1958c06977300440098bb89b5307240e2801498bf016462f8b2e9b4f104c2db424d849a00526d2c1790531368e2a6829e9b4314dc27b85749b3f0fbc2ba4d9d89aa320664085749b3705a41518298956b016409d8ab49b3315ac2f384e69b2f026c05d413b861604ec05c8d84956b149c62b8ab502ba0b1a6cac51d0a6207ca6c9c1c502ea053a6c8c10b013604aa197c56f065e140a6c7c05700a201826c6c3fb06dd362e008810a967b152459e4d898112016a6c3c15d04d9361602c812a970f15645c34d8389ea15da237c46d08de16d429882e2919713cc4654d818a6e13dc26a8c810aed35fe2ad8576994f03bc05d4c8b86fa0052638c3eb07bd1b9e37386fc981705e46384b558bde302a5a6cb4d16aa10fa603cc8b0a4e140a5bccca716f20b9210ac4f70b7a14dc63e8cb1042a1cbc60381ee97bb06fc5ee4d7d862e1db26bdc6e90d9e135c0e98576990715b41068c8309cd2dee29f85c109ad091e2da824716f611ca6bccd77196611b4237841b078a00526bbc419078611aa6bac3bf00b215441ee43ff84862eea163c3ff058d35ce29b84f70dd21b3c26a83cb0ae91aae1e183c51966005405b8124843709b462781ed022611c210ccc7d0432086c658872f0dd2135439686c718fa13dc2e88c230bee038468586ab1681308e27b8c23196135c62de85c1116935be0d5850a98fb155c29b8cb109ee31f25cbc56d18a205e42778b969adb14fc17585c3047235a65908b6d0e3614446b44c79837a152c2994c2d8b8a13dc6a144938826124a5ccc551156a30b40f84b6d96da2dba368cc7917321b42642c23905d232126a8c227046220626a1c2a50bae17e21b5c39506d5112606d84489a430e2c69040a981a602a2634c0d918d12efe30c8bbe8d6b177435a4bb5812e2ed268cc5d11a850b4611d82d0994b155c652404381b2010a180c2b506010c461888d509a2f036468b4cf981aa3462632c18519f12f0e0c58c64861f174c5e1429f861e0a7a68fc1a31a3d09a607182689a6706ac6994caf898a32ba0abc18502ad135629b84d4933b14644ce46b981da1ae2629c2b918a507960d081e4983b01c460e4c1b80fa306a145c0e705152fe61828bf8917f176445f48bd819e22f2102c19b04091bae30886ea86b70e7c1ad4d6b8752332a62ec5e718b92d5e1cf8b568d6b0c5c35a862485a306cc18b82d09aaf091c6ab4727877a1c9c07e82e2886b036c21a4bff81f21c0a114c22917fd35a659882d08a1b14342878c309acf17bc2764d658762116a5d1c1a71745358e1d7858b0352142a362c4af0d8935862a6861e9abf035432a4d5d810a1c626adc09501b602c26acc54b0b1d197632e80488087096c0594041808601042994d57848a005237dc0850805041e37d810700292e960728ba48d8b0e4c1e5836b8d8a0daa5f0c61917c12d165dd8b451aab040407e8b74860309041804d53899e13342d885a50872084e1d083808417084c293820a9aa3300c2a785a10c3d2fce39586b117e5353e23784710826127a6a6c249063e300a1ebc35b07ad352e209849508d5352615a8b4e9a8f0d442c74d458a7231e26a1c5bb193910160db84049883024c6204c47819e311a67ec07b17610abe27982b281530abc67e80bc814f02a40534049805e01ac0244d4183c214ca69fc0ef075a00aa69ec65d009134ee1d1802a9a730f1c0244d378ae2) (ReplayFast.packedGroup 6 0x11e417886b710a2002436f846107720eec5d5823d047d002628981b50372118c2078411001106c639e82f5162e1e4c5fd85110a7e1744306874d0ac606c43118db50e5d196e2ab856310310b1e17e82c686af17446ef8c170e610ab635982ad06ae196c35347538ea6172c3ce877b08ee36b43c947538ea61cac32587c908f62c843c3847705ce0bb43c980b90e791f262e5879c8ea71444384c5d10dc3158431145118b921e6a1fbc2ed0a210b0623b88a484cb0bb41fb8723164102e602c859f0b3a166c2cc8d7516562fa405c83a704ca0b0438446978d2e15d2135c5dd0a2102e6181805917d235d41d386e1025609ac05c87098e1607b2370c303027204f46c344e18e421b1c39186f10ba616e42d0859909c2366c2fc453b8ad214ea163c5510dc1086e15a83250e1104ee1d281a50a15010609f83030b3e16742cd8ab502763614020826b17d2086c11682c68e1316842cc8da48dc32ad437b423f847e002236ec2f505bd1b1645784f311511ad627b8ce08d4b22c427b88b48d2b0c0c09f83528cf30e8c1c146298c661272312c1971761186e33c869518b115e6017805e8ad70ea40418ba285cb0944172454d976633ca29dc6171679143e1928c0a89b3150c602447d828e347a232c5c1194110362de8bcc88070eb42014041827e0c1402c85511b0a049c04d80408817179c2b5440585d220121fac3291ba90d7e18a875286b3007c20142f380462fb2154c53709ee1cc464782a78ab20fcc2ba42a58f7a13d43e042838a762e1a11dc55907e636820ddc89b090a228a02ac05508c905be1f9857880ab06ec152805502de11ec3ef41bd88ee11ec3f0416f80aa06ec0b785bb054a0f1c31483170bae186c1ac87ed0d4a0efc30b823b0c221cbc3968bab08162cac591854d020603fc0d787c916ea37820b7c1bb054a0154250828318e901560dd847b0a7e0a9c2dd81bb050605bc2eb823b0c220bcc1af848b0dc20154397872d0e12153202ac5d7050606ec0b785bb054e0bcc1af853f0552128431086e10e5e1ba46a8887b1022152c2b481bd03e207bc02a815102b6135c6bc84ef09e6356443c84030742323424f435f89422eb2179c2f3077e2fa46ba83a706de0d7c59181af036e354459742f38aa201645fc853f08ee0b4c6e3872f0dd21acc1d983dd09b2226a169c47710290aa631482eb037605bc2eb847b05a220bc02c83bf17d235d41d3836f00260d7c1548b9885a311dc41a42a9835e2c8a153c3f503770a0c0dd88a7062e101415385bb080a0c5c658872d0d8e1cbc37485d7047618445d5840f081a308c5b884d50e620aa436241bb83761ad420241bb8376101418b82a78b7632c439686c70e5e1ba42ab85d718fa308c5b884d50e6235cc03e82a9054e342c36e847c83770a0c0b7813f062e101416887f10f9606ec07c8da910fe0fbc5b841bb862e32c439586b10e5e1ba411d82d305ae0bcc28781bb0c4a1ada3e5c31719621cb43638c2c85a30b4420246b5862e32c439686c70e5e1ba42eb823b0c2216f463e8c2316e213543988bab00fa0aa41538395081a2d62312c68f0b7a31f427b8b9b09ad15162a28db68a6b150435944eb8c8a1e52202c535080a1e5422e8283062e175c275864511621fb443d853f17f2189440c872f076e1aca275c47909d5101629a816f0d6a1f2c45188970fd621dc118854b17f20efc59788170a4e2ffc20247cb82de04fc32287ed10f62fe46d48df710311ad6141816f0a6a0c5c2eb823b0c2216f42a08693114e228c44b87eb1ada185c118854b106e1a94397872d0dd22eac205854d102e06f40f7815109ae13cc45084cd18f2313c19f86f88d4b15845b746938c8a1e622a6c1b70d660ecc591453585060a9445384eb8c8a22c2232c2830f390a96176862885070a9418b828319621cb436385d716e212bc39842d18b7a0c5c658872b0d621cbc2ab853d05a10a9631e8794850711940b783170bae08ec34984850dc21cb435286c70d6a16f431d887b0a9a35846d1859910720a9429a8d4305060c3c3f684ef02d21eec02c84eb09ce0d6c3dcc52507b91ad623284750d251ace3088563036e1b7a349c63b0c7a228a29ac5bd04760a940aa8c8505d237b435944658d2611941fac31707ea0d62232c4650a691a4e232863d112d14d631d889a87ef18440d9853d0dbd0d6618b8cb10e5e1ba439685d7047618442de8c7d18462dc426a8bab00fa0aa415383f706b20072232c16f062e175c29a854d1bce2ca46d183bf08fe119459186e1035e06cc39686c71af6085434945358c7618f418b8d7b0aae32c43ca872f188e14d42a787cb0f721ad2623ccb10e5a1b1c14f8c2d188d35ee31d879885a335ec16847318b7a1cc2623c3f5105d1ad60d986b50aae1e623e5c3f50fbd1ee62de8d7a8d2730b43e6428583661f2a130c67d017d05be34982e7062e08ec2eb87b90d8e1a94351862918620c246fc82a50b7e350c130825f050a0a0c0c5816f0ce2311a0b7c14102dd1a4e17386929bf30c0c18287d48d2706cc2b086b48c53175c2dd851082df1a4c187816e87eb0fd45b846259136158424786288a2308ec18b850d0c3a14443124d87821a361c01544ff8136329a1bdc4ff0bda159c1bd84e49bef03e42024df5869a07ba34fc69f043d10162b18404989f089c627815b0d552db602883c107b5))) (q (q (ReplayFast.packedGroup 6 0x26ea41acbc1137520b64d4898104ae26ca40ac5190b3a187a401c06d00f224022eac4cd0a021efc466880309e21752408c2bb0e19201627984f10f7d1fae03c812e8fd3075464947e7899a190c32285008fc31334268819b02fd1f5e3eb89568fbf1344267803d0136005236ec4cd09a2067c0bf44058dba21c4202884e809f167402747d7998a254a3e4c7c913891d4e3a9895e8f971f2c1ce839b13991f2e60c89d68f93274426e89848ea7254c26e896a8e4f0e5c1ce89be8e1b13342688b5e8e0f26ec26989768e031a544b5469f8a5616cc34f46ff899a0ebc5e246fd835614fa37ac4d10b3d1bbe47583cd13791b7e4aa81d312b11b763eb82ef05da20b236dc8dd12aa07544a846b792a2255c12b89588d670ec420846a7923e0bbc08c8973131a075447346a58b4a16742c3860888671334267843307051a7e6aa82e2840b16942d984cd09a20a6c1028c328d2b33644a8465b806a2dd2327c25b18d104d62d9859d0269192e0c78bb08c2311ec440460f975a172626884cf0b911356294851909a9097e11c82eb04bd183628c859d023a187a2eac1551301172e26684cf1a6117266598b8e83c713440f1859f834205822cac96b1a0a25522c8c5290a32133c2bbc3a70ac70f6c1b8454d92ba23ac4a4807301ae1532027cc7f009e2dd22afc0a11a0d15161d684068a7f0ebc208451588262f6a289c5a91699092e2f8824b0b6d14462548a908a1b02645fe450785da06cc18c83f58ac60fd2275cb8116ee22fa270c3a107050f1600486170a520f1464144d98c2e36ec23942478012185c20984950bd2091c6e6417782ee359a26ac05107b9118e29f8b7d1641118632782d4882313342834229846208a4192811906a5103e37484d887eb16541fa8593185d0fd65b785910b290eee18b8ca4877314e430e43b78a721b421dac1a502c10d9e30b8da6861f14346b442fd891a22ea09dc4ed0276139a156c4ad15f50aa61938d4883bb13bc27b840b119507360c68b15043d06be0a08c3902ad002600482ad0f3102e6279823c80131f2429f81af001214442dc84f703ba02e40e682fd10c507360ee84770f9102e63e481dd08ee1e4c0ee87c90a2213dc29f81cd01722dcc15341cd8552077400481cd0f9211ec1fa88728553077428882158baa110c15441dd842a1e520e6c7c90a2208540d785cb061e13dc29f81cd054e1c0437f86c30c9613545bd8b2106d205445d6847703ba0b9c17687e900b209962a88dc2839b156427b853f0c16225c4328817076e07340db82650dea145443b87eb0dfe1b0c02c857518e21352187c7c90a2213dc10a853f061e15641b380b90e461b3c15385770aea205c10b83eb17d21faa05cc3bf0f92144410a853f001216e459082e705da352c1da80b90fd50ed627b82a70e021b0c36384d5047a0da46ba87e686cf14443e48215061e1e1c0e6c53f039a11ec40b430f8f92144427b82150a7e06bc00485b910ca0bf615384f70e021b1c11e847b10c22d1442e42158c6a00220e6c21b0dfa08520dac5d506ee157c02041af836a002431a80090e4e17242e582ad06ce183c0e688b10d4a207429b855b06462f645ef81af0fe2085c2bb86ff076e1bd20e6c367055a0bf400487270b420c8c5ec86dd17be093c28f8531039a03f43a6830f08ee228a187c73d0ab614442e5859f061d0d9e15682fd00121c9c28885cb0b42167c44d88150ab60c8c5ec86dd17be093c28f8531039a03f43f4830f802a085c5d68d8106d20f541ee83670597022c59d42ad8c660026004879e847b175438342158ab20852114c54b0451086e30883b4836305140e741738f0a0c643aa404189e61c32004c0090916002423f85110ba2167c02087c90a7e06c40b9874d0ac60c645b7872f0d660ecc2354173836205cc6eb877a82e705cc0d8c793091e00220b9c5110b3e1db402a81b08083002423f85110b9616842cc804117f6219c02a8857056a0c9414c8173091e35e444f4041855a2fec192821b0a221e5c3bd84f30aba01042708b2105da08f439e42ad855a2fec3bd42ad8a22086602a876c808301045c0421589ee367a0d8c1b10ef50776431847710c906e60ee807503b506d62cf81b08083010439641b1820a372c5b440418d8e1bbc28885a10b3232246cd830e801306c439e85b90a2217443e481b1036a08540dc82e700aa00243a9860d04aa08f4313872f0596196c10c82b5055a206445181b70082151443d42ad8ba2189c39786e90a7e01541ab8c7d18462dc46b984d501c2064c03e83990caa0ab434f421980aa203410c88548597144416588550aae35cc5fc88508597089c31085c90b960ad41928353047f04fc323423d86260c646be87950e9a0ad41138694842b14fc5908c9d16c61c6c2ae8b1b0c4e35f439e874d0a1e1e5a0dcc75309d506d6004877a836300243bd87c90a7e16e41768b630a221f2429f85d10b7216641768b21193a1c6c2ae8b1b0c4e0c4c6be85650e9a05e43cb40098f9214443a985d117f60bd40d88bdf03820c4c313872f0012205c0da8645103106d62ab82151ae615444084009836216846e885110ba206c45ef83130c4e1cac3258b210db61cbc39683ff01f235340e082f505961d4c0048551042a37a416388a28013158c0e885110a7e174430685cb04aa16e45d6800910ea35cc322889a8013) (ReplayFast.packedGroup 6 0x19c435680ad10ea09dc4c78983168209ec19f89b4822300c403a80468167010c4a48045133e013406c80ad099a1344267825b04b225d44d5887502c633340b281e9131e00a44e181d111d601d467880b30cbd010e022899f008625740d38259022226aa0d3c045015a16cc2ce81a711d6088c4ba8273035626ac4ce81d90f99088e021895d034e0114056852b0a32134443a822302ca04440f84223808a16cc056859d04e206ae0218222834f010c087895c8087010c0368288808701144cf80d9008604ba026c4cd0306065c0c989c3131e162c1d78504808701144cf8687008625d40d382550099069e022899f015a21d44c7819301b2133426884cf199a058c4e1802901673154303404d808a267c342866d01b202ca021c6850cda010a022c4cd008a069c4c7804d12ba035c3f58687035614244e141ab834e263c0ca804d12ba01e406b81ab0ca901360d3898f009a01141128ba70222043c4d588eb03ae01d4023802f0513357448341a7809a089433684d1034e23ac01b81e5022e25d44d5825d021e257406b80af01222dd20d3c225174e0a240d38907005e011c0e886f5068225d20d3c289034e089442e89750696257406b8c4306830764451428980e622a2111c11112b9069e12a894512ea097445140f184122f2a026c0f112ba08945d38949009a23ac0d3834b131d069e03a85ab19e103c64a4804d11d608945d380d719e60a242d58223135501364a48095008a089433680f112ba035c0578255128a25d40d3804d031a06444c786ff1385069e02281a70a7e270c0d5c89b1175069e04589bf0e4e20d41c789c301ce26ec0d58b3881e3069c4c780f110c20a2604a82250cda02bc12a825d128a25d2078c0f1008a022c112868d01b6033c4df8935075a2d0c5d28983034625d408e89ab03a631920d3c045012a089433681a7051202bc06d80cf137e24d41d68ba4851313440f2897504ba2182026c949012a0894336895d01ae02bc12a894512ea09744d5804d04470d044c7404d92ba035c4a480790caa199c61a8907006607f41008983136a0a243864045844a1a3411189830b960fb44c78187008a257406b804d03ee07f4483807f0d320114111898307da263c0c3858911d616ac2a6469987da263c1118983044a1a342e58187008a257406b804d03fa241c0fb8066809b26f445885890e3d01161f6898f044a1a3411189830b9619b45d385290a320114475810f129218341ea8b8f1ab621c45d64045808a16ac377804c8b5713440e881d5185625d21f6c2250d1a088c4c185cb174e16ac483869d11d600bc1f6895d008e074437a869912e90fb62d589070d3a23ac01782250d1a088c4c185cb0b1226f45d380d710a225d402481850caa1a1c1f681308d3b0d0426881e512ea088c4c182250d1a19b44d5825d18ca074434e80371292025405780d711511a76294851907aa36222d5c2250d1a088c4c185cb0cda21744ba85ab12ba035c34e803516ea02440f389ab10af097405741e78a5214640f388568d3b088c4c182250d1a172c42e897511d61a74451c341135521760d38225174e13444a2816103ca09540e888eb188633c406789490abe24d22d5c2250d1a088c4c189750b5623ac34cc69913561a760ec8c648d3323ac112868d0446260c2e58ba7022225243778d288b57047442e85ab1355172e4de84d100fa01c403b807b131e241c475895d023a079442e89ab12ea16ae0e88c64844716244de819d16fe088c03e8071131e081c483458987121a72111c2230e1a0a3449a80cf04f22e2c33d8cfe844706745bf81f709a2162433e867b0d3219a4111898f040e241c2bc88eb07c607944dd89750b9606444e14223833a2dfc0fb870d099a13440c6819512ea270c4b881610a0207442b88222844b19dc112858991461c32112c983044a24d40678589117619442d588cb137916ae4c18225126a033c2c488bb0ca2024c46685ab11d601d403988be919b19dc1d683a1137e33e44dd48cb80fa01ec45fc98f11530d2c4ae45ab9306089449a80cf0b1219dc45d8651015a16942d885b30b5613342ce88a9137e334c5e089bb18960a044da8337131e01e4037895d120e00d40878ce89153260c1128935019e162433b88bb0ca203d4454841d114a270425c84549153024c06780c1050226d419b88a9131d22ee26684cf07121a7441a853f13860e44303c381137514fe0d586070a7d20d61c485a50b6616ac266859d137e0e3c66988348d3b133434e89bc915f01ac2bc4225844a26d44578337131d22be11289b5115e22a603c88a8915f260c0c38225136a22ec45f88af0ca122fe44d8603138522ee11289b5099a22bc3288389113634744e148af81ae22a619c895c8d3b0e644c589bf0c0e3472112c9831152260c34e834d131e061c45789bd00fa0894458c4cd0ae215cc4e186030a0122be4c1834d131e061c26685091386226c458865100f222ba458c0d7115f0d3c4ae48a983f60d344c74589830e062c4c785891385229620e84cd099e108c21389bf0cf226ea451c28d04f233fc49a489f831619422c4c4cd0c06162244dc3890e4e0e44440c433137521d62d9859d03c609c46774871898e26fa433c5f3099a1622431c4dd1385218608e89aa90bb14a428c885787aa309a428c6f503a2011a427c4cd099e0f944de83e70426)) (q (ReplayFast.packedGroup 6 0x58c48f8805108e2124404884307e6156c29b8d9c871b27441f189ca870709fc634434189161eaa199c4cd16ae257c1f182bd12c1088608c8220857b0e9c66542af899a162c388428d851a1c32144c4cf075508862948519099e158a103c4cf06e103ee1e3837081c713345ab40c18692187a056c48b116d013649e804d0842108c49b404d938e109c49d4047814232ea022c665008d010e022804d0976011402684c30086241c4e083e51379010e0268045008612ec4e04043815a26f410380c1126a229402189210fbe252402684a1176a03ec4ae40c1815a26f40218921008a03044e083e113760e8c21940ad808a130c0264045809a12844df80fb12ba037c1108045129202b449a809701c602fc33a8df0815b010c4908289009a088404c8b75006a241c25e82211382354c1f380ac8513010c49080fb008a16c44ae88eb00e60a2449a8ad70a5214641ee8471053e0982144c0451292088407d895d137e013425080e3176901164df80fb12ba037c02684a1008624843ef81150226241c4d588eb00da01140178cda844326fc07d895d01be01342508043124226f403d822112921f7c089890711d61bbc32e42218a3214a41ea85b10086248407c84710442047c40a82618f0e1e7423c87928443013407d895d137e037c25088eb0dde34f207dc13f0099038e20e8425015901360218921009a026407185c901f50136110804d0b4a14a42d885190b3a24d421e85c904c2187c5d68b4719a5098602689bf0086248411085c903fe2574258841d022a047c4a488eb00e62ed2054c47103fd013e3f281bd0fc50136110804f086224d42e48043124203bc20e80fb012207fc4ae804d01a20982026c043124208840278431126a17240ff895d01de03ec05b80a9051233244dd85290a3213343568223044a2eb415783d507ba267c1d6811f08b626ac2f9804c83ff14a428c859d03fd03ee28c8b750176135414f8bac81530a24110804f086224d42e48cc91376010c49080ef0a52146426684d1099e167407d89ab0c3e08945d683d509aa0f741d680150116016422d8091016e00ac0b285f301520abe3868d3310c6260a144c5190442013c21889350b3a09e407d861f13561724021892101de14a426884cf175a0f5426a83dd075a0054045805908b6024405b802b02ca17cc15e80a9830625d44cf8257015103ee110841d0086248408d8115023e25744a488eb01a201cc04b8031017a1f7407d867708ea30da112cc251159088e28c859d17c908862e48499009d07fe08c811b07ba187c5d6404d84f20344266827f009a260c1598b3504ae25d20fcc0d1012e32fa0f4c0ef075a11620d3c4cd1191044604c8b748183026468a40b38b0e1402027c9c10166252422f85290b6211ac02189210a3213442ce804f17ce0a7c30f8165023625d44ae84a70181013e2948519009e0f742d8846b1759030642081550ff1013e4e080b31292117c29485b108d6010c490852b0b6614642ce8119023e25744d582e30c3e129c43588c505d60b3c1768841136a1fe419d804e8167010c49087df120e213c4e040ad9376012626684cf09c101160e881d903ae25d437a898e8087010c022899f015a064c0c7898f10ea25d2021c043137a01144cf80d9009224d404980c111d60444057866f01661a4403e85cb131e260c10287e0822301144cf84d104aa096c12c8975135607a40b240c1809224d40498043137a01144cf80d9015a234c290851909a201dc05980af04aa096c12c897510ea09dc6668165131e260c61989c31316163c0e88be704fe15cc5db822110b60f240ff81f908c502ce04989bd008a267c06c84cd099e19ac337867517160e244c5838d13760e0c20e80c104f209fc36e89828093010c4de8045133e036405981a70cde081c08889070ca22e9c111897504b6345c0578949012232ec0244223808626f410380b3008a267c06c8111120e19445d381a70cde1344267822304aa02bc0488095002a252401b804991d61bbc0244223808a02b443a898f133e03642688277199a05944c189c303a2331a088c043137a081c0d3866f016601144cf80d909a208944c7822312ea157c4a48095015e095412c8277199a05944d58983138607440f4889f11d62e9c0884223834e19bc0228223133d0896022899f015a21d44ba82239a2e157c4a4420780fa01ec4c7835112b9069e02189bd0d22069c03e80710b96263c48389830357066c1038b7e834f010c4de80b3008a267c06c8b8a81670e241cc838d110226fa021c04312920254022899f01b202cc12a80af0ce21ab405685b30b3a09cc138804d099a31a413c8b35130633ec4da81a7066625720d3c04312920254022899f0166095405685b30b3a09cc06c80af0cda1a1443a82228167010c4a48095008a267c06c80b3015e19b434281a712ba06ac111c7eb131d06ae0228043129202544cf80d9016602bc33886ad009a133415988671386163427b8cdc834f0d440d389750086252404a8045133e036405980af0cde19844c781ab11d6075408841ab931e069c4ba804312920254022899f01b202cc05786710d5a19bc348804d044606ac0e98860835701144cf80d9099a1f4c0ab81ab1306270c5a082790db9088e0d3852b0a3204740f741ab808a267c06c82ae834f010c4a48095008a267c06c80b3015e) (ReplayFast.packedGroup 6 0x339c08d88f7005a078c26988de806b017403d8069005a0da429585b309a216740f281310102079c4bc8035035626b44c28137017a252c17180430222018413a8925136e0974167875a817b13440f28979005a0da42948519197a249463281d107aa016a021c07b026224e402e802d09a207944bc84d313a206a4040803516ea01a42d885b30156010c33a8683026602d401583b1199d010e03d813100ba020401a8b75012206ac4c28017017a0a04021413780f604c401684d100ba07944bc80810356261401a8b7501220da40f380170d161a4433781411272318409b827f136e0cdc4d04141935a044442b8924826f005c1408c608263134402e81e500da00b408d81311226134c47f4135899a133c1094131806a2c6402e40618412018208dc3af055d03ee0b680bc80bb017461a8802816713340594043936e082403f402d808635ac01640f193ae06444bd40e3887a1262057c0950cad020e26684110d4a1412032c8df19ca2392031c4cd111e3354449888d09e218fc448402d8086133c1d58043057a00b202ec07900e6238a01ec0df01a224ea016c02d0086146426884cf007a037c49380d11276026400a8b6d06e100f6041802d0086018c032805d010200f43e580af032206541a6896e815f00b46678bb081070174021891319960e7c1c6405d808614a428c84cf06e230d41ed403d8086018c032803d00b9019629484d1099e05845ea837080bb00b404080650f96333c02e89130c4a240a02ec02d00ba019606f80dd1345017602e802d01021f2c66780430a521464267808300ca044c1ed836d073e02bc1c68191176102be4bc83e312ed020e01680af026207dc3448b8b03062dfc4b64065929e18944a3405d805a020466780430a5214642688207124e0f6c5ea8ccb06b600a40b0806503ee020c05780e30a32010c1038b6d16ea02440168081026e32b402e40e3923e045c48a40af8cc600ca041c5b30b3a09cc2d286091226243448188f911fe17d412d883a810301ec68440658a52010c1038bd5199600a41ad802d124e01941c6891280cb13440b08b7f12da1f2c6678cfd0b4a167430484cd139a26843e485f51155017647c892307c6249201ec043199630d42c8403189e62282016c043099a00c401e805d069e2d5c0408d6b00ca03ac08d8119015e14642ce861f0b921694290852909a21824041816506a204fc19f802d105a332c1d383db0b1e191c07181dd0ba9038e09f84cd0d4e038c3df84f11001038e0de81a6815f14a42958519099e07c40f981a10aee00aa041c5b309a21674041826e805b019408c811b0a561464268835103e200b4041c16100c700a4665402d86a204fc2d28d6b0b3a182428c80650236187c08c80eb0b92020429085b304de018c1d3802b0306020c316802d0c8d020e314840680c716942ce86090a4214643e5858f00c6275c4d489b313a2266c47b80e1032601f40eb83cd176d01966b585a50a4214a429585b30a321334268859d040e332c01483a70b222f545b6811d1b1e05845ba827501220d441a7833f0b1e0834304891f02fe018c13c89a9133624ac0c98c6880c71334031880509ee211a02ec03100ba010c03284c90982242c071890f07c22422032c0650b92081c47c852b0a3213442ce834906a20d3c09a89050c3e2404597890302ca096447f81d30faa1f3c23b87d080cb0af4110403d8512010a018c05d0086133c47e83ab057a25ac0328951032213342688961073600f46b58965006225542ca833300fa020c3478d5f125a02645ba80350db602bc0ce8ce2815f254c0ab825515ad020e03e86d31ad6259426784af01f60fe2018c03d1ad625944b0896b0b4a133426884cf0b3a06ac4a9803100ee237401a8015013224b41a689570c1208142fa827f10b22d5c3a9403180ca25440d58953007a35ac4b287df12d625841cd819109a2133c01888dd006a00540488099125a0354637828104fe256c19d89568063250c4b58961073625440c884cf0062020c3288ba71a720dc2041cd6b12ca03841a68956807b25ac4b0839b122e02bc46e8077028200f406c80db12ae15ac4b2403d80ca25444b58191099e19445d3803d128603ec694403d8356254c04184d1099e00f42af8015125a0244637828101e2256a0a0c961015e237403b891712d60e6c032895103221b6c0a0855f125a033c26780fb176d050646e8917128633c432f81410ca902be48b80af0283036c1c740af899e134401a80150122245c4b0896b00ca25441f2807d12aa06ac4a9814100fe07dc1f680af0cd619645e183c887db0d344e443e792b625440d589530122245c2d885b3125a02ac140811718c22564335885687cb133c1b8896b00ca25440c8896107362e2c36c86550da60f1c6b5839b12ca12bc1fc84f708950f261ad895e871f35ac4b2433392ae25ac2d2859d088217d4304833280cb25ac0328957032e0af44b0839b0b4a1344267859d1ad6259430480e10bea0ccc0f286f511ba07441b88077078e2eda199c5210a3216542c787be80cb0af426881a302c214a45ea820680c71334425402d80c6019401681f70c661e7c24e834111e625f43f4899680bb010c199813f0086332c1d384cd16ae133c1d5838d005235ac02e80430442169429085190b3a0d3c3048d470a4214ac26684d106920d4419f81350422)))) (q (q (q (ReplayFast.packedGroup 6 0x4c600683c116da10241ee41218a2e149c0f9411b862a1b42071c249054102f61758319017903062ed8489193902f60db83f481630be460440ab944a28e425a8a3a815317741fb40978aae14e464e406989161c22031c48b0ac23272030c1d715550136531825d14fd011606e8a32808700bc03580450af101062de8040802f17c4004824106cd001e01a802d0b6216cc2688007002e24b408c810f0156196c47d806f008624c44a081e509a624ba021c01700e201bc49c811b1261006628c859d0181005e0038035005a0da4294851909a2005c08c811f00320794021896107aa01c41e588fd0cb602dc417834d0d6d010e01a8007002e0464268801903ca00b41b4804c8033001c00b8113006a04642d9852b023e0b8c28c859d0c3e2554037807d11fa258432d8135016e25642958519003207bc4a886df0f9a006e3f882eb0fb100662d285b3099a339413b8ccd053a1f5c3a98852802f001c01a8017021e00644aa806f186a23f200cc035000e00b41b484d103ca010c0304017800e00d401683690b6216cc26880ab0cb6005c47e807100de25844aa81e50099005e2d885b30156005c00385290c1a11c403484c5005a0da45d684d516e9005e00380190086018c00b85b10a5211c426881e50c1a00b4034811b0036275c269897a80d316c42948471005a0da428c83d504c1006e268800703ca00b403280490236006c48c84d31255006e016836900361c1c4e5401b8126006a00bc035002e259448b88fd012601c405889610cd60194024867519f2257a031c4d103ca00b41b48035021e018647e807112c2013608d87008087134400381e5006a005c03485b10b66196c055810f179608241f340198b62001c01a85b3003225544b2891700de01f404988fd12c204d432d806512be02ac07f801b884a010a00cc0070a5216c42d9810f0c1a11c4055865b0032006c486842500c1006e20e807100de264c4ca8049084a264200cc01b009a0184038806f1326019400c4061920224240548cea809b16c400d85a506ea10f400c806f11f2024c4868043802e006c0168673086a11d44454019932a246c0498435112a11dc4454007808601d4026806300ca0124003899112622654212802d06d214a428c83dd00c1001e031804300d600d4034802d06d2046c04b800704f21f841a5892d11fa25ac4a9828112b6082434a8bcb03c633940904007812e010c0358035000e06ac1a588fc800f025c031811b009a01940248035002e006c00c802d017a0d2c4b289530ea6257c1aa842506f230fc366800702e102f604b8035069624b204bc063023601340328049006a08143f0809706a216942ce860912ae13344b2896b0ea617d442c4097840a1f841a887d680cb16942d880970879018e0318042809b010c026806380ee00d44b0807506a2264a026c04d00d20eb403184070c8207d2031c3ad009a010c03a803500d225542c68406809b010c03a806b00ee00d401683690a521464266804d00ca018c2628049097224b447e895512be259c08d81ab084e0f3c3a983dd1105018e03b803500c5019603185a50b6212e409a843e80c7131c4b0404d808601dc01a85a50b62013421e843b026a13044b0404d808601d40358035005a019403180e3026202f449684bf009a0182098c02d099a25944868995097e046c0d5804d130e0f3c44140e3805a0da405fc5290a320f7205ec4a100ea01ac01a8017003600b426488fd12aa257c08d81ab06aa10943a983790d921b54223406380ca010c03b802d06d214a428c83d9127227144e68425005a01861e788728087010c4768061017a128401a88dd098e23cc46c85a50b62133426788f10876108c696806311ed02f601a88dd005a0da42948519097e0f7447783cb0f0d02a602480978742334a032c4cd099e0e1a030c03511ba00b41b485290b62018408680a880c3010c47684cd099e0e1c46b88d9083a024c00b8c3a80bb0e8c1c0404391b2010c02e8427187a235a02ec04311b2017446a806111de01f447181ab11c2235c049803511ba00641a5834510ea239448f838280c323cc01a88dd00ba23540218017003601841e388d911ae024c339802c80c312fc46c88d701260dd42d285b10df632bc1d788f1087a23dc2128cd508910176021802d006a2374038806f11de238c08d88f709a6237c1a5887480872364021803511ba02f4477807d06a2238a021c04311de01f4471803506a22372021c03511ba00b41aa88d9002e006c02188d500de238c08d88f7021a236c04b80bf0cf61b2c1bc84dd11c21f8410282a309a60192021c03511ba0dd403485a50b6216cc2ce87df11b6010c479843f09b2117c4454043805a0da42d285290b6212fc68785c9075a038a01ac01b005a01cc036805d006a339c46a811b035623dc470813511da0d5426e804311b2357446d809700c202f41bc867f19ad02f609a88ed083a109c21288f311e212e4040c3ad01de1152030c03500e6010c46c801b19ce01b446a805d0356238408d88f7026a23b426e802d06aa01a42d984cd0b3a235c030842511e20eb45d1887511ca09cc10288df04b609fc41240618dae22f2021c073006a01b446a855f006a01cc02e806d11aa06ac4708ce7023623dc09a88ed09ba14ac2d984cd11b6010c47382e30f020b3c47482090e2d010e01a807300ba) (ReplayFast.packedGroup 6 0x1ee20c6c2b303290226044818c881311d43fd43f981a2037452643f781a600021f7cd6b057b146429483d484db078c15e826c86bb16cc2d88ce884bb18c431a84528323096c12e8259154d063e1f7818e800309fc000417187520d7203ec24502e1007603e801d154e064456a429996962d7414c40f581ea0b221fac0dd16b50fb628e8bf48423145c6ed407b842201ea021c9ed0086280a1f3c55107b50f9629b85bd0e1e1cc212dcaa915a6096c51741eb83d635021e6c0d7171901360268a171436095c50e438f879a0e3c51a825b15650f8e182870b06a50f361c7825904ae28aa1e4c5c307710f1606e86a8871f2abc518825d15cd0dc6182838e80eb058c622837080e701cc03a407b80f6284c0698a1a84a709e41298280831f0fcc3c5407d803a063a039c07900e501d6039807d00ea279a1e0c00d1b150ec627884f710b100be0178a7085030a045748a5904fe2b12140c28114a609ec525428184fa0a0456043a584fa0a0453543a3899e2ee2159c07905650c5618a8a20859f09ec51f4195832a0aca108c0d7059d06a60688ba9025d065603e8210831b06a4015401d832a06340c981871561001632a865f079e348c002801c805f278c5398a4114fa27ec0698397005d0e7e1cf8add07162b7a1cfc39707222b6a0c7c187031d0e3e0ec816506e313442db418784ee061a0c7c18f032e2ab218aca190ae6289a14cca710ae62a22110c1930313096411040878722021a017c655005e197c691404d809a096412d8a6481cb065c072404586b60112067c1890ca501ee06c80d7019e290a03bc13d080d01ce03b807300f627c203bc9e300ee29da038c29913f601ac4f1406d80da0c5403b807113b50c564f3806b13fd01b6039807b00da277a167c0dd01a22852159cc1d1836281a14cc07300da277214ac3b108b1088606c8c670565084603789fe82ff12cc2588b0e82db01bc03a89da825b0b0c32340e5873a33d204ac6011ac9021e324867508aa107445e406180c202540308086812b129c2528962810f25a425989ce80c3018430b8615094202b403082950942025404384af13a9025630b852d0a36184c697408781e634aa030c061069205b44d8406180c2043c1cf4061852a185430984a1025a0d441a780610c8e17cc2528999134e253449482590326088406c8d3480c316bc09682e7094203941a88315069e078c19f86150a5e148c28d86190c26163c0308087189a060c0d281ef080a122c4d3894d125226e44bf8371012901862d782e703c6185c30a852f0a36186430981f1080a018447a8999134e253449489b903ae096406c82ce825b084414a812d094205fc1a880e5062a14341a782e70b5e168c14c8099017604f40f9819900550c5630a85a30a46146c2cd8613062a163c323834f089e182218ac5ad0b460ec41d2843884230e8c1c7833f069e0d442d782e703c6168c14d82950c2e1854297852d0a46186430984a1073e30d410884a5175a26e4488899917aa080418a439f8c2e14b428d861309420e7a1d1c6170a5a146c30984a102320e7e1ed8bac871f0a541a484a5136103962d685a301ca03cc21d437184fa09ec49f898901ca067a14ac9cf02db185c30a84a102d905fe1c78371067e0a540bf438f867e12944b44295894a259a0bfc50d052a05fc1344371867e0dc20bfcad7001205fa0c3c38f073e06540c38ac2873f0e3c55d818b15a90e3e0c4819703262afa178c0dd0c95066e0cd817a859f36ac16786710d420bc21c6c249177d0e1e567827f15dd0e0e1288262800307f4000417f885605fa1bcc009099a17bc6434371894a12bc550436d8a8e141a1adc0db01be038450d434b875e1a02049c425012611221a2c0251bd50d0657f8ab709a62be219bc337090a12243fa43378ffa12043fb424b86321d320cfc19f005507660a3816480c31284125402993ea00a40e981d913e500a603089ee8047008c014823684bf097c24484850f410cce3ac831b0e8d0c5619983150e910cce40387c705d2202a18ac3170ead0c0618c83150eed0bf624587a2815b123405642d59502299c12d8a1e815b02b412f88c684d7170c175826a857b09140b04271882609c215bc3c307890abe5f983ba854716f436186c709ae17e40a882a303e50aa60138bf081f70c0c5934095812a193a02fc1431af1000e12081f28003061c30d866700be000400180fa8543071c1908210852306646d8405b8072016a144c2171afd0a1e02c8d9517a909d62fe8273813a329a0c2c1d3030909c630a8dce84df0eb436042638b6a144a12fc4a105f906d62de81b481070ebc041424b8c420d020d7c4d1049506160c281ae8443025468042138bd60aa2106c009056d08260048bee840f00245f0420580120c020fac00918fd07ce004826e83cf002413a41e3801209c20eec0090b99076e004846483a3002420641b98a4a315a0dbc009166d06ae2e3861e834f024c0678672834312bc54e417f852216da0b8c00904e5039e3ca879108861e6a065c77f0ef211ec3c240a581ce029414380c7019610dc639416d86821eac24187b282af0e4460841558346099c65186b882830a5c600829a826f16ec2e1883a815f0ba40d9823902aa17142a187230e421c6c374869b0d462cc458f81db0372097c13182d5072e064c06c80ae826707b40f8814502c5)) (q (ReplayFast.packedGroup 6 0x2d1c1d780c9034203960a684b101c9053651d8a5d160e069c58540f79bce052c5e88bdb0b6a191c07d84051af203fc162835318f6053407b8cb91b7e0a4c26d8d9304f2053c24482730e7e0bbc3d3414f8296053c0ac819104ad05662588a6914de01340c2414f95de28ec6928ae2829b0324015819f029e0d4c0d68331053a16642fd8d610c8d052659781bf093e35e2098c029080103965348aa509a62a5a070ca3b15c62a8455c80d700f20732065c4a3094e2a4a05cc0e101c9027e40d803f8886204a014cbd103b219040148df300520ff41df863b0c2e03e4081849f034235dc0a58d7917b60dfc2be8131019605b40a681490b4e13b40d8836f1a1a044c0f38405007e1f143de84f302e500a601481d880eb14cc01c81b0805300a4093861702be06a42a582310afa1c0c03a8bdd0d5501d609280bb013e065a014c64100520762038c47b0f0d00fe0ea875b05de006a014c07501fe185c01f849f034216342c1857d0b0e057c09586b900521afc1b9805f960e2ae42698b10807f01d408180ff0c76185c655849f035206846bb8d790b1a15f40af812b0176355c0f9815100be051406583b308d200fc15b820f0b9e0cc41bc80b90c221b8423d887d00e221e205cc1b51ae202e203ac1d902b208c42a5810301fe18ec30b849f035206840a58d79067615f45ee81bf0df20e140f781f1076611a40a881a3198207741648075074205dc2e781bb03661b84308415983b2071411885870afa0d4c189854b020603fc31d861703ba127c0d0814b1af22f740df838503de07c4234815100be056403a8cc10b9e0e8427481b30c4e18420d9c72f0dd211ec0d98b7a838b08c42be83530a96040c07f863b0c2e127c0d08d7917ba06fc1c281ef076611a401f815100be056462281dd041e16dc19885ef037706d461080b882e705cc0dd81c483b3127c0ab41d585d60bb439a41c58c4e30342ed88c083771cb439586c70d6207142c981bb105616fc43741c5838a0754434823d10dd075611c81ba838b20fc11e884c83771c1414282d6836b234446188cf088606d20d9c1b305d61e04279885e81730afc2b086230e5e1cb436381bb10d21e0405c886e837706ec44288890172221a0ddc6e90a8214d426b882309e620820d9c83309e620c20d7c11b175905c654a84b1160105b60e2853a82af05c40b6414b82ae052a0d4c02706b1057e2be815e83430bf424387a8832f127c236416d82da06845504131877e152c30b8d7900b206fc09841718946129c2528a9a82db12c42598b0c82bf160c045805a82af128c2538a8c82972a3c2588af6819715f40654001941a2b845768acb0002296a098c3db0afa14ca097c02d079e0f2c4774123913a11d443e411b805a0da402c80be8197160c29940c38a8e06cc23040af805a0e5c1c589ca8153015c05f40138c6218e40098303060a0be430086410f6a02a400980af08f621ea057c0130f8102a6173801311661f043c188390fda170c11c8b250a8e06cc1b680a90e36118440c8855163603e46288c770f7606ec5c840958e4602bc2074013868e004a017c2a50f89004e0098571005e06a419a8dd4810f093414d402f86120e8a009c0130c7200bc1f7860e80a3014409840418ba60102022c0d700890216124838280f714f414440738a720a9a038c5d303b5012e1828228808717b4645403b8aa21bda017c5e30bfe114400983c506ce104c30b8631066a025431c8303060a0be40178c35022e11c4595851d0a4a00ec0b883c307e209340c780cb03b21d341808340805f0be42ff83050606178c0098451012a0d2422783c50c2e104c0b68367066a181409180a7009610b4218837100f601cc2f9841d0086063c129802e8097104c30b846b1af235dc29281af02960754131404380e6104c30b85e3089e17cc20e83bf0a2a0f7c1eb843105b2076403d8279005f0a640ab812e8027113c2b880130802316c1584013889e15c4200808518b6008403b83c5073e10b421886170bc6104c5958115168a18e422882e70c0a025419a85ff032e0c0c182837100f601c41e385e308a2113c2f9841d002609e40af8273005e04bc043402f80f601c40ab8b4b00960b5402180c3040227e2009c01305b2156400e811b005e085c10f43c58c720e8e3ca81938f2611dc3ce415f84f201ec0c9815f010d064e0fb807b078e064c5a5804285a7205c169881c873f145420042d987460dba017c071073e00bc1fc8b8c856335ac05f4077875a01da042c0850a8907562738380830f017421f401d830e00720d4c3090c8d065e30c82d8810f01ec5a58a7d148228640438a7482bf082c009815f04f204be0d4812f149e065c1e240438086012c06189e103aa28f2025c67d0d5a0ac44f2804b13f9064e105801302be09e40abc193025f04bc0d4868914a2295c0ab8a488027082c5e98b6516c20654009836e809719dc33d8ba70cd2012c10b88ae843f203440f8de5101d064e0c983c48087010c10f84f916290fc6379841a8723320426b431581ba034452a429996960c541c883f105310e4654c8a83062a2a7c1c88b5c84e71d9c39a87650eb60db43a3425b810a2f2a0b6c30304e501c60b680708323064412d411b8e8a1ccc39a87390e6e14dc08d42578eca1cd4176875a832306445168257145105b603c816c856715440f841958a2e) (ReplayFast.packedGroup 6 0xda426a80b716e9007604084d1012600b41b48081017e011c0898b8f000a0af426180130a3206ac29581ef18ea01940128047010200b41b482bd017e022c002851900261354088860102262e3c00e84c3035613341128d3f035a05a41a9863106261e7c27583970105011e04084d1008e024e08d8164808f00940028601003a004c2f98047122e255c0c48958808f004c0408519035600940168369000a180400e86310f3e0d4c189891f057a130c05f808b078e17cc26684d1099e00d402384d5012605a400a85c9012208945c085d90aba13ac39783970de2138c1fa86731239024e00e81ad106e129c01a85f3099a133c2e4816d093619e44d280af07e9020628c80130356190c30740658dbe2542009c64300ca00140098080810700d40688b8c80cb001402483ad0c86004c22a80e9010618dc032860e81070014009864300920eb422a80e916660194624408181020122035c9170ce6257a032c02d06d202fc08b84d506b90126321802d06d20af431c860e80271134009404781ae037448e40258c0a001600280e10c8600940418cc2804b0094002864301c2020c0168369057a04ba012c1a90c86067c002c00501da05fc0128343024d00960028ce5005a0da43018701099a1344002811f0a5616cc17186430a3206ac3018049008e0ae45af8ce512da01ac5c7802d06d200940de8065022213545d64065805a0da43938035007a2e32023c643000a011c56b863100ca003a035c02d12e6134c4d940498a56047c67285191be900961618024808f0014321802d06d214640238115057a06ac30740478c8600b41b485290a32011c1ec8b8f034d011e0028643005a0da428c82bd171e047c0d84005805a06840da81bb0c06068c4b2891712d60e540248047051a157c46e895311fa062c0358004809300b44b283950be6019449680490126257a0d1c3430256190c0dd81bf0346046c0d941bf836a06ec0d0804700ca012406a8603006a20444b68b8c837b12c44eb41bb868604920dac643005a0da415e8cc3035204be0d9812f10ed06ce2e48519022e06c60d58bac83532e3c0168369057a190c0d3c6391759068e2688c2a82ff0b0c6cb40d582fe00b201ec03d01a906864938d02833f0384041c6a50042020a06ac96501aa24b203ac1eb00e900c601887b6832f114c0074003969e000c14b85ef1b89034e15a800281a303444ab80d31259034606880dd126506563b9835f0f0501f60d8807d039d064630b8b3e82c7058c0f64185950209fc536417f87160e544e34177968e0e020b9c74d0f3e0c6c18c876882bf34ec21d41418be205020a7cc1f02be053a0b8ca4714f62a1c537806f1401036606c8171161e0e5c58140d9873205ca022c04506b62a1406c80dd144505ce1c9839b161105c61ca839d160905b6228844f0055059e1678a4282b32f9c0ac415f895612a454541598382153c10883ed0a6504ce2a88132829f2bd425a8a8e829b14dc1c8414b891e124445c407b89ea01ea0a2c55909ea1a5a098c4f707c904b62dd85f681ef1b9c6c1407b82d61b9c03d40e78dce15d2037c06f07ed039610082031579009e3d8877d05d61d8200fc027003d033e12c827b019d03862ce85a50c11032e0a2859e8037006c12b40bb8bca03ea04fc24103c5026e038879c80f3147c293858e8037006c17482ef0f09003e03c800f0d3e026c2ce85190c3e02b424d89af035e219463a82ed114d026e0078079015a126c4b384b113a501e62e4800e80bf0c841138bd706a611f40f6400f801e1e52014c4f703a10096014802505de1f6a014c84510520bb43e840258ffe0ba4436400f813604b40988029024e097c0ab863b07a218e40078d63013e10046d1871301ce017a007c12502ae18ec1e8808b029618e40b880cb0802368c56b80250176003c0b280e114c22a8452e805f00f20ebc6b7819f070e07e2012c171004e0094285816700be038625886bf03a629a2065c157013f18ec02c8400813704b40988029013e04ac04d8157029618ec07280f701960382072c09b011e039405d8da308010396013840681c3053c0a5863b0c7203dc0b881d70d7e1fcc3f783570fd9032e25384a3066e27a40eb8a78819310040ab401f803e101a04fc12d026218ec014809f069a0cf40898157011600dc31c80cb067a028422b80c90216009418882fb038e08da065c0cb04be039c5778a5d147609f4620409f822604b40ab81310c760f440458639005202b42008021080e0d2c1e38da300b20e241d08167029605c40a6833b0196039438c8c6302da082c100809f02b203820a6c14b06a6057c0a6417195c612c453d416d940212c4507415995c6074c55c414d82b205345128a8714f62a942fa822082bf115c050831f1ba5056625384b10299053e4f584b113ed05260de8409009d04c601483a2825b00a424b40cb819605c207fc3a707b900a601481d881f7002464340f7860e07b418681bf1bdd015e0bf8a9f095e2a8a014c1310052127c654402980ae0d3402b81310052127c6f38bdb0c8e32dc63d405781fe04c401480570256127c6bb8de71af22f6c32380f701da04b405d40f78b6a008463d83af06962e7400f80bb03e6050c1d581950bc1015e098814900520f4402b811307a6127c6f38bdb0c8e16d407d80f70042059a07bc14901fe0efc1e380f7004e))) (q (q (ReplayFast.packedGroup 6 0xacc0a283ed03da056c0838260805f07045cf821103da1864277802f0276139413b814300120ffc032805f06c604d2083c1091aee041a017c14503822e7c159802f1b661ad43d784790f1903460e08b9f025602140a2823e813307040f6847d06760b72042c2110646021203bc6190256365c03b82a902ae1e52042cdc917c5016e32280ef174208cc11a822b046219041a88347069a0cf42bf86330b0a114c1bd879501de09bc69d80d10a5a14c404c8141010a10bc214849d056e119c6f9805b01ad021607b8173010a0b7207bc0f7094a129c54840d186f60ea4077826f07aa03440308099008e016c0a080d703ea004c09181f2822f018404c40d181de10bc214849d177a185c6a7810301a2365a065c0cb09660a02070c0e11526144454a4069822e01a20a5cac715b207f450540ff80b203fa08ac6170229052618b82ae828b18640ac403b807602ea03bc5ff00ed04d6080801482670bac3bd40ff8aa20ef407f8bd4825f0ccc41341238b6a16a40af8262823f0c9c281411d80b207b41438265074e1c2a079c2690a1a03cc56b411b959e283c52e8ae300de2bba018cbfb006100a629b8028822f1cbc367823a822b104c6ec80d0803f007c0ab405380a6070a088c559029903ee6c8812681ef2bf42598a9481070904004826901060a3c0f140bf817e2a1454184a9150d03ce2f8808a8127024c109403185ea00c2053c53709ee16f42ab85d10482034c0e881511bbe04c4254814c8063002430c80b1181e0c7c057820d039600c405340f1858e02ea076c0a10029039e22981568197032c1d281848197059c52240bf817e032c57640e181c22c0425a8afc81c312ac15640df992e2eba06ec30518bd036e2ac816e81af049c27f812a81ab0c0c069407d841201f2068c0091aae00f2010cbe91aea0e9c02c8021196a04ca066c49504b9010e2f88b9702f22c4c2b6817503920df4021824d018a2d5204cc0ef04d2143404c8ad716a210ac04540cb896a2bba05fc4ad09562baa05dc2ff01762e1419e824e81770bfc02c81c1173102de12880fd177502d62ad84f501ce05aa059c0f702d502be004838d05ea3022049c269012502a62dd85d11921028e2e880291961024606680a30121012e15a804b0049029e15a8002806719a401940a58b862c941778c12813b052c3e1409b87462cac003409386060092048c50d1932078a002c0050321023600280ba8117001407d4075800a01d2041c0051a4d0206002827080b7001402d4077800a09d2035c0050149005e002801680cb00141034039800a00e202fc005014d0126002809c808f0014299403d800a16da01ac5d3028900c60028bcf1a4d00b610c877a804b0ad404f401d8942052200cc2f700bd004e0ef80ca800f026c3ca4005800e00b40798013000a009400c801d000e148428c8d468033001c0188019008d00c6003802d002601da00ec007005a03cc009801c805b001c00c8035006217240098007005a0da42948519099a133c5d68225078e02fc0878177007a13cc040403d805a275c495894f1396036c68d40358b92004c003802d06d207fa018c007003217240098007000a00b41b485b309a22eb40d782bd017e0ed437e811d036e247c41b82d1107900760028d64802704fc003c007000a00b41b48013003a0af41d68ced003a00b41b484d50b92004c15e83ad017e001c00285190b3a116c074835d022e187c1d1401d800e007400284cd007900760098007000a0bcc5fb801d12d600c420189d0806300b41e584b310ed007600286b2802700b41b48065017e0f1c0038005099a01240188cc3003a146426884cf0b3a004c1fe838101062f9c30f829f09aa047c0b28b750342024403580350962271c0788d2080d701ac0164083800e133402480810b9213cc1124081800a22d416085c9113901960038005099a012401ec031007a11d403285c909e62262032c0050b92048a024c01d000e00b428c84cd12d6275c01a81bd072a037c2e488970446229c5d681af08f231d40248b591a4210741b089ca809313440c1815302c2260200ec005005a0da400e80b305790076003801d0c1d001e31e80070986001c26684cf00ba1f9c02480650c8a004a032c9d113960f844ec40498976001e3228006807b00142668cde800f020409a8081097a0194250802d06d214a428c84cf01aa01246c680a9023613541fd811f16ea044434f80b7016a001c01e802b03062ec400d895880930014266850100260122040c005099a1404250802d06d20af44c5808106ea004c4b589d1006a0f2c43f887910f621f42dd85d30aaa137c37686f10dca1c545bd82f1180d02060168005099a1404250801312d6275c4e889cb0102037c1e58355083a0daa040c02d06d20af426689d113960f2c43c837710e5019600284cd0a02128401681a10026275c02384bd13b204d44e5804906aa10841e3836a8093276429485b108d6275c2d2843913961084439888b08f22252023c02d06d20af42e48260804b0eb422d401d800a133467b4013800a133435a8005099a1b12002c013000a012404683ad098a19042034013800a0124046802500260072012c0490992001200ec34b01c1004e1a78005800a190c00e80250b92004c28c81ab0c8600b41b482bd17590096047858d0a89007600985b30102009400e81e3005a) (ReplayFast.packedGroup 6 0x1dc46ea876e800731743d2874305ee000a017c06105f200bc0ce8352803b0be41a9400b80c218d402487950f320c8c005800d8c560262005c6310f360c8c29c871d18ba11dc3b880b30f5900161938dd48007004400180370bd218c4316856f0a4a149c62e86350f2a002c5fb82f30a8a0374002824f16a60cac0c0801d06a6013c07480cb008d0016318863500160bcc2a2879501ba004400185e9000a00dc62e810b078202840c3400b8c6a00440018795000a37041658156800b00dc20b805a800717a43168635042208bc3ca800303720322001c5e90c5a084400184130c6a08bc29285170a8a0f6c03c400398ba17a43168211000600341178635000a151402e843f0c6a00440058101020602b46e940058c6a1e542f48004800701043188c5d0a02185431a80110bd218b42b78211069a08bc5e58121052208b43ca800300be016c01e843b1b8231140798b3b16ae09541208beb008a0134036814f01c202fc63680d9019e06540c78ac901722b32020c615002217a4316863104220484292800300be016c01e8147009e1104074804080b716d42098be3021501062f4862d18ba154c21f83750f3601043cb404f882a08b4117870b1a762ef4076843e809b02ac0428a3709562882025c02516cd004631a8b9501bd0016002835102ae10e40478b3a800b190432287950b1a0d1c1a68633009e152419e8351032e2db4002851502ae016c092804d0be20044085804b181101361198231068e16341a6822b0c8a1e541a8800502ae016c136812b024a0cf407b86331a2205cc12781e503360134065812e800b18cc322849d009e15242c68b6d0c6619041a883470c8a065c3ca857f069a08c4115833d0c2e31dc5e883bf1b7a001403a811300fa01343ae404f8c8a001a026ccab009a12cc1c7401d82da03d2007c01d009e003a046c2ed0185020e17c824e80e315bc319832d01310146321805080df0ca42b780e480cb11dc3ca405981e21cf42a386431a321e6a028c017015e1e6406f80170be201fc0288313013d0146120813f060603542b28051028601bc0b0404f809e007423c87f880a3154402c805101f5014e30b820d0105005600a80398c821e6200ac0390626005201cc5710942188415a830303ea0354106824100ca327c614814300de2d2423d878700b20ef41f380ff174a0f8a00ac09f00a601c406a815b056a0c0c0fa820d002a03fc3854015856a0c0c0fa8b2f002a14bc04684190071014e321879501aa0c0c5a48053002e00e204fc09f0f2a0c0c053c0a70f35027e18182410a72190c051879a80a709042f282bb18a6027c14e40158aa22f7402980148003000410240e58c6602663cc86310c6a1e5404c8c9b0f3602c610a8790813318d406f407b97920b945e340618c6218d417c8b6b023e02c46eb84990097000c1c640258c6a1e5401285eb0b520c8c17c82df020a011e02584770ee100962d4832305f20b7c0128105007311dc3c940258c66179c2ef85a905f203945eb80390132011c012807b00c103961918c02818b13d429c816b016a1bc438a84af0259021e22187888023004400580c5010d02b608b879481371e1c141879880d301a404d402780d2009a00dc06900350076034801c812301a4169408b80d2064a027c069009d001e034800680ff01a4130407980d22eb2032c0690c8d01860348754809701a43ba404980d21e72023c0690f7900e603487c0804b01a43a2400f80d21ffa001c06903b90006185802502ba056c00185690ace05f43198527093e0c2c320824104ce09a414e85a7001e15f411882690a4a084403f811308e602b43ca818d02e20c5400084530235003e08c8351173d000e185815b01220ad40258003067e0c2c11880250c66190401c8b9f008e01e40328295001d011e18580250c6619040724039861608c4012863302ba19042a58795007217bc02380e50b1d011e668800e8073152c31981e1093e08c4185802502b6190400480e51ab20184023808b009200e41b2801481cb07a4007409f851609a404f406581d6019206fc069074503766ea80e6816f125405b40698c7a01a206bc79f0f262f44016879a813302643e24021860a0082068c2b5048217bc1928da48057154402c8305024e04a409c8351027a047406e83ed07ba0e9c015815d1a2502de2f48d770229027629c80de80ef01dc0a5409184d2009404840698c761e643ca809d00d2026204ec62f0f3d020e00b8082813318e43cd400182e212d4000408587d602ac25684a91445011e2bd8581008d01de0728a0503f62822037c19d033207ca032c0ef001d00be0bd8b610541006600c81c1021e0cfc170401983820acc00c802f028a2eb200cc065003204fc06b402f820a11ba00cc1c103da006423e806f03da00640aa812a803300bc00c81c1173e0acc04c8085067e132c0328076810b07b41278bdf010a2f8a04cc1ed038231ac1ff82e3010b058c0d28db880df0ce416e402f83822e7c00c82b30c86100200cc1c10032169c159814507da11ac130401983820064170833f024d006608380d11a9a143405b81c1173e07b4108806504ee04ec280802f013202140a881450c320434082835300320b6c3238ca7007a132c21d85b907d6096c0378111013901be5788ae514be2b440378a10820f070415981450b6a374413040658382)) (q (ReplayFast.packedGroup 5 0x102c100847f18290026003800b064e18c43cd80490f2a1c8c367807309ea13bc29c80db0ab20fcc38d8b310d5e16ec00182790002085c10e87490ea208e40468c8518ba102c18e847f06ea1af401983e8800f00240248007026e0034001875d002a1e6c00783b90e421b1c616876c802b002c006400f82660122004c0010f3e002c00480070f3602c43ca4009801e001c3ca8021002a1e4c2f48009048e020424a8025048a0df465940158f36012403780150bae1e5c06280b70e9d005605b8770801f001c024806501ad0036000879e800f0004318879e8003000400687950092003c17380070eda00540534007809200bc00782ed00021cf41dd872b0d62001c5fc802b0dd61d32007c0df001e104c0068017000200bc3b6801d0291003e3ca8049000214e42ab87910b820302000c02f01be00343ca8049001e007c000876d00721e6c39e87910b76151c1b682ed01821d342ae80d10f2d000600680df001e007c000876c803f005c3b6400f805e015400f400d80461d74024813300921e5423d800d00461d74007877b04d600dc3b5850f0e96377405e878f0a7200e201bc023001e1dec024875d17f21d341258ddd076e007e01c879a801f008c3bd875d00921cf404a8b24801b008401180490eba170c3ca87970bb2003c00d800d00761d02006c79500921d743cb85d9001e008c00d802f006e08e42e1801f001a03e4046873c801b1e54024847b001a1cec01dc54700c500de11c8c310e9900be011877a804b104c6d78c94801f1e5c2ec802300921d742e18795060a1dec175823918620c3c189801f001e1d3200fc04905d617642e1801e80471e545e8808a80430194024401f8a72018a00ec0f900d100662b88020802715c402840118ae2026a000c0010f31003e37c8798801b1ca43cc400b8c661e62001c633000601c400583230019002e19186350e3a0242001c003069a0c8c1a3800b04862f6400981f2801718d45e8807900060d1c191824f06a2002c09280fd03ee0d3409586350c621e54030819b0f3202ec1a28023018e116c0448d99196a015c06583b08017000c1a883230c6a1e5400e801109fe007c6cb40038f32000c00c83230692002c10b8635004a04f400e862d0e3a012c08781b9001d0076191803680330d241918635003218ac01d8b9300f1000e1918025000600bc3168527163a00943168527049201ec00e402f8006186417c835300d6168416f80611791000e04187990016085c31a81f7000600343ca804900ce2de459684770e81000e318879b005e000c01bc62b01c9000e01280e30f32002c10b863500ee1e5402483f3090e120c29c8003016a) (q (ReplayFast.packedGroup 4 0x14247875d1a320bac17780098ef6353439e40058aae001c3ae800100061e6c016845d0092123c03f805901e20012003c0030f361e7c00380090ba20c0c016876d04862fec3a680291705001e181800680131a4c000400780021a4c018877b01a6054412080010092004c3c885390ba216ec305802909ee04c40518b8905462dec20f87210dc6165c16683b8800b0124177873c8007190c000c00d0002005400180090ebd000e00a80070016003c2aa86310f3613d4001879500920fcc04e8477000a009a00ac0070426037c1818052801f0004003832701be002400780170125003e3b18de30ebd00260038001083a024c3ae400180021e5c00585590f2a0fcc318879b0006012427a877b05d60272000c795000e002c1f9800104aa0c9c318879b0092143c62e830501be125400c80cd1a6e003c1758009007e2bca007c0030ef500261f9853905d63514579871b0436021a000c7950092001c00586310f3616ec29c800304aa006c30e87250c9a1c6c59887230d9e09e400083f301b601cc27784fd09f613d400481f7065e314423f87810e8608e4642821d063a1aec32a82ab088a02941e684b68013001c00583270c621e6c02487950b7614e400182550036187439186cf00e613d427780db0ab20fcc35780090e661ce43a183b718ba) (ReplayFast.packedGroup 2 0x186350001000e00086930f3e000c00280d70f36001c2ab85d1009214e42dd80010eba1e4c00583c90152025c391831309221bc43678791006a124c3cb801100861d3412582170011002e3ae80491bae04ca002c55700061e6c0248539000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18098 : (runProg 6 (evenMask 217) (s18098,get4 s18098 0) p18098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4081 u15 15) u42 42) u79 79) u106 106)
  have u66 := (R (R (R (R Z4082 u15 15) u42 42) u79 79) u106 106)
  have u3 := (R (R (R (R Z4083 u15 15) u42 42) u79 79) u106 106)
  have u67 := (R (R (R (R Z4084 u15 15) u42 42) u79 79) u106 106)
  have u39 := (R (R (R (R (R Z5002 u15 15) u42 42) u79 79) u103 103) u106 106)
  have u50 := (R (R (R (R (R Z5015 u15 15) u42 42) u79 79) u106 106) u114 114)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have good : Claims4 f s18098 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5184,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1137,Z6943,Z1137,Z1137⟩,(R Z2077 u103 103),(R u128 Z3095 128)⟩,⟨⟨(R u68 Z365 68),(R (R Z5671 u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1358,Z7435,Z1358,Z1358⟩,Z2402,Z3445⟩,⟨⟨(R u78 Z633 78),Z6054,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1537 96),Z7788,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R Z2713 u114 114),Z3828⟩,⟨⟨(R Z969 u67 67),Z6394,(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z1814 u67 67) u103 103),(R u128 Z2896 128),(R (R Z4974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5305,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1205,Z7076,Z1205,Z1205⟩,Z2194,Z3211⟩,⟨⟨(R u65 Z424 65),(R (R Z5769 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z7480,Z1393,Z1393⟩,Z2454,Z3550⟩,⟨⟨(R u78 Z699 78),Z6138,(R u78 Z699 78),(R u78 Z699 78)⟩,(R u96 Z1581 96),(R u117 Z2742 117),Z3876⟩,⟨⟨(R u68 Z1008 68),Z6510,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u68 Z1851 68),(R u121 Z2934 121),(R (R Z5021 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5390,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),Z7190,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2242,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R Z517 u3 3),Z5814,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u96 Z1432 96),Z7582,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u128 Z2490 128),Z3620⟩,⟨⟨(R u1 Z814 1),Z6226,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u96 Z1643 96),(R u53 (R u50 Z2759 50) 53),(R (R Z4913 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),Z6618,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u117 Z1907 117),(R u57 (R u50 Z2951 50) 57),(R (R Z5052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5542 u42 42) u106 106),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1311,Z7389,Z1311,Z1311⟩,(R u46 Z2300 46),Z3376⟩,⟨⟨(R u4 Z566 4),Z5978,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,Z7675,Z1497,Z1497⟩,(R Z2635 u49 49),Z3762⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z6326,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,(R u65 Z1698 65),(R u53 (R u39 Z2820 39) 53),(R (R Z4944 u15 15) u79 79)⟩,⟨⟨Z1108,Z6749,Z1108,Z1108⟩,(R u39 Z1982 39),(R u121 Z3027 121),Z5130⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z5203,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1163,Z6979,Z1163,Z1163⟩,Z2082,Z3102⟩,⟨⟨(R u68 Z372 68),Z5705,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1372,Z7442,Z1372,Z1372⟩,Z2407,Z3472⟩,⟨⟨Z645,Z6074,Z645,Z645⟩,⟨(R u96 (R u78 Z1542 78) 96),Z7810,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,Z2717,Z3837⟩,⟨⟨(R u4 Z978 4),Z6440,(R u4 Z978 4),(R u4 Z978 4)⟩,Z1818,(R u128 Z2903 128),(R (R Z4993 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5333,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1212,Z7083,Z1212,Z1212⟩,Z2216,Z3237⟩,⟨⟨(R u65 Z431 65),(R (R Z5779 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1404,Z7502,Z1404,Z1404⟩,Z2459,Z3583⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z6160,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u96 Z1588 96),(R u117 Z2747 117),Z3881⟩,⟨⟨(R u68 Z1015 68),Z6526,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u68 Z1859 68),(R u121 Z2938 121),(R (R Z5028 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z5409,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u121 Z1274 121),Z7204,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2266 u42 42),Z3321⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5843,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1444,Z7618,Z1444,Z1444⟩,(R u128 Z2500 128),Z3642⟩,⟨⟨(R u65 Z849 65),Z6262,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u128 (R u96 Z1648 96) 128),(R u117 Z2782 117),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),Z6642,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1928,(R u121 Z2976 121),(R (R Z5063 u42 42) u106 106)⟩⟩,⟨⟨⟨Z334,Z5557,Z334,Z334⟩,⟨Z1329,Z7408,Z1329,Z1329⟩,Z2339,Z3386⟩,⟨⟨(R u68 Z581 68),Z5994,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,Z7699,Z1505,Z1505⟩,Z2662,Z3780⟩,⟨⟨Z917,Z6340,Z917,Z917⟩,Z1712,(R u117 Z2836 117),(R (R Z4952 u15 15) u79 79)⟩,⟨⟨Z1119,Z6788,Z1119,Z1119⟩,(R u39 Z2002 39),(R u121 Z3037 121),(R (R Z5149 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5248 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1179,Z7034,Z1179,Z1179⟩,(R u57 Z2102 57),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z387,(R (R Z5757 u42 42) u106 106),Z387,Z387⟩,⟨Z1379,Z7455,Z1379,Z1379⟩,(R u39 Z2418 39),Z3493⟩,⟨⟨(R u78 Z681 78),Z6092,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1546 78),Z7846,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u53 Z2729 53),Z3860⟩,⟨⟨(R u4 Z986 4),Z6466,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u4 Z1828 4),(R u57 Z2914 57),(R (R (R (R Z5012 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5358,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),Z7122,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2222,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z5784 u42 42) u106 106),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R Z1419 u32 32),Z7520,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u46 Z2467 46),Z3591⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z6186,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,(R Z1605 u79 79),(R u117 Z2751 117),Z3886⟩,⟨⟨(R u53 Z1027 53),Z6560,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u68 Z1864 68),(R u121 Z2942 121),(R (R Z5034 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5444 u42 42) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1280 121),Z7241,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2278,Z3351⟩,⟨⟨(R u4 Z551 4),Z5872,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,Z7630,Z1469,Z1469⟩,(R u121 (R u117 Z2551 117) 121),Z3684⟩,⟨⟨Z864,Z6294,Z864,Z864⟩,(R u128 (R u96 Z1652 96) 128),(R u117 Z2789 117),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1076,Z6666,Z1076,Z1076⟩,Z1963,(R u57 Z3000 57),Z5081⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5586,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1337,Z7423,Z1337,Z1337⟩,(R Z2346 u110 110),Z3418⟩,⟨⟨(R u68 Z589 68),Z6010,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z7730,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u50 Z2667 50),Z3789⟩,⟨⟨(R Z941 u3 3),Z6358,(R Z941 u3 3),(R Z941 u3 3)⟩,(R (R (R Z1763 u66 66) u106 106) u114 114),Z2859,(R (R Z4958 u15 15) u79 79)⟩,⟨⟨Z1126,Z6823,Z1126,Z1126⟩,(R u39 Z2036 39),(R u121 Z3041 121),(R (R Z5155 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5273 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1189,Z7070,Z1189,Z1189⟩,(R u121 Z2126 121),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5763 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z7468,Z1389,Z1389⟩,(R (R Z2449 u79 79) u103 103),Z3505⟩,⟨⟨(R u78 Z689 78),Z6114,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1568,(R u117 Z2738 117),Z3868⟩,⟨⟨(R u68 Z999 68),Z6484,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u4 Z1836 4),(R u121 Z2930 121),(R (R (R (R Z5017 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5378 u42 42) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),Z7160,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2236,(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u78 Z478 78),Z5792,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1424,Z7558,Z1424,Z1424⟩,Z2485,Z3603⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z6210,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,(R u96 Z1638 96),(R u53 Z2755 53),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨(R u53 Z1039 53),Z6592,(R u53 Z1039 53),(R u53 Z1039 53)⟩,(R u53 Z1888 53),Z2946,(R (R Z5041 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z5500,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1300,Z7259,Z1300,Z1300⟩,Z2293,Z3357⟩,⟨⟨(R u4 Z560 4),Z5962,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,Z7657,Z1479,Z1479⟩,(R u50 (R Z2585 u49 49) 50),Z3729⟩,⟨⟨Z891,Z6310,Z891,Z891⟩,(R u1 Z1668 1),(R u53 (R u39 Z2809 39) 53),(R (R Z4937 u15 15) u79 79)⟩,⟨⟨Z1093,Z6702,Z1093,Z1093⟩,Z1973,(R u57 Z3010 57),(R (R Z5105 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5667 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1341,Z7429,Z1341,Z1341⟩,(R u46 Z2356 46),Z3425⟩,⟨⟨Z599,Z6030,Z599,Z599⟩,⟨(R u96 (R u78 Z1529 78) 96),Z7770,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,(R u50 Z2678 50),Z3806⟩,⟨⟨Z961,Z6378,Z961,Z961⟩,(R Z1789 u3 3),(R Z2883 u64 64),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨Z1130,Z6902,Z1130,Z1130⟩,Z2056,(R Z3074 u64 64),Z5165⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z5190,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1146,Z6944,Z1146,Z1146⟩,(R Z2078 u103 103),(R u128 Z3096 128)⟩,⟨⟨(R u68 Z366 68),Z5675,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1363,Z7438,Z1363,Z1363⟩,(R u39 Z2403 39),Z3469⟩,⟨⟨(R u78 Z634 78),Z6058,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z7803,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,(R Z2714 u114 114),Z3829⟩,⟨⟨Z970,Z6418,Z970,Z970⟩,(R Z1815 u67 67),(R u128 Z2899 128),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5310,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1206 u32 32),Z7077,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2196,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5770 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z7481,Z1394,Z1394⟩,(R u46 Z2455 46),Z3566⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6142,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,(R u96 Z1583 96),(R u117 Z2743 117),Z3877⟩,⟨⟨(R u68 Z1010 68),Z6514,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u68 Z1853 68),(R u121 Z2935 121),(R (R Z5022 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5398,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z7191,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2248,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z5816,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u96 Z1433 96),Z7586,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u128 Z2497 128),Z3633⟩,⟨⟨(R u65 Z840 65),Z6234,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u128 (R u96 Z1645 96) 128),(R u53 (R u50 Z2760 50) 53),(R (R Z4916 u15 15) u79 79)⟩,⟨⟨(R u117 Z1059 117),Z6622,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u117 Z1914 117),(R u57 Z2953 57),(R (R Z5053 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R Z5543 u42 42) u106 106),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1313,Z7400,Z1313,Z1313⟩,Z2321,Z3382⟩,⟨⟨(R u68 Z574 68),Z5982,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,Z7679,Z1498,Z1498⟩,(R Z2639 u49 49),Z3775⟩,⟨⟨(R (R Z914 u66 66) u114 114),Z6328,(R (R Z914 u66 66) u114 114),(R (R Z914 u66 66) u114 114)⟩,(R u65 Z1700 65),(R u53 Z2821 53),(R (R Z4947 u15 15) u79 79)⟩,⟨⟨Z1113,Z6781,Z1113,Z1113⟩,(R u39 Z1984 39),(R u121 Z3028 121),Z5131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5208,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1176,Z7006,Z1176,Z1176⟩,Z2083,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z5753 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1373,Z7447,Z1373,Z1373⟩,(R u39 Z2409 39),Z3488⟩,⟨⟨(R Z651 u79 79),Z6078,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1543 78),Z7824,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R Z2718 u114 114),Z3854⟩,⟨⟨(R u4 Z980 4),Z6442,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u4 Z1822 4),Z2904,(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5338,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u96 Z1217 96),Z7089,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2219,(R u128 Z3245 128)⟩,⟨⟨Z436,(R (R Z5780 u42 42) u106 106),Z436,Z436⟩,⟨Z1410,Z7509,Z1410,Z1410⟩,Z2461,Z3585⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z6162,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,Z1592,(R u117 Z2748 117),Z3882⟩,⟨⟨(R u68 Z1016 68),Z6538,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u68 Z1860 68),(R u121 Z2939 121),(R (R Z5029 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z5412,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1276 121),Z7221,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2268 u42 42),Z3331⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5864,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1447,Z7620,Z1447,Z1447⟩,(R Z2502 u110 110),Z3647⟩,⟨⟨(R u65 Z851 65),Z6270,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u96 Z1649 96),(R u117 Z2783 117),(R (R Z4925 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),Z6646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u46 Z1935 46),(R u121 Z2979 121),Z5071⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5559,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,Z7412,Z1334,Z1334⟩,(R Z2342 u110 110),Z3412⟩,⟨⟨(R u68 Z583 68),Z5998,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1507,Z7718,Z1507,Z1507⟩,Z2663,Z3784⟩,⟨⟨Z935,Z6342,Z935,Z935⟩,(R (R Z1734 u2 2) u42 42),(R u117 Z2843 117),(R (R Z4954 u15 15) u79 79)⟩,⟨⟨Z1121,Z6790,Z1121,Z1121⟩,Z2030,(R u121 Z3038 121),(R (R Z5150 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5268 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1180,Z7038,Z1180,Z1180⟩,(R u121 Z2121 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5758 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z7456,Z1384,Z1384⟩,Z2428,Z3498⟩,⟨⟨(R u78 Z683 78),Z6094,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1553,(R u53 Z2735 53),Z3861⟩,⟨⟨(R u4 Z987 4),Z6470,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u4 Z1831 4),(R u57 Z2918 57),(R (R (R (R Z5013 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5360,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),Z7123,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2224,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z5785 u42 42) u106 106),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R Z1420 u32 32),Z7525,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u46 Z2469 46),Z3593⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z6190,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,(R u96 Z1635 96),(R u117 Z2752 117),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),Z6562,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1871,(R u121 Z2943 121),(R (R Z5035 u15 15) u79 79)⟩⟩,⟨⟨⟨Z264,(R (R Z5468 u42 42) u106 106),Z264,Z264⟩,⟨Z1282,Z7242,Z1282,Z1282⟩,(R Z2289 u106 106),Z3352⟩,⟨⟨(R u4 Z554 4),Z5923,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,Z7633,Z1470,Z1470⟩,(R u50 Z2576 50),Z3691⟩,⟨⟨(R u50 Z877 50),Z6298,(R u50 Z877 50),(R u50 Z877 50)⟩,(R u96 Z1653 96),Z2806,(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z1087,Z6678,Z1087,Z1087⟩,Z1966,(R u57 Z3001 57),Z5083⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5663 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1338,Z7426,Z1338,Z1338⟩,Z2347,Z3420⟩,⟨⟨(R u68 Z590 68),Z6018,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1526 u14 14) u32 32),Z7754,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u50 Z2668 50),Z3801⟩,⟨⟨Z954,Z6362,Z954,Z954⟩,(R (R (R Z1764 u66 66) u106 106) u114 114),Z2878,(R (R Z4962 u15 15) u79 79)⟩,⟨⟨Z1127,Z6826,Z1127,Z1127⟩,(R u39 Z2038 39),Z3052,(R (R Z5156 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5274 u42 42) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1192,Z7071,Z1192,Z1192⟩,(R u121 Z2128 121),(R u46 Z3178 46)⟩,⟨⟨(R u65 Z418 65),(R (R Z5764 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z7474,Z1390,Z1390⟩,(R Z2450 u79 79),Z3531⟩,⟨⟨(R u78 Z690 78),Z6122,(R u78 Z690 78),(R u78 Z690 78)⟩,Z1571,(R u117 Z2739 117),Z3873⟩,⟨⟨(R u68 Z1002 68),Z6486,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u4 Z1837 4),(R u121 Z2931 121),(R (R (R (R Z5018 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5379 u42 42) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),Z7164,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2238,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5795,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u96 Z1427 96),Z7567,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u128 Z2486 128),Z3609⟩,⟨⟨(R u78 Z797 78),Z6214,(R u78 Z797 78),(R u78 Z797 78)⟩,(R u128 (R u96 Z1639 96) 128),(R u53 Z2756 53),(R (R Z4909 u15 15) u79 79)⟩,⟨⟨(R u53 Z1041 53),Z6602,(R u53 Z1041 53),(R u53 Z1041 53)⟩,(R u53 Z1891 53),(R u57 Z2947 57),(R (R Z5047 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z5504,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1302,Z7280,Z1302,Z1302⟩,(R Z2294 u106 106),Z3359⟩,⟨⟨(R u4 Z561 4),Z5966,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1485,Z7660,Z1485,Z1485⟩,Z2613,Z3735⟩,⟨⟨Z895,Z6314,Z895,Z895⟩,(R u65 Z1689 65),(R u53 Z2810 53),(R (R Z4938 u15 15) u79 79)⟩,⟨⟨Z1098,Z6716,Z1098,Z1098⟩,(R Z1974 u110 110),(R u57 Z3011 57),Z5108⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z5668 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,Z7431,Z1346,Z1346⟩,(R u46 Z2362 46),Z3427⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z6034,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1530 96),Z7782,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2683,Z3823⟩,⟨⟨(R Z964 u67 67),Z6382,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1799,(R u128 Z2890 128),(R (R (R (R Z4969 u15 15) u42 42) u79 79) u106 106)⟩,⟨⟨Z1134,Z6934,Z1134,Z1134⟩,Z2067,(R u128 Z3083 128),Z5170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5192,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1160,Z6968,Z1160,Z1160⟩,(R Z2080 u103 103),(R u128 Z3097 128)⟩,⟨⟨(R u68 Z367 68),Z5678,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1364,Z7439,Z1364,Z1364⟩,Z2404,Z3470⟩,⟨⟨(R u78 Z635 78),Z6062,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z7806,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,(R Z2715 u114 114),Z3830⟩,⟨⟨(R u4 Z973 4),Z6426,(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z1816 u67 67) u103 103),(R u128 Z2900 128),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5322,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),Z7079,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2198,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5771 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1398,Z7486,Z1398,Z1398⟩,(R u46 Z2456 46),Z3575⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z6146,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,(R u96 Z1584 96),(R u117 Z2744 117),Z3878⟩,⟨⟨(R u68 Z1012 68),Z6522,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u68 Z1854 68),(R u121 Z2936 121),(R (R Z5024 u15 15) u79 79)⟩⟩,⟨⟨⟨Z228,Z5401,Z228,Z228⟩,⟨(R u121 Z1270 121),Z7193,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2261,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z535,Z5821,Z535,Z535⟩,⟨(R u96 Z1438 96),Z7599,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2498,Z3637⟩,⟨⟨(R u65 Z843 65),Z6238,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u96 Z1646 96),(R u53 Z2761 53),(R (R Z4919 u15 15) u79 79)⟩,⟨⟨(R u117 Z1062 117),Z6630,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u117 Z1917 117),(R u57 (R u50 Z2955 50) 57),(R (R Z5054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R (R Z5544 u42 42) u106 106),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1316,Z7401,Z1316,Z1316⟩,Z2334,Z3384⟩,⟨⟨(R u68 Z577 68),Z5986,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,Z7685,Z1499,Z1499⟩,Z2660,Z3776⟩,⟨⟨(R (R Z915 u66 66) u114 114),Z6330,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,(R u65 Z1703 65),(R u53 (R u39 Z2822 39) 53),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨Z1114,Z6782,Z1114,Z1114⟩,(R u39 Z1986 39),(R u121 Z3029 121),Z5136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5212 u42 42) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z7024,Z1177,Z1177⟩,(R u57 Z2095 57),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z5754 u42 42) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,Z7448,Z1375,Z1375⟩,(R u39 Z2412 39),Z3489⟩,⟨⟨(R u78 Z679 78),Z6082,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1544,Z7834,Z1544,Z1544⟩,(R u53 Z2721 53),Z3858⟩,⟨⟨(R u4 Z982 4),Z6454,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u4 Z1825 4),(R u128 Z2905 128),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z5339,Z175,Z175⟩,⟨(R u96 Z1219 96),Z7107,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2220,Z3263⟩,⟨⟨Z440,(R (R Z5781 u42 42) u106 106),Z440,Z440⟩,⟨(R Z1415 u32 32),Z7510,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2463,Z3586⟩,⟨⟨Z758,Z6174,Z758,Z758⟩,Z1594,(R u117 Z2749 117),Z3883⟩,⟨⟨Z1018,Z6546,Z1018,Z1018⟩,(R u68 Z1862 68),(R u121 Z2940 121),(R (R Z5031 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z5415,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u121 Z1277 121),Z7227,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2274,Z3337⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5866,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1448,Z7621,Z1448,Z1448⟩,(R u121 (R u117 Z2544 117) 121),Z3649⟩,⟨⟨(R u65 Z854 65),Z6284,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u128 (R u96 Z1650 96) 128),(R u117 Z2787 117),(R (R (R (R Z4927 u15 15) u42 42) u79 79) u106 106)⟩,⟨⟨(R u117 Z1069 117),Z6654,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u46 Z1939 46),(R (R Z2998 u106 106) u114 114),(R (R Z5078 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5570,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1335,Z7414,Z1335,Z1335⟩,(R Z2344 u110 110),Z3413⟩,⟨⟨(R u68 Z586 68),Z6002,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1509,Z7720,Z1509,Z1509⟩,Z2665,Z3786⟩,⟨⟨(R Z938 u3 3),Z6350,(R Z938 u3 3),(R Z938 u3 3)⟩,(R (R Z1760 u66 66) u106 106),(R u117 Z2845 117),(R (R (R (R Z4956 u15 15) u42 42) u79 79) u106 106)⟩,⟨⟨Z1123,Z6791,Z1123,Z1123⟩,(R u39 Z2032 39),(R u121 Z3039 121),(R (R Z5153 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5269 u42 42) u106 106),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1182,Z7042,Z1182,Z1182⟩,(R u121 Z2123 121),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5759 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,Z7458,Z1386,Z1386⟩,Z2439,Z3501⟩,⟨⟨(R u78 Z684 78),Z6106,(R u78 Z684 78),(R u78 Z684 78)⟩,Z1564,(R u53 (R Z2736 u49 49) 53),Z3862⟩,⟨⟨(R u4 Z989 4),Z6474,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u4 Z1833 4),(R u57 Z2922 57),(R (R (R (R Z5014 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5374 u42 42) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),Z7131,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2228,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u78 Z467 78),(R (R Z5786 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u96 Z1421 96),Z7528,(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2472,Z3596⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z6202,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,(R u128 (R u96 Z1636 96) 128),Z2753,(R (R Z4905 u15 15) u79 79)⟩,⟨⟨(R u53 Z1036 53),Z6570,(R u53 Z1036 53),(R u53 Z1036 53)⟩,(R u53 (R u39 Z1874 39) 53),(R u121 Z2944 121),(R (R Z5038 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5469 u42 42) u106 106),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1288,Z7245,Z1288,Z1288⟩,(R Z2290 u106 106),Z3353⟩,⟨⟨(R u4 Z555 4),Z5954,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z7641,Z1472,Z1472⟩,(R u50 (R Z2581 u49 49) 50),Z3725⟩,⟨⟨(R u50 Z882 50),Z6302,(R u50 Z882 50),(R u50 Z882 50)⟩,(R u1 Z1663 1),(R u53 Z2807 53),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1088,Z6680,Z1088,Z1088⟩,(R Z1971 u110 110),(R u57 Z3002 57),Z5086⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5664 u42 42) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1339,Z7427,Z1339,Z1339⟩,(R u46 Z2350 46),Z3422⟩,⟨⟨(R u68 Z592 68),Z6020,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1527 96),Z7756,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2671,Z3803⟩,⟨⟨Z956,Z6370,Z956,Z956⟩,Z1765,(R Z2880 u64 64),(R (R Z4964 u15 15) u79 79)⟩,⟨⟨Z1128,Z6845,Z1128,Z1128⟩,Z2044,Z3072,Z5157⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5275 u42 42) u106 106),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1198,Z7072,Z1198,Z1198⟩,Z2189,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z5765 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z7476,Z1391,Z1391⟩,(R (R Z2451 u79 79) u103 103),Z3546⟩,⟨⟨(R u78 Z692 78),Z6126,(R u78 Z692 78),(R u78 Z692 78)⟩,(R (R Z1578 u15 15) u32 32),(R u117 Z2740 117),Z3874⟩,⟨⟨(R u68 Z1004 68),Z6494,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u4 Z1838 4),(R u121 Z2932 121),(R (R (R (R Z5019 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5380 u42 42) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1250 57),Z7188,(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2239,(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z5801,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1429,Z7575,Z1429,Z1429⟩,(R u128 Z2488 128),Z3610⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z6222,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,(R u128 (R u96 Z1641 96) 128),(R u53 Z2757 53),(R (R (R (R Z4911 u15 15) u42 42) u79 79) u106 106)⟩,⟨⟨(R u117 Z1053 117),Z6606,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u117 Z1903 117),(R u57 (R u50 Z2948 50) 57),(R (R Z5049 u15 15) u79 79)⟩⟩,⟨⟨⟨Z281,(R (R Z5522 u42 42) u106 106),Z281,Z281⟩,⟨Z1305,Z7284,Z1305,Z1305⟩,Z2295,Z3373⟩,⟨⟨(R u4 Z563 4),Z5970,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,Z7665,Z1495,Z1495⟩,Z2623,Z3746⟩,⟨⟨Z901,Z6318,Z901,Z901⟩,(R u65 Z1692 65),(R u53 Z2817 53),(R (R (R (R Z4942 u15 15) u42 42) u79 79) u106 106)⟩,⟨⟨Z1101,Z6719,Z1101,Z1101⟩,(R Z1975 u110 110),(R u57 Z3012 57),Z5114⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z5669 u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1347,Z7432,Z1347,Z1347⟩,(R u46 (R (R Z2370 u14 14) u42 42) 46),Z3428⟩,⟨⟨(R u78 Z631 78),Z6042,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u78 Z1532 78),Z7784,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2684,Z3826⟩,⟨⟨(R Z966 u67 67),Z6390,(R Z966 u67 67),(R Z966 u67 67)⟩,Z1805,(R u128 Z2893 128),(R (R Z4971 u15 15) u79 79)⟩,⟨⟨Z1135,Z6935,Z1135,Z1135⟩,Z2068,(R u128 Z3084 128),Z5171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5193,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1161,Z6976,Z1161,Z1161⟩,(R Z2081 u103 103),Z3098⟩,⟨⟨(R u68 Z371 68),Z5700,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1370,Z7441,Z1370,Z1370⟩,(R u39 Z2406 39),Z3471⟩,⟨⟨Z644,Z6070,Z644,Z644⟩,⟨(R u96 Z1541 96),Z7809,(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R Z2716 u114 114),Z3833⟩,⟨⟨(R u4 Z976 4),Z6430,(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R Z1817 u67 67) u103 103),(R u128 Z2902 128),(R (R (R (R Z4992 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5326,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1210 96),Z7080,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2207,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5772 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1403,Z7501,Z1403,Z1403⟩,(R u46 Z2458 46),Z3582⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6150,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,(R u96 Z1586 96),(R u117 Z2745 117),Z3880⟩,⟨⟨(R u68 Z1013 68),Z6524,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u68 Z1857 68),(R u121 Z2937 121),(R (R Z5027 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z5408,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u121 Z1271 121),Z7199,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2264 u42 42),(R u128 Z3311 128)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5822,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u96 Z1439 96),Z7602,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u128 Z2499 128),Z3641⟩,⟨⟨(R u65 Z845 65),Z6250,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u128 (R u96 Z1647 96) 128),(R u53 Z2762 53),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z6634,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1924,(R u121 Z2973 121),Z5058⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),(R (R Z5549 u42 42) u106 106),(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1328,Z7402,Z1328,Z1328⟩,Z2336,Z3385⟩,⟨⟨(R u68 Z580 68),Z5990,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z7691,Z1500,Z1500⟩,Z2661,Z3778⟩,⟨⟨(R (R Z916 u66 66) u114 114),Z6338,(R (R Z916 u66 66) u114 114),(R (R Z916 u66 66) u114 114)⟩,Z1706,(R u117 Z2833 117),(R (R Z4951 u15 15) u79 79)⟩,⟨⟨Z1116,Z6787,Z1116,Z1116⟩,(R u39 Z1995 39),(R u121 Z3036 121),(R (R Z5148 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5225 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1178,Z7028,Z1178,Z1178⟩,(R u57 Z2100 57),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z5756 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,Z7450,Z1377,Z1377⟩,(R u39 Z2415 39),Z3491⟩,⟨⟨(R u78 Z680 78),Z6090,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1545 78),Z7835,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2725 53),Z3859⟩,⟨⟨(R u4 Z984 4),Z6462,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u4 Z1827 4),Z2908,(R (R Z4999 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5353 u42 42) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),Z7108,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2221,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5783 u42 42) u106 106),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1418,Z7516,Z1418,Z1418⟩,(R u46 Z2465 46),Z3589⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z6178,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,Z1597,(R u117 Z2750 117),Z3884⟩,⟨⟨Z1023,Z6558,Z1023,Z1023⟩,(R u68 Z1863 68),(R u121 Z2941 121),(R (R Z5032 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z5417,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1279 121),Z7236,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2276,Z3341⟩,⟨⟨(R u4 Z548 4),Z5868,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,Z7624,Z1450,Z1450⟩,(R u121 (R u117 Z2550 117) 121),Z3651⟩,⟨⟨Z859,Z6286,Z859,Z859⟩,(R u128 (R u96 Z1651 96) 128),(R u117 Z2788 117),(R (R Z4929 u15 15) u79 79)⟩,⟨⟨Z1070,Z6664,Z1070,Z1070⟩,(R u46 Z1942 46),Z2999,Z5080⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5584,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1336,Z7420,Z1336,Z1336⟩,(R Z2345 u110 110),Z3417⟩,⟨⟨(R u68 Z587 68),Z6006,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,Z7724,Z1518,Z1518⟩,Z2666,Z3787⟩,⟨⟨(R Z940 u3 3),Z6354,(R Z940 u3 3),(R Z940 u3 3)⟩,(R (R (R Z1762 u66 66) u106 106) u114 114),(R u117 Z2847 117),(R (R Z4957 u15 15) u79 79)⟩,⟨⟨Z1124,Z6803,Z1124,Z1124⟩,(R u39 Z2033 39),(R u121 Z3040 121),(R (R Z5154 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5270 u42 42) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1186,Z7068,Z1186,Z1186⟩,(R u121 Z2125 121),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5761 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,Z7465,Z1388,Z1388⟩,(R Z2448 u103 103),Z3503⟩,⟨⟨(R u78 Z686 78),Z6110,(R u78 Z686 78),(R u78 Z686 78)⟩,Z1566,(R u117 Z2737 117),Z3866⟩,⟨⟨(R u4 Z990 4),Z6482,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u4 Z1834 4),(R u57 (R Z2929 u49 49) 57),(R (R (R (R Z5016 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5375 u42 42) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1231,Z7158,Z1231,Z1231⟩,Z2234,(R u128 Z3301 128)⟩,⟨⟨(R u78 Z472 78),Z5789,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1423,Z7533,Z1423,Z1423⟩,(R Z2479 u64 64),Z3601⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z6206,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,(R u96 Z1637 96),(R u53 (R u50 Z2754 50) 53),(R (R Z4906 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),Z6578,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u53 (R u39 Z1885 39) 53),(R u121 Z2945 121),(R (R Z5039 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R Z5471 u42 42) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1299,Z7246,Z1299,Z1299⟩,(R Z2291 u106 106),Z3355⟩,⟨⟨(R u4 Z557 4),Z5958,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z7649,Z1473,Z1473⟩,(R u50 (R Z2582 u49 49) 50),Z3726⟩,⟨⟨(R Z885 u2 2),Z6306,(R Z885 u2 2),(R Z885 u2 2)⟩,(R u1 Z1666 1),(R u53 Z2808 53),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z1090,Z6682,Z1090,Z1090⟩,(R Z1972 u110 110),(R u57 Z3003 57),Z5087⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5665 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1340,Z7428,Z1340,Z1340⟩,(R u46 Z2351 46),Z3424⟩,⟨⟨Z595,Z6022,Z595,Z595⟩,⟨(R u96 Z1528 96),Z7760,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u50 Z2677 50),Z3805⟩,⟨⟨Z958,Z6374,Z958,Z958⟩,(R u39 Z1782 39),(R Z2881 u64 64),(R (R Z4965 u15 15) u79 79)⟩,⟨⟨Z1129,Z6875,Z1129,Z1129⟩,Z2047,(R Z3073 u64 64),Z5164⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),(R (R Z5276 u42 42) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),Z7073,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2190,(R Z3209 u110 110)⟩,⟨⟨(R u65 Z422 65),(R (R Z5766 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,Z7477,Z1392,Z1392⟩,(R (R Z2452 u79 79) u103 103),Z3547⟩,⟨⟨(R u78 Z695 78),Z6130,(R u78 Z695 78),(R u78 Z695 78)⟩,(R u96 Z1580 96),(R u117 Z2741 117),Z3875⟩,⟨⟨(R u68 Z1006 68),Z6502,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u68 Z1848 68),(R u121 Z2933 121),(R (R (R (R Z5020 u15 15) u42 42) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5388,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1251 57),Z7189,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2241,(R u128 Z3307 128)⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5809,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1430,Z7576,Z1430,Z1430⟩,Z2489,Z3613⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z6224,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,(R u128 (R u96 Z1642 96) 128),(R u53 (R u50 Z2758 50) 53),(R (R Z4912 u15 15) u79 79)⟩,⟨⟨(R u117 Z1056 117),Z6610,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u117 Z1905 117),(R u57 Z2950 57),(R (R Z5051 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5529,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1310,Z7290,Z1310,Z1310⟩,(R u46 Z2299 46),Z3375⟩,⟨⟨(R u4 Z564 4),Z5974,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z7671,Z1496,Z1496⟩,(R Z2634 u49 49),Z3756⟩,⟨⟨(R Z911 u66 66),Z6322,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u65 Z1694 65),(R u53 (R u39 Z2818 39) 53),(R (R Z4943 u15 15) u79 79)⟩,⟨⟨Z1103,Z6725,Z1103,Z1103⟩,(R Z1976 u110 110),(R u121 Z3026 121),(R (R Z5128 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z5670 u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1349,Z7434,Z1349,Z1349⟩,Z2401,Z3430⟩,⟨⟨(R u78 Z632 78),Z6046,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1534 78),Z7785,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2698,Z3827⟩,⟨⟨(R Z967 u67 67),Z6392,(R Z967 u67 67),(R Z967 u67 67)⟩,(R (R Z1813 u67 67) u103 103),(R u128 Z2894 128),(R (R Z4972 u15 15) u79 79)⟩,⟨⟨Z1136,Z6940,Z1136,Z1136⟩,Z2071,(R u128 Z3090 128),Z5176⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18098 ok18098)
