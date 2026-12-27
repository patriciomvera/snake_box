import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 7969714092754625363980) (lf 155653)) (node (lf 56628003266595) (lf 1080966174076698682) (lf 7969822198936891752496) (lf 56628003266595)) (node (lf 69823216607263) (lf 8264979110216524578862) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810525) (lf 1080989262411497556) (lf 1810525) (lf 1810525))) (node (node (lf 9597722763) (lf 3522871) (lf 6124994653782087483412) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1035953267547095140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023109831) (lf 9371873829932193398836) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 1022420478901846028) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013723795) (lf 3539291) (lf 972862191974416406) (lf 12013723795)) (node (lf 3959857203) (lf 102262634922014) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301325) (lf 9371954895824997842998) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211023) (lf 124807321698366) (lf 7584211023) (lf 7584211023))) (node (node (lf 6241394701) (lf 131950321729566) (lf 1044953871141371992) (lf 6241394701)) (node (lf 66524279136297) (lf 819749698234925100) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134467) (lf 963882476215369804) (lf 14430134467) (lf 14430134467)) (node (lf 7852433461) (lf 1022424880169648188) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597575) (lf 3227927) (lf 8560117989505461846028) (lf 1597575)) (node (lf 127005875364007) (lf 981897977524863054) (lf 7969849224932702535736) (lf 127005875364007)) (node (lf 516153) (lf 1080959575597416494) (lf 516153) (lf 516153)) (node (lf 15101288663) (lf 9371972927815693402198) (lf 15101288663) (lf 15101288663))) (node (node (lf 112711552868493) (lf 3195205) (lf 6789122476433113088020) (lf 112711552868493)) (node (lf 846771849111306380) (lf 139646903238776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047159881) (lf 8412724202890844700724) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394310) (lf 1022418280012775438) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 98966248267908) (lf 3309929) (lf 8560145016600784257046) (lf 98966248267908)) (node (lf 33538661720085) (lf 119852807913502) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300615) (lf 8855355991966666555450) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 1022425977802244128) (lf 17114718383) (lf 17114718383))) (node (node (lf 1288063580436160526) (lf 94566926450732) (lf 8117360113933724549152) (lf 1288063580436160526)) (node (lf 105016045559987) (lf 9371864818334892130348) (lf 105016045559987) (lf 105016045559987)) (node (lf 102762974726246480931749908) (lf 8855419052257054507084) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 1044959921273897028) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 122887) (lf 3227941) (lf 693636815516778510) (lf 122887)) (node (lf 7046897705) (lf 139646903238740) (lf 8117450202418946539582) (lf 7046897705)) (node (lf 13356277955) (lf 1080959576134516782) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800657) (lf 9372026973210245202010) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 783705509597364358) (lf 3408207) (lf 7010510426915794632724) (lf 783705509597364358)) (node (lf 105015240155279) (lf 918829986595848222) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302214667) (lf 8043618185729653817398) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 1022418280415428628) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1677910037) (lf 3506547) (lf 855775199000772646) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 1026943867054456862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843434573) (lf 8265105217603160948794) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 1022418281623388198) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 123156108083344) (lf 98964972666932) (lf 7674701306558673305632) (lf 123156108083344)) (node (lf 33539064504365) (lf 8412697176895033917484) (lf 33539064504365) (lf 33539064504365)) (node (lf 14430134423) (lf 1008919572671791182) (lf 14430134423) (lf 14430134423)) (node (lf 1999068) (lf 6051198665889813790732) (lf 1999068) (lf 1999068)))) (node (node (node (lf 1253511) (lf 3440943) (lf 6789122473134578204686) (lf 1253511)) (node (lf 3959775267) (lf 1080983766262743130) (lf 3959775267) (lf 3959775267)) (node (lf 97926681115941660810297348) (lf 8486340042399976734772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 1144039658134372452) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10805715087) (lf 3408215) (lf 8560145015501272629268) (lf 10805715087)) (node (lf 7583703085) (lf 1144013269854748702) (lf 7583703085) (lf 7583703085)) (node (lf 51132727140365) (lf 1026920777310175286) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 846759199962005526) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 3473791) (lf 1044936278955327544) (lf 14563877013)) (node (lf 105015777091735) (lf 783720901215895596) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579145) (lf 8486529196882861523002) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 1044959919931719728) (lf 2007267) (lf 2007267))) (node (node (lf 88255274378863047984037892) (lf 963870384741597238) (lf 6789194542823244169252) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 6715425586424339398702) (lf 8523341883) (lf 8523341883)) (node (lf 123159866687640) (lf 1144027563506466894) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121098337) (lf 828747003227209740) (lf 8121098337) (lf 8121098337))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 6789149493632830849036) (lf 286731)) (node (lf 88859811120682653817520134) (lf 112159246417996) (lf 7969849220534656024624) (lf 88859811120682653817520134)) (node (lf 140200551833775) (lf 7600977388355065577518) (lf 140200551833775) (lf 140200551833775)) (node (lf 51133398294605) (lf 1144040757645852756) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10403045515) (lf 3440955) (lf 747682210471264276) (lf 10403045515)) (node (lf 103915728511147) (lf 1144039658604183652) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489772093574) (lf 1080962874132299828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1099005867797004484) (lf 1022431474018287628) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7010483406417541988374) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 963882476215304222) (lf 12282405043) (lf 12282405043)) (node (lf 990906280989769868) (lf 9371972910223507357750) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449927727) (lf 124809066528856) (lf 7449927727) (lf 7449927727))) (node (node (lf 6241624085) (lf 139646903238686) (lf 6789140497428692369440) (lf 6241624085)) (node (lf 94300641405253634983526424) (lf 8043618180232095678508) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 981902380672499858) (lf 1035940071327039564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023543) (lf 972880880249536572) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3391773) (lf 8117450174931155845132) (lf 1335443)) (node (lf 8486322024707362447494) (lf 113258624122958) (lf 7969876246530466807864) (lf 8486322024707362447494)) (node (lf 4094107697) (lf 8855401021365870575662) (lf 4094107697) (lf 4094107697)) (node (lf 17114603735) (lf 1144031961552978006) (lf 17114603735) (lf 17114603735))) (node (node (lf 918828891447050372) (lf 3342661) (lf 7305631310497920057364) (lf 918828891447050372)) (node (lf 26941189316623) (lf 819749693805658142) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 9371954894725486215220) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022425976594284558) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 47832447049751) (lf 3441003) (lf 747685509408800800) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 8053751838) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131405666967751) (lf 8265069188806141919290) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856913489) (lf 1044959918857977888) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214846489) (lf 918829990421299246) (lf 7231952427191074488352) (lf 2214846489)) (node (lf 103916399583387) (lf 981879282807242796) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104419557713788998) (lf 8486511192379956658252) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147497) (lf 1022435876628267088) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1171591) (lf 3227943) (lf 8559964868217642598414) (lf 1171591)) (node (lf 15637749927) (lf 1008923973201428566) (lf 8117504248913009967172) (lf 15637749927)) (node (lf 14161600707) (lf 7527091336166825705524) (lf 14161600707) (lf 14161600707)) (node (lf 6510288977) (lf 1026943868396666976) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187857) (lf 3539279) (lf 7674638249566820237332) (lf 1187857)) (node (lf 105015105872015) (lf 1080959575597105182) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980291) (lf 9371783759039157452854) (lf 13758980291) (lf 13758980291)) (node (lf 1080992019110232232) (lf 1022424877485293588) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214797333) (lf 3408249) (lf 846773497304154160) (lf 2214797333)) (node (lf 1499191) (lf 1144037459110920222) (lf 1499191) (lf 1499191)) (node (lf 62128917192781) (lf 963872582892437562) (lf 62128917192781) (lf 62128917192781)) (node (lf 958563) (lf 1022424878693253158) (lf 958563) (lf 958563))) (node (node (lf 11208532131) (lf 1026919680013271092) (lf 7674728328156437577760) (lf 11208532131)) (node (lf 499765) (lf 8412724198492798189612) (lf 499765) (lf 499765)) (node (lf 9076770979996205891734) (lf 1144027563506171982) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253509) (lf 3178801) (lf 8117288046444081840142) (lf 1253509)) (node (lf 12550774955) (lf 1026943869269082208) (lf 12550774955) (lf 12550774955)) (node (lf 1026932878448541828) (lf 7600977391653600460852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 1144046255204139120) (lf 827491) (lf 827491))) (node (node (lf 11879456909) (lf 3539287) (lf 8117459186528457113620) (lf 11879456909)) (node (lf 132503030849705) (lf 981884780365135902) (lf 132503030849705) (lf 132503030849705)) (node (lf 100344827939109294114947140) (lf 1144014369366638646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859787) (lf 1022425977131155478) (lf 1859787) (lf 1859787))) (node (node (lf 120409073868947) (lf 3277185) (lf 1044938477978583100) (lf 120409073868947)) (node (lf 135802102669463) (lf 7527082324569524437036) (lf 135802102669463) (lf 135802102669463)) (node (lf 8855446076609906966728) (lf 8855473085556978401338) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023635) (lf 846777893270290488) (lf 2023635) (lf 2023635))) (node (node (lf 125906229436579) (lf 1080963975053443126) (lf 6936804524210208047140) (lf 125906229436579)) (node (lf 4228243487) (lf 8855247898978539700270) (lf 4228243487) (lf 4228243487)) (node (lf 1794139) (lf 1080981565829988436) (lf 1794139) (lf 1794139)) (node (lf 1729451534196801632) (lf 891797398010511372) (lf 1729451534196801632) (lf 1729451534196801632))))) (node (node (node (node (lf 548899) (lf 3244303) (lf 8117360102938608271372) (lf 548899)) (node (lf 100616656707747) (lf 1026932874152804428) (lf 8117540266714912718896) (lf 100616656707747)) (node (lf 139650796044462) (lf 8855355985369596788782) (lf 139650796044462) (lf 139650796044462)) (node (lf 6510321749) (lf 8265123247394833252438) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624369291) (lf 3350935) (lf 855768601528352788) (lf 13624369291)) (node (lf 103915460059277) (lf 126451891093509) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436416071) (lf 8265105214304626065460) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1044959917515800588) (lf 1892455) (lf 1892455))) (node (node (lf 5704458261) (lf 3506533) (lf 8560009908611962896406) (lf 5704458261)) (node (lf 12550856883) (lf 112158239719454) (lf 12550856883) (lf 12550856883)) (node (lf 44535523139655) (lf 1080963974181027894) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 1022408385615937568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1279072875734892556) (lf 94566926155820) (lf 7010510433512864399392) (lf 1279072875734892556)) (node (lf 101717040758936) (lf 8855274919476792344620) (lf 101717040758936) (lf 101717040758936)) (node (lf 51133264076821) (lf 8043744298613848326220) (lf 51133264076821) (lf 51133264076821)) (node (lf 8523800679) (lf 1022424880303865918) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 106501) (lf 3522845) (lf 8117540246923703418892) (lf 106501)) (node (lf 3288670247) (lf 119855693643860) (lf 8117459206319666413624) (lf 3288670247)) (node (lf 499761) (lf 981880384332185646) (lf 499761) (lf 499761)) (node (lf 17114554575) (lf 1008926171352268890) (lf 17114554575) (lf 17114554575))) (node (node (lf 43432789794827) (lf 3260743) (lf 8560009907512451268628) (lf 43432789794827)) (node (lf 91277957880799342247591950) (lf 981879282806915102) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564335817) (lf 9371972909123995729972) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 1044959917650018318) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 84023517546408279848181766) (lf 3285391) (lf 855771900465889312) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 1026938369496236062) (lf 103915996995733) (lf 103915996995733)) (node (lf 13893198023) (lf 963872580610719802) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 828752499644497956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6509830175) (lf 1008901982968873006) (lf 8117396142730743578656) (lf 6509830175)) (node (lf 855787295844221082) (lf 94566053740588) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384979) (lf 1026932873280389196) (lf 14564384979) (lf 14564384979)) (node (lf 8121032761) (lf 1044959922884509788) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 204817) (lf 3375405) (lf 828747003361427470) (lf 204817)) (node (lf 12416589993) (lf 117655797940229) (lf 8560280156475442823248) (lf 12416589993)) (node (lf 55530505150531) (lf 8264961099116549947444) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944727638820388896) (lf 9371981940512506298464) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 5435957263) (lf 3293521) (lf 7010591491709087449108) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 918833285130780702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698537163) (lf 8265060179407863906358) (lf 14698537163) (lf 14698537163)) (node (lf 1007725) (lf 1022438071625023508) (lf 1007725) (lf 1007725))) (node (node (lf 5972959257) (lf 3539321) (lf 972874286870757424) (lf 5972959257)) (node (lf 93696104730989123407855654) (lf 126451891093534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901350691461164236816) (lf 8855419042361449857082) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974947) (lf 1044959919260631078) (lf 974947) (lf 974947))) (node (node (lf 8338730055520019054755) (lf 98964972961844) (lf 8117459193125526880288) (lf 8338730055520019054755)) (node (lf 12685107381) (lf 8486529189186280128556) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769431) (lf 8855419053356566134862) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783935) (lf 8117234002149041668108) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1384593) (lf 3424565) (lf 8560081961807954444302) (lf 1384593)) (node (lf 11745452171) (lf 1080987063388209157) (lf 11745452171) (lf 11745452171)) (node (lf 56630687899719) (lf 8265060178308352278580) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 124804905664524) (lf 1876195) (lf 1876195))) (node (node (lf 14027202705) (lf 3277145) (lf 8560280123490093989908) (lf 14027202705)) (node (lf 797232803100295312) (lf 918836583665713182) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100344827939109294114897932) (lf 8265123229802647207990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194661) (lf 87971265798176) (lf 7584194661) (lf 7584194661))) (node (node (lf 119859250946194) (lf 102263507337246) (lf 936856484968005700) (lf 119859250946194)) (node (lf 9076653869361651925142) (lf 8264952087519248678956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609906933904) (lf 9372026955618059157562) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1728691) (lf 972878681226281016) (lf 1728691) (lf 1728691))) (node (node (lf 8412490009117514285188) (lf 102263507550266) (lf 8560145024297365651492) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 7527091332868290822190) (lf 34638576148511) (lf 34638576148511)) (node (lf 12765696388745191374922) (lf 1080983764853276756) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3416479) (lf 1044919785341386764) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 7231952416195958210572) (lf 1335429)) (node (lf 127005875314855) (lf 1144026464464650316) (lf 7969840217733447778360) (lf 127005875314855)) (node (lf 4228358177) (lf 927837188803641390) (lf 4228358177) (lf 4228358177)) (node (lf 15101305051) (lf 1008923972329013334) (lf 15101305051) (lf 15101305051))) (node (node (lf 5167521805) (lf 3506497) (lf 990876590349713428) (lf 5167521805)) (node (lf 103915460010125) (lf 131950321795184) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286981) (lf 8265123228703135580212) (lf 5973286981) (lf 5973286981)) (node (lf 108202919607636519910162470) (lf 1022405085873045518) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 810731505810817156) (lf 3457383) (lf 7010555464011580047382) (lf 810731505810817156)) (node (lf 12550824083) (lf 1026933971449659422) (lf 12550824083) (lf 12550824083)) (node (lf 12322920481182758551622) (lf 7896125300132025040954) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718439) (lf 846764697520144416) (lf 17114718439) (lf 17114718439))) (node (node (lf 34636831121431) (lf 1008900883591462956) (lf 7010555469509138186272) (lf 34636831121431)) (node (lf 11585104751533025091634) (lf 7896125292435443646508) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 102762974726248130400632900) (lf 8855401037858544992332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986798647) (lf 1022431477776384068) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1155205) (lf 3490079) (lf 6124985643284297842702) (lf 1155205)) (node (lf 3825541157) (lf 126452897726548) (lf 8560280143281303289912) (lf 3825541157)) (node (lf 466977) (lf 1008901982096457774) (lf 466977) (lf 466977)) (node (lf 139653010899150) (lf 9371972930014716657754) (lf 139653010899150) (lf 139653010899150))) (node (node (lf 81605370723237347941498886) (lf 3391821) (lf 7010501419716539875348) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 1144008871808172062) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 1080962874669400116) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205353373736) (lf 1022407285298987028) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7896026202252887867526) (lf 3359091) (lf 972865490777735200) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 1026940568519524382) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040714383) (lf 1080966172667183162) (lf 16040714383) (lf 16040714383)) (node (lf 132507191877809) (lf 1022431475628900388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805772432) (lf 1144009971790233646) (lf 7969840204539308245024) (lf 10805772432)) (node (lf 1548349) (lf 8412679162496524402732) (lf 1548349) (lf 1548349)) (node (lf 14564384919) (lf 9372026965513663807564) (lf 14564384919) (lf 14564384919)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598041) (lf 3506477) (lf 936833394418515982) (lf 598041)) (node (lf 3154485291) (lf 1008926172224684122) (lf 3154485291) (lf 3154485291)) (node (lf 55531042054213) (lf 837768492375031860) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101272273) (lf 1035953266674679908) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288604689) (lf 3424597) (lf 7231970434992514236436) (lf 3288604689)) (node (lf 3288719405) (lf 1008905279020367902) (lf 3288719405) (lf 3288719405)) (node (lf 8043708269824413548682) (lf 8265069186607118663734) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909355) (lf 1022407285433204758) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 3359103) (lf 855785094605422648) (lf 12416393367)) (node (lf 105015777091763) (lf 139646433427486) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178595529) (lf 8486511182484352008250) (lf 132505178595529) (lf 132505178595529)) (node (lf 811059) (lf 1022424879364341808) (lf 811059) (lf 811059))) (node (node (lf 55528357437477) (lf 1144013269854748679) (lf 8560226086891635212320) (lf 55528357437477)) (node (lf 1564735) (lf 9371981911925203976236) (lf 1564735) (lf 1564735)) (node (lf 103972048137830297584074776) (lf 9371954909019137376334) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040505) (lf 8117243009348296425484) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1646761) (lf 3359031) (lf 8560145012202737745934) (lf 1646761)) (node (lf 1417261) (lf 123154362990688) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 8043708256622689763380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 1022413881831981068) (lf 1876069) (lf 1876069))) (node (node (lf 10403094675) (lf 3391835) (lf 855768601662570518) (lf 10403094675)) (node (lf 1080961229026295952) (lf 1008908577555300382) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 112713566560397) (lf 9371927874227233570870) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 101165405331512) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214764557) (lf 9060384798) (lf 972891879056801872) (lf 2214764557)) (node (lf 1515577) (lf 819749695819005996) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 8265069198701746569292) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 990893081346408504) (lf 8121131093) (lf 8121131093))) (node (node (lf 1368103) (lf 1008908580038639674) (lf 8560136018197622521894) (lf 1368103)) (node (lf 69823216705567) (lf 7527109347266800336942) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853147) (lf 1080987063388209236) (lf 14832853147) (lf 14832853147)) (node (lf 3547567) (lf 7010483400919983849484) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 8117288045344570212364) (lf 548869)) (node (lf 56628540203047) (lf 102263507845178) (lf 8117396151526836600880) (lf 56628540203047)) (node (lf 105015911309487) (lf 8855274920576303972398) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555817045) (lf 125352379449428) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 10403029131) (lf 3277113) (lf 7969669061156398088212) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1035953267681312868) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7896134315035445444742) (lf 981883680853753908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644037) (lf 1022421578413490188) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14161207443) (lf 3318163) (lf 990876590483931158) (lf 14161207443)) (node (lf 3959873587) (lf 1144016568389681182) (lf 3959873587) (lf 3959873587)) (node (lf 121509793800333) (lf 8486529194683838267446) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 124807724351556) (lf 7584210991) (lf 7584210991))) (node (node (lf 6241624097) (lf 131950455947294) (lf 1044956070164627548) (lf 6241624097)) (node (lf 66524279136281) (lf 9371765739143089799212) (lf 66524279136281) (lf 66524279136281)) (node (lf 14430134419) (lf 981896874993287244) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 891816086956720188) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1204363) (lf 3277079) (lf 7969840193544191967244) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1008919575154917454) (lf 8117423177522647384120) (lf 6715398561535624495238)) (node (lf 4228259873) (lf 95665565368366) (lf 4228259873) (lf 4228259873)) (node (lf 15101288655) (lf 8855473100950141190230) (lf 15101288655) (lf 15101288655))) (node (node (lf 774698310208405636) (lf 3227973) (lf 6936696429023057936404) (lf 774698310208405636)) (node (lf 846773498580074636) (lf 139647037456504) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512069) (lf 8486511179185817124916) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394278) (lf 846754801915494414) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 3342697) (lf 8117459187627968741398) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 123151745450014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448523) (lf 918836586618650682) (lf 14027448523) (lf 14027448523)) (node (lf 16040714415) (lf 1022431475360464928) (lf 16040714415) (lf 16040714415))) (node (node (lf 10551816850933027094542) (lf 1144008872278605868) (lf 8560081971703559094304) (lf 10551816850933027094542)) (node (lf 105016045559979) (lf 8412643133699505373228) (lf 105016045559979) (lf 105016045559979)) (node (lf 102762974726248130400518164) (lf 981896877006602316) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 1022431477910601798) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 188423) (lf 3309861) (lf 5903633721598635327502) (lf 188423)) (node (lf 11342766245) (lf 139646433132551) (lf 7969930293024530235454) (lf 11342766245)) (node (lf 13624713411) (lf 9372026949020989390894) (lf 13624713411) (lf 13624713411)) (node (lf 6510321753) (lf 1144034160576233562) (lf 6510321753) (lf 6510321753))) (node (node (lf 927820697673220230) (lf 3440975) (lf 6789194534027151147028) (lf 927820697673220230)) (node (lf 131404458762415) (lf 95663149137950) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107521091) (lf 8264979114614571089974) (lf 6107521091) (lf 6107521091)) (node (lf 1080992019110461608) (lf 846758100450377748) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2214797335) (lf 3539315) (lf 972868789312618534) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 1035951066443415582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412361) (lf 8412679170193105797178) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507124760752) (lf 846767996055027750) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 123156108083344) (lf 963869285364187188) (lf 7969849211738563002400) (lf 123156108083344)) (node (lf 4094124085) (lf 8855419034664868462636) (lf 4094124085) (lf 4094124085)) (node (lf 16577650887) (lf 1026933971449708622) (lf 16577650887) (lf 16577650887)) (node (lf 1999036) (lf 6493920523659648335884) (lf 1999036) (lf 1999036)))) (node (node (node (lf 1384583) (lf 3457327) (lf 6936696425724523053070) (lf 1384583)) (node (lf 3959775243) (lf 119855693889626) (lf 3959775243) (lf 3959775243)) (node (lf 918844288368394372) (lf 8855274923874838855732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890896033) (lf 1080990362460094566) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11879456911) (lf 3424599) (lf 7969876226739257507860) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 837769590141796382) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 59928820162573) (lf 1035927976699134006) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958115) (lf 1022420479572934678) (lf 1958115) (lf 1958115))) (node (node (lf 12416458905) (lf 3506559) (lf 936852086921494588) (lf 12416458905)) (node (lf 135802505339063) (lf 9371729710346070769708) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 8855464078357723643962) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 1044931878828441648) (lf 2007251) (lf 2007251))) (node (node (lf 88255274414891845003001860) (lf 981884783251111990) (lf 7010555471708161441828) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 6862999539014284247086) (lf 4228309039) (lf 4228309039)) (node (lf 119311374549144) (lf 981902372551442516) (lf 119311374549144) (lf 119311374549144)) (node (lf 991345) (lf 846761401736724492) (lf 991345) (lf 991345))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 6789194529629104635916) (lf 548875)) (node (lf 88859811120685952419553286) (lf 963882476215304197) (lf 7674728336952530599984) (lf 88859811120685952419553286)) (node (lf 105015844192430) (lf 918829987132964910) (lf 105015844192430) (lf 105015844192430)) (node (lf 6241869909) (lf 131949449314388) (lf 6241869909) (lf 6241869909))) (node (node (lf 11476787339) (lf 3473723) (lf 792718206745051156) (lf 11476787339)) (node (lf 97318390292621) (lf 1144039658738401380) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466157489704943750) (lf 98964100251700) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099005867797004452) (lf 972854491970469900) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1220629) (lf 3375461) (lf 7674566193072293806102) (lf 1220629)) (node (lf 12550840499) (lf 981896874993221662) (lf 12550840499) (lf 12550840499)) (node (lf 990904631520952460) (lf 8855473083357955145782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735119) (lf 124809334964316) (lf 8523735119) (lf 8523735119))) (node (node (lf 6241624077) (lf 783720902088310828) (lf 8117306070738196004896) (lf 6241624077)) (node (lf 833265998702641304) (lf 8264979109117012951084) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972369429) (lf 1080976068271833164) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 990895278759051324) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3440925) (lf 8117459182130410602508) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1144027563976278094) (lf 8117450199120411656248) (lf 8486322024707295297670)) (node (lf 4094107681) (lf 963865985822670894) (lf 4094107681) (lf 4094107681)) (node (lf 17114603727) (lf 8412724223781565628506) (lf 17114603727) (lf 17114603727))) (node (node (lf 918828891648401540) (lf 3162439) (lf 7674566191972782178324) (lf 918828891648401540)) (node (lf 34637904994319) (lf 837764092583575582) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399365) (lf 8486529193584326639668) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 936826794463068174) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84022336846697872777953286) (lf 3457387) (lf 792721505682587680) (lf 84022336846697872777953286)) (node (lf 103916265447603) (lf 139646433132574) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858267791) (lf 8855364999165921312826) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856716849) (lf 1022408385884373028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214846481) (lf 95666437783598) (lf 7305739403486046912544) (lf 2214846481)) (node (lf 105015911276699) (lf 1008900880974118956) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104419557713788950) (lf 8855446073854818779212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528440164409) (lf 1022438075651555408) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1237127) (lf 3260711) (lf 720660612304338958) (lf 1237127)) (node (lf 11879653541) (lf 1026938371710943318) (lf 8560262135479863541828) (lf 11879653541)) (node (lf 14161633475) (lf 7600878312461798129716) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 9371972933313251541088) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140973581) (lf 3211601) (lf 8117360107336654782484) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1144009971319816222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698520779) (lf 918834385179476022) (lf 14698520779) (lf 14698520779)) (node (lf 1080992018976014504) (lf 1022425976996937748) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3825410069) (lf 3424633) (lf 855780696558911536) (lf 3825410069)) (node (lf 34638441930775) (lf 1035953265466703902) (lf 34638441930775) (lf 34638441930775)) (node (lf 101553310987325458780586000) (lf 9371909862027747311674) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 1022425978204897318) (lf 958547) (lf 958547))) (node (node (lf 11476967587) (lf 1035926877187244037) (lf 7969876233336327274528) (lf 11476967587)) (node (lf 499757) (lf 8855446056262632734764) (lf 499757) (lf 499757)) (node (lf 1777753) (lf 8855401038958056620110) (lf 1777753) (lf 1777753)) (node (lf 8523735103) (lf 7305577262904345001996) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1384581) (lf 3309873) (lf 8560009904213916385294) (lf 1384581)) (node (lf 11611234443) (lf 1026943867054456839) (lf 11611234443) (lf 11611234443)) (node (lf 1026932878649892996) (lf 918833285667848244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 1022395190134030348) (lf 843875) (lf 843875))) (node (node (lf 14026940557) (lf 3178841) (lf 8117504222524730900500) (lf 14026940557)) (node (lf 132503030849681) (lf 1008906378532012062) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344237589254090412032012) (lf 8265105215404137693238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859755) (lf 1022431474689376278) (lf 1859755) (lf 1859755))) (node (node (lf 120409073868939) (lf 94567060045854) (lf 936853186433122366) (lf 120409073868939)) (node (lf 105015642742935) (lf 810742496564248620) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 1035930176930496570) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023603) (lf 1022421581366280248) (lf 2023603) (lf 2023603))) (node (node (lf 99517413531813) (lf 100064484589622) (lf 7231952429390097743908) (lf 99517413531813)) (node (lf 8523341871) (lf 810743598491795502) (lf 8523341871) (lf 8523341871)) (node (lf 12765696388745191374922) (lf 117655797940308) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3162371) (lf 936833394284298252) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260687) (lf 8560081960708442816524) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 1035940071326973957) (lf 8560280138883256778800) (lf 127004935774371)) (node (lf 139650796011694) (lf 918829989548884014) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321741) (lf 8855419057754612645974) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 891797398547382292) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 126452763656294) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973286983) (lf 8855401024664405458996) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 1022398488803180558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801155093) (lf 3359079) (lf 6125057705276382412822) (lf 46732801155093)) (node (lf 12282388643) (lf 1144026463994478622) (lf 12282388643) (lf 12282388643)) (node (lf 44535523139599) (lf 9372026953419035902006) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734831) (lf 1022413883174158368) (lf 17114734831) (lf 17114734831))) (node (node (lf 1279072875734794252) (lf 94563637493767) (lf 8560036935707285307424) (lf 1279072875734794252)) (node (lf 101716906541208) (lf 837764096744439852) (lf 101716906541208) (lf 101716906541208)) (node (lf 48933972254741) (lf 8265105227498765598796) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1022431477373730878) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 172037) (lf 3408159) (lf 8560280119092047478796) (lf 172037)) (node (lf 3825541159) (lf 123154228576340) (lf 7969930289725995352120) (lf 3825541159)) (node (lf 499745) (lf 9371927869829187059758) (lf 499745) (lf 499745)) (node (lf 17114521807) (lf 9371954915616207143002) (lf 17114521807) (lf 17114521807))) (node (node (lf 43433863667727) (lf 3293511) (lf 6493992585651732906004) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 1008900880973791262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 8855473082258443518004) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 1022399588717477908) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782161559) (lf 3375473) (lf 882793498230161440) (lf 118209782161559)) (node (lf 103916265447589) (lf 117655797940254) (lf 103916265447589) (lf 103916265447589)) (node (lf 13893197967) (lf 981886979388637242) (lf 13893197967) (lf 13893197967)) (node (lf 7583965233) (lf 846766896543399972) (lf 7583965233) (lf 7583965233))) (node (node (lf 270361) (lf 1026916381478387758) (lf 8560118000500578123808) (lf 270361)) (node (lf 855787295844155546) (lf 1144008871808499756) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 119311441748119) (lf 9371972922318135263308) (lf 119311441748119) (lf 119311441748119)) (node (lf 8120901689) (lf 5460875833932270125068) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 335889) (lf 3391789) (lf 855768601125699598) (lf 335889)) (node (lf 15637815465) (lf 117656670634070) (lf 8560280160873489334360) (lf 15637815465)) (node (lf 55531042021443) (lf 8855256909476329340980) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305049) (lf 1080987063925211232) (lf 15101305049) (lf 15101305049))) (node (node (lf 2214731789) (lf 3342673) (lf 7231952420594004721684) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 927840484519739422) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893197963) (lf 8855355989767643299894) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 1044959918052671508) (lf 893003) (lf 893003))) (node (node (lf 5973155865) (lf 3187075) (lf 990888685380272176) (lf 5973155865)) (node (lf 93696104730989123407855638) (lf 1144040757645852702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 981886981401952314) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 1022418282294476848) (lf 974931) (lf 974931))) (node (node (lf 1351717) (lf 98965107179572) (lf 8560181050895361425440) (lf 1351717)) (node (lf 12685107373) (lf 8855464070661142249516) (lf 12685107373) (lf 12685107373)) (node (lf 66526963769429) (lf 981897976518230094) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114718399) (lf 8559955859918876213260) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1646737) (lf 3473717) (lf 6936804512115580141582) (lf 1646737)) (node (lf 12550758563) (lf 123153356161029) (lf 12550758563) (lf 12550758563)) (node (lf 56630687948871) (lf 8855355988668131672116) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 1022405085738827788) (lf 1892579) (lf 1892579))) (node (node (lf 1204243) (lf 3293529) (lf 720660612841209878) (lf 1204243)) (node (lf 1080961229026328744) (lf 102260219002910) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510062301387) (lf 8412697182392592056374) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 124805308432416) (lf 7584194637) (lf 7584194637))) (node (node (lf 119859250946186) (lf 102263641554974) (lf 972885281987035204) (lf 119859250946186)) (node (lf 9076626847213796245654) (lf 8855247897879028072492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855446076609772716176) (lf 1144016568390189114) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1108019663920054450) (lf 1022435875017654328) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8412526037914533249156) (lf 102263641767994) (lf 6789194543922755797030) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 8043600166933097791534) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558312547387064394) (lf 119854821228628) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3449251) (lf 6493974566855176880140) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 7674674273965792755724) (lf 1597573)) (node (lf 100617059360931) (lf 113258623828046) (lf 8117414170323392626744) (lf 100617059360931)) (node (lf 516157) (lf 963865983540953134) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 9371954913417183887446) (lf 14832853197) (lf 14832853197))) (node (node (lf 5167751181) (lf 3522881) (lf 1044919785878257684) (lf 5167751181)) (node (lf 846773498580123812) (lf 131949449314311) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7047028805) (lf 8855419039062914973748) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 1022407284896333838) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 83572884127876) (lf 3178857) (lf 6936804516513626652694) (lf 83572884127876)) (node (lf 6863008549520194945170) (lf 113257751363614) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12322920481182758551566) (lf 8043699252721969889338) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911055) (lf 1022420480244023328) (lf 16040911055) (lf 16040911055))) (node (node (lf 34636831121423) (lf 1026915281966759980) (lf 7231916398394055458848) (lf 34636831121423)) (node (lf 11585104751533025091626) (lf 8265060173910305767468) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 102762089264516544363790356) (lf 963882478497087564) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986667575) (lf 1022435875822960708) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1220741) (lf 3522847) (lf 6493920524759159963662) (lf 1220741)) (node (lf 7046766629) (lf 131950321729620) (lf 8117450201319434911804) (lf 7046766629)) (node (lf 401441) (lf 9371954891426951331886) (lf 401441) (lf 401441)) (node (lf 139653010866382) (lf 8855473103149164445786) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 81605370723245044590043142) (lf 3440973) (lf 7231862348601457147924) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 810743593928343582) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107537483) (lf 9372026952319524274228) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404901) (lf 1022408384810631188) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 963870386017198214) (lf 3391859) (lf 990879889287249952) (lf 963870386017198214)) (node (lf 103915996881045) (lf 1080983764853276702) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781587041621250719886) (lf 102262635135034) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132506789224625) (lf 1022435873675477028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 123156108083344) (lf 819754097153851444) (lf 8117414157129253093408) (lf 123156108083344)) (node (lf 4094124085) (lf 963864886311043116) (lf 4094124085) (lf 4094124085)) (node (lf 119311441649815) (lf 1144026463994839116) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 8117206980551277395980) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3522861) (lf 972862191437545486) (lf 598057)) (node (lf 3959791659) (lf 1026940570734198874) (lf 3959791659) (lf 3959791659)) (node (lf 55531042086981) (lf 7896044232040197341236) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272225) (lf 9371981942711529554020) (lf 15101272225) (lf 15101272225))) (node (node (lf 5436088337) (lf 3473749) (lf 8117414150532183326740) (lf 5436088337)) (node (lf 62125695688749) (lf 1026919677798285342) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 8855364996966898057270) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 1022408384944848918) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 3383707) (lf 936849887898239032) (lf 14563877015)) (node (lf 101717107957927) (lf 783720898799976492) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 679987) (lf 1022425978875985968) (lf 679987) (lf 679987))) (node (node (lf 55528894308389) (lf 837769595174993974) (lf 8117540257918819696672) (lf 55528894308389)) (node (lf 4228341815) (lf 1080958476622889004) (lf 4228341815) (lf 4228341815)) (node (lf 103972048137830297449857048) (lf 8855464089352839921742) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523751521) (lf 720660612170121228) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 7379454317793767374980) (lf 3408183) (lf 7674728318260832927758) (lf 7379454317793767374980)) (node (lf 24741897609229) (lf 1144037459580928096) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768226848774) (lf 8265069185507607035956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 828739303894351884) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3440987) (lf 882790199426842646) (lf 12013707411)) (node (lf 1080961228892078224) (lf 1026922976333217822) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 121509793849485) (lf 8412724203990356328502) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 124806919045176) (lf 7315497005) (lf 7315497005))) (node (node (lf 4093911061) (lf 119855827861534) (lf 990906277566316624) (lf 4093911061)) (node (lf 3825655861) (lf 8043600165833586163756) (lf 3825655861) (lf 3825655861)) (node (lf 6107619411) (lf 8855365009061525962828) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 1044959920468590648) (lf 8121131061) (lf 8121131061))) (node (node (lf 30239724216359) (lf 1026922978548154426) (lf 6936804530807277813808) (lf 30239724216359)) (node (lf 34638307647519) (lf 837765193840148526) (lf 34638307647519) (lf 34638307647519)) (node (lf 14698569883) (lf 123153356161108) (lf 14698569883) (lf 14698569883)) (node (lf 3383707) (lf 7231844329804901122060) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 3293449) (lf 8560009903114404757516) (lf 286727)) (node (lf 88858040197222780681601030) (lf 1144016568860000314) (lf 8560118009296671146032) (lf 88858040197222780681601030)) (node (lf 140200551866551) (lf 837765196256067630) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332555817037) (lf 1144039658134208596) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 11476770955) (lf 3359035) (lf 8117243013746342936596) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1080989263820882020) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486430125394151096454) (lf 1008905279020630068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644005) (lf 1022424876948422668) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12013756563) (lf 3375457) (lf 6493974572352735019030) (lf 12013756563)) (node (lf 3691405347) (lf 927853678659469342) (lf 3691405347) (lf 3691405347)) (node (lf 990906280989769924) (lf 8855464076158700388406) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523735143) (lf 124807858569286) (lf 8523735143) (lf 8523735143))) (node (node (lf 4093812749) (lf 8926461982) (lf 6125057710773940551712) (lf 4093812749)) (node (lf 3825639465) (lf 837764094328520748) (lf 3825639465) (lf 3825639465)) (node (lf 14698569923) (lf 1008918473160163404) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 936852083230507068) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335435) (lf 3326231) (lf 8117414146134136815628) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1035941170838618117) (lf 8560145035292481929272) (lf 8486285992611741450374)) (node (lf 516145) (lf 1144009971320127534) (lf 516145) (lf 516145)) (node (lf 17114603739) (lf 1080981566367072342) (lf 17114603739) (lf 17114603739))) (node (node (lf 918813498284261508) (lf 3260741) (lf 7010483405318030360596) (lf 918813498284261508)) (node (lf 1433647) (lf 783720896249823262) (lf 1433647) (lf 1433647)) (node (lf 14027399367) (lf 8855446060660679245876) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 1022421578547707918) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47830836387863) (lf 3359083) (lf 8117504223624242528278) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 125351037141022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858300559) (lf 9371864826031473524794) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762097385646) (lf 1022435873407041568) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1288063580368977934) (lf 810743599364210734) (lf 6936804522011184791584) (lf 1288063580368977934)) (node (lf 105016045559963) (lf 927836089292013612) (lf 105016045559963) (lf 105016045559963)) (node (lf 1761367) (lf 9371927886321861476428) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1022435875957178438) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 319495) (lf 3162407) (lf 6493929531958414721038) (lf 319495)) (node (lf 11879653543) (lf 981902375437156438) (lf 8117504245614475083838) (lf 11879653543)) (node (lf 14161584323) (lf 1144009971320422446) (lf 14161584323) (lf 14161584323)) (node (lf 6510321745) (lf 8486529217773582450784) (lf 6510321745) (lf 6510321745))) (node (node (lf 927837190414786694) (lf 3457359) (lf 7010555462912068419604) (lf 927837190414786694)) (node (lf 131403519221903) (lf 981880382318559262) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107521035) (lf 8855274924974350483510) (lf 6107521035) (lf 6107521035)) (node (lf 8855486620552901755048) (lf 1022420479438716948) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825410071) (lf 3252619) (lf 990883187822133286) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 1080987063388209182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62128917192783) (lf 8486466146488078221370) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506722107568) (lf 1022420480646676518) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 2617548835) (lf 981883683739484212) (lf 8117423164328507850784) (lf 2617548835)) (node (lf 4094124077) (lf 981879284820557868) (lf 4094124077) (lf 4094124077)) (node (lf 14430036119) (lf 1080977167783460942) (lf 14430036119) (lf 14430036119)) (node (lf 1802428) (lf 6789068428839538032652) (lf 1802428) (lf 1802428)))) (node (node (node (lf 1646727) (lf 3506479) (lf 7010483402019495477262) (lf 1646727)) (node (lf 11745468587) (lf 1144034161046044762) (lf 11745468587) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 837768494790950964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709622460577) (lf 9372026979807314968678) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940559) (lf 3473751) (lf 8117450179329202356244) (lf 14026940559)) (node (lf 97318524526737) (lf 918834384642424862) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132458639373) (lf 1080963973643927606) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 1022421579084578838) (lf 1958091) (lf 1958091))) (node (node (lf 14563942553) (lf 3539327) (lf 972880883940524092) (lf 14563942553)) (node (lf 101717107859607) (lf 6715425585324827770924) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556881) (lf 1026922977675739194) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 846777891659677752) (lf 2007219) (lf 2007219))) (node (node (lf 88255274414894044227608580) (lf 1008906381015384118) (lf 8117360116132747804708) (lf 88255274414894044227608580)) (node (lf 4228309023) (lf 8043591159733843034158) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905540248) (lf 1026938369496236116) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 991329) (lf 855768600991481868) (lf 991329) (lf 991329))))) (node (node (node (node (lf 286739) (lf 3162383) (lf 7231916387398939181068) (lf 286739)) (node (lf 88859811120685952352403462) (lf 963882479369502796) (lf 8117450194722365145136) (lf 88859811120685952352403462)) (node (lf 1144019321196298414) (lf 7896125293534955274286) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241869901) (lf 1144046255204073556) (lf 6241869901) (lf 6241869901))) (node (node (lf 13624270987) (lf 3506491) (lf 828747003764080660) (lf 13624270987)) (node (lf 103915460059301) (lf 1080990363332509798) (lf 103915460059301) (lf 103915460059301)) (node (lf 1646665) (lf 1144013269855010868) (lf 1646665) (lf 1646665)) (node (lf 1044961022799544484) (lf 1022435872064864268) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 3556941843) (lf 3424613) (lf 7969714098252183502870) (lf 3556941843)) (node (lf 12148170915) (lf 1008918473160097822) (lf 12148170915) (lf 12148170915)) (node (lf 990906280989720716) (lf 1035927977907241014) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523735087) (lf 127558583795816) (lf 8523735087) (lf 8523735087))) (node (node (lf 1279055281669701644) (lf 810742499852582956) (lf 8560027928508030550048) (lf 1279055281669701644)) (node (lf 101717040857256) (lf 8412553061706957799468) (lf 101717040857256) (lf 101717040857256)) (node (lf 51132995625029) (lf 112158239785036) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 1044938474623098940) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597603) (lf 3473693) (lf 8117504218126684389388) (lf 1597603)) (node (lf 1384489) (lf 117656670355540) (lf 8560172056890246201400) (lf 1384489)) (node (lf 499769) (lf 8265123225404600696878) (lf 499769) (lf 499769)) (node (lf 14698602703) (lf 8486511200076538052698) (lf 14698602703) (lf 14698602703))) (node (node (lf 1171471) (lf 3211591) (lf 7969714097152671875092) (lf 1171471)) (node (lf 34637770711055) (lf 918828887084204062) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270277) (lf 8855464075059188760628) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 1022431474152505358) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 84023517438318590189256710) (lf 3506539) (lf 828750302701617184) (lf 84023517438318590189256710)) (node (lf 101716973740181) (lf 981902372551442462) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040730831) (lf 927843785873408058) (lf 16040730831) (lf 16040730831)) (node (lf 7584161873) (lf 1022413883442593828) (lf 7584161873) (lf 7584161873))) (node (node (lf 270367) (lf 963865986695086126) (lf 7674674284960909033504) (lf 270367)) (node (lf 105015911211163) (lf 1026915279752036396) (lf 105015911211163) (lf 105015911211163)) (node (lf 12618104419557713690646) (lf 1008918474770874444) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121131097) (lf 1044959922079203408) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1368199) (lf 3309863) (lf 747682210068611086) (lf 1368199)) (node (lf 12416524453) (lf 1035945568885194757) (lf 8560280149878373056580) (lf 12416524453)) (node (lf 8338874188302428700867) (lf 819754093865517108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510288929) (lf 8855473106447699329120) (lf 6510288929) (lf 6510288929))) (node (node (lf 2214731791) (lf 3244369) (lf 8560081965106489327636) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 819754091852234782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 7896125297933001785398) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1022431474555158548) (lf 909421) (lf 909421))) (node (node (lf 5972893717) (lf 3449251) (lf 882802294323183664) (lf 5972893717)) (node (lf 31339772698647) (lf 125352379449374) (lf 31339772698647) (lf 31339772698647)) (node (lf 101553901283135817486237712) (lf 8265123232001670463546) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958515) (lf 1022431475763118118) (lf 958515) (lf 958515))) (node (node (lf 11476983971) (lf 1035926879268028468) (lf 8117450185926272122912) (lf 11476983971)) (node (lf 4094074925) (lf 1008900882584829996) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348821) (lf 963883578008715342) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 7674512144379207122956) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1646725) (lf 3375413) (lf 6936768483318561112078) (lf 1646725)) (node (lf 11745452195) (lf 1035951066443415557) (lf 11745452195) (lf 11745452195)) (node (lf 1630279) (lf 7896125296833490157620) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 1022398488668962828) (lf 811075) (lf 811075))) (node (node (lf 11879587985) (lf 3211609) (lf 8560226080294565445652) (lf 11879587985)) (node (lf 132503030833321) (lf 100063611633694) (lf 132503030833321) (lf 132503030833321)) (node (lf 100344827939109294114947084) (lf 8855401025763917086774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1663147) (lf 1022435872735952918) (lf 1663147) (lf 1663147))) (node (node (lf 102264984453258) (lf 95666571690014) (lf 972881983452151870) (lf 102264984453258)) (node (lf 7010591510958326464662) (lf 7896017206044386557996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855378520966094717072) (lf 9371981919621785370682) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859795) (lf 1022424879901212728) (lf 1859795) (lf 1859795))) (node (node (lf 125905692598437) (lf 1144014369836744758) (lf 8117396144929766834212) (lf 125905692598437)) (node (lf 8523341855) (lf 9371756733043346669614) (lf 8523341855) (lf 8523341855)) (node (lf 1558312547454246994) (lf 1144031961552699476) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 3195139) (lf 972862191303327756) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 6936804511016068513804) (lf 1138821)) (node (lf 100617059377319) (lf 1080976069681348684) (lf 7010609525898806263864) (lf 100617059377319)) (node (lf 4228358201) (lf 9371864819434403758126) (lf 4228358201) (lf 4228358201)) (node (lf 6241820749) (lf 8412724221582542372950) (lf 6241820749) (lf 6241820749))) (node (node (lf 1155085) (lf 3440961) (lf 936833394821169172) (lf 1155085)) (node (lf 97318390243469) (lf 1144040757645852677) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028807) (lf 963869284357554228) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 1022399588314824718) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5704687637) (lf 3408231) (lf 6789149499130388987926) (lf 5704687637)) (node (lf 12282388627) (lf 981897974504865822) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 1144014369366933558) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 828750299010629664) (lf 16175194319) (lf 16175194319))) (node (node (lf 10478164998020239884300) (lf 981879285692973100) (lf 6789194540624220913696) (lf 10478164998020239884300)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 64327403610133) (lf 8412679180088710447180) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800631) (lf 1044959920871243838) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 303109) (lf 3440927) (lf 693635716005134350) (lf 303109)) (node (lf 7046766631) (lf 125353251864660) (lf 8117504242315940200504) (lf 7046766631)) (node (lf 3825606689) (lf 8412724199592309817390) (lf 3825606689) (lf 3825606689)) (node (lf 123159933796558) (lf 8855464095949909688410) (lf 123159933796558) (lf 123159933796558))) (node (node (lf 81604190059559036492267526) (lf 3342663) (lf 6789140490831622602772) (lf 81604190059559036492267526)) (node (lf 91277957943850287122137102) (lf 1026915279751708702) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638143177) (lf 1035926878395613236) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 124804905730068) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 819738705199775878) (lf 3457393) (lf 891800697484918816) (lf 819738705199775878)) (node (lf 103916265447573) (lf 1144031961552699422) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040714439) (lf 1008908577555513402) (lf 16040714439) (lf 16040714439)) (node (lf 111225344864161882050265136) (lf 1022424878559035428) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 270353) (lf 1080959577006932014) (lf 7010609512704666730528) (lf 270353)) (node (lf 846779546229620890) (lf 8043744281021662281772) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564384967) (lf 9371981929517390020684) (lf 14564384967) (lf 14564384967)) (node (lf 66527500640313) (lf 693632417335984140) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598033) (lf 3440941) (lf 882790198889971726) (lf 598033)) (node (lf 15637881001) (lf 117656804851798) (lf 15637881001) (lf 15637881001)) (node (lf 46734412161093) (lf 819754096281436212) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 9372026976508780085344) (lf 15101305041) (lf 15101305041))) (node (node (lf 3288473613) (lf 3375445) (lf 7969822183543728963604) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 98961684070430) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698504387) (lf 918834387595395126) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 124804905746454) (lf 892971) (lf 892971))) (node (node (lf 10268893333) (lf 3219847) (lf 1044931880908816432) (lf 10268893333)) (node (lf 93696104730989123407757334) (lf 131949449314334) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595533) (lf 9371927876426256826426) (lf 132505178595533) (lf 132505178595533)) (node (lf 974899) (lf 846773493613166640) (lf 974899) (lf 974899))) (node (node (lf 55528357404707) (lf 1144013269854748677) (lf 7969930276531855818784) (lf 55528357404707)) (node (lf 12685058221) (lf 1026915281094344748) (lf 12685058221) (lf 12685058221)) (node (lf 103971162662587912732344344) (lf 8855446074954330406990) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204243271870) (lf 693636815382560780) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1384601) (lf 3506485) (lf 8117396132835138928654) (lf 1384601)) (node (lf 12550758539) (lf 123154228772960) (lf 12550758539) (lf 12550758539)) (node (lf 98530627489893313900199942) (lf 918833288083767348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 1022407284762116108) (lf 1859779) (lf 1859779))) (node (node (lf 1543675923) (lf 3342681) (lf 792718206879268886) (lf 1543675923)) (node (lf 8855234388183685070992) (lf 963872580610506782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912724082829) (lf 8855419040162426601526) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 124805576867876) (lf 7584194605) (lf 7584194605))) (node (node (lf 981886983751221386) (lf 112159246352414) (lf 990899680496549956) (lf 981886983751221386)) (node (lf 9076653869361651826838) (lf 810742498980167724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 927853679062138956) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 972878682836893752) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 963872583764852794) (lf 8560081975002093977638) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 8264961095818015064110) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832853203) (lf 1144034160575987796) (lf 14832853203) (lf 14832853203)) (node (lf 3482023) (lf 6789122472035066576908) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3162391) (lf 7969822179145682452492) (lf 1138823)) (node (lf 127005338427555) (lf 113258758045774) (lf 8560136028093227171896) (lf 127005338427555)) (node (lf 4228325425) (lf 981880382318870574) (lf 4228325425) (lf 4228325425)) (node (lf 15101305037) (lf 8486529212276024311894) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 6051252713483388846100) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 131950456012912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5973352521) (lf 981883682867068980) (lf 5973352521) (lf 5973352521)) (node (lf 131407277777063) (lf 1022408384407977998) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 810731505810817156) (lf 3211625) (lf 7010591492808599076886) (lf 810731505810817156)) (node (lf 1482805) (lf 1144027563506122782) (lf 1482805) (lf 1482805)) (node (lf 12322920481182758518798) (lf 8265060181606887161914) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040911023) (lf 1022421579755667488) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636696838159) (lf 1035922479140667397) (lf 7674638256163890004000) (lf 34636696838159)) (node (lf 11585104750433446281258) (lf 8855355984270085161004) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 102762974726248130400632852) (lf 9371909871923351961676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 972885279906660420) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1351813) (lf 3178789) (lf 7010429358823966933006) (lf 1351813)) (node (lf 3825606697) (lf 8926462036) (lf 7969930291925018607676) (lf 3825606697)) (node (lf 11806195463340117327904) (lf 1026916380605972526) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 139652608213198) (lf 1035947769116541018) (lf 139652608213198) (lf 139652608213198))) (node (node (lf 96216999387275) (lf 3457357) (lf 8117306064141126238228) (lf 96216999387275)) (node (lf 105015240155303) (lf 819750793317302302) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302214723) (lf 1144013269855305780) (lf 5302214723) (lf 5302214723)) (node (lf 128108608659657) (lf 1022413882368851988) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 963870385950048390) (lf 3424627) (lf 1044923084815794208) (lf 963870385950048390)) (node (lf 6936804533563976614036) (lf 119854821228574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 1144016568389894202) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 1044959919126413348) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 15033704600) (lf 837768495663366196) (lf 8560136014899087638560) (lf 15033704600)) (node (lf 4094124077) (lf 9371909854331165917228) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415255) (lf 963883575726997582) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 693635715870916620) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3359023) (lf 990876589947060238) (lf 79791760605869320014184452)) (node (lf 3020251147) (lf 1035947767908483077) (lf 3020251147) (lf 3020251147)) (node (lf 97926090784102505085681668) (lf 8043618184630142189620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101206689) (lf 1080989262948466788) (lf 15101206689) (lf 15101206689))) (node (node (lf 5436219409) (lf 3490133) (lf 8560136008302017871892) (lf 5436219409)) (node (lf 3288719377) (lf 1080962874132037662) (lf 3288719377) (lf 3288719377)) (node (lf 51132727140421) (lf 927841586850152502) (lf 51132727140421) (lf 51132727140421)) (node (lf 811051) (lf 1022413882503069718) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 3408255) (lf 972878684917268536) (lf 10805780629)) (node (lf 101717107957911) (lf 8264925065921484406828) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595473) (lf 1008908579166224442) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 1022431476434206768) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528894341157) (lf 918834388467810358) (lf 8560262115688654241824) (lf 55528894341157)) (node (lf 4228341807) (lf 9372026947921477763116) (lf 4228341807) (lf 4228341807)) (node (lf 123159866687688) (lf 1026933972792016974) (lf 123159866687688) (lf 123159866687688)) (node (lf 1040497) (lf 747682209934393356) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1138699) (lf 3424567) (lf 693636815919431700) (lf 1138699)) (node (lf 26941055082509) (lf 1144037459715145824) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821735768159698950) (lf 8855364995867386429492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280644) (lf 1022418279878557708) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161191059) (lf 3473755) (lf 891797398681600022) (lf 14161191059)) (node (lf 1466419) (lf 1035930175722176542) (lf 1466419) (lf 1466419)) (node (lf 121510062301381) (lf 8855446061760190873654) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 103364428587068) (lf 1957999) (lf 1957999))) (node (node (lf 6241394709) (lf 123154228576286) (lf 1044949473094860880) (lf 6241394709)) (node (lf 66524279136309) (lf 8264961094718503436332) (lf 66524279136309) (lf 66524279136309)) (node (lf 6107586579) (lf 927853681478058060) (lf 6107586579) (lf 6107586579)) (node (lf 7852564565) (lf 855787289937690684) (lf 7852564565) (lf 7852564565))) (node (node (lf 56628003282983) (lf 1035930175722176517) (lf 7010591507102250238000) (lf 56628003282983)) (node (lf 69823216672815) (lf 7896044228741662457902) (lf 69823216672815) (lf 69823216672815)) (node (lf 14698504347) (lf 1144037459110920276) (lf 14698504347) (lf 14698504347)) (node (lf 3178761) (lf 7305631306099873546252) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155659) (lf 3326217) (lf 8117306059743079727116) (lf 155659)) (node (lf 88859811084653856798556166) (lf 112159112200268) (lf 7010609521500759752752) (lf 88859811084653856798556166)) (node (lf 140200551866543) (lf 9371783754641110941742) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321755) (lf 126451891093588) (lf 6510321755) (lf 6510321755))) (node (node (lf 13624254603) (lf 3391803) (lf 720660612706992148) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 125353252028516) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8486466154191170060422) (lf 1026919677798547508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108474179749) (lf 1022425976460066828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161240211) (lf 3440993) (lf 6936696430122569564182) (lf 14161240211)) (node (lf 3691405331) (lf 112155823800350) (lf 3691405331) (lf 3691405331)) (node (lf 936861435992506508) (lf 1026920778652483638) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449927759) (lf 124808529657936) (lf 7449927759) (lf 7449927759))) (node (node (lf 6241296397) (lf 9060679710) (lf 6493992592248802672672) (lf 6241296397)) (node (lf 8120639541) (lf 7896044227642150830124) (lf 8120639541) (lf 8120639541)) (node (lf 14698569875) (lf 1026932871938080844) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 1022431477239513148) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597579) (lf 3375389) (lf 8117423153333391573004) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1080977169327194190) (lf 7674728341350577111096) (lf 8486322021408760414342)) (node (lf 516129) (lf 8265105211006091182126) (lf 516129) (lf 516129)) (node (lf 15101255887) (lf 9372026971011221946454) (lf 15101255887) (lf 15101255887))) (node (node (lf 7527046280383705464964) (lf 3293509) (lf 7231844334202947633172) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 810742494416699422) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564270279) (lf 1008905280631341108) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1022424877082640398) (lf 1908841) (lf 1908841))) (node (node (lf 47830836371475) (lf 3391851) (lf 738678310154043424) (lf 47830836371475)) (node (lf 93091568025196665124454420) (lf 131948912214046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448519) (lf 927843783457488954) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 1022438072430329888) (lf 1974385) (lf 1974385))) (node (node (lf 1318945) (lf 837765197128482862) (lf 7010591498306157215776) (lf 1318945)) (node (lf 103916399648923) (lf 963864884029325356) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 1044959921408114758) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 581639) (lf 3211559) (lf 8117243010447808053262) (lf 581639)) (node (lf 12416524455) (lf 981902375571374166) (lf 8117540274411494113342) (lf 12416524455)) (node (lf 13624729795) (lf 6863008549512073887796) (lf 13624729795) (lf 13624729795)) (node (lf 6510321697) (lf 8855464099248444571744) (lf 6510321697) (lf 6510321697))) (node (node (lf 927837190347636870) (lf 3490127) (lf 7231916391796985692180) (lf 927837190347636870)) (node (lf 105015105904783) (lf 1008901980485435422) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893214411) (lf 837769594302578742) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1022421578950361108) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5972893719) (lf 3375481) (lf 828759098794639408) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 123153356161054) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750412305) (lf 8855401027962940342330) (lf 53331750412305) (lf 53331750412305)) (node (lf 974965) (lf 1022421580158320678) (lf 974965) (lf 974965))) (node (node (lf 2885984291) (lf 1008905281503756340) (lf 8560145022098342395936) (lf 2885984291)) (node (lf 4094074925) (lf 9371927868729675431980) (lf 4094074925) (lf 4094074925)) (node (lf 16577650839) (lf 113257751412814) (lf 16577650839) (lf 16577650839)) (node (lf 16376365244) (lf 6936642381429482881036) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 1187973) (lf 3522863) (lf 7674566188674247294990) (lf 1187973)) (node (lf 11611234467) (lf 1026943867054456837) (lf 11611234467) (lf 11611234467)) (node (lf 1026930679425286276) (lf 9371783757939645825076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1013430876934635680) (lf 1144040757646000230) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 10805715085) (lf 3490135) (lf 8560172037099036901396) (lf 10805715085)) (node (lf 132503030849709) (lf 100061195714590) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 100063611879478) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958059) (lf 1022424877619511318) (lf 1958059) (lf 1958059))) (node (node (lf 14564139161) (lf 3244417) (lf 990895282450038844) (lf 14564139161)) (node (lf 135802102669479) (lf 6862999537914772619308) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353681) (lf 9371972912422530613306) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 1022420481854636088) (lf 2023651) (lf 2023651))) (node (node (lf 99517413499043) (lf 1026920779524898870) (lf 8560081973902582349860) (lf 99517413499043)) (node (lf 8523341879) (lf 8264952088618760306734) (lf 8523341879) (lf 8523341879)) (node (lf 123159866572952) (lf 1035945568885194836) (lf 123159866572952) (lf 123159866572952)) (node (lf 925793) (lf 882790198755753996) (lf 925793) (lf 925793))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 7674638245168773726220) (lf 548883)) (node (lf 96218610196643) (lf 963882479503720524) (lf 8117504237917893689392) (lf 96218610196643)) (node (lf 139650796044470) (lf 8265060175009817395246) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332555767885) (lf 139646433427540) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 11476885643) (lf 3522875) (lf 846761402273595412) (lf 11476885643)) (node (lf 95119232770189) (lf 1080990363466727526) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 8043744285419708792884) (lf 4899528773) (lf 4899528773)) (node (lf 1099004218327990436) (lf 1022438071088152588) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3556974613) (lf 3457381) (lf 8117288050842128351254) (lf 3556974613)) (node (lf 12148170899) (lf 1080976068271767582) (lf 12148170899) (lf 12148170899)) (node (lf 1695823) (lf 9371981917422762115126) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1022407286104293408) (lf 7449731119) (lf 7449731119))) (node (node (lf 1279072875734892564) (lf 918828890909671468) (lf 6494001599448057430048) (lf 1279072875734892564)) (node (lf 101717040857240) (lf 8486340038001930223660) (lf 101717040857240) (lf 101717040857240)) (node (lf 51133264076869) (lf 1144026463994544204) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147447) (lf 1044959920737026108) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8560226075896518934540) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 117656804573268) (lf 7969885253729721565240) (lf 2751782949)) (node (lf 4094042145) (lf 8855419035764380090414) (lf 4094042145) (lf 4094042145)) (node (lf 17114554583) (lf 8855446081551400173658) (lf 17114554583) (lf 17114554583))) (node (node (lf 25840603766799) (lf 3227975) (lf 8117288049742616723476) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 94563637493790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012101) (lf 1026919679140855860) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 1022435872199081998) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546404981246148614) (lf 3539307) (lf 846764701211131936) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 1008923970718318622) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027448463) (lf 9371873833230728282170) (lf 14027448463) (lf 14027448463)) (node (lf 7584161841) (lf 1022418281489170468) (lf 7584161841) (lf 7584161841))) (node (node (lf 6509830175) (lf 981880385204600878) (lf 7969822190140798730272) (lf 6509830175)) (node (lf 855787295844221098) (lf 1080958476085788716) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12618104419007622332438) (lf 9371954907919625748556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121032793) (lf 1044959922616074328) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1630343) (lf 3326247) (lf 792718206342397966) (lf 1630343)) (node (lf 15637749925) (lf 1080981567373705302) (lf 8117540284307098763344) (lf 15637749925)) (node (lf 1613893) (lf 8043600170231632674868) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 1035951067651424352) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288473615) (lf 3260753) (lf 6936804515414115024916) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 837768490630152222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893198019) (lf 8043699250522946633782) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 1022435872601735188) (lf 893027) (lf 893027))) (node (node (lf 3825475609) (lf 3473785) (lf 936845489851727920) (lf 3825475609)) (node (lf 34638307581975) (lf 1144039658134208542) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553901350691461298454544) (lf 8486484160886587736122) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007735) (lf 1022435873809694758) (lf 1007735) (lf 1007735))) (node (node (lf 12013854883) (lf 1080962875541815348) (lf 8560172043696106668064) (lf 12013854883)) (node (lf 103916399665325) (lf 9371954890327439704108) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526426882133) (lf 8265123242996786741326) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783983) (lf 7969660049559096819724) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1253521) (lf 3391797) (lf 7010555459613533536270) (lf 1253521)) (node (lf 12550791339) (lf 1035951068523839584) (lf 12550791339) (lf 12550791339)) (node (lf 47834058006599) (lf 8043699249423435006004) (lf 47834058006599) (lf 47834058006599)) (node (lf 811043) (lf 1022399588180606988) (lf 811043) (lf 811043))) (node (node (lf 14027071633) (lf 3227993) (lf 8560262109091584475156) (lf 14027071633)) (node (lf 132503030833297) (lf 1144014369366392862) (lf 132503030833297) (lf 132503030833297)) (node (lf 100344827939107644646129676) (lf 963870383869182006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130857051963562) (lf 1044959918186889238) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 119857170497674) (lf 98965106622494) (lf 990896381961666622) (lf 119857170497674)) (node (lf 9076653869361651925158) (lf 8043591158634331406380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906966672) (lf 1080966173204283450) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859763) (lf 1022431476971077688) (lf 1859763) (lf 1859763))) (node (node (lf 6641602578041397330052) (lf 927843786880041018) (lf 8560118002699601379364) (lf 6641602578041397330052)) (node (lf 34638576148527) (lf 6863008546213539004462) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558312547454246986) (lf 1008926169741606996) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 3326211) (lf 990876589812842508) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 7010591487311040937996) (lf 1204357)) (node (lf 127005338443943) (lf 112159112495180) (lf 7231970454783723536440) (lf 127005338443943)) (node (lf 4228358193) (lf 8265069182209072152622) (lf 4228358193) (lf 4228358193)) (node (lf 123709890977997) (lf 8855446079352376918102) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 5167489035) (lf 3473729) (lf 972862191840198676) (lf 5167489035)) (node (lf 103915728511117) (lf 131949449314309) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416069) (lf 9371909858729212428340) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 124804905680910) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 83418980840614172431630340) (lf 3424615) (lf 6936768487716607623190) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 1008919572671741982) (lf 12550824099) (lf 12550824099)) (node (lf 61028331806735) (lf 918836584202731578) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194287) (lf 1022418281220735008) (lf 16175194287) (lf 16175194287))) (node (node (lf 18144022421519) (lf 1008900883457245228) (lf 6936768493214165762080) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 918828887621337132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51132995510293) (lf 8486466156383682871372) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 1022425980218163268) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 565253) (lf 3473695) (lf 5903624714399380570126) (lf 565253)) (node (lf 3288670245) (lf 126450682986501) (lf 8117540271112959230008) (lf 3288670245)) (node (lf 466993) (lf 8855446057362144362542) (lf 466993) (lf 466993)) (node (lf 139653010899158) (lf 1026940569861783642) (lf 139653010899158) (lf 139653010899158))) (node (node (lf 81605370651179753903570950) (lf 3375437) (lf 6936714443421567451156) (lf 81605370651179753903570950)) (node (lf 91277957943849737030778894) (lf 94566053412894) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 9371981916323250487348) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 1022405086275698708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 963853893275631750) (lf 3482023) (lf 936836693758705696) (lf 963853893275631750)) (node (lf 101716973625493) (lf 1008926169741606942) (lf 101716973625493) (lf 101716973625493)) (node (lf 13893165199) (lf 1035930175722389562) (lf 13893165199) (lf 13893165199)) (node (lf 132507192074417) (lf 1022425978070679588) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 794657) (lf 95666438078510) (lf 7674692299359418548256) (lf 794657)) (node (lf 855786745484361882) (lf 8265105209906579554348) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577667287) (lf 1080976068808933452) (lf 16577667287) (lf 16577667287)) (node (lf 113643491687329514818043960) (lf 5903597691702104670220) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 335897) (lf 3457325) (lf 891797398144729102) (lf 335897)) (node (lf 1400875) (lf 1144031962157006934) (lf 1400875) (lf 1400875)) (node (lf 55530505183301) (lf 9371765743541136310324) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304993) (lf 1144037459111116896) (lf 15101304993) (lf 15101304993))) (node (node (lf 5435957261) (lf 3391829) (lf 8117396136133673811988) (lf 5435957261)) (node (lf 1450033) (lf 981883680853491742) (lf 1450033) (lf 1450033)) (node (lf 14698504331) (lf 9371864823832450269238) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 1022405086409916438) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 3416479) (lf 846777895350665272) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 1144046255204073502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858316945) (lf 8412724206189379584058) (lf 114912858316945) (lf 114912858316945)) (node (lf 811091) (lf 1022421580829409328) (lf 811091) (lf 811091))) (node (node (lf 55528894275619) (lf 1144013270325116980) (lf 8117504229121800667168) (lf 55528894275619)) (node (lf 103916332548268) (lf 9371972904725949218860) (lf 103916332548268) (lf 103916332548268)) (node (lf 103972048106303450790821912) (lf 1008919574282502222) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523817073) (lf 5903633720499123699724) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1646745) (lf 3522869) (lf 8117423154432903200782) (lf 1646745)) (node (lf 6862972516324592599178) (lf 123153356161031) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98531217785703672605851654) (lf 9371864822732938641460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1022408384273760268) (lf 1859747) (lf 1859747))) (node (node (lf 10134659219) (lf 3359067) (lf 828747003898298390) (lf 10134659219)) (node (lf 1080961229026328720) (lf 981886979388424222) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 121509793849541) (lf 981884782378696758) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693645) (lf 124806382174256) (lf 7315693645) (lf 7315693645))) (node (node (lf 981886983751221386) (lf 8926167070) (lf 990900780008177734) (lf 981886983751221386)) (node (lf 9076653868811560468630) (lf 9371756731943835041836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167571) (lf 7896134317226884448332) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 990893079735795768) (lf 8121131109) (lf 8121131109))) (node (node (lf 8412526040113757855876) (lf 981886982408585274) (lf 8560118003799113007142) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 9371765740242601426990) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853195) (lf 1026943867054456916) (lf 14832853195) (lf 14832853195)) (node (lf 3514795) (lf 6936696424625011425292) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 8117396131735627300876) (lf 1204359)) (node (lf 127005875298467) (lf 963883579015348302) (lf 7305766438277950718008) (lf 127005875298467)) (node (lf 4228325409) (lf 1008901980485746734) (lf 4228325409) (lf 4228325409)) (node (lf 123160135155916) (lf 1026938370838528086) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 112711552835723) (lf 3178821) (lf 6493974571253223391252) (lf 112711552835723)) (node (lf 846773498580123788) (lf 1144046255673950320) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7047094345) (lf 9371927873127721943092) (lf 7047094345) (lf 7047094345)) (node (lf 128108608413863) (lf 1022413881966198798) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 98966046916740) (lf 3260777) (lf 8117423158830949711894) (lf 98966046916740)) (node (lf 31339638464533) (lf 117653516222494) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920480632667160590) (lf 8486421110491804434490) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718415) (lf 1022424878290599968) (lf 17114718415) (lf 17114718415))) (node (node (lf 1288063580436160534) (lf 1080958477495304236) (lf 7969786161343779700768) (lf 1288063580436160534)) (node (lf 11585104751532957909034) (lf 918828890037256236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 102762974708232082422267924) (lf 8265123241897275113548) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783959) (lf 1022438074846249028) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1613957) (lf 3195173) (lf 8117234003248553295886) (lf 1613957)) (node (lf 7046832169) (lf 139646433132549) (lf 8560280145480326545468) (lf 7046832169)) (node (lf 4765294659) (lf 9371981913024715604014) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1080983765390327898) (lf 1843297) (lf 1843297))) (node (node (lf 113811198713999) (lf 3490125) (lf 6494001592850987663380) (lf 113811198713999)) (node (lf 97318524477583) (lf 837765192095219742) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107553867) (lf 837769591886659638) (lf 6107553867) (lf 6107553867)) (node (lf 132506789404873) (lf 828743701940862996) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1253401) (lf 3473779) (lf 990882088310505508) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1144034160575987742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412365) (lf 8043744288718243676218) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124957360) (lf 1022413883576811558) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 15033704592) (lf 918833288956182580) (lf 7305766425083811184672) (lf 15033704592)) (node (lf 499771) (lf 8265123224305089069100) (lf 499771) (lf 499771)) (node (lf 14430134471) (lf 981897974504915022) (lf 14430134471) (lf 14430134471)) (node (lf 16443482301) (lf 5903624713299868942348) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1187975) (lf 3408175) (lf 6493974567954688507918) (lf 1187975)) (node (lf 3959808043) (lf 1035947770123173978) (lf 3959808043) (lf 3959808043)) (node (lf 97926681079912863791333380) (lf 8264979113515059462196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 9372026978707803340900) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9731956877) (lf 3539285) (lf 8117423157731438084116) (lf 9731956877)) (node (lf 7583703087) (lf 98964099989534) (lf 7583703087) (lf 7583703087)) (node (lf 44535388872717) (lf 981884780365381686) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1022418280549646358) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 3441023) (lf 990893083426783288) (lf 12416393365)) (node (lf 105015777091751) (lf 8412499018511429255212) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 9371954898024021098554) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 1022435874480783408) (lf 2023669) (lf 2023669))) (node (node (lf 88253503491431971867082756) (lf 100064484294710) (lf 8560280130087163756576) (lf 88253503491431971867082756)) (node (lf 4228341791) (lf 1144008871808794668) (lf 4228341791) (lf 4228341791)) (node (lf 1008925627905540248) (lf 1080977168320561230) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1040481) (lf 792718206208180236) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1006739467) (lf 3473719) (lf 5903633724897170210836) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 1035953265466703877) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023060679) (lf 927840487338524724) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 846753702403866636) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403111059) (lf 3490139) (lf 936833394955386902) (lf 10403111059)) (node (lf 3691421747) (lf 1080966172666970142) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 1008906380142968886) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 124807187480636) (lf 7584211047) (lf 7584211047))) (node (node (lf 4093911053) (lf 123154362794014) (lf 990910675612827736) (lf 4093911053)) (node (lf 8120639543) (lf 8412535047308448284716) (lf 8120639543) (lf 8120639543)) (node (lf 14698602707) (lf 9371873843126332932172) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 882808887701962812) (lf 7852564533) (lf 7852564533))) (node (node (lf 56628540153895) (lf 1035930175722176519) (lf 7231952435987167510576) (lf 56628540153895)) (node (lf 69823216672799) (lf 8043618181331607306286) (lf 69823216672799) (lf 69823216672799)) (node (lf 990912328639266970) (lf 1035953265466703956) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 7674566187574735667212) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p35788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c390871918fe32e45f58cb505be073c56f80c5016641c2107c6e7014608445ba92fd18ca07e410f820f042a2fac98886fd25064baa107c0a3043e084c10742118146084410b8cbd043f1e443ca8cb50432315210bc2110e9e028c1218249261632bc37c86690dfa07e438f87130e421c6463f8cb917d632d412c82db039e085c42e885f10c21fec3f887f31266249c48b87350dc2144434c42178e422fac38f8c7f0dfa07e498a42118146090c124930b195e1be433482450dfa07e41088cbd0e3e1c4c390871918fe32e45f58cb504b20b6c0e78f630d2e244c48a89170ff61fc43f98933124e218439a86e10a260ac2109c3eb07ce2fac10a8c548423028c37e81f904222fac10a8c5507ce083a108c7b9261d083e3dc80a3048609249858caf0cd21bf40fc87cd12be25843f987f5122e218c1078beb042e1c5c65a8cb9039e1a5a107c20f13a60a9410f822b0e2232e2107d2f319721c4c65e87b90146083c5f5821118aa0f8c1098cb50f321bf437381f9110e319497e8b7504b24c0a97ec3d325a5221e3dc87cd12be1fcc43e895d0fe2221c12f8303056a0e5c2148350a5e7028c1078beb042231541f18213196a1e641218249261632bc33486fd03f2073c10f869710c24bbe4a68916843f028c37e86e703f2087c5ba92d307a64bba10fc25905b60aba051c0a325fa2faa0e7c6a70d524c2c65740a3814632743dd92f3039e072437e86e703f2087c65e871f0e261c6463f8cb9196a12fc3e982df260a4c5c12f825918ca2dd41e983aea62f19ac98b838f871e1b82982c71319721c643788caf0f064c1298bc85f262b4a0c158469b88e61a6a989c919126e239210fc21f262331fc38a92f0843f028c64e87bb25e6072437e81f90fba32e43888cb50f22087c5ba930f84b20fac981c2d9056b1f3497482ae843f1c4465a87910dfa1b9c10f829b05ae0fac15a928381662b7a10fc7910772087c1e98c64843f1eec12f83f725061f32051d2f30052009437e81f913a6028c65a869d0e3a1c4438d8719043e2fac65c8c7f197a315498187b90f2a1f344b087f510c623149878c9515be031c09e80b30252412439782b4a61f188456f8ca70166151415b86df0a35028e05187910f2e32f43178c94a60b1b8c982530d8aee16a2984c623194d028e33592f303921bf40fc80a30d2e1a9c9858caf0d5232e4984871319794c2e37192fea6131ee40fc86fd25e6072437387170e2a2fac63f93030f9a25843fa886315be02cc97582b5056e319416b825916ea4c1e1e9829a81471bf448989170ff61fcc4af8c8b014632e438b871317d632f43dc87cd2607100456f40a38e4e1a4437180a3260632bc982c68b24ca1a3a981c90b0cd61df435486f10cfa116c63a93018c361f02051c90b0cd600a401286e513a21d8c3ba8783195e1aa4378867d089e116c63a861b0bfe142c28280eb0f8a028c1e9816ca5ff1e0c34552f3a5e64bf638b8cb90e421f7465e52fb8bd64be627688f725ef256c45b52f582ce0e4a979c9d3044a1c6465e871125e31f7465c52ef98ca097c16f82ae856b1ee43e692e905694bb649b8862a5d71ee412f83f7056e1f34974c863126e2582973c2230e3a089a401c93110050d1e01e8243039207ca19ec33d0eca0d1a972c0ed03854b8e0268245057a088a970c039052e028a07dc0fd01f61dca96fc30b075d4b7609a87a7026d06fe3d281be8a531294294856ca5b719743a152d98b6216dc3b952d78076057c03d45c38d3e12a42e152d5839207c2969c24504860a6a968c531088e120a967c4a3094a141292ac53124a94b3613486eea597059c25a92caa327131c3775185846208dc8c2518da59a464c117918ca59b08d411d91848b8701342e152cb809a091c03d411981f20462964c40b0e42103a963c16d02de0eb4962c5fd0ddd4b0e07c815f02314b0695380a5257f099495ec4cb0ddd170e113802d090d16fe2e185bf0ee54aee0b181b8a57312942938570a56f013c254807aa3b31cbc39991d8a56b0a5c17d52b38ce61e743b952b185324a9a957c33307154ab607c833702314aae14d92a6a553039c0dc52a78072028a41fc955107d4a8602692a0a547090c95152a582c60702951c04d0392089a950c227003201ea455c95311554a7e443895710654a761fa80b303414a6e1ce92998eb617c294bc26905420a6c1da808301d20292944c1dd079a4a2294ac7830f854a4e3dc879507fe1f32948c4b300f51b3e36786d50eba0e5c947c93d129a2222946c0f7023d4a2e3dc83f924e649ac3e652898c2a116c3be809b0cd21a0448687f3050b215445d82850dbe13ba943c06f0bbd24b645f86e10fee24b22b7c95b110915a62b480730add4a1629f84b909d90a1637d8284a50749ac1cd5281822a167293fc30b06891a263388688a4fb20844a28810a4f71e9c3b95279899617fa93bc4cb0f8e49d63b185fea4e71ee41fc83c504b60e6a938c3cd03ba42de08a90b691371fe444d526f8252067a936c7df1cc949ae4ae926992ae221a142c09b0509499e1808396a4cb12bc364438f92ae249a1c6c38f00ea0e32931c303073949863dd839aa4bf256c4ac525d8bfe1dc41da525b8796496604d8190a4af17fc2c28587005d06fe339871d04421a920dec1bd00de06fa92ac44709151b0e037807505f51b0636080790d85) (ReplayFast.packedGroup 6 0xb9c132829ca6e31dfc33486f905b209641e3867f05024dbe486894d10a94d3e16c934ea6db0bfc1bd8350a6d71b9c3a15369a5da222a9b3c5750ee524f64a6857512794a3e947875c90bb256c42e53658cca070a9b1c22f1ea14d8615d82c1076d4d7e38a855b0e794d7618f832108794d6e38b826f08060b529acc06700d60bc29abc7130fa94d5601c803d0e7e1b9c14e53538e221a8a9a8c56f11254d3e12c82aea69b0c441b7534b926e243a400c945100201729a4c54f26574cac02e534788da14ea9a2c15900f54d0e15e8224903b254c40e493b92ae24ec3ae481791da255440b53418932176a99fc0f502594cf60ad813490fb253443e533b8efe4ce64a6893d927a1d72437c95710dd23be4a288ee901b254c4065337881e0b32989c7970b524c4c34a5335919620264aa8808a6670594076807aa66303bc03d532f8bb6200e02e880311e14cae9958800a65b23bc995c94511994ca6177807a908325144204a8b95122a2c03d417382ce01ea0b8c173004605c2993c2e70e2e0b42992c14502a616aa492c39b106e17ca471c37706de03fc0ac813691871c844924837911e227448045ad906e1474324864f0b5a068c471894d106920de46188c5129a24dc47188370b5a19340d153238f3a1c643ea5317a62e1f52990c8fb0b5e4c7e4a688e2918f2424463530f81e201ea94dc7bd0c1a4a6a984c89d111d4bc643f8919926e246294cc2d90565498e3de9262a50b1ef41ef907107321b7c94c507187be49824acc2b10ddd1a6e335869a91ff038c06148f78dd21db42ff486388e61a522f0c3af04271d943e140a395be4bc42f0821317d6028c5ba82e704262fac38b87df0f8a1d0c32a8ca681470fb42f083cb0fbe1f146538619014632723fdc6130df6026c94247f58d861fc612883928bc3178456f47478136116c27745e1835a0fb41098beb0fba32e438b87df194e0f4c5ba83b904de1ee42f08c9d0c46188430c8c7f192a1f0438587930ec21f343778c8b12b2132c3fd8c75104e185492c45e187da1f7465c87df194e0f4c5ba83b90147028c4ae87f10bc1028e2f4821317d61c5c13787b90146189c47f855b192a1d0c3c9857b05ae1f3436b86d90e0a17cc65a88f70ce61fec987885118ea026c14140a384262fac3e487b918fe18f4051870b0f9a4a4c3c4879118aa32d41888403037e17141bb42138f721c341f58adf04261fc4419895d0f9a1e4c64a81ad0fbe068465380b30c4e31fa109c213193a178647c87b90fbe329c838931e842717844b087f510c6084c56f83eb0e1a0f4c5ba82d904b20acc05987df261231fa2f0c3eb0e1a1ee43e68793192a18842f0421384261d1c64e92838bf21f1292ec0b3035a06823a3c7b924ba1d1c3f888f925051d1e92e8adf07d61c343dc883312ba1f343a387530f264a542f68c95195e23dc3fd88b711aa1f1464585e10c3a189c63a8c7f09761bdc22d80b309de16840bc81a0a63f17bc2f684bf0af631fc3138c948427084c92ec6010f891fe6263850484271fe464e8adf0e1a1ee4941929511f232bc3f8895d2526315418887df076a329c134821704262dd437d8c74a4af12bc03d49d38e221bba3fcc9d113a61fe430c85e08ff3495c1da925d062e0c643fc45eb8af617aa98ec80300b9495e376827304ea495a493c92712ae230298dc57b0b554c663fd8850a62f1dac1d75283a50617b2495c92b0dc14c5626884d2a62306b409480b303454c3e37e870b0e1a31fc5f584c7260b09bc377530392b623da97fc40507194bf613a816b07694be6039807703754bde24081bea5e703fc09e52eb8b9a16aa2f0c7df194d17762ee80770bc10bde12982f085e70bdc03882f289a71c5437744cf89a6133c0174f63898e4b32492c4070fa9245e20487d491ff1bec37c8c75195e131c33886ee8fe719cc33b8224843b1fec49286e08147327410e8caf0fe612fc47f8b750df21f7465c87b901461f7c6538f630e8614f448b52838af2322a7b1cb750df219a425f870b0f7207e416b8f6317d609641f586e1055e249c4ab885e9ec71c2c3dc822118aa1e541f387cd12ba1fc447c8f628fe7327438584bf11fe2dd410e8caf0df21f7465c80a30fe61cf429e8b750f721f7c65389178ac631d4306809b25f217ba3f9ccb50f2232bc33487b903f21a9c34b89170fe6257c3e683ed15bd087664e870b097e23fc3dc81f9043a32d4335879125061a9c34b89150fe223e43c188bd0bdd4a0e3ee8cb90e1623fc10e8cb5250619c405189d10e7a1cfc078824505e20f9c62a8783043607bc345421d8fba32e405186bb0e7a1cfc078821c90b322fc4848858843b091433889d105e208740f792fea50719c43dc80a303f2274433587910f9a257c3f989170f061a5c353873f0d1609140e481ee91ff27441e987df194e1f0c94a82170eca0d1c94b47f78fee23fa7b1cf6320e3182c6454f63897e1ee42f748bd8c021f02443c95711f11fe626b87f890cf02440b487f989aa00ba34cc4cd099200ba289c02b02dd1446048844b020e00ba158c6750cee00ba10fc9371179085e30e87c4842b1bd42a084b9013613b2109c66904ae09a43e28b750c02186430e8c9d18ea322c04d84bb08b61b8427792f7124908462bc86090bd5083e33892fe839f1fe443340a38146090c124824500e2274c1078cbd0e3e)) (q (ReplayFast.packedGroup 6 0x2452136c2d105a609b411353e7a63e23ea9f2c26f075d223e1fc888f279d4f8e89a85a722714f8604480c6a7bf03ec08e53dd8d564c4637b9310a67f182499f8210a7b725744438210a30345743d89180a7b31fb44074cc587720f6412b83a324c233129ebc12f103a1fba9eac7830d114a6e3c1929b0f814f4e04488fea793022406153c18c164e122f5c605097617aa9dfc61f0f814ede07280c4a76b12ec2f853a5849607da9d1c2530d894e7e3f28d10a70b15e49a1c4bf0be14cfe2cc88d911f54c4e25d85eea623116c33e52fb8fb23442960c25f073d4ad612986c8a55f038c06252998882121a093c0ad253104960928127255b1fac3f7529b8c3a18646698ce519ea084625d8210a4cf011c9e4495b87ca4c42492c7bd12490ad63dc82b492af1eec97d408d80920232172c2e5277d255633893b492a70c549d1494d8cd64c4a4a5c4bb2535238e9cf88e28da300e496046cf8da21b3a431c79710c5251627993c092871ee49db494182fa4e9249fc17b270924e63de9266926f010c99f4935809a4d0a2f5c7bb0bd508463dd82109263057c956491f849a4aba489c0e925690e6e3de839a8cfb19a433e46958cd61a520f0c03503c1078e01a81e283bf00d40ef445f806e117a22ec03708b9118601b8460813b00c404e412f808604ba096c043025904c602181308257010c09541178066045a05ac041016902e602080b8816f010405b40bb808202ea103c045040d08260228208840b0114102420d808a08320f2c03503c9082e022820a88ef011c23b4479808e11e223ac04708e911f6023847c88f7011c23d485392ae214a414c957105122e64ab88b891af255c46b480792b6201a484c95b122521e64ad8878914b24c4452484b9262212a467c931123d204e4988812916324c446748af926222c2451c945114521264a2884890432514410489d928a22ba440c89d110121de44e887690b7227442d483b913a20ea418c89d1061239e48488e691bb242446e48bf921222fa41cc909107120be484882e925724dc4954923926e24d2486c94d129521c64a6887091b3253446c48a9929a2432448c89111512486448892291eb224447a48d39122234a45ac8911169240e481892090d7240c435484d92062132421c90310851fb64aa87ec9143255445047eb92a61faa422c95310891d764a1875c925f25043ae4929927e1d72403c9390eb91b8649786e0900b24a4370405d900e01723ffc80500b91ff63ff805c8fdf1ff402e40138fde004a3f6c7ed00254f4622d86f70efa13bc04a82a103a61a02447c88f113a25943e653cf87f20e643ad87b907361b7c3aa86d90f9a257447cc95711f217ca1cbc7bd072d0e7e3de839e87331ef41cc439d8f7a0e723e6c7b90f9917be3dd85ee8be71eec2f945ed8f7617b22f8c7bb0be119fe334867e8d0319a434052898df64a229dec04927794cf6025933c91ff012447f53538ce64d4a993c265264d4b7602592dca5cf013497352e181d24b82983c269260d4bce02592f2a4ab013c92a52d1809e4b4296ac24325a94b0e01d92c28b8709242e14119807604629e6c0832561088e0268222844b01341124227809a089a115c04d0455121e02784868917013c2454485809e1212241c04f0905122602784888453013411441f1807a07c293bc61b24ed02a601c80a8814b00e405241d18cee0742226c6750899047e01d811e823700ec08d40c78092031a352c6730d494a3601d928c826f012c09b4139809604e209ec04b027904ee025813a818b012406240c180920302061c0490185029e01c80a6815700e4055411d8076047209ac04b0269048601d81208d1719c434546a38ce61a8a350c6730d4107be01e81ee83ef00f40fb41f3807a07ca0fac03d03e9119601f846488c700fc2314469807e11a2233c03f08cd11ae01f846a8d1b19c4346468f8ce21a3a292c0490a491fce02687f2924f249c37047eb8fd6004a9e4c0dd27914f2e32d85dea79312449a44c29985204a4564408d8182022c04686eea78f18940b853c58bf205c291ec4870cea11243b951b98ee604249e245838dd609d413987730b0316042c1802ea36f48f48db8649237148f6327864d24794f1637586e901260ac28fdd1fb234a10dc8cb51fb887210ec8fd53c38056008c26c444b889613640118588a783148c32a856a8a4b039429293bca77f099407280eb059e4a8c14e53bd811a030a9ddc049009a0b3a9dcc6f903ba0a029dbc7090f221f329dac6770dd607cc14e53b3887246829d8c4b90a7e146a9d7c2ef0ab94eb621c843b228d4eae8e6867b23154ea681390df02f247129d3c16503854e960bc8feea7474e7c01480ff044a0dda9d0cff9214a061c8e2539f809601341bb539d8c2a116c8ba539b803a007c0b753198e2a15543a1455d8e2a15743a146978cd61c243cc82030d2d221698c8884a73306b4851539790e6215e49b8856a72b00e401f85630a194e4e0d68ef2a723196c0e0538f84be498a933c25f24cd4e3614486eea7171c542ad8742a71310149ab48c5926e23129c3d12f270b05e47f15383807e44ca9bec1dd26f94dc60ee93709d8f3b1c74181791e394e061808322a6ff4bc49b6537d8df219a43bf83c705fe0dec33f937b8646243e487893710e54de612d83bd24c54dde3dc87050f994dd601c803d26e7) (q (ReplayFast.packedGroup 6 0x3f6c89986ef0062032ca51849905120a3404e912b224e202c11b88009a57051c02083b90b4a20c477983d506120bcc2df912b031e44d421b80cf006603d4249912d025e0d7c1998823230a4c7248bc901261220ec418861d035a06f42f483fb02e218041f281a1120a44e4a158d5b1a72192489b84fd2266164c0c74905a606241448093091de6172c2da92d9226a0bf41cc8d5b1a561454328441b8bd218741fd81ad037a05c43e1912f0ebe1dd43c2841b086210b4a3d9499225644b43e98251071a245c1c98c2980de0be21fdc60118520feca4254ad880609bc1db5457897613ba1fdc60107f630a430e94570fb2240441888fb11b252b41e887d9035a0ee465c818f022a382aa56d2950f861dd43c28e5d1c1636dc65c845b0af2520e08a85a0a8af240441881ad28ae0ee41e88c92a8af4a54a414c2987f630a298bd303104d33b66528e4703ba2f2a614cc2907a20ee43008ced290217b42bc87df1bf133b64808831035a33b46494c298c021f0c3ba87851852180447d890111b220c4a3d8ced835a1f7c6fc8ca5022a0f240c74c939c1a33b465d4c29a8ca1f64a4043fb8bd218041fd86570c5218ac61483110f421014a4986e70dc60ebc1db87bf0ee6041c2c4802702dd30a6a2b8901107623ec98f942f18a60f9498b83d1192630a2a55c1290f36527a649cc5307ca101c991838d192606b41bd91a6a62f515c480883b1852254e203931687f717a41fd84050f420c44a49947126461b9c371871f075e0edc31a87bf0ee617041b88377048e254a1fdc3fb28631804a1854a9a94e37a42e98e24a94f17442e68e0a87f7240441d8c5307ca06b40cf812907f618cc70b94a58fca3892a1ec3d30f850fee2f486350f3e06b46298601118650f43f283faa84f34aca138c02a66b035c2a893350139528e03e807f018e412aa50c0ff026d254e4a98225004a05baa4fc37b05fe0d4aa4ec3e929370964a1d54998bd206f40b89130a92f0f946ad8d47036249baa4ac25f20e1524e3d084050fa9524637383b6a91f0ee40e98328a91b0c443b9548b8c9213a2a44c06f0235358e69c8d211ac615e425d877d0dee116c2d084ef012a06149c3548787864f3aa42d4570bda189ca1742b58e1a0ad2a41c8fb11b223f49a58e0d1cbe36e42bc877d0dee116c2d08681021604540e98cbb0f0a49faa40c60128c63832a3fc71b0f461204350547d896a1b2aa3dc6011caa383465d8e690af2174c940547983ba1dfc33f547785fe4ce2a3ac6df073d51ce3c287c2a82f505c3e154718f421c8448b546f86260892a36c3f5258151ae13282d08f0f1e1c3b9546984ca1bbaa33c1dd064550c6a2b94310bd9519670594638af217b2a2ad4550bdd518622d8680a8bf31cc29f8c7ca8bb0c2c2c192dea8b712fc387851ea8af17b42f78579097e3712a1ecdd5287a30da6e5c3a70ee530a66e58c2928ad372e6e594598252515e0d6819e9b97372c0d6943ca87f0c0c1f8943ea8ab508c0cf5453899e1bbaa28c8810eb9513e0e786e0a89b160c1da544b8f0e1a22a24c6db0be1511e2ce88d711c10fee6208ddf1ca60fec0d79426a88b020401754438e164a4a2d5c1290b9e16aa711c79b0f1e3892649ce2318fa324c659812908e616ba711c7990f36388aa20c155026950fe48087f72612258c1cf86d925254bc697883509af712fc25d8d7aa87b0feca13543b81661c3c159543980f201d42f3543781661c3c9d8543582521e6c975c57725d550ce094931aa86318cca17c57b0af237a2a16c1290f36173498d451b897e02cc387851aa8570c0c1cc542982b604eaa13c4bf016617bca12c1a1284720ec480542181ce141aa0fcca5186e24e46ad541d90ee1d72a0dc4c70c6908a61238228a83301c403a81baa82f1d7c3b287d50dce0eba98bc72104de4c5a4acc16b02d20eb44ac541580e60702a09c6df0be550460b18390a81f01bc2b9540d874a05c2a05c15702695016180839ca8070ef412d839aa7f71c8c37753e984d20eba995c3b504de104a2a6d32b0a994e7e13492dea5f702149535259905e0642682c44508c5314e629939f1a0a33f2685d34b0cf9341631592fa99eb06b492c4ced822a063a629cc5325f5336e38e86a098a7314c31293fa99a711042414cc58dee17343be85770c1e116c2cc84e9043e236a629ccdb19ea4feca018ced0c7a314c6858d110f1a1dd42bd94050f06339447d8d050b9e4fa4a04931f0f7e334c2d4846d280e01cc03b8cc50abe502a629cd111a16500c31e8ced27f633d46298d052536334ca048ce4a81706e433354098eee15ec2e7933ea53718743e04cc58e321e7425384b50d41314e38c932319ea33b42bd867325364a5447d89010f8223649848ce50c02187466287790b9e1bbc2cc859d0896113c08a92b30d1e0cbc62954078e321e7435286a104921b2aa02d3c119c9500e9fd862925f502f613880bd05a1500641b93cea7ff092411153fd8f061f02484c909128d342e68592fba5f6344a9f4c217252a334c99f8d049a17342c9fd862927d233b29fdd39f19f94fe63fb892ea67f116c99f53f7811203029fac0ff02b204d29f9c02b09094fc60b385e6a7df14f428c53ed84aa1b129f5c25107154fa63cb866b0c4a18ac67a8cdb0af61c1c239891510c634443d786ab0b52341447088872535245625f857b11f2) (ReplayFast.packedGroup 6 0x55b610e8850aad724ac4945569a9ba0bfca0e5567a69623f2488c8bf1221559612781f6aac712bc235556185fe201aaafc7a12abb0c243b9555b84b60e5aaacc7a50ee5555e0e48222a4df0ffc9375555861649fc19f815f0235554e359867caaa30594aa7c0ef038155361568204aa970c7c0ef55498272040608181010ee5551e04080df254e0294a7380c12a8b131c3919468a9fb056ca7e55438b26550607a8116aa7f13ec377553d862e09cc1da553b82ba046aa9cc693040d54de28794e6aa6b21141029533854a0302a98c03101ae1fbaa97c6ed0a1154b60b180e124ad54ae19b811caa53197c3a15527916a2092a92c593087e1172a91c10b063e164c1a18c8690d71ffc43582e2aa430f741f18cc8aa3f01e4a8ec0770721546e0758570aa33540c2b94c2980ea30a2a8bc12b001a0812a8ac6e50a11544ea8985d30ba22e9aa89cbb10b9a2eeaa88c8911035247e0b1891eaa1f01e40388570aa1b039c9d3550b81e215c4a84c07905f1541e3d2871d04421a8aa82c7850f8d540e27a86ee86eb08e401a8043028a4c721b6c3750ed60db2a80c14d01ea169c0974105820a1dcaa7fc68503e553f62dd813686d303e408d435d86d20d743b954fb8d0e119aa7cc083014953de220868308ca158c36554f583c653ce1048845107953c61a681c5041153be03f80b8a9db469c21b9198a9d716d424154e98d06119aa73c08101be030aa72c76f0ece0dcaa71c08501d60292a70c24b03e530462678c10a9bf09340f854dd85fe0dec19154db81da4a9292bc03f24ad003e98e805d104622d4097800f08e95366343846aa9af1df43bf8777191553561b1835f26a5534e0af8335072542ee0198037006a42eaa68c2310415533e24e8faca99b19c433a85070946119a7d2cfa51e9e1a4c7d754cb81c60b0404654c990861ffaa63ce570d56392aa62c57b0aee37d2a61c36102b20e42a60d4c1197a1e0470754c18ef21dec64642b384be0aca94cc4a3253152f60e281dea9670a540f854b18582038c178548186be0af411443fb87ea097c94e929f0735068e1fd85f70bf2068c30086190c3616ac0de9481296239546fc8dab194a385c08a83c907da06b43c994bd07a652cc5e5867101360654413925f0f9a23a437e9305186d52c61fd81a3290218042fc861b0b5606c4a5883b907a61f7c7068db91976389c5ee8781022a17342bb809b297f1674a5ac1951062237aa58c5ab252a52b43ef94b0a95b09a4a56943ca9030fec30c8601034617e430d81bd0b5617d431694b51bf236ac6528115035a0f24a5e87bf07a652cc5e58671013652ec0ca8c53104e497ca4054bd8b5632946fc8115252a428ca59811f04d2509aa5ac6190fbe52d2a5dc31124f552e60b08120a96f09a41d954b5a8f63952a0ac165282a177aa59cdf91b5632947239289179552c67068db91976397c9448bdca95b1d941da54a587ca49baa4cc09b0329511e0598fb6a86f0c44a56542786320ed2975c5cd022a46fe2bb859ca213039c0554c7d82ae04ea617c0e10189304638d86ee920f21e443643fb87f6068c4838e4092b702240b749078fb238fa474c40109131c343e641a38912186430d85f90bee18c43178d7b18a60f940de81ad0c0216ac0d18721080e09bc78e86ee834706b40d18e171bf2509c65288350ca30f24a5841a3a94a04a43cd81a31b8a511c63e45ab8f0a0f443e141a38f3604a41f281a31b163084a1b895b107623220d1c5cd25d623a498f883b120e068c32880b30a7e3042244c3fb035a52cc32b86290c5637c47098dd12932314c1f281290b564c8c8848e3b027611cc03b8489237d16ae7098c530f3615dc2038c2f12b620d498f85aaa9331014a4c54b387f638bc3f28e3ea96321c4a57c78129570dec17f94a3822a0c92a4ccdd11af651c49f08c2f07d2525e05990648b5716ac71f549187ca52aaa42c31106e1511e2e6857725d61e0408a9446a9033954a218dd4a8f71f7c3f28e68a8c31c2ca2ac7930f9950c6203826f11861dac1db54279baa256c61b541f8aee16aa6bdc311080a5244a494d63862210141d84c938dee5182482c30108370eec1cc43fb8bd20fec0b88601120a23f447d89010836087c46c88312612187c32b8d7b19261f646b183b9279e35ba6b1c5e902e24a5448b8d62992735c41ef9403035a0efc5ee912f07aa324a6bdc5e9120a106c30f865712024c2447d88d911fa087c1fd86010c5218aca0f87bf1af60f941f483df18a651c46014d7b877206b46bd85e902e23bcca2a91310fa21f4ca188c5328e2509c838839904ae0bf4377844b0ee550c6a1581291a8d507e2f48171252a358c695c3bf035a44ba482c3fb0c0250c4a4085ef0bda1b5c3a985791a720efc447441b87f618740d685e902e206f4779860111f6240446c883110764c2448286370c6a1f2438f84c708361bbc1dc825720e234e4a4b818f18a60454a388c6318060f541798b9105b244aa482c901261218741fd89050fbe356c48bc3bf279d24164809309106223ec46c81ad07f6180420d83b9120a35c464983df28060f545ee49058f7e0ee41fd8633122e314ca38890507d20f7c601490598a618cc3df83b912024c2441d83fb0c3a06b42f48171037a3bcc26d8601293206840cf87d30082241489c81471a560f5ca0f82790c9244dc28084fd09e6)))) (q (q (ReplayFast.packedGroup 6 0x4c72b1fc4ab09fa118ab1ec3392b9524fe49f8fbcac771e143c181f28d5f1d8435787c2ac733bfc0bf8e7085370a6c15080e9014958de2d38eeea5a74b4c49a8371044d58d604482b0ac67116c7d056319e12192c783562b8dd658aab17cd0107b6357ab16c0cd1d5958ae1509621053d585675b814d1e4937fe3568dfea993050407a812a9f5b58547d084971f594d8ea6493631e7952f619094bcac5305440a48eceac4f037cb12c0810181588e01e803905415886338867729c1587e0b085e6ac3b055407b811aac3705740e15619869a31320f5c07503d60482b0bc5010149532611d82351e550796a6481e4ac2b127c24d8f98ac273bfc0bd8eb4ac1b034c06d8e889bd7140c2344de59bca37aa762c033006e3b22740d60d1d0205e4762560d82f65832b08c01d00be0292b07c3372be946e69e291b8ac1b05fc736560bac163d841188f50ac1708fc11a8f3eabb7129caed46b19d9e192c76646af8d621abc3b086530f8157be39d93ecab5b3b2c2d38eb2a72724ac445839c8d630f5435886af2b9619c433a8761253611a49c995f514ce56b47878f251e523c7c75b867b0f5e164c70155ad87aa1ac453386af0ec21f0437195ad0caa1cf2ad6c3d50d6257ec53386af2b961d8494d95f52bde05e4b0594f91d1a56b4748560b82f23c24ad68f0cabf701c40378392ab5b19c433a84690f5e56b421d85931d0a0a5c7ac55ef8ce219d42348ecf1da63ae476487af0cf606b45a655eb80ee01e41c955df8cc61f02aeac7d918e957360ab81b8ab8b057409055b18732063cad7c82f111956b633886731c16381e70186a91c0d1ac635893938d5e3aee3b08e458cae1f02358c6b11e2e0f54ad782971cfa05e477d8ec11bcf03e408f4cb3995a1aac659495581964c72358c6b10d5e0f543b0929b12aa047c07c84391de52556338867508d21ec4ad9843905263c3c78f95b50cf632ba358c6b108723ca2358c6b10ce219cc36382532b651ac625784b500ee0f54af7812108723c9475b95b50f6657ac64546af8ce219cc9c986af0d6225540de8f171e52379c36384b50f663c926f3c6af0d6225540de8f2904a656c2651c4910ff930d61bf8c5092ab1ac435795df27260f543538c351e2e57344aa93a72be530d63388673186a1aac1c38ca0986b0e1c65146b18d5e577c9c983d50dc619c433995ad2bea3c3c5338f290d623914359867b1c9a3c7c39e8a6b89565782358c6af07aa56b49c98a671e52577c3584a678ce219cc12a86c700ee0e4a358c6e30ce2581c3d795d525ea3c92357d5df27260f5437586710ce619dc13c960b1bce06cc0da8a672bea0a7412894d3072601dcaf090bb2b8a1aac35786b12c0e32845358df70ffa0b9c08a883f044a30d475c8ebb04020782afac6710cee56e2ae2c1ad0ce62d0a533d3932bbe379c0da81b32c16069c1ea86732bea56cca5c829314ce328c1c38e7d02f23b02533c6710ce619dc13c86ab0d5e1ac4b038ca114d6299c3fe82ed05ce0e1c41f8225186a3cbc0f082011e81379eb058de707aa3a44ae295fb04a2534cade55c58dd619c433b829d2b725712b05cde72bbe4e4c14b960b08763d82b05c6e30ce219cc39f9609ac0e39143598e4cac0f1aac3568e46ac0715bc4364de7abbe0f5437186e90ce219cc3608de70d8e01dc25984af07261d0c14b85072c0606b458656058fb236bab01c4392c033dbc7b684df1cf957fe33d8f1eabfb050c09655fb88723dea774c04700863ba2aebc0230239379e33886732bae1b026f2c6710ce6379c3558de4abf31d9c3b686730cea1724afbc527090957ceaf995f58f5e1ec47b955f39ef61ecc7d755df8fca4e4aaecd5d92bbd57c61ce86df0be157be3388677049e07caaf6d5e31e3d57ae78f85931e4957a629794e6abcf15ec2f655e585de1d0aaf1c64f1f315786338867508cd577e79186491e49577648187feabb719cc33a85b5090d5766326864f1f514dfe3cc83e30d2e080c9bf55d780e201d41768255038656caae9c4fd09561192a3dc7e728f54e4ead4939307a606dcae955d585da095439f55d3a78a06f477955d1869a3b5aae7cf3d1da60c7c7bd55cd80ce01a40e155cb82be0482ae4c4ab01d613fc2b955c792ba49a41cc4ed1ab8e3a3c0bc8ed0ab8f05f40c08e6cab8b3dec21a8f60ab873cbc33d8f6cab5b56b40b180670385570611382ccab7f3eb43998f60ab7b05e476955bb81d615aaadcc24d03e556de3bf867b064556d678b8f0f063e3adaad9d5af2b633c5c21b8f12ab5f10e421d8f52ab5b255495255ab85ce1cfa933c51524cd3ec67868fb102fa06047698e9101f2020c158495580e203b40738954ab531d843e055a792024c241cc539387a61d843e08b47037a4f149c955a5897e17baad1c7dd1cad200e40185d4ab43110423348a5914a23c2acfc247044d56760e481eeab3703a495355998622565e3d28370ab2b1a949ff86a0ab271a3c1278688981315242a28c08aaa71ddcaa9542181de5082ac8c0e127ed563e39c86eeab1b03b49d3558b8af617caac4c24d03ed561e078873cab0b158c39e48638cd6218aac1c157026d56063968518aaff46748e0841d235955f60ac813aa68f4d1c2d7557b844a0dbaabcd303042155de1708280a7030e1c9c0557586220ebaab9c4e90a7a1cf2ab8c6bb0e221cf2ab7c7af0b31) (ReplayFast.packedGroup 6 0x564c364868882671e0cba2803f2e9a19c43b981050a221114377858902660dbcace869d261504ce3c1974d2c8e07bc1c9930b02661a741bb574dae8a01e425781ef0d155d2e37a8282ae931eec2bc893aae8f0e441a157458d1e564c0f75211a422432c2c9920cae8712ec370892b261223f44a55741ae3e49fab9fc88b111a215c417828308760642b9ec0830151537e30e87c6a4ff0c2cb9e80f924fe537c1a0573d861655540f88075049a046c1a0573b84aa12a4365487f86a20abc976887e997f32fc1f083db19d132fe69e83e7197d4b7e13792deae7303dc09b544f8e1e0b6412c944e92b3132c4ac573785ae1d12b9ac4cb25995cce01e806b007601a41c8833c83cf079c0e8544f897e513ca1d553dae3e54f2b98d3570ebe1f0a9c9c7bd27255cbe1dd81dd2ab6580c9c0572d878e0b6412c93b8ae57524c3739714ae530dec1ed9214ae4f080c97886ab0d2d5c960ee825b2aed55d61349574ae4706fca8397218952120aa70c2a129c20a7ab8fc025005205baab6c2db04b255b414145e184d21782b8ecc83097631aaaadc3010782556a6ffc6b31bfd04960218124801f1ebc007551981d65462608c6731821000e249800288bb126422e5653846a594a196c15f065948f6027923c92af12ec4ab56f989425be2b57c2352d5d55663f99558a9ef1294a7b541f8f36507a99fc77d267d4cc60259330850f0354143566781a2599a3c3c6710f0d1a76124869ca533128c94c5659828e596204ec0d10139161626a8584a97b08bca5e552d84aa54b2a92c4932a49550e0a39542aa7308d4a9c554b8472552a2dec15b0b795c6e29793b6adff12a4b7f4687849e1a1a95ac4b3256954161e89504a9ff093ca7f567d82ca59f2b35c6592cd55a8e12496a2aaa71bc4aa9552b82be54aa431c70710c553a625794e8a95b0f4ca5654ef819653baa59c24b296524de0a08936926b091449a4931807624c2489c25112254e263d09388acc30204b3055578486555ab8cc15d06d1568625195a0ae2f12b4af04cd38946334a96ac03d25a95c562029574add30c3cb74571382f2433ab88c88d0fee17c29c0c77b27015c3eb4786a0aae31aecab884fd0d115c363fb85eeae1712d42f3417384a205cab84c4b30e76094c36545bd8b7a04e2b83c93b10f60d4219cc15f02420ce4b3b48a58c822292b71c49d01ba1fba468c0eb0155233e25885e28d2312a4241969f0a1e1a442a58209109a234235cc3bb2dc5003e24c872d0c921ae49a088cf11e1000e02385a7001e000c0008823025d512e0f7944b03e15c1603c807305e21c5c17d5703838a0782b80c71505f15bfe34f8484adfb039429793c8adf71c8c29d54d9895e5362343c68703e55be6120815310015bde07496c8adeb038c9fb56f381d61404a7c56f1a80e1b02b77c6652aa15bb616386eeadd703c417d40a781d6029a948c2532521023e048808f0ddd4ad639d92b486c703ac1b156e9861a00ba220c44129d55b9e29796e581ca15aa8c9c71523255b8e180965b2dc3580c192533182ae4cc2452c4970b1e137422ec8a508b95b7e3cf9356adbb1b7c36c88c5123214643968694adb70aecb6cc0e301195b5e25c84e8adab129424242d382ba06e2165c2d30dce0b2a3a7c7510e9e1b82b69d26f107625964b29292ada30c449f256cf81c24f222c2c027005616140b685fead9b1d941b856cb81ce5b2604192a684d709ac049494d88e61aac4a656c782b20d8409a56c5a63a23c42ec56c38f6a0c7c64a40a789fe029ab60c0c30276189c0e04105820e0412b57c2ad2d5d0a3e14786eead7f01d403881b8ad7b540c05256bb894e01eaa9bd53708ed205e32e81ba8baf205c2eb56b9916a0172b5bc5f90c3d5ad631f81bcad67195c0de561781d6585ab58c52f01ca030ab57c69304154f2e25381650b6a4f2ab56c66102ca179ab55c12f2d53549c23c56a78f0a0d02aacc0290446089418a95588d3b1a7411287170d915a9601192a6914b22942ea56a38d3e089ab50c4af08cd5a7e2548486ad3b1cb42a8569b81ce5a6628180a4ad2f059c25a85e2ad2b039c0525693915611e42d2813aad23039c953478786121e1ab47c4410946118ab46c4ff0ad55a2e12a807aad1301fc06580b6ad0f040409b568582ce0e42b41c4a709055a0604080df01490d8e27f80a486b30d8c1ac8772a56f093c95b567f84aa0e4ab3ec4b10cca1792b27c0f92c9d59ee00b801f00f559e600a801d00f559de07d811aaceb01bc03985e6a9d712c429394eaace71b0c1328c28ace30954363432d823a0cb419c8772a533110494c84830e361a8a961c335258559be04280870ddd59b62dc9662acd712c40ad96698b72177aa7dc4af29f55676121959caccf145405b566580e201e4053802708c5027603f84df0139598e0ad94a0acc3037c953565f8072039c03d565d891e10fc23a845d114222b2b2dc3bb07ba24e2162c3d52a090aee15d82c50ddd59662d3812c850f09f404e427f84fe1b5414356578cae06ea342c685068d59560ad85b9026d594e02284950d261ffcb28c84d0411040e2e08103026d4ef629993bca67b03fc99e564f82c2046ab26c53709054a1e0399286ac9700940605649845e07140f1564784aa093434556458a6e4f22001c8af263a000c23a5643894614dc669529181e24a42b20c0370932)) (q (ReplayFast.packedGroup 6 0x32641c6811520c24284c47c0c500de048266cd6df07b21e7c319839502e23364c44988f3122624e4809309077e620ac48c60b28c5623e0de9471311b0e3461a988b835a44b2c44c77919320f24c43d7db310b580c4824cd98f0a1f0c3e083b907aa180466c9471310a2d76a3189012612500cbfd8b5cb10b373c6169367835a0fea66cc7850f8218043e183d507721de49b385792f9a33645be825b30d54d9e0de839502e21ef467887850f1e0dfc18181ad077e1f0c1cc8ef31de244b4444832b26ce4ce2c40c77919320454c405883aff624145f35881985a3264c3fc3870d7161f63178b2eb0f71c4ca498af892ff46bcae590ac92b325f44bf895915f161e61d486eeb0ef608c49d587585ce0994c0d587387ba0f7c563549b9802526c694587187be0e6abd7c5552f5d2c5e58b8633165d61be41b9462a38b41dc88f8197238961b62aa84c70a0d61ae25f83df1249619e255846ab0a70f4c13498532f120e34c3357e1877e182c2bc877906025f84bed586985c20b7c5ae5867a19e379c1da557587a655d2c32c11515b1618e1e583c916e14b7e1e892deaf9b1ef43c783db06065f34bf94105811e0412c30c1851fb5617e3c782ff283a52aac2ec311080a4fa61e993e8b02f1de462f8cc32ac20bfc1e4886d302d616e0b8913ab0b336ac7178bcb1ab61854c2bc21111fa240442b883126125fd2c2ac85b1201614e1349714a7cb101c9f255618f1e5582c28c7190d41613e3579468adaf12b4235492d925a5b5ac26c4630d1d612e3c1868eb0934b642ee5847807e00f434752df880e4b7a61ac38718694cfe2bc933e9a3757ac9f8460f9a36183c3048d4c9a3734743018d1ab08b135c05457bf8aee5efa433c3dd1595086e47f821b10cd610e2658508b0831a9c66495071ad960fe10f84e8b07b19ac38384bf125560ee35d9506b0731aac6da58378e2e104ac1ac43522ad60ce3d38582b063598429d527f8ec219c493f582f82b21fc2c16c25905b25e9ac15d66f015160a629e84ecb04f06b40c857b58a125ed4285582589425b12bd6d7ad0739608e36e8759072d1dc6bf9890518ad0ece13783b707660c5c18c87710dca135c26a88ff009a00bac10c49f100146ee8dd91c48bf705a42fd82b1291946ee1d291bab03f116cb6b581d822a275ac0dc1d305396066387892ab02f0deca5144598ade4c0c2bc8458b02b013402786a4b0271bb414e484b840a212c411549b85b2526ac08c3e92875603e0d6818eb01b00cc01b85a0b017107c0c75809aeaa0e34be3580781f6047ac02c211106e2412c01c53d09d1600646e8874afff1e6c99c57fd8f7a0c0c9bc879b251d1ca622d877d0cd212ec30486f32696087c49593110e5213a2bfdc3dd2ff3097c1cd57f78b26476abedc3872fb55fd61df825b2f4e0efc04d940308460642bf9c3db2855244648897e6afe30efc1ee825f2e215fbe46c85a0afdb166446e892eafd71bec1dd877903ba116c9c0890f0d015fa641b839aafcf1824a2b57e5aaf2242a18ac315005d5f8e443926908b317c436f839a88a7116422992acafc357c443657df8dbe0e72beec72309a21bbabedc3012945554e22d9552afb30eec9c057d78f4a08841b9573baa0e5cec0df55f1a60615bcaf857d59062063abe9d661059e0d7c168501ba036137480c57d180ee01d4365575f81d25d7abe7c211262e064abe6d79d111217c4be5c6db26715f263619778af8f457c6f390d6af8b116c90b57c3915220120f3c30d03cd5f0638c879d0d455efe2e7859caf7b379c867579d8f7a23ec480933926121b741cf579b922a218abacd79d2f365d620f3c26703cd5eee37682a0af730c0c3c793f8ae2315e430484bb2e224982bdbc027005605b2222c4452f655ed62af8466af6712bc23157b18aa65ebe2638508820b04140bb57ad8eb224aabd5cf7910d951de3c794768d1b5a3c34657a9abf64aeabd3c09b0df60a0abd2c07500de0bc2812d0db204a05e48dd57a3a8764f04443885eaf430944178579f830a061c8dd579daeb216442cb9228af37434c2c790d4af33057c1b4579784d20c2c1e783b4a73f0f3c9cf5795897e17cabc9c07100de0e42bc8d2bb00e25042bc7c40704de0ecabc6c4f90ddd5e2e43d8352aeff1df422d977f0af24ed2bc4c3190622047c1c690ceaf0f4d2c10f93d0af0b59bc0525783a432164c90b578182f605fc7e25215a42a47f421791a685370a6c04182a0aee70f24bb957758c125dd2bbfd5670d015df607480aaaef71b942824443888611a2bbcc25107215dde2568466aeeb1df437886b30af2116c25d867d2ace17c2bb9c115219d5dc61e583c916ed5dbe8a9908b02fa44aa9ccc11527315b4620196d0ae9b5d14ba684628a27009c289532b8886118a1d8d32b07615db6015811eaed70174469854aaed301ccbaec07703714ea63059152a7432d641c38ae09f934ea49d0817d03023f22ba8d75d2ea22f72baad755197a0dec68a5767848e0892bb2c0eb2d915d8e361976181da06e2bafc25305f55d7617082d918855d5ebab841d083e467a7bccf791eee201a72dc6ad1cb55d6e082816eaeb348dc86b859324555d5e9008423235d5d561c3837f18ad5d4e08a860b21955d4616f8b62ae9f59849e480e52a291dc63b883a70bfd23fe16688ff05a9564e01380c2a6170c5cb8f83b68d3b) (q (ReplayFast.packedGroup 6 0x19a4bdc49478af230d41c687791eca485c4a3821108b638b647d8cfb28ee32824a3cc3502661de46388cd11b4e0bfcab0878f2ad221b44a3867b313a0c92708cd9f193238ac1dd97c4985b558c23584ab0e792c5e3de929502661de4a3887e3185a2c5c6528dab1c8e30dc2bc83010cd2596c445888926964ce43d49310985b51c43de929502661de438993572f7a367c64c8e2b185a0e1c1dd83010cd2596c445930926964c4435387a90f5e1aac3ae8e2d0aee1a84a6a8e110b6a4862bdec57928e24a5438993570f8a0f6430085ed2ae223f41dd934b043e31c465093110976116c37b95738d4e55caab8d883106e17b29bed8691796239e16c8c368ee30944a0841338fb255c43b8861b099604ccc468c35071a239c3bc8ca91a02626c08a94ab10e6215cbde83d3179e4c049fe87610ec6392c2ff937d2e5a0ea43598c3b0dde1c5c72a57bdaf7a49da3b8c7d931460ee4c46813311ce1de46548d011abe0f6cbed886d0ade1dc2c51d571313f186c3e2557191ce6234ab887d931370f2465455718fb204ccc468c35071a239c3bc8ca91a0238cc17f878f0f7615e43f18e552956182c43695611ef219a43358f650f7e392cab88e50b11b16ac3ec813311ce357c680987716ba38cac3bc3bf0ef215e4c4654c78f7a49a4c3b548da98e3942099c7d9291a04cc2ee88e71c362d2465485cf070e25fe0de81ad022a25faa46c7d9291960c62aa98312f5d52363c2813311ce52341e887c70c3618daa46c13311ce386c2e785dd037a2d240d6913916ba05c2099c7d902655176338878329192d060d68b40826704cc2bf84cb11ce2d74980861b19521e0c31685ff070e04540de8b491bb2379c0d690a1215e57ecaf58d1b279242b481b87af0b1e02cc85890a7187659c4ad081be91331c5c95f4583b0a60fb457c41338fc61f64c4f87a711ce1de472a8e330b0632a41c381150c1622641ec9575179e32a41e48a7d06222d24c4d980f286e09bc415971f10e204cc19481dd1c952266719858319520f2408a8b490c1606b4c078827105e4c0c44c93c1087a376416b93188b0738cc53d8a7d06221e9c3c283d10b065134b68945d2e3e30ec1ec8b4931461abc8c98638b1472f3c93f82d904b2464cbd18dd8b13f239cc4f87d91abe38ccc50d7e11951627e47387850fb21f0c3e08d5f1c660ee41ea8601179e096ca318901261241c45a4589d8b261edac4dc3e907da30eac29c3e107be2d22982c7172609581e38b9468aafb09141784ced8b9e43524acc7212609239e3f1989b0bba614c6768c35071a25643bc8ca519fa385c3c782ff0aee173c7ba8f71125e239ca0f8b4499db1f8c6764e4d98020fa457c4ced8f42614cabe89590ef232941c3989b1c2e15dc2e7878d0c3633b447089490f6e1a9c9fe96071c9a16a4236985099db2564c29989b1c2e173c2bb8ca5070e1de446b886f313a356cc2e8bcb078e0454194859f03a633b4227984ab13b21bc4ac9853194a1de41dd97dab13718bcabe519f835a467aa84c0732a11625639092beb0a72d74abec959312a55f43f194498ef232947178d5b070e04541e487bb0af2182cc29989919fa52ac436930328925582c4ccbcb28e210146bd8c3705e6379c0de82d9218a109c84f58978fc63294bf08e2eb12b2564abe87e30b56356aabec9592afa1f8c3bc8e2f19fa15e41df988d8c165f32abec95928e21f8c7178c37077e182cc3797fa9b9f1f8c6ad4b178fc638ba4acc713162e132c31785dd1b9e55f430d93010f8a1d7c3b0876326ae4af42ff83a31bce06f44ac8c5f1a8206b408a85cf215955f65ae8b169c2b04a40d681bd221a55f48d74dcf962e132c38983950c364c043e293fd16ba1d843b183d7257a17fc14482912f6e1cfcb50850a96bb1e149804b378ac2119a58bc77916ba373c70a987b166e1eec2bc8b170bba30d41c68779165e2b6457585cf079252ac7b8956110d92c5e2d28b1715b22bac1e494ab0c1621b498193849c2b2cdcbf08ad89b9f2d746e785ab15f1373e5ae87850f861f041dc83d50c022cdc6e785dd072a2cbc55981bd02e2173c12d9139084e61bc1cd4dcf8b4a5b7c58b8b3715660f6466cc4bf0af2096c4924bf599223854b978bb696bb1c4c5fa8b5d19b24e242d58dcf0c6a155426393190e7a623428996f50a766254991969eb12b0eb41d29193302f1d843e14dcf97ea2d746e78cd90b56605c1378767232618d266cc1bd0bba35040b88cd8b12706b489c4dcf837a17746a68e11035a4e242d585cf071a30d48d74b5d97ea0e541ef81711b9e2d74c4694710c6a6254300989328c5625698c87c52f5e0a5c1eb588d837a62325aec57907be1de43c287c30f820ee41ea86012f9a6254a388b5cb12b06f42ee8cd919d5373e1ca8171037a17747088cd9835a173c89c4bf58c665b7c3cf83d919b206f46e79895302e625c9c4838d186a2fd463d81ad022a44b46f390a097eb30d41c685790f7606f43bc93c111f6240441d81ad24ba3c545f3947717e9625e6948c010c16625ac0bc5790f76230ca388171302e0e3461a8ef8b12b62543c285ab0f8234a46008601312f518ca11925cb12b06f446194711a5205c46618785035a182c1bf87c3270a44b41dc83d512020ccc5c588311136449c0c8827d0879373e0de8dcf1a9a06b49c4840719e230b41bf80b30b56) (ReplayFast.packedGroup 6 0x46ba586cceb1b26324404d86152956045443a987d105e06b40ca48e78bf6160c1eb88e70fc61f645e59389179d239e58688e70b0617ec1dc87791682355c04d86150aee173c3ec8ca9169204540d694be968304ccb024b0d8bf6160c1eb87a1080a4d5c3f18ca5022a6262559cca50a8231ea473c4810c5e38b424085fb0b060f5c31787a70afe51740998e2a8f0f02a4b9e80870bfd160e72585dd0b0638542c185fb07a2392c2ee87d902661de43c38d5f1b5e34044738e1a8f0f17ec3bc87e31c960f442c185dd02661e1c70b8dab1ab633f4473c5770b9e026c1bf97fd1d1634a47b8478782661c4c81185830bf60f4472585dd0f0e330c6a08d9f15f11e1e2c18e4b19a2026c0de85dd0bf60ee409987790f0e15dc2e78e8b20025ff40d68aea8f0f33ac7bb95af26f1160e2fd83d10f0a392c2ee87c10b062edc2e781bd15664f14c4945838bf604cc3ec878507a21f0430083b90f0e36bc37d809b1abe096c2c1973f28051e1e09984810fc61e142fd83d10f82392c2ee83b928e218c40de8b0d01361e1c70b82f311ce2d142e7919e8f0f06f43d083090f0a1c4c2fa87730f0e30b48118e851ce6116c5a04b0d9a3a2c3460793671af1392e3ec87e30bf60ee424081330f0a0f443e086011c9641bc88c862f179d44663178d5f1b5e395412d93790df6026c445821f10ae60b4bd3862d18760b5c6ec87170e8612e4c14506f8c5e3402725c57f0f4e33ec3c386750dc611a43178bcf1b5e3954725809b08b63a14811c8d12efa1d0a7cec79f0ee53dde6c98b2f0c2a33d22c1d8530b06357a726d7572441391e01f803b2eb138ce181941f0aee531c47047a9865e1dca2fdc7a90bf616acc314d578fb2386a2fdce4d0bf630d41c687a9037a46946ab9789035a61926abc5fb186a0e3424087a91aae06f48d2813325fa0ec40548de72e2640526abc5fb0f52120471998631aae177470a83cb1c65355e2bf879f1aad38ce24085fb026618bc72381bd19a239341c691fb2efa38ca726c5ab0f51391e24085fb0c5e177470acb7d176e0dfc2e78e15156533462ee813319a2364c5868d9f86fe173c70a48e785c2239a6abc30b0f0a355c3b94c99a5da60424ccc62f090117ee3d4848119320f2c4cb899930c61e14716831125fa358c3d085fa99331ea424081331932367c716c7d9179d367e09987a909020c4497e8c990152367c3ec8e2c9c67177404d90231fee173c0d68b2e9c5f497c4284e2d8bba36bc70d809b0b9e408a6cfc13309021ea464c857f0f4e51746cf8e2b8fb236a66d78e4b251232a26cfc31119f6355e33b86eb24fe0ed264cd6d11ac610143d081692e7a32640de85f91aae541430a811f2049355e60783e916191ea63ec87a89a535e4c0554cfb8afe1e9c5c54bf5807a00ec1a24b8b8f0a55723d4c1330f5236bc6af8bcf252a392c3e197eb0f0a32a23d4c7e3090204cc94a8b8b0f5234746618d5b1aae0dfc389845b0c5e1f0c61685dd1a821e142e7838d24511ea694a87e3090204cc3bc87bd17ea2f2c67e8dab1c8e1bec181937908b61ea42bb862f1c2d2fd694a84812e6218bc3e183d90bba1e141df838d186a2fd42e7921897174a543f18481026651c45df863119f634745c58d5b1aae61ec600949b1a5212e437d87130cd2116c12c870f10be18bc616838f0bba35042e78f9c99f70efc24092950c5e1f143e185dd0bf21e145fa85cf22c932669ab937d26ae0bcc9034bbfb0e639320aac1552e7112063ec8480962f04cc3bc8c7130be3342307d1992232065c83744818c1e04cc2408bbf14f638cc3048c99179e0f4ca5685e1252a0eac7258b17252d32662d58ca90c3e4ff49448e4a977f04cc6e78481177e18242bc87bb1b3e1f8c307839502661de41dc861f28924ff43899389185a0e3461a922b1eee116c650985f19f52efe6cf84810c1e04cc64c8da9177e0f4c6e7c61f0f8936a630f93fd251238aa6d3c8fb0421367e2d5860e9a9b4a54a1e974099e30b64a4e48bb8e2222ea58bc1d30dee5dfa240c60f02661de46d78d9f0af212041dc87e31b564e241e88cd1071a30d430f8c710f1e52ac17f860b2f5512060998d9f0af21eec6d7860f0ef21f8c4a9972b1b56303c6688713252a1e3c1bf83e30f8a16ac3e18da70c0231c43af8669161a0bfca3b97492e0e5c9c47d88e103f236a49c2941f0d4a35e42408d928c1f1f6430748bb8d765c3c344460f8266183c6d78e331abe22ecc50860907aa615c5e748bb9c6604cc6d787c30f0a32a445d8b488f5319a4445888926964ce43d4867c91770f7cc02460f9176373c0998d1d1a9a183c3bc89471aae187c9fe48bb91762c5c67898969c231f8c6d54cf1917604cc1ea87e330b12c5e3de81330ef22c5c708838d186a33c42bc8e2f27fa485c304894704223ddc716521782665f846384e2f8266187a678c133162e384467883db311138460998b1707721e84a38935707b238442bc860b2ae13846a38813331022c5e3c293be917704cc3bc92950f8622ec3078d4d1a3a355c6e789478dee116c25d8713042223f49a5821f2ae64c4245dc7850ebe4a5409987790f7a2c5c3f18947194a38bc6d58e4719fa0eec2bc84bb0c1219a4bf594772ac22f2c44488bb1216498c12b93d0928f30d41c687bd252a04cc3bc8713185a38442bc8947077631c46508c510422))))) (q (q (q (ReplayFast.packedGroup 6 0x1e143e0860130ee0efc9cc89290e2638cc47390230b9e1de41a4936f16720dfc04d97fd1cf63a2cb239684a73338cc3bc878f06062c2c91bc37f07b604a491b46cf860636446478b2d07b61854473906f0d9e2ed412d809b2e7d4466c3b87e5022644642bb89510fc618a47095119877e61dc71987790f1e0f6c3f18da10c2a446418183db0d9e392c12d809b27694dbe55888e715ad25469b798770fb238cc6d28951178e026c37d825b273218549dad73f26f125463ec93991c6636943bc878f04f23dc41be8ca110e621b443b934b0ade25449c78c330e2e0b9c39f87430d4e4c443db8e390ba64ff432a8112a7330f0c1e28f70a6df1f64c3b936695970fc456553678fc63902494c77912513476258856a925319a468e845b0dee24a298dc7e31b714bf63f18cbaa5d3158c10b861d0e860f5c9fe8297251d4afe3ce9850a52f0fc488c4e339c663284436856f07b62412947c5630a121434a8a84c92d425612497c5790ef219a4ba4892f100e252446e886d0f6e56dc2cc52838ac656143a287172f4938ce92c928f30ee4a0c3148625191e2b5c1df8e32a51f61dc94187d915c2327cc4f83b91c66325c3109258a507485c92c527f8ac61d0a1cec8fb12024ce498486dd073949663f28112a46f531cbc54e3387e21de43c78e32a45f18543058c6ea453185463b52218f0a1f028cfc077233d485e3c2929a995b1ab43558caca40301bc2b5492d897224b28cfc06f0ad94466c428ca0a0df0c0c1f88398924f12e449348658e321a8cc2881f908da0adc28e88c710c93dde35393d49eeb097c1cb4e4b9c962f0a7b8cbc711ce327a725c8e7193538b61df942a9bf349a44438df89c571c5cad54e1b8e2e1cfa70bc6730e3a4afa70ac71528a5384645a84769bf351d42f94dd98f7a096c37a892a98d315246344dd5aef656126d5c7770dee19fa6d4c1131bf1367e132871705ce0b326bcc6ad10c5356e173938a9a1718349da46d1acde1b42494c9290f5e342a6abc39507ad350606e87fc99431de41818ca09a53496444646bf910a5e9a34bc9190d2d11fe35f87a30e2211fc3504d1d8cd2116cbf64cfd879a096416d97a699d702cca2d4cd184d20bc25f3c60b0af21e3c2e78be69987097c1e2809b05b60e5c442974a96e3131c5b84ca58e46613a650c37d064b04541e1832494fb1de453e4c918ef25efa63dc03f0072142a638c5e70b91317e3af935686a3080c444887d06a11206305848098a300a40b648bb8f0622ea09ec101027930eeb40829c984f12cc2b545a984be16a25f3c12926364f9c2f646db8ef24f721cfc3f106061ef42bc8be70be61b7c36d928f073d2f9e1f883032f392f2e1e2825b0dea5eb25dbd36f27712e6e041969496e31c542aa98312b42141258bc30104b607741ce9603064d2c3604d845b0df24d2c10f8857262213c4bd386a70a7a5cda57cc57f29752b669ed88e895671bd43798b9a94fb116cab7931094e315bc48549998f7a51b4bce88892f9617ca4bfd43b25d223a23d5c70b0f9916a638784b90439160e25f9818890315e408a877906020f0c24085f10dbe1b6c947839c89030c043bc88fb12021fdc46c887126121674192839d0f561b7449742efa606518a172c56f0739044e240858302260f4c94194ac85bb379c1e4939882672acc6384113822626646a085cf162e317c1c385dd12fe2be2089c9990bba2c5c2c1848102661de43f187d90226395470d8ca90d5e15dc2e7878d070e0eec1808b7d18760b9c38b82dd0e7e2c3435394c712921eda16ece1b04ca5f7417387170dde37643a1873f09aa12ccb91856b09063944afd8473245d044e3f187bd1332177458b8583090204cc3bc8113071a30d416e83bb06020b942bb85cf0f1a3dc4403886d2fb50b963578e1715b21c4c13297dd05ce51a439f874309aa12cc2b584832b760b9414e879d0d760d1c35242dd962e30d41c687bd0bba04cc3bc8c7118a232443c783030aee173c7b883bf1276201c90c86151292235491b85990f6e1efc227845b0d4e1a2465041138fc61ef44cc85dd162e160c24081330ef20d24a388631177e29f41c383bb06022b642bb85cf0f1a1b3ca63885f11c225243db86a705de384461b8a71168a375435c825f09721c3c0599811022655ac2d482b705ba19bcb2942ef8d5e18c4389873f0e7a0bbc2b580772bd612ac09092192eb20a242fb86ee95b32df46134a7d97ce2b6463d83bf26cd266624089990fb218bc6af4999962e160c24081330ef229f461a87e30fb21abc5b88999176e32a25b8c2652fba18bc72a82e70e2e1d0c39f84b32b7615ac14e82e501ca1aec1a382ce94fb26643d384810afe2c5c2c181330ef21f8c3ec8e55195229f453d838716e22ede61d8b7d822a1ae25b8c6af04ca1c5c17397dd309e1cfc3a184d509ae12ccadd856b062a0a7407287730d0a0b3a18ac31306292d060d68b48962f239c2c14b0d87c258ba473c78507aa1f0a2fdc45b2399160e5868e2d161a160c47385fb07ae0ee424081330ef21f8c3ec8e55195236bc6808da9295619c49fe887310ae60b461d85f726092c362c188e70bf60ee424081330ef22c345cd8b7d16e21854a55811510ea237431797bf176d2c362c188e7186a0e342fd83b9090204cc3bc862f0bba2c342bb85cf1eea3dc458b809b203a5df488492010876) (ReplayFast.packedGroup 6 0x2d22c6c0e32db25c040624517852e5bda26bc15d0231045e40c811688a702a4055973d2efa4424011806f023a5dba1c1c0e905f50a167fa8187214107661f291a683ab0a14353858d09ae041463383d316ee0ee43bc8349071a0dfc3c787e525fa044c0ea8c770df6026c0ec87bf0c32327c2bc825d19621aec65b83832fce113c347974503a6567401280290152047c8048fc50406164c5f687b7203a1c5c4a7952910ae0b5c13f4383916e4c0c685425da4c6116c48841d98b1a07549148c77050a4ff4658956308b625420eac58d25fa1f9408982850d4e135c0828c6707a62ddc4ec89d507721de41a4838d06fe1e3c30e929b0ac64ff43b18cb12aca4a3c5b886690df20254b308c810b32327c3dd85790c1612fc8f6923520ea07640ea80d10a2e14549c2923111fa23ec48095a11256243499c883112a209741c1830708a5166630e83490c4249e464b8ae125e60e941f2812922390a162c684d7020a319c1e983b906920e341bf87e525fa044c14286012452182c2cf87c10ac64a3c64f87630e8a5bdc93c42858fca044c5bb82852472187463b809b20422344bbe8744850b1f940898b770ef21ebc36787830d161a249fe929b03a6113c30c8c77050a327c46c85790b311b3e5bb8cb10d5632dc388873d2b0a234463b8c2d0136116c80c428581361bec142459f8f0622f22c6c2ff09ae1de41a4838d06fe04143c787e50226167c2c686cf27fa0ee4a51886d0eba15e43058f788ebb0ee44038e7b0eba0f4c4948d4a900f38e43108e208ebb2ef43108bc68d9f0bfc1dc86010c3a186408a94a310da21d441786cf1aaa36941e98bc7013606540d68b3e8d9f1eec2bc8ebf100e379c77c458d89ae1f9408982ff07721de41bf86a70f5e1634300861d0c320454a51887511ba16742d18579089e36949ea845b1c711636353810509ae1f9408987e306924ff42c683d31ae2359c08a86ab1ada1c44ac2875d1a4916369fe86a70fca044c3f183490b1a2f5c5ee86ab022a2f6438895850eba2e822c6d3fd0f5e135c2cf87e502261f8c17f83b906fe1e3c2c68e271cbe18849b387bb0c1624ba2c6d3fd0d4e167c3f2811305fe1de41a4838d06fe1e3c2c68e21022a1b3c6d9875d8c2a6022367c621250638e40908ebe8b1b1a9c3f2811305fe135c1dc877906920e341bf81050f1e1aac0ee86f929ba21cc43b934b10ae324c340972d0b1a36d461f87172b0916363e0875f27fa1a9c3bc871126a6561496a875d0b1a47b22cfc5cf05fe1de41bf878f0b3e1edc4a4886f2701167e17f84d707721de41bf859f022a1b3ca51459f8fca044c17f84d706920e341bf81050f1e180435385770b9e0ee43bc81152946182c30a887510ee23742cf844f0eba3da49b385631ba91d769fe86a71a4a4c6c6d983d30cd21aac33d87c10eba36d4798875f2b3a4d4a7b4d29b09961d8c2ff85051bce196486a4ebf8af21eec08a93811d7e5072494c6211aa9135e082931318ce4d0c26d8349071a0dfc49482fd0fca044c7b48b7704ea0f2c26b4929a6264d0c0828c6706920e341bf878f12520f2c5bb92591ed309a426d9229252a52b43e28cb10536186437b81d32efe327a494c4db2452486c7b493990226186494a8c9f196215e449453998c7e174c0db9219234a4e9c03996aca7030f24a51531386920e34989534386920e349898c77042e4962989c37f079204548678de722ad09d6054973d04ea0ed288cc7bb0bd615ec9fc4e3384de4fea1c1c78f07061edc0a8814d032930ee2bd9342921f1834a2b44d7813640521a8c60d262504163ec8697020a1f946fe41058fb21a5c1ed83952702323408283d717664a5471941058fb21a5c88c9381191a53041a4838d077e0dfc1ed8303072a1e3c35784d70c0218646fa8e2d11125f34438887d298a0c8c9b68ded03a607e461d840d184a5ca48ac83510f7e382438887a30209135e3ec86970d5e44649c08c8d29820d241c683bf06fe0f6c1ca87c527fa38149cc8df509ae103461292230d720d440be81871c1245648d390170e22023c0738291257a029226bc71704ca0b9cb0388990e861cfc26b8d8f0ace1a9c052981b121d4e663ec869722324e0464694c106920e341df837f07b60c0c1ca878f0bd238b4444887110fa0c8c9b681d303f230ec206817122b130ee38b826505ce4ba461d82cea7031f6434b83bf0f0a239c94d8bb31b1e1f0412d937901361bec300973ea6f7083cace86a2a6df0f2cc16531182f25e7a985c27326154a5e37494cc99271df464952638efa4c4291bc6f928f117861e985e0a4570124a964dab86f2548a487c3bb2702243c6d551198fc63832745c0710d9539ee37c947903ba4dea719d72f1c0924b62a0892c99430f0c1e28b768d9f600464846978d9e49621a8c78f271e0d4444587b10d2d1b3e65086250d9d0d461818351271d328692c87d90d9e38cc1ca8ca10c2a0d2430c93fd0b0a1f04234878512a2116c6588115301132863678e330fb218643e0878518ee4a5c589495186920dfc1c6922a8d9f4964c3b83bf12a238cc31486cf0aee364430a8b2d252e41bc647888d11ce20bc67a8bb48d9f0efc3bc878f06061ef43678ca110da15bc40386dd24c51b3e4a8862930ee0efc71987790f1e1b3c7458e7b15ad3a2e1df87790f1e0c0c91b4e7b8f7a0c0c3c789512232)) (q (ReplayFast.packedGroup 6 0xc94210841a87df51c467f83b1a0de2d1a18bc88d179a04646ae937919fe0c5c61c94711cae49cc5a34317911a04646ae83bd2ff50b7635286a3088e5c82157c3df168d09ce1f7938f04064da41574213862e09cc1db41ffacde4b82093d7a5024104660938cff02320dec1d8411983fe046416e8bcd024e084c1d8c5ab194d084e18e83c7071a455a0ffc1ff07a2329a0ffc12719fe0c741c6837b037a2d1c08c988a82d3084c1d8412785ba2f3408c943718720b645a3925d037a06b40938e5305e6466420295a2824f05a45a381ad037a046492e82dd179a049c71891311de60e8c2028639232636b40d9c4bb2505049e5a381ad05ba2f340de8119286e30e492e81270ce623dc78e8e4f080a395c4a1896110ae4dbc4b4412782d22d1c0d682dd179a0f2c0de8119286e30e416c8259062249740d983b7080a395c38684ef257a36b4bd3885110ba049c95e82dd0dde61140ff44ef8e221c547278dd70f2225fa0ffc2dd179a1bbc95e84d11b5a375c04d944683672d1c0d681bd023249741d1913082d32d1c0d682dd179a0f2c0de912f02330b745e68a7914ea06cc718816b02d22d1c1588119075a0e940de81ad079613bc67f840303fe30e2277c1b31c62046453a8a7902d205ac158834909de395c20985fd0fba4c1472944ef836638c416e8bcd079606f408c83a502d2101c2774119836638c453a8a7902d205ac1588b4724ba0b745e681bd035a0f2c8da83a907a204647fc84cb0c364af48c993052e9e375ca4b8c389ff32d1c0d681bd24ba0b745e68dad2e7a026c7fc4119836638c416e8bcd1ca62d1c92e81bd035a0b848cc96f70d863fe408c809b1f9225a630d8dac89df2f3461c82d9168e13bc4b493f72dea5e4c8fd496992d25b1c09a97a523f525a621c89692f265e8488b819720d925a68398197223513be5e68c3905b233fc5a391972f4a5bd409a9063220e02cc8df41b389de395c16e8bcd079606cc1d683a5080e2d1c0de8c39035a3c6c0ffc2d9232e0bccb7b96f51fee418c04d80b31b5a464c6eb41b389de395c92e8a7714e64b043c487670f3e1e743d08e191c9e33fc97490170e4e1c4cb9885ab037a0ea4653838d20ea1bbc1bd88fb24aa469c43e921f0fd206d40d9936d08e225a40ff931ca02f13bc72b92c10f4233fc16e8bcd0796497472982e1202e481c1e88ca7071a0dec8fe501789de395c96087a119fe497416e82f32dee1b0cbe492df02324b94653837b202e43440bc91a6a5d34b0496ac75f0f814b062778e57282e37ec16e8bcd09de395c9ab8e5305c249741e88ca71bce230c08a82f321891a2e3c28ca68b434c0c92f85ef0bda1b5c3a987cc89df0b743ee8e530b56329c27784b7097e12ec6eb8dad26321554b7b85071bf6142422787810af20454305868b20e913be3ee8e530b56329c16e8bcd079649742778dad1bf61e042bc81150c1617cc47d89010fee2364438883112c616840c78193089e10e404a986d2946375c3aa87aa89df0f2c37d860d01364a0c2f7843b11fa087c42b84ef04fe113c0e981dd3096392292ed25d1cae0fb45a352838c1a17bc98b925aa4bb497461c947125051a6e383869aa50733fc1f28b46a4bb0fa45a3525981360774803523584920db2918c781022a0c9a914c11f1bce509a16ec3d3168e239c65394ad1bf606f416e521b8fba394a8f6c083005d46fe6eb81290c66386288ec70d07d61f3283ac60128c637ea80ec397203a0f6c67f501da8e20f7461c48058e0e11cc3358805071e4bbc460958110c54066a388cfea013331472b85cd1c513de63c2803d00760d0a7b4c78500d600f401d80692e8d3cc647e93c0929b1c1c4a64ef98c22518a75fcaf70d2e2ba22c1c7bd0b05389e1f4944e9c431c4c39e4dd58d56218a6cfcd9f0be5160e25f8583111623f46ea946c9c0f0fd40d88dc2924f19a437b8927276137563ad85f29b8712fc94e8833110e49a42f9875b2581367e480883b034935b625484848c2f5f9493145a98f7a16a22b2c617099635a428585652d9135ae2b18d698996185c2824d6189e61cf26acc7eb01321fba6a7c73d0e7e03c42b54d45835602640c8425d8136097269bc1ad24b5347e1108d9e998b174c0894cb784224cfc47e87af2696498a64bc0e905ed31862e691be977b1c5c173927e971f05c4a7c8269053d09ee36f827a95fb026c8144a7d9c6218c46eb458384be160a4ffd7a502750e7e3cd839e93fb1b1c3a249578af2116c30485a092a31aa45a8494faa1203c42b642198d4a1a84aca82190d952526b508744925f16e42ee492ba78224a6480883b07d24972488cd090d2e359a486cdff1c0d23766e28dc70d66370a424d59b0e851b3e3678d5910924ff46b08d3711ba35a43e087851ad61f646b686250e2618a46a78d4528124ba468f48dd8fc635aa13dc27b09dd22f629f84b91989212642486cf1ab121de10888fd043e12ec22d86f729164cfa424c6011a6e27fc4fe861d0c32347c6a78579042212ec47e88fb2696087c46c88491ac21df422d86f7267e206453e92632fce1684274823b09420264088872d2bba1ada424cd37042224044188afd252a0ee40d6980f0322045404d8c6107aa2e3a40cc2112ace324a403c4b32d151d7630686fb0136255a367c7e51ad51a2ebf788fa8d1307341b9459f90422124a8b459980fe) (q (ReplayFast.packedGroup 6 0xd546208305017206dc303863f12a650c41dc81bd2376068c5aa4355860a0d5c6b783551a220a9405c81b7088e2f6c17982d90b56382c65c838d022a0dec86195c523290e5e05c860728c90d5e05c8607077e5fec44687f728c90d5615280b9036e18fc20281bd0bc22f6c17982d923310c161aa830518810d56a388d1107ca2d52182c3e916a906a6b2d88852e5902e618280b91972382c5aa8085035238fc183c90110620ad2182ce0b010a06a4c488e3e856b182c1e48115301d02e605c8d1106121e147058085035238fc5aa8119153a2a6415a8d6f07a25b44a6f8c411b6e2b643c487931c4a3534a2642b59c1602140d48e3f16aa046430583bf2802518a05cce0b02322d5405c8ddf28862574443808503524f0471f40b981723894313808481732d540948085035238fc2bd811907fe02e40d28d9f10761b5c4b240b9856a31043918b55025202140d48e3f0af6143c08c879507fe02b418285f311fa23ec48087f7287e087c98f883b12c635bca1985af24de1f342e5815108da069c06686cd0e0a0c1c6db80b90a7a068c33340b9892602e423b88ab113a23ac40885db29de182427640b98926002c21f80b909d2204430488ef0bb50c1e26385530a750c1615a8c410e462d540948085035238fc2bd81190f2a12dc36b84bb252636dc4af8553263e4d1a15acb55025202140d48e3f0af6143c08c879507fe2a6c54b870d11d2257c4ae8963263e221c41c94330b5e124c15a820303f65b4c2f981a5019a05442618e1100b90ad608c8b55010a06a471f8a9b152e0ffc094879511d2257c43e8357060e0c142bd931f06aa4c942d794330926258c41c895d110e1c34b6985f3034a033436f84c3098a0ad43f5823d0fdd0466734808509d635bc3458e25023234447118397188202145aa81191a2204a420381a91c7e15ec991862b1cc6377c25f8473264217ca1cbc0851cd213ac6b78119054a2d543158ddf03461c3c1cb4119880a0462345c0850c5239a2275ce6916aa02140d48e3f07be13ac6888119081231043158ddf035a370a28cc3df1b8612fc12f986b0be610bc64c88fc89d72d541ef8085035238fc73483030c5218ac7128e231bbe15ec09484bf1bf220cc43d85f3033e0d4c480842b261250aa139c70904e5111e7058d1111ce0f4c1348cb9071a48a41bd9772872f31049fe8e5d088e36dc275839717b513ae37b81a91c7e12ec33487bb04b21b8442d936e888f310468881a91c7e485c10b8cb9071a0f4c705860b06f62f6c17982d924050abe3c09380835318643128e6916aa0fb43128e690c46377c38586211c4a1e4c5aa946112ba49a40d48d6f055e0e5e1e987c4855f189473486211c4a188c6ef946112c24d2c5ed8b550f261c2c4ae9269035235bca828cb927fa397491b86a70efe1be40ee8681079a20a44af8871118a215c0d6972d29ba310468894372a0e398c15784731b6e12e492d84dd0a3106a6945890503510abe5ed81dd26961a0422785648357045487241a997b60b1465c41198f921e8408c88fd118a18a4712862b1bbe51c43ea93231882189437e8e6316aa38fc23980b3097e147a0c7c6d90f99046673486290c4a18ac7128e3f1bbe15ecbca4085a4ba13ac7188085260213ac71880850c3606a472b81191aba1d843b187750f0a1e0c93c8ca71c9237ec6f38301078604541cc8b1711122f344388325037a1f7421c8e53214a22642084085823235743458ca7060237ec3c083c3010a0e5c4448871022a0c946d68615055e20bc21c818e810b37ec22381191aba097c61c82570356394c173868b194e0f0c1808dad0f020454042829d03a60c9c436856f08362d1a042c7170d5e13ac71880850da214f4af2468b91ce111e6d681191aba0abc4178dfb0c2a2f3404d83c5304e2d1a0d5d5a303531e4461c81a91ca60b7c08c8d5d04be111c653965b11164bb40d544478352394c345879118721c0c2758e31023235743de8b5d11ce36b45598bcd1986026c3ac84472ad90fbe2528486835304646ae868b03521fa41f78c388fd306a434581192ff235720d4c1191aba222c3c88c3904be06a2345c1191aba0ee41e1868b0f851e462758e310c5e3864a388cff055e20e4a2c8b4683534bb439387c9035606a44b387e8835713ac7188631168e50ec6eb41a9a5da13ac71887130c5e386415788c7107204646ae8a7714e60b5c3a1853d168e18c46eb870f01664a7415b851d035606a4118846f10011a6e3cb869a8da71e449bb44f187865012277c25f28764da493044eb855e1fdcc488dfa810b0abc45f8a79012a00e426d861509d6113c22d8e490ce21e0c94a868f09de0a6427680ab015212e40398025004602146eb8e1518221a72277c6fb179a1e0c14c868e89d713c436984ea89ab19cc33886c6876315ec4cc4317a6460892157c3171ca6568c44681191aba0abc653965b18720ec480c441b87be24121d8c88d023235741578ca707760ec2157c2af111a04646ae88e7179a096c1de901c855f04646ae83bf0232357415781191aba0c0c67f841b1cae2234a3897f91871111e25d84b914f9106e90d8317823235741df831710ea22344738ca70602596c61c871705ce613c71587430966106c72493fd0f0613cc6fd8781022a187c19384d503a6613220dc88d0232357418b88e7194e0c0443a877f1bf6) (ReplayFast.packedGroup 6 0x3b4c7948a7d1f5e164c69e8ce9020a383a53ec2511532059c53e81791d2136de12896ea9b5b0cd4ae54d6f8ce2397c3398e650d5608024fbca990da20e34a3d85ab0d1627dc68980b91ae21a5c7064d6d94e63ca26a6c413075d27be4f78f5e99ff10ec78f4cc38ce219cc25995ee99730564b3d96c6953319cc33882550da254743634a71a46e29c4aad4a7d81d22266b3c92a68db312d454d46d18ec229f43e086551986226453e8cb90ec21f0430c929b15321abc05587c30dc61ba439e825315360bc4032806d095233fc6b68d291a9a16ac53388c72df61b643688eb708723b026b6d4d31abb587453b4d4d8ec21f0430c81709a533bcc688c1791d6933fe3b3876d0ede1d847398439084e39f474194d329620d8420191b899873aec53e4cb98dc61d8465395df0e8529f644c81bd14fa329e371873f0e8656cc54bc2550fd129f60de8a7d11322a5c39d8f29168306dc5a04a9791321b8c54b873d1537094c26a4a97837a2264371873d096a57643454a7d8d5e2a6c45f8ca7198629f40de8cb9036e29ac5394a7d8d5e29f433986710cea1d8494d8a792efa11a454b845b01363a12661c761194e1f043388e610caa1f9465c4a7d8ce219cc53e8bd6997319c4339948c952f19c43398a971b65329e44c86a70dc61cf245fc6710cee22fa54cc0730ce619c403886c711321b8cac380730ce619c403886c7153132660398561014931ee128873e98e34dd44d14c4183e20ccc14f4c3982c65d82608ced51d2e065c7794bdb849208925ecc1572ec12f36371874296ab12cc39f4b47836e394257ec4ff08c92b663388677007a092c99481f0956719cc33a85bb090d2a76795867b1e912a6e3538a9991321b8c39f4a97b07236ea53ecbdf0d562f6253cce090d56383a53bc7670ede19cc33b8371126a5392539d5ff1e1d226633986710d8222624bfce6f1dd6137c773489992fe22644fbc9430ce219d43b087e31cc24a6c70784692c6636ea4f7cebd0b263d624bfc89912fe26663f1808492ff1f9c44c496984921fca362c6710ce601cc03886c492cf19cc33a8d6c928719cc4a149659ef610dc7b0494392861acc3548e66928719c43398e5b1cc1231e3b3876f05820afc1b748c18ce219dc14988bf849607c244ed5bd1d21226644c8cbb113a16ac6b84899863a22fcafa86711cbe19cc73286c104021aac44c489d913a22fe45f86711cbe19cc732876104021aacaf98f7b0f8210e43ca8f290cc2395245fc6730ce21b0244ec89d0ce2397c3398e65117e231c46048e986021dfc12d81dd27724e5c19148c98a1211a2463c91304a219c472f86731cca1b0410094d30d563b4c74886af05f603b40bc8f28918319c472f86731cca230436082010d5619c472f88c72bea32ec44ccf3d03ba2262463cf610dc61bac1998f3d0d5e2f74ba8827d2fa63a42460c89d0ce2397c3398e65117f080435586c11f1d22761de88998d5e2f72442c50f018921d6af9820090cb03fcb1a485d9ed63d5c21a8f1c90a759d425885708d171a2c04248298fb202123f4c4b309a91f3665e81151c1d1e463c8864f0c9a493a3cac7e50fce08023c8d1db0c92475a175c2eb1c351b4608a8ae1193e2ddc64086d118ed1b666fa8b2b1b1e2ecc6e486d1897e06b494146cd8d5a2d4a177c2ef104d1af63f2868b822637f22f9c1130109176e86f92470b2649022d6c85310bd151e0898a3287170cd41c54315862a49ea29fc53f00c201942f3453f8a7e151c4fb453f8a7e182c4f945438e321e74c0a453f80c2019429f89ef0c4e178a29fc9730cb2194c29f865b009e007c00e80490a8641740bb85478c4214a22a1c19723a214548eb453f809e01240259123224a1454823452980c201942f145218e2a148c39e451f807a4ada28ec7d9040113ae9ec80b689cf116c57e44c58f4e0c4c3b944c39b520802260c4a50a5215b429086ee897b05040a19086888f0d34104439781ee51021c7c04f2d750d5e09a8c70860b1bb463d4201817251ec1828e3f040202e431f81bd036e18bc71283570bba529c8ed4357817218447054201860a38fc092861b1b6d04960ec84db024a35bc05c8613036e08048848b5503460d56b9e913a840302e40ec8bdb0136184c05c81b7024a35bc31f8b55037a068c80141d9824a35bc100939f06aa344465c838d06f602e40db863f16aa06f40ec435584020494aba8d6e840304946b780b904021014a3d4201824a111c6b741fd878a026c6949402824b02e4a3d80c781722d541828e3f018e31043178e2528e2344409483f10362067c41992691c59031e063888d10722d541828e3f017218c46ef81b12539031e5aa83f504be0a943de83051c7e02e431f81251cc619cc3ce87190c6218bc6ef870f016607f46db8569097214fc49393b110ca397446088c90d7a073c15b81f90d4a0b746698483004e031c755907b071e139c37d8fb90dde2f6c148929483fb0c1471f965b16ba32e2092cb5507ea097c1828e3f01722a5c38486311bbe02cc1aa81fd04020d5c71283970f2e11cc47288c50a3a147c2a18547098212f409285ac872f0c1471f86311bbe38943cb84730172382ca53930c86af0c143178e3e86ab2d541828e3f0c62377c0598709056e2184977869b0c5e3892182c0b928f60c141aa8c4128e234441ab8d6f1c5a22343fb839686af)))) (q (q (ReplayFast.packedGroup 6 0x82c7d084b52ce1082eb5786931d4e082c07095328fd30d847c88349108e00cc338867715b21fc43f48fa10716232c5f781c51e6a00f44328ea7019e032c5ec4865809621947814befaa9a08241028ea70d260a9406285371f2d1fa656c83611f2205640258349008a211c12a87e91e6a0714aa682051d4e0a9415380c11eb2005404096791d0a12345f787fc8fd309543388677007a01ec3f4848d1f321ff406b80dd17b33a14a598f588fe3014c1178231046a3cd47ac8fa11182330c3f84ad982b2012c338867300e62f641178231046a3cd47ac8fa115b24fb25ecc0c900e6011433886730ffa2e0e1c596711f4111c61a48f49008a211c40f80330ece1dbc33987611dce0ddc0a080f5299204bc2d28a991eb208c46748b8300e603245ec923d0ffa3a9c7cb82a908e253425c1cb8318723a9c0cb8f1e99d3050407a812f0b4a1d9c3b786730ec201dc0b3923d1f3654047cb4bd98ece1dbc339876100e60324072923d17b21ff25c1cc391e3e03643fe8f032dfa3e64b228b829873070432d865d1f363e6424e8d4095332a6475380e305824fdc7814aa3a5763c7a54cc19714fb30e478f496584a219cc33b822729021fcc1b282bf06923e447738ea7033a5322465c045046a1ff245fc04500863d241b28ee68fe3042c7c088cb08663c7c0b187f101da058c7cc876f0ce219cc3b083452ce21b0455188bf0a3e12d439382e71f2e3e6c324854f0a1e14549578ea683f303b40fc834d153107e64b280ed03f229f40dc8f3506f21dbc3b0815d02ae3b241a194e5063e315262bd6251d4d2fbe06b80cb1f323a9c024929097b33e645c1c4911f2d0e2e246838b092a2ace5598f9686831dbc3b088c1068258825a3c38912cb259454d84b50f663e6a551c48d15363eb254cd5cd1dcd29f6460842d1f0125963d88fa09287020497049239e06593c53e485da47a3e5a37fc4351e3d1b4616a840d05a11a561f38bee88db033406c8e9e85d31f643ef8e48859b1aac354820084bb0f941ed8b02836b0b3412e81b507b60ba20dac6af059a097433886770b5607d41f281b515c10ba6166825d07ca2c0a0dac25d059a06d41f282e917b22ae2174c671169d0b3612e83d90dc61bac36882cd081a0ba45fb82d50ce234240da876f0ec21abc5c188bf0d2a3cbc0ee842718ae3c5c1a1966102ba11b473e469588420972236c09b25ca4a6c66b42cd84ba0f640da86d10dc61bac1748bf7059a2d1c39f894312c90ba6368825d07d22bba12ec6d105d2097468087e51a2909763b087c108da1a9c368867105d234243578b830df2186494d8cf919ae0974674446d8da20ba43398d0f0ce234240da8d150d5657cc7bd87e5087234043308f28881b19cc33b8245044d0bae54c8f1685a70384169402f807619dc33a808901f200ba174c2e91a9a21746b783d10d5e103437186e90ce219cc360894306fe3e546228e611ae62f7c73382010df24de43cc86ff05c2222c7b0891912460b0434a87351d6211b428a853d0a763782174cd4d10ba35bc20683d10d5e0ee40da837f188a35cc5ef825b26f2222c42b82e91c1619c473086f90dd20b5c39d8a9b05065e9c25780950a0e36ea174c6af17be0f446b9825b154619c473081b50ede3de41dc86e30ec21cfc39e82eb05ae23041748a6b2f4e0d0c6dd84390ac235b40ae807a9a9b21746b781b51ed60f446a64e0b8dc61d84ad987432bbe06f26b7c1b51ade3dac42e81b50da2103c1d28efa9adf0dec6b74dfb82f239d25a3c6730cee0924113485d968e06d47b3837b0da206d442e8f671adf0dfc65e485d8ede3d9c3398761067e0d04951885c9a9b1b442074b47968e1abcbb84b478ec206d43b7833f0ce219dc5a380630d5e07c25a3c76f0dd610345a383b50da219cc3b081b5067e4a8c37183bf180e1abc45f9336968f0efc3b786d10dd62d1c6a68c06968f06d43b78f790ec20d0407c82b101121b44339833f25461b8c37582cf0d5e22fa54cd5d11e2121761cb8b46881b19cc3688677054a08ac42e840d1e8e06d47b5837f15312f661bd81dd1e5d217633986770da20a94115885d08263d1a42ec85d054a06d436886730406104c5a98f6b035a0d3478e8bd91dc9217615281b50da235bc6fd841310ba3d5cac882a91d4937ee36882a50dd61dbc20983b69adf19cc33b86d1054a08ac79f86730cee1b44152822b036a10dc7a04c7b8f662f7a5a3cee3069a3d1254cce671a2a080c6224a7d8c9a3e6a0dac1b52bc21b44a8f49f793ee3c824a1c9431add127e53e84a1093e3ea253ed4cf1f5d29e633886752ba527de78886931e510e2e24d84a11f3506d6c0b86d113ee06d40af838a93ef27dc54c86e318f5244633986772b3d0e3e3398675090e18b424241b5b02e29f44fb8a990da21b8c33886730cee1d8439e873f2a3e094407888c1044e1f04a0881b502ce197c5458a9d14e62d1c3498dfd071e06dc53d41b58da22a644fb86e30e7a1cfc128838d282216acc0b88c10ce619dc11393630ece547c53e876f0ce21d8453c9779027e0564afc923d036a244473041b59dd23b146fd8a731f363e5c773864d036a12843d785a72d8937f67cb867b1e6d37ee33d8ddf9e76164c75c4dd79d0a3a342c98e6c94f319c43398a791c0929f654c8fa113ee1b4437187610e7e547c128838d0d5e1f0c2d583352822) (ReplayFast.packedGroup 6 0x3e7a000c1550002195c78f400180223b24781964f1f36000424e8f992c3a1b12000c155000219547cc400180223b24781964f03f214f40088ec9005e3a9c0668f9b02aa18fc37184711dce259c00081bb1f4202e639e87af017100060088ec9005e3a9c1f788eb02622074000812c87df004476483ef2f323db2098c0410ce619dc47588f1101a207498e8131025a08b41a48007044e02d40fd8f4888e30044b0e8ec887df3e6c7cc849d02aa18fc0088ec90dc61ecc2ec961d1dce06ec7d0873d01731cb405c41f9802207e4764438f80925112105c0111d92060c0c08f811d0a145c9618f59086a3db20ddc6730cea16942d3969f1f2d05560aa8f1f10ba02140088ec92bc61934491415582aa082c0088ec90dc61ba4338867302ba0fbc0dd92f9283203b407780e1071e1b1c7ac8f991d4e14ec7cb8fa10e821cc428a88bf24da0b346ed43ef80223b240ae86e30ce219cc0dd92f9283203b407786c71eb23e643b88fa082ab05540de8f1e82ab082c31780111d92055477389670c6221941f78471165d259e0088ec9032e3c0c0178ea690cb19cc2388b4287df19cc33a848b1f2e0fbc0088ec902aa3b9c33885a708e63e6c58c81610bca1aac25a8fa087df2d4459984731635082e10580111d921d844328f1f07de1f0a105c85d00223b243b087c1041657b404249658c92021242ec0111d921b8c3f2885d1f4222fc3d7873d12473e6c465c4b12c3d217637180111d9219c433986c111963e6c3d98f6d2ce20954259874329b6534c42e48cb8ce619c425a8a9b09aa59c4a0c95b2917f19c43399608856303dc158486582ba553a42ecf8108663c7a37fc7611b5a1f0a2efc50111a111c600889231d910fbe6d68470805f0124017438b8ce619d41f7420b8dd254ec30f80230d5e141ca1092a683f3050cb0e8ee6817f175466285d8802300447b681f91eb21bfc0de80bf1d0a039c37486570cba3e7c282820a83f307e474280bf82f2061c05f8f1e83f300447b686730cee03a42ef81f91e920914113838b14ee21940ab88171f31177e78f8f0302f6145c7c0438b90ba00447b6810b06823cd418f88bf029600cc3398677048a089c1a48a7707164c744418b46871719cc1c585df1f424ad47cc485d808a010442e48bf80223db4085823d04723d641a08f34910b19dc33a803923d921960088f6d0192037406880d701b63d647538e851e3e07e40408f49057e030242ecea71e921fc612282bf0fe51dc63a087310401177e246849d09222acc7cd447188723db2057c2cf081500460578a7d1e0600440bc817d1d0a5bcc7cf424785824fda008c011015f3d640578cfe8417061c78194f91d0902feb598f9e815f4aec0738e85037a061c05740bb81ce4aea008c01114f902be32b8f9e802302ec00885171e05004633b867129663cd40578f49002220fc7c094bd04f2566c0418f02817705e474240af81763e6412387f3015e03740688f59057e3a9a05dc48d08e102be057891106ca3b9c0a0835f1f2222fc019931d1046259443240af848e1fcc152891106be3e441b28ee70ce219dc0578823102602fc7ac82bf1d4e06742cc80bb1d0a143c28a94b31f2e3cd44b3823b1f4102fe488835f1f2219c411b8f35068e0ccc20b8f80815f24441af8f9106ca3b9c12387f306921b8c375896529923d641688199046e08fc78f8f031e6a3e840709645007a3e5c96595011f35004601986e30dd6207c0088911048e0d941af8965069222fc3f98ee710ba3e447ac94c905a2050407a8199025e3c7c78185a501c25bf4b228f991f2e0374a8087fd1f3608fcb4b8fa0802300cc7a48045041602fc77381410fe221743fe80110ee23e62008c0111e9202fc77381410fe200cc022885d0ffa032407a85df054a032440f88ad096212942598f9b1f2e3e84b2c85a70d2602bc23d88851d4d00467a480bf1dce05043f88033008a21743fe80c904161dc40088f988ee3037406d8f590ee23c7a008c0bf10ba3b9c7a48847115a177c25884a509663e6c7cb8fa10b4e54e4349801108f1177e7a480bf1dce05043f88033008a207c42e87fd01ea1d9c3b786730ec2177c7cd95f9247a3e5ca809659069e3e4454c8f5901b22a8a2efcf49017e3b9c0a087f10066011440f885d0ffa059c46585a50cb2177a465c16701ea050449b812f069e3e4454c8f5901b24d9478f485d8ce619d42468471152e3e8424a95f71f2d1b1624687670ede19cc3b08f9b092657e442e44718ce219cc5ec40bf817e11c47ac40bf82b2082c7a4804500661b8c37586730cea0b5c11886c5059e04d401188cb15b201cc05f80e101ca121478f8f991f2e05246514ad98416056456c8f910dd61b8c16b86c5059e04d401188cb1e9208c40228033179a3c7c0a48b830ff92f360ac820b0dd61b8c16b86c5059e04d401196c09197032406e80c30a5e3e62362c6c5019203540678c571d091b167a482310d8a232a5c1c48d07163e8412a8cb891973d2402280330ce219cc46587fd091a2e0a465c159029206e478f46c59e92056410580330d8a3e841c588cb029a3e6c2dc813a8d8b019c038807305ae1b145e6933119fd2f66b388fac95b311c4432c4251eb111c612881590722082e7a4820b08e11fa606b87fc84170d847c88349108e19c433987e900ae05240a68f1f1f364f2cb2a8f970046)) (q (ReplayFast.packedGroup 6 0x11761f7808108ba122c40b884b0d8a197476b484b8cba3c9240bc001089e1ba432a850a8d8b18fc06a80cb0102014402a80010ce219cc32e8e991e263c8415887f1087e169c4fb84791b2e3874455845b11d61752245c45d07de035c0408001089e1ba42838f231dd63e8c7d485a70cae3ea40008fab09ca163c6c0445d87de032c06b86730cea0e2c24585371d590fbe1f78e8708ba020473980c90cba3a240688e6b2c8a39c2349c4a52bf111761f78e870ce619d4349838b08ba122a349c3ef1d0e576c0408e730ce619d497c84852bf2117629b8e8901a239aa1f7c3ef000210fc73780811ce6014422786931cd61b1474480dd1cf21fc473b884b102e18fc32b865b1d1e375c74684dd0b4e1172425ce6d1cde0004227876f0ec2058c0b283411cfa29dc6eb8e7506860c7cb0c48178102106473946c5810239cc32e81bc8d270fbc73780811ce6032406880cf1d1239e432e869303860ac47488e6d0ede1d8403b816302ca57e41a08e7d06863a34b618e748d27034474480cf1cf20204739865d0b4e563474643ef9cde020473983ef0b4e3a3432d80811ce6057420cc0c903810fbe000843f07de3a240408e7302ba0144064800108323a3c45293911d1910660ae965687df0204739815d0192205a040c0d3019a0204b068e6b2dfa39c2098d6a9126d020609880db01921a4c56c894301023e1c1f784191f251a4e33b81310ce252cc06680010ce60ac4af48eb11d3619ec362884b0d2624d446481f91d2d23267528eaf1d521d9c3b686711d2a17242d3819916611a4e06695e910963abc3628ea9000204c41588eb10cee19c4a598e9b0cf619cc74e86931cb20ac43d78eb090970334af486c51d52000409882b11d6219dc33894b31d3619ec01c80c90ce612c4b358e9510963a743498a8302e629dc750834d1a0521760e2805500a621344218903041259241be86b490970134206817314ed1b16293846c8a5714ac23646b18002113c6fe8693153911b633986752da90fbe16080c0856312cc49141f1909604aa098c0d908da2cbc06d95e91eb90046248931c80030004b8b80010ce219d4b50801081733a240bc8ecc8023000400886710cea37ac05c81310562232411d81f1045a08fc1f7849f9d0223046fd8eb887df1bac33886771e5a3104afa434581c6091a098c2b103e2000400886710cea37ac0af83690262583c11d8ef4856307c4158834502be0da478443458562000400886710cea3b3c23485030d623a32158c001002229e405c81a72bb200043388675068a00040088a79017229ac008800114f2127c0f888c90d8a2c6457e80b902a20de45a383ef05620174469885d1d965e64782485d94f22e0c0af969d10b92e0e2878ecd1d6a154428a87311d264f4c75e43ef87de00025a3c011000229e424f81f111921b1457e80b902a219c433a803300ba234c3588deb000229e4b4e8e8896332bf405c815106f2000453c86710cea578423480770a065834158805d11a6152c744817910b90ac6019803500620ac47364afd963224447744a6b81922b64b0680812d312326464813182623a42464c00100220fbe33886751bd507c600080110ce219d40f883ef119237ac74848c9800200440f883ef01722bf453c849f0ce219d423495a109b6140c7438e8d1d1239f402387b50c96036c535961d1cda00cc4644a6b9d0e011c74687670eda172473785a714a25b120f8c7670dd61dbc33886730cee08b4535823f048208ec11a8f531e5e3d040f888c1068258749694a6b845a19cc33b8f7b047a08cc11c8f611ea23cf41138d5d06810fbe1f78131817200040bc8ed302623c321f7c3ef01722bf4000801114f2127c35880b901a600c400086712b4229e433886752bc211a403b84db10ba23240238ee92c3a3b2a464c05d11a65a7242ececd06d23c1a358c17901710fbe05c8001002229e41f781790d611b1642e800087df02e4000801114f2578403b83692c6100460008a6b00210ebe12a9256856339d4b078e7c80230004338867500221ba4464401180020044af0807301720ac4785817d1d690ac635796c880231b141b486c50242004405c8335168d055602582b080232e0c0aa800107de1b8c3b786710cee1d841d787412966004419f43af8172055400083ef1e1a3c1c78583af0306080477f87311dee0046970802300212e0e3628120968f3c2c0c18efe8d8b1b14000415582aa00025a1c49d0a964cb42ea4b2f81b2034c73c4b19808e01147a54afd82a2053c7b94ad981b658b2559c113190920f67d796371f4d0ebe7848f0d0f6a3bea1a2c4db08d10c8678e8f0f0fe23c440e2808101be3adc3b3876d0dd61dbc3b08ed702120ddc1a785172a6a3c6c1a283af107a0c84a5e83c5188d2a8e3978a989537095496b4a998f62080254bc72d2b7d22fe45f808494fb057440b49678f5e0802491c6710ce61cec9d1491186ca2442432c0e70ee1217633895a08ee3196c9d346c580ee5782238c6e30ce219cc3608a9b0e850fbe338867509562bf2105c157294107e602580ff110902e60008a6b017106ee75b8f27030e39ca05cc00101725da4af040b980025c5c05c41558ce219d4b5040b9800257842578f291e4a3c8c37195d9017104c607c8011abc201dc08d400180223b2400080f91e050006781800100223b24a9d8f1f0416) (q (ReplayFast.packedGroup 6 0x108420190b888330c7413c8d5687df07544bb8a3d142e27444a183d114060f8419e8a630c160e46c379402867b00e401f833c83b311740ec81d4867b132c30d850a861728f401d803d216d049622e81d5024a07663ec8a86824b07544bb812513424dd43ee81d8824b25dc1f7841908b601ac034839103aa00f401f81250616248c4e881dd23d50c2e1f789eb08321df401d803d06160cf450183b926f2096c445861516190fbe1f7841992ee28f21f7c06b00da17cc0ea83ef131a117401d803f0832271452d81152512116c4ca937512e21b2c873441983aa1e2c22e87b9002e005436d89c9090210644fd46db842223ec46c88fd26961de422d86f70db619f44ab86a7022a541c4e6498d88ba2a1c4e88a630efa116c2bc82110c1223ec46c948287df0fbc1dc83d507a21f6453189a1140615e425d825b07c224922f9c5f30c2a26322f9c1d50c321f7c2f9498d88ba00ec01c803f12ee2a1c22d90e52052061408a809b247627441ea89a089cf00e401f89bb131a139c4e449bb807600fc4dd81ab88b606aa4ddc03b0072266c04d81151fa104963ee81249313010c9eb430b86163da23d2d43706224bdc11087a511c525de3ec81d492e329843598a5a873f0e7c285495b8cd24cea4aac3e528b1250e1f797329247248c4e8837b13d5248e1bf8387137523a6ad385ec91934734bfb90ae914b06b40fe4885807600e401e8fd104fa42f240bc45b01364032358d3ab23bd0e7e263857083ab0e7c0ea87851542290435e845d242e2a2450c8cb70f82186453241d58d620ee40ea839f140a2a844eb83870fc6117454f8a8918e25cbc21288e88d630e7c0ea86b107de28144eb83bb13ae2a845208069007601ac1c98387303a433a1f8c3872eb10e7e0ea83f1073d1e3e3f2854687e3005c00a816c873f07541cf89f107e228cc3f28a3c87e351c44ef8303147a1e3c034801700da18a409c85e3145a25dc1f881290c4a28c42bd91011bf21eccbc5439fa8e2221440b8a0313d602143148a53130a11743128a8714c61df41cf4817910a51c4034803b007e01b408986290bc6229434b89e10b9e205c31289e3267e45cc84b89dd0b2e18748bf48a580d2005c09c89db13ea25c42e7812922012216034806d0c7e179c3f2863f00d2019c01d803f038226140d89133109744e42c99086902f205c34b883d88ba27ea40bc45d13cd1b161848f7883ab0754a1881d50d8a101c1378816871f0f4c1c748178e4201a4033806b00da4c8c95082d500ce005c00a895b0c62030a362c721292507560ea96d107a21a4e5508a4100d201ac4eb8393303a0e1c0348067007626240dc81ad2141075652089ed15421a4c0ea46b193da2904550869714091a4e55089ed1ed204141858a04891719a410e8851277111b691b83c1176d11763c19846883305bca1b43ef8f0a0c245fa438f84ca588a1c5c04d00921bb437282d4868310f49a88904864300c4020895485d74b9ca358222848f0fb41ef8c0681ab52e43c2967680a30a2c97d400d80a2003432e80d4801b014400682470002113c37485050d5e4422123c0510cae03560de805181023bcc00680810002113c33886730cee03547918247110a0144026804f1d32033c78994b3056235b44fb8a82848f020406a8f23001a03e41758e99019e091c78942eb81020354b7e8f22848f5bcc7938eb70a2e062478d40d5801a020402980c90ce219dc06880dd1d323c4c028802f2966091c1904051807219dc33a838e801b0fbc06a845d083211b4295838b001a3d6c76e80d51ebe169c0408f130192586c06a80cb1d3e0324000844f13de026477b965d0a1e4f22006c46d083214ac1c5845d07de032c04080c90002113c338867305620bac0068349081a4a9476b8e991e4a3ca478889f71e420d3c2d38f1d1c3a0b0453993f72c1e34a2006c2eb08ba0fbc0658081019200343f892a51d310036175846d05621064295838b08ba0204028805500a603240008341254a3c9478889f71e4210fc2d384792d5622cc006965086830bac22e808101924a9476b42eb88da0ac420c852b0716117404080c914ee1034175834109163c5a1a0ca77081a0ac4295838b068257cc33886731a0e343467786b11079122e3398f251e5227dc3da8d0c868329f41a042eb94ee1034175848b25c914ae3b3876d0d261722245ca77081a0ac403b815d2bf20d041c5852b0d8a00043b786710ec23bb47778eb31db23b7c2458daa8d8b1b1440b884b1ea20d347bd484b8ce2379424581291649205e00086711bbe164c6628ed32b5a19ec70f46c59ee60d347a7452b800219c433988171bbe1b147d2852b1f5d205e3b78761068619c43398ce119c6313435895ce8d8b00042c98cc52b5a33ba236c41908ba0fbc06a80cb01ae020406480010ede1d847918eeb1d5a3d747d487f11e9a4a947b78a77069a07040ae8ecd06820d0c2c98f39063e313220cc46d07de035c04084191e4514ae33d8d028833117420c446d819211749d3846c8833059420c448b8002113c33d8a9d2b860d3476c446d89620fbc06a80cb01020324000844f0ce219cc74c8f13009214ac15887f11e2227dc2368173007a35b4540446d9e523b5c3398f1714ee0d343d88d0c88bb0fbc22e865901ae020432d8f2288bb0fbc06b80810ece1db43b0845d0b92189c2368e451e45) (ReplayFast.packedGroup 6 0x1f944e3897d14460e1c059905087e3046409289b71406021451489851c0e298a139c06900ce046410c80c70e3219cc3d0838f024a006c03685e50c6a120c19e86a50ad61d0cabe82890dde17dc1f887bd0f1e26dc12f811908ba2a1c0428a29130a285c38780b3124d031e1c7821908ba049400c806b00da088c063879d2f821b2c2059356818f0e3c03583b90432046422e806d0d8e031c389873f05ae1ee4139883d140626f44ed86cf0d564dfa139c27313ca1f944f547b9823204944d887e5136d09ce1398a930fca29ba139c25f04e5031e1c782190f72280406389e90d2e28ea3dcc1190d471f8c349c79501090e3e0358069072608640928019071e1e84a498311080a1c64abd438f823201a403381c3024a0f4c9ac806b0726117401c803d007e01b434986c712461a8c3dc919523123fd48d4827d0cf60e3a3dcc06b00d20e4c09283d326b2248c21d803b0072430c0bc900a8d4746cc21d92048d2701ac092801904460f4c9ac80690726086422e8067003601b433987190f3a4c8caca86a307461a9c36587430dde53ac4a281251246391c4d58a3513824dc44c844e78e862514377441992fa1f9c4c042db835a00ec01c9383210e3f6c16d913687d70f6403480670232070400a8125018200ec01e81ad07d626bc482904b0ade449c894908711260aa49ae43eb86020f6401d803d224e0e64843831f111a44b43fb83590aea17b2182c77f28cd0bd63c6911885b7137c20c421987d6046453d87e515410756101869a823311741f5806900ce00ec00b801b00d601b408c8a8b150e189410c87b90c52284451a8a4b0b12178c2e781d501360e3c47389c9072604541c390d483ab117451a83eb00d601a4033806d151600ec01c803f1bae3f3c08a89c90f0a16acaaf81d48433046422e8a8708ba1f8c542411987d60494033803b00d604644dc89b70c4a26bc10c82db1352187490b83051356269417a898b0c16045444290ca85b7049410c89b507d626e431289af2eea26aa10cc12507d626e431289af0eee1ee44d48947135504661f582191542189453181190f72285c51e877d128d046610c83eb15421894531863f08ba00ec01f806b00da046436586f1147a1df430582db11ce274408a8305142e116c25d895721ce236c396983e860b04940338039007a01ac30e83050db50b6e10c83eb15421894531863f023228f4305806b00da1174365812500ce00f401f82f513420b6c2738a170c3a25c4906867b23c9139e01c803f102d08661f5812500d2019c01d806b00da086417c93590f72239c1c984e71432281c4df84190c520e1c2f18ced1419139e092821926b2239c357806700d60be41f58039007a139c4678693148227c438983d32f764b32349c8e70eee251c1f58692919f0fac467845b0d26233c034803b007e01b44ca44e78dee049410c935911ce1ddc3348069007600fc03683dd077e139c467845b128626563128629138a178c52281150b9e438a4a1c3eb13ae6074c3f48cf87d629043128a3089cf097c1f59711131e2904387862b143508663bb866908ba0fac01c803d00d601b44a182df05b208644ca87b927161f043e2899b0f0a0ee436387110e86139c5208991140e286c3129307053a1bdc3878a31119e095c4c7c7bb2e85139e4a182df05b208643bb89950f821e143e287b908ba267c1e9898f0c2a139a4cfc77712860b7c16c899500da1174035899b0d8e1c443a1806904321f043c283930f72233c4d1899e919f0fac0348a0507e218a446749a387d6005c00a803f303a106431281752739267e3bb8437007600fc86986b908b626fa4cac03d133e239c98389cf140228ec1c38b7c843300f430e8619132a000410c8a3b142a29844cf97f1260e280210cc6190c3a19a422e83eb002a006c035806d271613644cd86a70d8e08643888a19148228ac53286ef0dee498c38784b90f76095cbe1499b87d61cfc9aa87131345265630e845d00d601b44dd82190d8e26544c6c7130e7d086622e81250032006c036862b0e321e74314865509061d0c10c4943931a18744a1899b13761c4c32a874293770fac50c845b1481266e3f189959476116c50a4943931a186400b8015007e26544a183d102ea45324cac03f00d2019c035839323fe10e40dc919a931b1174034803b007200fc035898d0f721f043c28393132a40348638187241926564ca8387137e116c4e04995807600e4861900b2406139420c498d87d6006c035806d0d961f8c54f89710d562a3495f89778c5618a42414971807600e480990cd030e484a4a3c609128d122e37c848a87d725dc22e87d90fba1f7c092803b007e26dc1008085150e0fac1e487b9142e28f422d8615251204544d090e521b20f4c30c8971140525de3ec87df024a26dc4e8808507d61e142d5947325361f0450183b9142e28f430c897184be5c4453147b98c3a4e5220cc419140d1e2e270920a87e301ac0348393007600fc50189bd07e227c23a3cd611a9d1b6e17c829c8be70454648448185fe256a20cc115137d0e3e22e899a83b31bec3a341d5946a279c34b89fa824b075401c803d024a07644bb8a3d142e268419e826505420e3c53183b907aa280c2bc89d10c160f841f7c30111d1076609281d912ee01ac03483ef063a0e4c0ee803b007a28f41e3830b0832280c08a90b51246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5543ec8a9482ab2a440aa8a5d0c4a29b40c98a130c261d2c51b8037006633140bb474b82aa29743128a6d0c2622f41dc803100661d2a0c9c19314fe1e0c0aa930114b9064e45e83b902aa29743128a6d006200cc3bb862f146e29343088c6111be20c40c948bd82aa29743128a6d252a627c509863114fe28943178a37117a29320aac1550c1628da3a6c035006e1dfc340415582aa1d341e5899c8e9b055447383c913951d2e0db94b482ab055451b874b0d9e1e042d589ca8e971d343a580310066064caf8882682ab00c401981931056236451b85793019003e0078154862b003c18a4957801e60ca1d9c00f0765251e00793309287003cb744173801e05ca493c00f2521248e0078fb08b03003c2c04511801e1442467c00f2665133e00784ce8d33003c34c48af801e4b2a03dc00f00f51e2e457878b241e137c906478b89ca1e2a457d011201e13748064893981a0b645cc48858e2660da26cc09109b121de3b687690ec604f241ec7210e32089218bd471062d205eb1d87c29027003c258930e8257051409541ed80f213fcb3281ed08d5201e0a385a70a2a2d0a008c047002113be1fa84ee8f730fd46e147a58dee607a13dc6d504f5180e30188768b471be42d1421b8c22086a35ec53d152d0f9e3ec86bc84bb0f9c12e42dd8dca0b72262c67709891e3e3be89568ad70efcbfd43258f020c921e0c3c10ad51d1e20187a48b33032c2cc47298f0a557a19fc785067d1b163c294fe8d431ef45e54685811e4b1a302c60d2f9d171e3dd8e268b470eecb92432586020c922cdc781294515ae3bf8b168a8f0efcc1344e78dea55da22cc60b08b1120e3bd947688eb1eec3944003828e000a236c7852aa911761ed8e2c8833003c25a825326650fc63c2868487d70a54b7b401181b6004210dc78125d505ae007816b0dca134410d4119870e04621d8c19b033a442a1c7c75f0ec617221bed00323ae137c8e642bb857616321aec5390a661bba1a1c78506850cf62dc942886170c2c66280850b9a2cca185cb23163e1744594413b82b2040c1ae81350276171c08040c5a55e14e4b6c408b8a4a0314061857101161c5c37740b7801e201a005c813115e02dc0058474860b03d4b2c42f58062035c3ff42e58062032c3f742db810617e40b742a180e601c4364429f86da51bc1b840d582c20352140c4091a3d09ce702830104b60f04139923705ca242a139c3c104b638140ee86f90d4e06a4612827310e6215c140972505ae386c7064273afb2383a10cc77f0782096c2368e7b083a29c20e5c2ff06fa0c120e0c147025905de2d1874b0b3505d6151829f039607ca092d3030ade4a1208cd1ad20c214548d540c79c5a20dc685406d86e224d41b9406b801e012c9a2406986965322033d245204e137c920403f8dce0a8201ed05f055a463a01dd03b217e0ab486240399faa065c7da401b8dda141a00bc19b033a441200ac7a1080a4d32007c00f04320464092806900ce00e401e803f00d601b400b82f926b251cc38986af2f761f0c1c992cd0eea179c00a801b0fca26dc5018a3d077600ecbc186b88077003c092806700d6005c17c801b023200543f293590d5e08643898039007a5eec9668a0307760c2c034803b08720c7c0e090a28037003c08c801528e61f944e840198fce266200bc017001e0464034806700d651cc1c981c1079647ea00bc00f007200f41518119132e1f944d040158a8e29d2007c00f024a006400a80c707a20f5413b93590f0a086422e806700d601b426a86cb0e26139c3e0400f8432031c09283d526b2263400c806b0036089408c83d1002e0054007817502ed070e0bc8fde82ef00540928067018201a40e18419035a0494894904b22561e5415489b08037049400c806b26465f04111835f0d89003e10c811900d2006c03685e7001e18c438c879d0d4218bc241400f803201ac0928225067a04640348067018e070c1ea935907a2086401d8017002a00f4036816d0c6215ac3178745026e10640d690f3231a44f49c19127210e44dc0a09139109619ec00740c78432046422e806900ce005c00a806b00da0e3c13986c702ee031c19e86310ad607040b683d70762353c16d841882ef046430240c785ea1efc300806d08ba01ac13986c7003204941128219018e1e841c783b9023200e400b8015007e05dc1f883d70d5e0ec43ea83eb30da1cf439f87470db70a24ac743eb823210641f589d10fca271a1f8c2f50232187a1d8c12500ce00e401e806b0dce1c4c36d42f5803201ac0928273044a031c1c783b105ea0864319806b00d20e4c00b801502ee0fc43c787b885eb08643d0806b00d20e4c00b82f4876300640358125044a08643d080690726005c31782f5826e0dcc3b287c084e708641c7806b00d20e4c08c812504e618cc40b427384320e3c1dc845d003601b417a863104e6120ca0342f58232181410c932307b218d441e83b105e920f610c845d007200fc036986d098e501c29385068c0b27e43f28a028763046422e860514ea29a44e38a5912fa29243bb83010f1a0ec2302c7e513a2294c5318a17060215ec30288e885eb046422e8125136626c44db89a5134e26b44d789a90cd21ddc18082f484e708641c7806b00d20e4c08c812504e6205e31783f1102e1f944d84817802e00540bb878f80ce046400a81250182) (ReplayFast.packedGroup 6 0x1b42004c34d001129f615e82f894eb01e453a4a7b80e601bc2f14a79896a1b2453ac0750bc526ae4d5910294e7542461485e2907b072441e49db9282426249fc93f13b6618484341c38386422a538cfe102f24232537cd291ce634447384a6d83023f8a535c17f1fdd29a67ec8179210929967ff818723ad298e7e6818121d51cc63988fc894c305e40be902a94834684520909e94bb0a2c3774a5b8a0a029252cc1ad0d59294e5298a5902f6060c8784a59a47e05f486e4a53a37a42c40c491de949b29645268a531f7e062c8574a5994b205fc0bd81831fa12966812817d03023f1a529c1892622400a526cff72622428a525c17d21352916522913c851b0a343774a4986f63372522c94121e228ae0be81811fa528a60bc817d1f751cc6515957f14521cc420e8a41830e3fca51ec1872009097612e8ae307c22bba51dc4cf0a7509b6390826c946f1014a4247078e0e47c22a4c727195a1acc655435b8a920212168c35b0ee61bac16845458e4e04cc2a28c68946b108c21a92249463543cb75495185825b6453b840a87570eac3b947f3a0d61fcc88846ad92a22d343568b4a8fe706748e342d185a21fca4e7c9cf1461254635989508e63468439891de946741540cb90fa849f1b24360824f0d1d28c6898904b033a43ca515ca2b215528b611c824123cd28ae84f8731216128a68ca87312365288e0218a22944b0134122807a944701048214a1ba20206648b649cd939a53ba50cc49708c1285e7ff872d2009273e4e7819b033241021f9c3f317ed285696496ed0815284e809872d201d03360668a1514250ec61d89066942b035c0688fb694273ffc0659066819b034c06d80cd1f710ec61d891c0942342ac39690b0941b467439691a2940f433439690c8940b092c1288342814f12ac0534a038fce0212440c881120115ce25c9392814f03ac053439f873e15ca4bec78512fa4acc3644431886247ea4d3c145134d27d60a489f4940340d4843819720f926763938c09133a303a4fdc04f094601ea4fcd059032e43fa4fbc0f5025d27d60a68141221927c60a18151210527be4f79079033241224f7c19703364482053d679014d27b633b876f28960d0a4f5c2a7055640e24f4c733205d279e39990ec93cb056c2f249e38dd2141a4f0c9e113c608fc11891f693c727848f98235240927861198241047a47d24efc1c925c521de2e0887692af0904c10447b8b4e5964a93847a87ff0c444ab43fd87fe2b941fe8ac087ff10041ff8bf0927f276c0bf893e8a9308042a485451af927763d185c893b74e1c84749d7835a274621b912c939f43e4898819720a500261548008939b0a9420549cba60615bca09926093930b845ad49c78f02520a4e2c3d3042d02de0b180ef016d1ea63c287a893831c74c2749bf828e169c2ec49bd8dd21b8c29d49bb81c2593429b95929373140ca7c49b781d612acb4649b5a09e44ac0cb90f48ebb15043ae49b3920a49aca2a49b18f264a2a49dc4731276238498649afa12244c40bc8fe4900b5b7440249ad822a077485e431b804a0c6a4d5d13b032e41724d4d1c909ca3ffa4d3c14b029e41fa4d2d1790c9e44e2395c72b235e19248d6472b8c9e193491946a1809601341b6431b80460c6a276c09b0dea096c25d821111fa240410f8857261213b4bd3872b0d41268e026824900f526860d78ef92faa24020c7c3c32e1a063a4cfc57b0af22e9a3bec77d0f0232c24cecc370a82305a4cdc45b11fa23ec10f88d92fce06143c7499993321ccc397917c9333453c39691548df70f1437d4273991a2ecc1398d3c932f265c5f084011599265e1fe83ff15751a5634a8c0687e70fcc5654995ac96088a48ac10f2559239604d8b6a906b20d4326864f248520d68e1864923811bee12d86fb131d1c1e870831f244916be62e82ff19810b1e16385250ddd0d4e08a83c0836306c45eb87d917a906c64cb8bb917aa06c45e08625133106c64ca8b7f0f361f242bd81b1179218ac1a98ab517462f4409484bf0e0e11ccbcd89150b5e1a9c5ea8d7911ca2f4c46293ef1c4106c655a899516fe0f940d88834932f18a45e487e517a926565ea8995171a4e244cb499597aa51c45af87e5179218943148bad178226545dc45198af614624ccc7e51791265e3f18bd286a72f5c55a879d0c564c8c5d1862907b212fc5dc857b132e2dfc094835316be02cc6cf49978c522ee42bd862b17464c8ca38840516be14645c643538f3604a42bd88c317aa2e341bf830306a637e443d439b84be0fdc1cd4995932a18ac5d149958aee146455a48358252067c41a931f285a2eb22d0c60b07da0ad42d0882693230f9417f87bb0af604a449d887b293d0866180821893171aa491b4985830a3fd23a3c09b022a18547e840898e3a09bc2018221286e1d1c47f808905a9260603b940e92fb093c12a834290b7535c65787811c0507be19981ee8eb759bcb5e474f81c259122a8c73301ba15422cfc25b1bb2222c1cd416b84de50dc201838b02d50abe12c84bb26de1bec42d874e83e30abc08a980a801308c42cf8811016a001c00481f083271f640c9448987ee12220c7c963111a0e643ad818e92e31d6c1cc418f91d20e6c3aa818e921f5fa49c248dfa4fa5a22226c4c9089922f605480ab004652223a5c08302d9064e3ee820082ef1bec48741559522)) (q (ReplayFast.packedGroup 6 0x1a560398e8a87e70fcc34a4bad975a174c2e68c2a975b308c2e88c1a974f3264add479186020eeca63464795e62bec22d8af08c8b40246f685d10b9a383a20bc4170f2110a603b9200882f1914323864323a910562148417082a4652214d21508524662145c55523265ebc373828b0e852e8e5ac8b0315de1a5c5954b2f965e241258cc7150aaa2c6498c4105840235c40828d1294d329a48874b8d8522540cadd4a29945241a25c1cd5f020a34025bfd5030e852df66d7809b179d0aae3ec8e54854f2df415382ab20992df682982a9228127ae4f590c1055240f2598c711166227f2238c6e308e21cf2045c0e501152d9e389874296bf06748814b4ba1ee41440cb912c968f2d1c0cc819720ed2d1e88f819b208d2cc625a84b10e892cbe44488712fb12c8e1bf838718952c66b6d853a95b326d421b843b22592ad63728742953f1c5c2084a938e2e2fb2548c3dd1ee92a261818301189d12269358488950f0094628498f84be263a161c2c308212a0ebbb977a8d4b0b0c15e86a495030ae416186ee94fb12440984a79810a044c6c249e188762a2221fc43f091e11e23f0d13520ae065c87e47db8fc21f6c3e64347847609044f0834723c129ce2bf927894cb119c1cf422b810a044c59141d98c2a0762114c229045525060d3894094c7091453e4a618f7660f24dfc493137d0b9602082e494b308bca784a53879252ba51bc1412a811b4637186d093ef05044fb4a2d8f4228da4f8c23d1459274e0a489f0907b19cc4e9460f845e5c0a0f7c24d03dd090e121883c86830eec1a040178c1e005c822819920bd291620083f90d2928f66e58170946b20dca01424787d2091a503d66f140d28ae1ea9660942f02143ec868a91bf41a4857910f2006237c49b46138c0e184c3088d8294233f5c0c3907e941b3edc0c39036933b0b7c4ce4a07961a4a9a4f4ca9113ce061c4f449a994c2281a1bed4e72c4e5a04b30833f898e3292186c18906f9089e80d84e109ca489a0c4c2271351060e0c490990306421a0c4c30d031205ec89d430d861a428c0c190da861b06248b3422baaae08ac186833e9247248c7944a079f96060487449db93b625047ed8187210d27be4f78a65215527be531817902fa40b20e6c025039a4aaa3f9d5d701811cc68ef91cf09ca4012219d47105e510c621884328cc31984a8645e5804e119a286ca8723be28f485842c7858e023201cc179007110ce56c91fa8763165c85842dda12a2a0c89b42b3a6d20aca047c08f2c9e0b72113c4e109ba3fea047c2dd011e020c11384b5076217e432996170c6a4a1ca7c93c5254e11c438f8f6287631c9c1138a7527fa51f2113ca9f0032196432d862505ba023c3938171044e145c4a98a72844f2834548817d13cd059e9668170811f0b7404781670bba1894315817127c20e944a9416785ba023c00c86250c5605c4b8f87f2811f0ec416e87270032189432c86530a265454286844f0002059c53c94e9011d059e00c862b05ba18942899683257e19641d886530a1a12b4a8a8171292654bcb8f8a070e4e29d42f1822702ce17941d284070865179639382d514e61794398408f8f3a023cbad43b187620b749e380188bcb27a40bc89e687630064329865b05ba0ec41d28a4c886729cc21943b180320b74312971f0ca6196c31587270bca59b499187f327fa1b0450883b114b227ba508c7270d821ab45088a8123bd28465158a11030e285a3f9d32327924f4c9f0807128e21c8413795c087571f441d54433886628321d8c7f30e5a0ec2341c5f9281910ce21991fa85bb177416e865302c20bee9108120831306240c1912e84db4c8ca38826c85bb1a0c2ee86530cb2196c3158a93146a1f443e98a7b14ea1c9c5458ab50e5a29cc53e82fb0572027c14b8a4514a6296c16e8a78946b1774315868329ce194c32c865b152629d453d8a352caa056ca14967b0f4212b458c4a358e4e4c8c53c8a75139e4a6c90b93fd0ebe4bd435687d50e4229ccbb78a3514192916b8b978c8d072a4c2ee86590ca6196c53a8682899314349fe85090992119a341c50d0e4e2914a3e868325352c66bbd87d4962f132ca0d4b0d85221bba0e1c1c3225525064a089db03023ef257ec3c907962d9a4fcc9f9226d2b9611991f895b310cc2169194952717743298a930f892b2e3e986ee95830b049574ab5aede1ccc5454a9594d644ea549ca9502c22a4c53a8a7b0e4e048447382fa95433fc40c09182952700643298a9294271f8c58849e994261cbc4f44a95952a2a7e3298018952b1c9c2f285dd0cb62a4c53a8a9d27fa51f4522ca8b0e5a2912549d3fd0e4e179453a947d1331281e32d94148bcb12c432c89810bc9279e503872f13cd2a465498a90946728cc8994a8d936a2a544fc8a8c95172a2c89b4a9d852e5df220fc41f228d2a4e3998a92952f1c84c274a8b951645ea54ac73313692a4e39692129523483c3979250951b1ccc89b49db93b644ea545c17d21291af6adf86bd0e5e3d72544c427087247f2506d1d91419060e0be8183211d1a26887819d20d100260a280088627102c13b83130d1129b6266809294d729ac53691668317062c7ed4a6b830629aa543ca2b150343c40bc903294832904540818102fa3f0a542d09b02f23fc2541c1791fd528a6514903e950340440bc90ca94ff10748cb46d18dd6) (q (ReplayFast.packedGroup 6 0x391638987150c7138fe0b880850f6638c6717917e93c7586c946811f024252e4015802300ee03044f198070f061efc233839f0991278e4f1852b18220c2c7844e2f9fda060489c44c3882e26642614e2da59e1212713c2011b52460432487b322b538969d793190149388e0749785162e297270fc527252e16fa356c6ad04021f645ab4dfd8c1637f270ec1932ea138663d78a849c2b46441549064839b07341124e1185e610c2705c4370509381e30e97b09bfb1e4c9e04d13993a37cc6898bc4820b08043ec8104971b2e0c5c64dfb9bda340a6fcc7951b5137b63ca8c349b3f367c8ab4deb874a0f5a3d3d32726d62ad441e87a6971b0aac3f287df036e34546b983db234d2e0e61a87df2ea912963f287df036e5d546228bdf05b24652155cb8301090a8e3ca82aa83d70a8c07584a503d62e32151c7450e8612a40f5c711090905d694a817503d60a8a2ecc7b30bb1379613492fa9bbf13fcb474ddb9fd2424c0bc91349adf35bc89c4dd997a20482542ca852279375e3b187690eda601a327c64f0c9a45e2572c24115c9372e3578dc381d20144bc24bdb8d3e2f6a2c0c0610b0136be090811f00de5a9267ec18102fa3eca3adc0eb0eb50026004915e986b30d4042442b99fa5e042154daba25a05fc7f04d9fa11a05ec896442b885646924faca6729c91e9e3d3829e93a7274c4fa4d85a30a463c11791869ac31ba45eb4133879204ca591c5411645355e6b09128989b0e1c6d14b23a49e43ac2c99248952b43c4929859324990026881905d22a600248a2487f90fe31346454a6ba2be3f840c3908c83172a54535818b225d29266ab8b2314912f560198035213927d64fa8bd5028e41fa6bcc7b5304935be84b81791fd9358684481791fb935766ae91629083127424b91ca800b152cbb588cd008a010c002884122264204aa5911495fb12742a5932d15f9357e8b69143069e44024c2d6391e3510ae4c290a0839b07240e64415885610526aed13702f64252607cc0f22d1307e0428113183d2ace5598084900712744014afd893a17622a2c3bf15f904ce2a28132989b0dfc62645458c7e1514a2f4cb3996608026abcb2318fd014607480512a7d353e5388421135d35364d784250385339e21b8a7090ff0dec1c38ce68f331e6443f4d418af6334243fc70910fd24264848d168b9b173404d95128d43018c03083930d41315e3c998908c23181c3088df29213363c62b8c0a8b0f379c08f858724f11ede3c6886312121eda2a6c4910a99263e381898e99d333a45e34d298fb2363268fc7d91761344e71b92891b4534464ae8e0c9a1f064c686d3671c85342605480ab11a22a748118027004a01cc03887450e225d343634d07a256454c0c08fde9a0b457c89681811fc1340e896915f02fa4232142c28521ae46c40bc901e850b0a140be81811f89107e20f912c8f8f1f1c3b293e89a0344ac0bf8fde8ab729042128cec85ef156c38a938b05ee1cf267fc7e30f9933f680a9713234933be6f38a4c99db276c1d28fc899d3026c6d24cc39986313c1bf8c9c90ff080c1f182ff06f621fa240c79b09012016239880499870e1c6614cd199a2342a4a5c25b2f4e2144981856f1295338e3f18dba99c31f8c5ee4cd1b0aa4dba37dc4bb0df60f141ce44ed8c1613b2661cc9d06f633da660c7dd1c85316e62d88e7170d32e63c19295291e1a3a656c7d91aa532ae3f18d7299471f645e24c998fb2368a3c9c901261220c447d8871078607c23c8c79307c21e44a304c858fb237ca0c7c3e1031d31c6ae3946092bb1f8c70744ed878a13b23c8c79112b931a6305890e98831f6464e48598fb2308a3acccfd10b208523a4cc8311ce2ea21cec7490739031e1ed80c68ea3360434b8ccc87ef0f6c620439d8eae1d443ac839d0be10e6e1fb839a98c31f646cd45a98ade0f74c1185a898af0f0c244469b8f36080c1f192f10d35314621d81b286ef5d9c1bb46b38d6648da3c8c5770f210e763de839c989715ec6854c4785e210dc0e14a7194e244b2620c57b018d2e3614b8a07171a2ad261cc0ab254e2ee4a9f978d010e141261bc9a923a130ae14f822525ea0c241bb4c1784de33425c1c7d917052cc65988742981f426c0bd913c855702143f182aa8f231e043c84c09ac263c6a49cc71705ce1d0a244c3f7091224e25fbc3d3296d07c618081f112092fd688e8e2f26dd0e6e1cd946097e3187c4ed8a9d03052fbe0e193ad13a10e6e935839a97c3457c5ecc437276527c6265850a8013033c00440bda5ce02f22ffcbd70bfd0d1e4f8834723de08dc9024bd78dca132cbc24a31946215a25eac9d313ea42b25e9d38d15020bc209ec785171604f21a3c23f068d278e000844f13c5174e1c3837b15d917362e685d2946328c4c4a950a97a301dc0378570885f10bc89b45d39b02174c6cd4b5fa2de2d7c82e4a1b943644e22e8c64d0ba12f3e2558d0495132a2489c441f979e108c20f4bcfa29610d48ac4bcd8a4a1ce4b6d4bcb84e229b212ec24704b92f2618496a68a7314e4b6d4b479c9a5d5c8e18435241129fe54084108ba3192489b45cd8ba217346c64415882a46d453f91a4885f45ac0cc90fe885710bc8a4842b228d10be217983482570d2c0954a89a2da066c82d45af951216ba344cb470d1247125e0c07529412ee607588d125f6540a5dbc0eb29f1) (ReplayFast.packedGroup 6 0x5792060c6af03e61efc127825d054e030cc038121023e187c0158023018218e43cf8634818301bc03b86af098e551406082a30e3e18cc3ce84870a75030e153825d03e6093ca5c928d0f7e1abc0f581bd1cca17dcc038121023e572c3b5807700ea01bc01580290046118c18a80c305461f3c3e8879d0f421e7cc27938d139e0bac34e86c113320c2c72943158c620a8a153c25d03e6093c94687bf0d5e07ac0de8dd9054e14b42978523309e4e3418a855713c60a8c3e889cf083f1e54115431583d626049ef82a30fa21e841c687950629099e011811e84bb093c0f987bf0d5e099c12e861b300e39143a18289271a464c58b879f0c71097613381f30d5e09743898b67271a17dc30f439f93f206b418dcb4b12ca44e212ec26703e6093ca5c928d0f7e1abc0f581bd300e048408f95cb0c3e1da403a806f004617dcb0384112ab203044e7836d0456097441a4267849e07cc3df86af04ce186c2aa98071c9a1f4431c4267849e07cc13381210c3e18c42144315837a30d420f426783e6093ca5c928d0f7e1abc1dc81eb037a601c090811f2b96187c3b4878900ee01d421485f72dce18b465284112ab2273c1b6830b1abe1222127c1f30d5e07ac133824f052e0a6414882a7062a140ca9f984b05461c64360831a862b1abc0f98267049e0a9c14c82970f7e07ac30f85f7161a0a8c38c831506372664285431585421b04052868f004e5eca153c501054d0a363ca8b44849f099c0f986af03d606f4151826b049e0b7430f850b0e661cb40e18a850526094c14686e5162e13dc3cf984b0faa1b2c360950909521a92146c2530a0e4e3438c9264849f09ac15187bf0c3e13f427982ed1ade093c54287af0d25093e35784b3049e1c64146984b2de21a5495c42ed8bba18cc42942c38e5e259a135c2a30c3618bc31885dd0ad235bc16e8c370fc60d6a133c6af04ce0a5c148826b1c8a1d6c3a1426b84ce0df4148829703e61efc35781eb0bee17d430d93152c0e2c3441e8713082218ec13587450586092620881bd142e20d401e825d0492131411242c3852e1abc68d94392cea24bc96c80a50f4e0c6a135c41103d6585c16195bb004a01e4112803d837a285c01e83e70fbe3112133c1f30f7e1abc1dc81eb037a0e7c722861f04ce0b743a1873d05ae0a249c682ed05ce16348c98a6d162e13dc726840b062a35bc32480850456044c6f78c1f1a6a13bc6e04267873e07cc30f8e45037a07ac3df86af0aaa13cc2b08e4d0c7218d404596070dde4e34135840b131a099c5f7967f0b020d6218ad70b0b6216d4030844d06290e7e0de81eb03e61abc2fb861b2c0e130c16e839f05124e341769315107a1c4c31d8a1714fe19244d78d6f04ba346c49785b7053d0e7e5b3839e89871abcb0386db03d606f40e1839f131a18c461395fb19cd0e7e0de84111a990b0e2ee96750c5a34720f9c6af03d606f43e093fd0ec607cc161928d2972048408f95cb00ee01bcbe8802b08ce14241cf8e510522130ca8c852d1bb10e7e682839f082e38fa161c1f327fa1abc0f581bd13b60a5c148976f05861d6c54587330a1737e410042c3837a5dbc15187190e3e1b0421b8d031a3657ecaf58571098507ce3e0876327fa07ac0de82c313b64a34a5c8121023e572c03b807500de00ac0148d0508ce07cc2848e3f082e142c9de98130e7606dc3f2861113561ac45a6450b8d5e06f40f589db2972572c6828e3f1c8a142c9c6861317b114260378e1524f24ef42688429082e08ac53c89ab146613744fc42c38d5e0a5c14882c31c8a2c343a1966f16fe148c5d342c391ee38520f5c1eb07ae0b0a0f5cde703d60b0e9e287c483d707ac35781710bfa2a1c9e281bd27fa0b0c3a5829705320df458680ff0a1218bc31887d30e421c642ee899d082e08ac5df8c1f0e0e1a2400b976713d52676a8d95eb0f2a1c1e3608085177e2acc0898da91bfe1c1a284c1eb05450b0e0f581710bfa0a8c54b93c502e207ac0de82a30c5e177431886af0bfa5edc1618a41271a28c43e98417177e3f22161c1bd058627bc2848417133a36a41ad42c3837a29945e8950f07260a120f5c1710bfa1abcb038a87278a5edc0de87c10ebe0b0c3a58083052e0a4458680ff1c4a20f438981eb0c7610441c78d1b287230ac5c642c3a78a1f043af81710bfa1abcb038a87037a27c4144938d05da563c41e87130586285c7e4841704ba59b461549f1837a4f149fe81710bfa1abcb0397b7148239bc318898d16ce27c40de8a41085259fc7054e6f837a39b620884251f9139ae73587b3243939ae3d887af243139a62e8817e9ccb186c2c34e63927e17e452644018bba35bc200830a9cbb35bc4b282dc9c2b49d43e042a781d639742969784807b3854153803d0c9a454270ac2a7241219348cc49eb93d605f470a4e5d8a0215a261bc201295236a25d6c5012b750bae1759597044910063228401175925963d9896497af1d0c59bc74515c71c443634a65a7fa2a8c28684b30d2a29924d4cc37135242a40c38ffc93e32cdc4f848f7956a03ac5eb45ff91ee17fa0bdd149225605ec8454489957a2b8c566848915dd396e4da830b22a1395e11e823723d139560d7912e9c471c7c3198e229ca7357c6294e51852e36ba0bfd165227205fc7f64e4f9b961f12726c6352dbe18e2724c0850f66455a723c30b1add)))) (q (q (ReplayFast.packedGroup 6 0x49e05680c5001600f40938405026605a63df81ba82670e340de8ded1a09049e06282a2815b0314005803d037a0a8c0568d7b033902b600580c5037a0a8c4ed893f007a10143e9838d015a29c2062c1bd0266002c01e938928620e340b480c5035e34140f594ad0f7e06ec09381bd071a5b7ca5c830b168d084e57583e3158d06ee3e89806835f174c566837f15bd03160b4928d007a002c0999431037a1c4c0d787d5139e1dacc4783b70a5e03149b541af82d200f40058133286206ec005803d02d24a340999389071a06f45a58c35035e10b472a41af807a04cc9c4838d02d24a3400581bd169630d438994b9035e26ac056c7bf015906eec4780c50a5e4dac1ae41af8c8638ba0b4c03d02664e241c681bd001629c461a81690ba61f9456f4169837a002c49f89db0f7e00f40999389071a29c43898d4f015b30d40d78601071a00f41ec83a107461f443778773096e17dc2ba8877198617c4480883b034202b40b492d90c3e13cc13b41698bee2c5c30f4133801600f40998169007a04cc0058311076a09a40de893f0f8606ecb1e843083d736ac8ab417ba1ee06648964133826607ac005803d02f6047c090831900ea01bc60b83b6837750dc093417b837a002c4ed87bf02f606761c68d4e82f706f400589af007a50dc3508311049e0ffc1db413383d6002c01e82a7026618e408f8e6502420c64214817a82674a34005803d17ee084c0de871503764c642ae87430e7e09bc2ac8133071a12940ce41338d422a6c91a8132854f07ac0de800b1a99093e0de8401142d07ae01e83a3037a002c0f5871523260d740dd86ef09a2148c29885210c6e094c127928d1bae52e4a69838f297609dc5c1872b010a1f645a44277837a2d2c14f8c34849f06f40058bf083d706f4005803d0c7218ec0f58e150afe276c9fe9279024252e494684430a1107ae1d187bf0bee2be444286ee83771c5437785230e8505ee9b583b6801700f40de800b0ede1bac371876702f60a8c0dd93e52e2a58ac179838d2b6506ee1d287d482f7002c3b087c3007a06f4005817b0bf2000422783a51c9a61b430f400b8376002c2fc803d03d6505c31c82a3252a373c263986d2b422c620f5c1bb037a00f40f5824f2e560e346f38ded0855093e15181eb807a0eb40dd9295001617e4b8f81bd1c8a1a146e786ef01f253848c984f30c7238843a1938912a65e941c6970b085630d421691b68377002c2fc81bd007a0e9c1d287bf07a606ec0f586390c6a1e7c7ce88c30b824f843ca801683e70ddc1b8401785e64df400b822a83d706ec01e81eb098e61e438f82a283d75adc00541bb807a002c1d283a90bf239348c9861e833b0e340de8085186a1f645a08b7d1fe9002e0de8cef007a002c1d283a727d206f46f380f399da10842ad87f50509024604885fd02dd002e01e83a50016033662f87c0801700f41d283a9037a06749cd971f1c8a18e431b98790a1e5ebc1ae84cf0a4614c42d280f301fe03e406689a9018200fc4f78491001608ac411861314d257f446f419d807a0e941d393e9075206f42fe930530f20674bd2958f2e0a179c20b8a16833b00f40de8de70ab505ee6f381759da206ea099c36d2b320892060c03f1f92066c0ce8a110d1100fe5148cfd141900f60de81eb007a15141eb803f130a36bc604403f807a07ac01f80c1037a0f5c6d781830bbe357428587330e5a05ecbaf8c0e818300f401f81eb02663914060413387ae49dc055977d305657ec3898717082204ca089c05126d50306b378bb9109100fe01e83d70a8a07ac0de893f297205fc01f81212b961b0c8a492951c920b0cbe8864d237900fe01e83d7037a07ac49f818b297215149c392950f8658f4090811f00ee01bc01580290046119c0608e69128a00fc7228dcf0dde61b413b8e4d057210c201fd277007d03060428ab3022634d46fb83c1175500fe0bf8e690c9a10a47fb862d0b9900f63578175007e4a3401e80c1037a1f143e1976d297258f4090807703e6093c31a838f090a1c646e58430853f17444d2424f837a03040ba803f0f8658f40f98e23086107ce01e817501821f146e78501054639146e5874282eb03040de81eb007e52e40bf803d1b9e4a543e181752c7a048408f8077005600a423394e104ae59cc00d986d0e7639341ec81f3085a36aa0f9ce6b010a39540e6cb29167a2c046348b1a807f1abc01f4133837a105201fc0c103d606f40c1893f007a373c94a809f0a0213ec6ae8133007e142c399872d02f6303c72787190d8104ce31c82a30e2a2974712403f9c8a29745b3403d8d5e00f408f8023024201bc06081eb007e49dc052403f807a048408f81eb018249dc0de818b0bee52e40bf802900ea4a3408588170f8605d401f8775309e04cc115830b1cd218b4214413383d606f40c585f700ea0aec0bf89cf14fe18c42148e6913f202145598113183e34d44b286b8807b1abc06081eb037a060c2fb8e6303e649dc09982a3142e093cb03862d082200f46ae864f0c9244e201ec1bd0546551c0c18bad01d6538cac7807908fe073401e413383d603040de8e6303e649dc31880c30ad23574099835b236e09763f18da8849f18ec15192770e2a4ebcbc241f3818206f40f58e63030617dc68d85dd287259d449785b70c5e0a8c93b96072f0a1044388829f1719030e389978501d6) (ReplayFast.packedGroup 6 0x273c037807509e62f4c13b4133820e000c319800b026e48843008b5d07a200f41dc813304561f943ca8b1b16522c0455b8b3d2dbe096c1ec890e84271ecc58d8b2916022adc59e842119b104f6138840a8267000c2d2800b026e488426d826d0f0a0c74500803921e6412c0a08fdb019604cc19592d90b7e35bc6ed813d146613f44fc85d10a2a02146628b42827b550ca889524826709b4500803921e605045118033139e000c2d2800b026e488418e8a71026635bc18d87b305ba13f451985930932175caa1413384da412c7ed80cb020e1e7c09b800b2442136c1e8878500324b642da85b106120cbc6ed840b224e2f2c11c813305ba03ec17641338a2a153207dc309061e13f42b0844d06ae01844a14003826e002c5ae826d0f0a18d42ee80032c3a04ec6b78a710f66259404282dd0aaa1e52001c1370bba002c5ae8635162e041c1368785000608ac18582b9066a0cc48ae80fb0fa20b1a07dc0fb0ee616242248b190f29000e09b8b17020e002c5ae86350e3e1bbc1e8826d007a1e144e787d100060cd419880fb16961dcc2c4802706262a0413b4003820e09b44e787d1026e17740058b5d0c6a2c5c1e8803d063a35bc0d690f320963f6c065813d0666449c09980030e5104ce4e7850f081604cc5408cc526321a4a001c9cf0a1e136c1a4835f1aae071411780031bb6149c224850713f2174494c849d0d2104f64e789d7073e070c2aa8a8105e504de08381370c5e187c10941378016041c1368137066a0cc4b0e800b0f0a084cc24861f00161e142fa87730fa2273c18582c722b904de083826d007a04f409380a9153a02ac468982b004601cc038806f0fa61c643648137139e2664146413d80161e1401e826d020e092409d8d4f00161e1409d8a710fa204f4b43887700ea01bca388c46849309b412489cf0571092600587850f820924136800b0f0a041c3e0824f0fa21dcc1958274826728040998039102a412c40689cd1fb50ae62ee8e4684eb187c2fb8a8117dd093e00587850f820f442058729049317d430f41078492002c5ae8639098e09d41e8826d0f0a0a8c0838b192632387c53f83310656353a124c27500160f44136878504260924198961d3092093a0ced3b7033a022c5e6871716a9093e00582a30c3e285c3168cfb081e093c4e78a1b0c9210bc9db80e5179a309c70d424f942e1f7c5d14249842609d400583d104da00f43c282a3049e59842ef8a9d015660ac3a28e450e221c5c2bf96750491093e005861f142e33ec20789af0fbe0f9c12742a18a660ae213ac26d007a002c31b863b16ba0a84b0e8274854318dc005803d04da2d7431d83d104ea0cd42ee86370c76134415182b905420c2c8ae82bb058f10848b642bb8bba0a84185915d14fe10dc72d42b98e2a14bc153d6db0e850a865a589cf14fe09de21b89b484eb17741518a170e2a60ac6b787df0c8909b6005878507a24f143e0424f9a2a0f6c6b94213a442002a0f5c0e5058d06ee39b86ee833b14bc2b4417b896a2792099ca01007228dc87941138f0a1dac1849548811b05ec8ac403d87aa002a00bcd07086e3412005c017302e00f40de80170d5e1d9c371876100161f042ef808d2926230c1c680c505e656ca062ce21192e1d0a046c00b002e1abc3b087c10bbe0df4371867705461d0c811873d08e24b8498080650952008c51d8638802f002c062803d002e044ca568daf037a060c2ef8d63071a367ca0b87d3011a37b2089c0c5002e002c01e81330f8a177c15187c30eca09d41da86e7022504ce01e801729590316005803d07a636bc062803d07a6005c0058d7b024e04cc01e841f0032068a099c38d037a37ea062c03d07a6002c06282a30f7e04cc98081070c7104ce3df8d08818b00f41e9801700160a8c3e087630266041c0624133b0561e1c72241278e262ee40ff8742820f1c540ff9318818b18e4539863a802f002c01e8017020e03142fc94171b9e13ec09340c58016005c06282a2820f031416d81070bf20ea43df83d3147a5cf4a9f87cf054503162fc96f31c8a02366e18742802f002c01e80c50f8a06f40419547074a145c1e996c92eca01cc038806f0546023413685e7082e005a062c7c5001600f41d4851707a65cf4062871316fd0316005803d07a65b24038807307525cf4bb28517018a13e441e93fd13f9049e1d68aca818b1fe428285fd0c71023607f94a10c5e05ba005c03d0016023406281bd02d229bc94686af024e04ca0b4c38d035e3bea093c6e3286e049c39e873f01e25e8453b412792d227d2062c08d037a002c537928d182200f43b786eb076e19c433980c505461b0420386af2b52623c17981a30a5e2662062c76f0dd60edc0628127080e623c297847100e601dc3f94127a51a1b8c20982c10e8652e4297852b0c7503163b786eb076e1b8ca1b988f0a5e1abc238874300f252c2046c00b007a03140468127033a0e340d79159054650c43ca8212824f06f404680c5001600f409382a31ac60e340d781ea824f00f400580c5011a049c0de819d071a06bc68281690545067601e800b018a04ce6bd82a2824f06f41518405071a06bc53840ad9a024522046c00b015a4a340de8127139e031401e82a3295a4c8ca188d7b05e604ccc4781a30e3e14bc04682a11331049e0de80c5001600f409394ad0546358cbc7838d1c21)) (q (ReplayFast.packedGroup 6 0x43b942259d7e2cf20f9c40526160c4420287a10c5251c46bd932311c607cc5e0822484ef2f0418b41e98f0a07a43474275824a34f2138d5e728465292136c1a316ad09ae00087150dda09aa0bbc09b02ed097608f812100560972135c2a10a75097603b8462849f06b45b081b31861092600083aa845724a40bd421397be34dc6dd41f98b9e32440858d6e83d7070c5ac41cd9ade1ecc53841c39656173c59a41b796b236ec7218bdf036b06b40d9419d9402164c519417babce56942f784bb1aed05d6af395a50bde12ec6bf86271b3905a6899913709be3f6a09ec797100904de1f08af6826734dc5bc412796222c246488b06822738646b741078d9a2d62080c7c914890096055977d00e2009207dc001150102f66b9906f1a290096b4080a901560b2c01280bc818b186cc2140b98f362642057c0d1100d024e249847a811b1bdc4cd408187f226ca017c6071341000600095a8801b03c4258817280031d843e180030caa194c32b86190c3a1abc3b087c300021bfcb0e810114ee003401783690d061b44bd2400dac3a040453b87610f860ee435787670dc63c2400680810faa06d406281070369020653b86e312a2103c608862b04263bea006c5ab02d2024c60840018ec21f0c0408a6f0ece1b8c34187d5036a02bc00093c50b5660bc763842708423c5a000c7610f86020453787670dc61a0c3ea81b5015e186430e81710ec21f0c76388c10ece1b8c3ea81b50d5e18fc37585ab017229dc206808d00020b549e9853703261c9c3ec800c8003000422783fd132e25fcb0095b5033206ba05cc6e314ce1cf43fa40af8dc61d0c0c9409381c61abc375876f076e4d8456082f705e5020630c861d0d5e024cb9e86e30d5e5df4055807100e613543a08081015e598405c863f000200dc339867502021af47838ef71d2e010407d89112c164d24933850f090a3c1207dc7610f861abc055977d2cc23044037807100021d9c371876d0dd619c43b083932f260f4407d8647059e2cec5648b272fe22c3a083c7d9000219c45888b2908b62d32080c6e30ce219cc3a186c10d7a21d2040c0811e46037478940fb86be0b42062c3ed1e0102e6000849709323ea2057d6292c29024e35788bc811b01140218eda801b29bc0ba85f900021d9c3b6800d13a6172431e850f137a1fc40498e731e463c847928ed709be0232049c00d000200dc05c849f092e153c9a488cd045e23bc7a78edb137e3d2a046c5a715f901e61e2894a80a3007c030811a801f002c3c287c3000706f400187670dc6002c046800f05461abc1e88051145607e404985df0faa58743b78079140a0e0a03cc6710ce61b0437186eb0d7a080403c8361122202ba03cc001089e27b4af9807900ea59a2049c6710ce61b040258923117e06dc77940518016000c1e8808d018a4f14b0e8a6e801f023400186e30dd61dbc00586af00a223040078a2b01d25874502834305e2530c48882d4801f0f4435787670dd21bac3b780c5278a29bc19a800f01261fc40718397118e0dbc178971b0822094c71040c5ac3a05d2046c003011a0a8c35780fb018a10ccbe440c5801603ec19a8003011a1abc33886730d820a8c3b386e3018a1f543418a6f1456177c60886bd051903ee001808d0d5e0a8c3b386e301f60bcc06287d50d060b04608841e81f756cc00140c5ab52000a046c0030ece1b8c0058785011a03ec19a86af0f824d5c3418a6f0bbe11c406284092a3d03ee04680030ece1b8c005935700a203ec39e86d904a6576435783d12b5252c49e28c11045503ee00580030ede014446083430ece02349ab82b107a256a446595f3010a57cc000844f0dc619c44a893c518223c245a6864d1ad90236001800b00a2023419a88c1036a1b8c33882e90d5e56a407d873d0db2576450b40fb8002113c1588d6d0bbe127c33d889c811b002c00180510ede1d9c33b867300da1b8c046873d0db257641e882aa811b000c028876f001623041a181b50002113c33882b1119657cc04281b71ada0ba2028cca7000706f4136800b020e000c515808d01f658744ed8113020218c42fb826b033a0142089d61d00161e1409d8a710c6616e40ce8e5c820358740058785027629c431a852f0a660a8429c82dd038625945518d6f02f62a12046c00b0006041c04680fb96ba040407d87132dbe07aca658742820318d415080fb8d46142a046c00b020e1e14046862f277d0236005800314560f44083826d0f0a17743e0861f0c6217dc2fa819d0e522854028841f04d610bc50d833512ca0232028c713054d00f612e8084800704dc0059221020e09b401e87850006049c2ef850301f61e7c20f8051027617042dc81010e521ea409a984b0d865f444cc8e2680a304dc0059221000600f42ef8107024e09b44e787d300a22a3428540fb826e002c910800309f600f42ef8107024e2d7413686350e3e107c0288a0700e601bc2858a8d2c3a044c081897d1331000e09b800b24420f44083826d0f0a000c319879f0266587409d85c10b7217140808a711f3a1ca46b7813512ca0b745e880fb2dbe04f45364133820e000c3cf8633026e002c5ae922107a209b41dc878502660354b3b824904560a7c11584f317a21c4cb6f86ef07b2095c3f281cc8493000c0058785026604dc083879f2cee035419a922104da273c5a587d3073e) (q (ReplayFast.packedGroup 6 0x1f8c6c64175975e1f8c5d840ad815a065430c817503462cfc30c83da834705d430c81710c3a068c0da8cad07f206b489884110caa24e20dac6190c3a05d40d18601195a328c64c83f91149068e3008d551bea068c13c824f1ee1068e6d28bc7031f06b40d141758c3a18643008175036a07a4473818f03de07c462b8ad083e3239c10888fb12021fdc43888312612258c1f083bf2fe207c41cc8abb0eaa356c3d58ad283df063c2bc8acf03de23ec2f641ef8f02045446c8871138e113c3238cb9070e2c020c7caf3160e2b5425d818e83d305c415581e915e22ab4a3183e1146907a615581e903de0844480930906dd07be3ec8ab683d30aac2bc821303d223f42f641e98f0a1f0c555821f10ae05dc9b7844f0c8e2afcc2581e90e2e0cec0f78b01062a0732155caf3160e2abc628807884272aac567928915f61e0408a83cd013615e468588fd11f6240410f885710e220c40bb9499089e102a0dac60116062cac589821105562cac589821112024c2441888fd10ae2c0cbfa8ab882eb18040ba81b50426239ca3189012612245c2d087d918c9084e30081750c3205c40da946312024c2447e821f0c3a0ddc9e7821305d21f641ae42e9813605dc1ff82e886ef0ee4a39854485d33fb4b409023153e2a22109c7d9172506d630e86190c0206d447382130bda17bc3a984b709765c741748908842724049848213290e1f6469d4213922e31620dac1b51a2e2e5c93983c5111a1fdc2f685ef0ea61b5c44741b5897617bc48088312612245c69b8b8482eb187430081b502ea239c1098d2518ee093e1e18301022a06b41ef95b0842705d447381b50c3205c43008211120220c415a821112024c2441888fd043e12ec63381ad077e5fc4c38980f22722fb436a8593300624e20bac61d0c02084c6928ba1078a096cc38888d0fee05d2109c1b50c3205c430e8601042224044188213049e0ee41df808d252a359a127c211120220c43008cf50422240444d9309172a15acc3881ad07be2d8c12b91390e2e0a7c3d98655087a0b5c55a41b58c3205c430e86011a7a0ddc4738c8d078609d40d683df104e21b48988e0f0a8e1044bec809530e9065605681950c3218740da83a11932065430c824f07b71f6459e424f832a180430c861d05360f6c08a85ab19460f341f681ad293220b4415882710ae21c492f936f14a61b4c3ec824f19ee344cc1d8e3c87b716ac62043a1815a06540da861d07420f6c200c7d916210f6e2d585a12ba90e860ca86190c3a0a6c2d5860107b610041d08408881b0454302440bb09632e40e9843504fd10263ec8ade880315e455381150f02084447d88d910e2271c3c7844f036232e41c38ab687b712ec2bc829b0b5617b447e821f07b6026c0ec8177080216843ec8cae88034a543c183ad077234247f683ff8b2618121fec3b9304d0f6e2d087d916e906d630e8d290c32321430c861d053618040da83c18fb22ca20dac4bb0b5617bc4808831036a347c04d83cd304d06d60da8b6a832b186430e860103290eb6289971f2e99065614d85ab032a2cfc5958b1315c22ae41d0c1150792026c3024195835a0e846d28df5193e2f1c674839f022a0654416882b10ae21c49b78a53186633e438b9437062a379c7df43a186ee09b463b82b5104e4c0c0ba426d835a0844480883124b609b21bbc3771b1d02b6056819307410e8e0d68da11aa20efc0fe81b71c950e8630c861d0742338c6dc43a18c020e8468681ad1a220844480883124b60ad41d188e707574bf465e43a399c2084a1d0cb3f16562d5c58184ed04222ae4155c79311ce2b820dbc301022a56c20d1c3df03f902b60db861d0c32068c0568da485370f4c14d41a38c3a068c3ee8b0e815b18046c78b131b7215e40d680ad07a21efc1e98c771742045415a82e11056209c438930314a64e14af385f119ae35fc6ce84b705560c3c6eb82f3213d02b66dc8d8f2a7a4a5414d8db3174216ac1708c7703ea49c46f39229117a0484b3980ac873f0f241e58b6e836f064c0db429baa7a09a4a56829b102e01c41258b8e83471f740d141b78c3206dc686437f96b21f8c5ab426d856a2dda0dbc61d0c321804136895d0af2084447d88d9073e0f441e9837f15c206dc55c85f30eba2cd43138b1c873f084447e934b252a0e7c5ac9553169d0e7e94a8211120220c447e84bb056a0e7c13488e72f0e32c21cfc5ab06fd0e0e0e9984a86ff08444808831056a06d45bb4377965606d45d9435d9b1a2c446918da30af20fe42f6835d1202239c984890518e90d76588835d173e2404984927286df1bec3e5940286db2f144738c9c86bb3634a318da286b7144c26c435981ca4f22000c001258906ee00081ba86af00043ad40c38002030a1a1c00116190ce60008c38866700045e94331800229fa197c00117990a2e000828a865b000452e432b80022ee218dc00109a50c660008b8a862f000450341678002059a18ac00130550a3e000828e8277000409d431380025e32187c0011c65022e000808a81ab000406a430b80025e120ffc00103fd0c2600084c085ef0004c0342ed80024c12175c00112b10ba6000960685b70004b9a42d180020ce2167c00123250b1e000966e858300041ac42bb80020cb215cc0012b1d0ac6000953e85570004a5d42a780024b32150c0010d090a7e00086ee851b) (ReplayFast.packedGroup 6 0x4cc5858d831b2206b489c85cf1b4504ce089861d015a049c0d181f10c5218640b8860102662c845968b3d044a173c0fc87a128e205fc6b788db158a1efc17b885711ce4dbc5584133822602b409386290c3205c4300813302ee0f7c0d683bf03fa44e40db836d0b9e2ed44738c8e82ef02b4093861902e2068c30e81f1022604cc3148d3f035a354c2e7817f1ade40046d6809b22ba2e241c388e718b904ce31486190c0234cc6f187bd07be06b46958ef1227244c40fe87bf1be62ea43a4878d0f5a1ecc4738301083644b4444838d127a0b02089c61d015a049c0d181f10c5218640b886010266044c5788b0716120efc58881f90b9e235489c842708b1044e314861d0c0206b489c8fdb02ee15e40bd83bf07be34ac09297e322621efc4138833301e042c2c991332d1e067c6cd87510226073422282c0833f4f8c0cf417b8c5207a20bbc1ad0c521c9c30e863f0c02345c6c083bf07be34ac2bd95e72fc623a489887bf120220cc17e86550c561f4498481a1051a388489b8d75280602c42228841266904ce30e80ad024e068c0f8861902e218040f981330af20844bf880c711fa24043c9885710624c24bfa82e904222404984883111fa087c1df84bb0e2606b4c0790712272164c12b86d5226613a414f853d265612bc71041338c5204cc58f821518962b0c48093090ad504ce30084bb077e0e74314861d035a0f7c89c8fdb026618aca38865502f605a489b89012d1e138c41d913502ee169c0cf41338c020efc0928827301e042c0d681b304e207bc099427191ce09c20f9c6290c0207cc13f8af5160207e4abc88d484ff18a430081ad042206cc47d890111b220c415a8c5b03f208ae63288e7172507ce314861d0c022bcc0d681b3170a195431589391a4e08ac5fd41f18e26030c81141a38346186430e81f11b421f8c6d141f18346186430081f116762bdc59086f3077e07cc3159471162a2b1438084b90a820b7c2d488b7126613a43d28735089e3ddc59c41f38c32089459041f1834618640b8861d0c0206b40f887bd1a560efc1ef8ef10f7e07f40f987a10c5651c413f83a30de61f8c15582f7210e212c08a8be518f2097c381892c8557239c5e2427f9be230743a48dbf0de6097c38183010ae507ce30c8171035a44e477883df077e1ef40d1861d0c0218a40f983a30fc62f1447385af073256c444481150b2a162c62797ff191d07ce6f887e31be507c60d186191aa21f8c6a941a38c3a07cc0d18a13161d068e30e8601034609fc1df8125104e0ad40f8861d07be18044738391173a1f8c5cf427f9a421f8c69141a38c3a068a0f9c60103e609fc2bc82ab2fe2084406388fd12021e4c42b883126125fd4174c2e911ce2aeca388acc85d32aa4a388aa4855707cc57f87e3160109fe25d8b2715e61bcc1df839d042a263c5614215a8e218a457383f7163d07ce30c81710c3a06b40f98211120220c498482b5042a0aac69583bf07be1efc13f42ab98c61f8c63242158422240498481ad0366187430c878511ce08541df83df04ff61c4898839904ae0bf431586290fa21f4c146844b053d08565c887e3172507ce0d68601036607cc10a862b04fe106c44687f72b4a37143f18dc684ff32243f18c8a84e30e3443f8a70842b34e43f18d3a83e7239c0ba41ef933e031a0f4cd171a46173c68c41779836160c6de4127815a187430c81f3036a05dc3148127053616ac0f48b2116162ac456b8ae9158a4dbc9cb8a5283d30a6c38990230b5618040f781e918de333c1278d9083d30a6c2d581ef035a08540f48b7b176a093e5298907292108560d68b6f189e2f9464782d9013604a47eb89ff1fe507be5d48d831906337c60e8de326de524443c8850824f02b430c861d053618a40da81f30b5618040f78215049e09c45688127161223ec61d862b160909c62bc827104fe342a138ccd1157508565618b07155e350458f41ef8c520a6c2d581ad03de08540d98271056a20ac41388712606294caf38ccc84e331241388c6c842b085448082112bce2e6210ac1ad106220ec15a8b65294a2db20f7c1ad03de06cc6358d811996579c440949083df06b43dd8b9716d62de44cf8d0b17620e3443f88fb1e2a120a0dac61d0c3250c4289862b09b20baa0bbc61903e6187414d85ab02ee06d40f78b0b15622b5c574928914a62ce44398783075a215ca18936f158907be30c861d053616ac0bb81b503e618040f781ad073e08540f48da1199e0b841f28a5306f621c444a843c83d3045414d85ab073e4a24a4c882d1056215c438936f14a62fcc67981e92861085664d87e3193907be5e187e3178906d659086011be22ea46c181ad073e026c0c8882d043e08543158dbe82ef186430e85ab0c0206d40f7824f02ee2b4409388fb28c5049e08a88d90c52049a0bbc3cb013610340bb427f91fa23ec42b887126de294c55e417787962b74170817711fa08420bbc09b0976087c42b817703b209fc227838315b5093e14d85ab155a369c5538115155a2364438878f14a606c45548783075a35ea0f7cb270fc62ca20dac6190c3a16ac30081b5035a07bc0d981f104270bbc15a41f198e61f8c63a41ef853616ac0f78b69056a209c98195e70c522e620f7c29b0b5608444808831056a2dcc3f18b7483d31e0c1d641b58c32187414d81ad02ea06cc0d1cd8b032b))))) (q (q (q (ReplayFast.packedGroup 6 0x74024804b059a14a42d594ad023a4a9c01c404f800a1694160806100be007c00e816d0a52018c333816f0aa6029408d804e80c70b0400f801d02da017c01080650c3a02942318051015d013e00f801d13b601340b64039940235bc01c85a721e5001600280490582012c02789ab0ca6195402f801d0042019430e80a508c601446b78a01033a00e40b48a08809f0014160803b00be007c00e8049009601940b6939b0bf2188c34483a5009e085c2b6404d8092012c4ed8a4d074a0302002c6010346013c08c84db05820b34025804913f21244047863f00c2017c026801d00c60194150862700a2276c5008183113200cc0be92e1256209e416290f32096067c6c28393097a145400242a18076295c1508a4e82330b04030805f003e0074052811b13b5013e9cd86230c42287c00f801d02da0b04030804f0092018ca828a550726270c0d681188347180401d805f003e0074010806527fa068c2b6816f02da4e6c23382b7938a15920d1c6230c4e154c523860d141d05be32c808f0076017c027804b00ca15b494d8763071e49e431e408f8582007c00e80490096150c31286290c5605bc166838b011e26ac30582cb145d023e31485430c560b0400e801f0c4a05bc16682b7011e0124025803b00be018c32a81a3151a0bac17c42cb8c52150c31582c1003a007c312816f059a0adc1c586010c164ff450e8a39121a5e6a15bc03b149e0c0c51342a18fae295201dc06100be007c00e80210092012c032803b037205b415082b7001e187402880a508c60b2c4b9853f13e606746b742cb80420194231801d00be0294028860100c206e4057897b12f225d42bc8d0b2fe223f4480896d10ae20c4984839b2fea25aa057c63f0092012c1668a0114661954329803905ba05a489c884b209602bc87942b7803e00ec00e816d00be01840dc800f004201949fe805108ce276c15b96108543007c01d801d02da017c03081b90542003c1cf80511ac2276a150c619001d00ee2d5806100be018c03282a107424e6c01d96111132186c1e987c680770e849cd82a100c2007c08e805f0372012402585e105aa00ec2fc80c08077012402682cb00c2007c08e896f12d625e44b6811505b200ea1d0c2a100c2007c08e805f037200745fb92a705aa3532150c061003e047402680490096018c1c982a126b60c441b9875f07420e943e143a180be01840dc8063074229c4a568c468743018402f806300ca22646f283d307690a86005888500be007c00e802100ca07e405284630542018c0308393003e047402f81b90092012c53889db035e21fc0ce86531add0e7e30c8e1487370994173871727750bae20382ea8717291c52f847314410bae1c582ea85ab017c0318c1705e20134024871705a90c0e2398a8e859b013c024804b0fc109ae35d97c0842b5684135408d99160b3464e860b30de0b3464e808d0f8a0ee456f80a3042a3192166c08d0f8a0ee40518c6515be0e846578585074602143128623197a31fc1fc870b0c423254a2a8c71073626c44b0830317d62dd448c8c552e4632d443186a71c560b32046c39f0146319456f83a1195e32741d180850c3a322c63a8211011a0f121d0c783074231d494d800a8743028c6328adf252a0ee41d08c9d191608441e2c901261208569e7821519790e8e31f800a87434ff41cfc619001508560518c652ff65fcc5f5947118a9028e0518cbd0016189413f8b75073e08545f5439f95be189464e8c8b07d2096416c97a30c5631fa1cec65702fd0e661f683df1a490e46393837e87071c440fc43778fbe20a20cfc0d101ae412ca738fda820304040cf4375877e06b4837929f29490dbe30686fa857703fca05413981ee04e42de82ba86671ce4199435dab921c54add433b8a6a334a18ac3372b390aee2d982ba85fb12cc4d142f78a4e334a177d4fb005a1a1a08bc0f506ea0c7c08b41338f3604ca174cdf504ea2caa16fc4c70e2a4c64163832d2b350b06030805f03710ade2b1977b030607fc93f42b388ce009cacd42ab8b221752146d43b097e23e442f427f87a6085c14d427187ba0acc548425f8ade0f7c4b889ca839f0eec3de825b05c2122a0d2c1a518c236720d2c271034a073c3158d76834b09c40d28d19042b230c0da92d4839f09c43128d91097e069468c829b1732073c66687bb181a224c12f870f04b216ac6368799078e122c6cb8d950f3a085212fcd990fc6366a0e7c1a51a3209c43128d910f762c24c2e9389080a524ca38862b1732366499186fd181a35dc67886f51b2e096425f81cf0cd61b820d2c2710c4a36445848a0b04fe0d24a38862b181a35dc12f81a484ff09c43128d91199a117444687f70c5635dc9e08d8084e3366c3f28d9284bf0eec63683bd11ce2e620d2c4bf0e1e02cca4a825f07ea13bc3dc888b111a249406c92ed118a20e42be82b719d6146c0d282310922050c4c44225a53618742b1927f0f064a3cbbd87450e225a8425780270d8e01c495342158e221aec9bd41f9a536085c30e927f0f0607fc94741a38cae068a0f9c9e103e61084212919483e72784a7641ef8fba2d620f4d5fb086e340a0e6c4391a0906860c98db8833f54841f9417f8ca602b20bdcc1518ee36ccb968ba082ef19a43bf80b882675144a48412785be2722089c1931a2102b608980ad024e18a430c81710c3a) (ReplayFast.packedGroup 6 0x35ea012c025024e1f8c701412782e61c9c3c193fd001e4a6c1d68d7b071a06d41798127228d00963ee895d001e19e439380af0b5605b420388c3286251c4991875f073a0e3443f86c1121a4a6c0128513204248e4024846909ca48b20b6c6f10cf219a439387bb0fc62ec46118c8b02da1c0c12c937110a2087425f862b11b905b6611972d191504ce263830e8037006c31c411b8ef21dec3bb8c86823352e4ae280ac807b003c01e817f0cae00f6099811928e21c8408d803d0f8a1f043c283d7071a002c173862525b605c45f0403d8fc634e46298aff17ce354431287e50079046e30a860d023504ce08c9471198e04cc6968b010c5618c40428d530bd623ec98f942d1a7504ce099816d160104ce09980850232235c45c87fb0456086c69d416d82660214a388cc702322384a1a8d3a82670464a388cc7160204cc4198954826718946a9857b110e342a08cc00f0c5234c431486251a7e2bd42bc8d0b120220c408c8279056a316a08cc5791a16240441888fd043e182425d8b87013607646a183fd2529041e5fd816d17fe041c6038be302322ff460287e318061c4c09981f911aa55e45fc416d820e189460341338c1617ca08cc107180e04643148c00823318fc00741078fb2301205ec72711ce041c00c87dd0e4e0a8c3f182171a2a2d6404681730772294cb0180bc820f271415140a19ad25ddc233975d0ccd027e1f683e11601006626d87dd00320464099809f0c36132c2c2816d020e4ff432e97b51ad20284bae8466820f186c16294c10c4205bc0d68b1d16b2041c5708b5303862cd41c387b682df188430d84cb1c5a0b142c387e31bc2399c71487cd08e642a20b6c09f0c360b14005409f803218e400c81190266239c30e809f02e257140b5816d1aaa319c69e860b022a42620b6c72702da05bc20d888910e24ff436081730c1604541928e430f62426a0b9c727022505be646860b193d05b667f909882d72c7459f8b2b15c237f4581409f8032046409981710c3a239c393821725364ff43af87630d82027c0b4c1690c79027e4ed809f25c25dbc3979183149644f20b4d61d01aa048408f85c900ee4fca099c72707a609a4b68872505b654f4a1e87850f06538415887c482330464473800b138a32aa08cc11911ce1f8c0464119803204cc70b831d0e4e0a8c08c83950822132c30e858712ba04541cf93e10fc640f46f08c4501662d62099c019072a05c439382a30c3a4a6c9fe87650c7a04cc0df973b0b8a5f5a099c3950e4e104408c916f0fc6044c3058e4282330e541238866818715dc3358797127500660618119003104763af96cc8233381c26380a1042e0c5c38d809f25c20f4c2a9861d0e4e188c0b8899927fa1b02061c7dd19c502de2a4808c8103518c2f784bb009101b63b2875f2fae01b2024c195001e04740408c0b0092345c3148d810c5635d43128b070a3202ba024c11d1b1618a46c080b71b12020460587092712332c10183e300922e5c9a7886125de07543158d74809302dc0408d8b023a4e246658713054e030c6358785079e4e7cbcb822903ce012412440c3823a362c3148d810102302c05b8d8905fe0dec9bf869b0d4e4d7c6ba4081823a030c6c08081015e15ec3dd811918d602dc6c4866b28e2332c6c682ff0ef604cc58340818102363c312800e8103046463580c31b0202dc6c48d8b0e0a2c1c04083ed1a2e1b4c176895f02d621f4a488cca823316ac68b811d01863604a388ccb06ea2c1a061cd290232363a05bcd8b018602dc08ecd291b1d02de05b81198c52003a05bcd291b1e1e7408c8d291b1e02dc6358d8d199619a46c0877b001e189405780b9160d02de05b8d291b1e36346c0878d18d60a0460593891a2e1ef4180965b1112256c2bd811b801e189405740b79a52363c6358b97023604746c38d8d02d2302c04480b70432345a0b4c1a92712345a08ec6bb04d64afcace868c82372e5c6948d8f0f3a36046358ccb160e36341e3949110f621bc0e581199176361a061c7850f821f0c1ce8002816f1a9c35595071b1102be6f98119015e34cc05b8c830f0a0f545d4800f242e1f046c18b210c02063a05bc0af1a660c7459080b702320ee41eb838707be06b43f18b2f0682003c6f881d305ae1c4c9c5927f1b7e030c1fd829d04ca307208cc7c5001e02bc6998b2102e2195c69540b78fb237d2057c5ab016e02bc60e8c83164232146fa83c907d206b46f98387023206f410b827f1b065cac5d4809b071a442480a4119a36a4bfc8d240b7816e32146fa40b7801e37cc59081ad015e30741f483b907a20f4c6418ba9070e0b6421e889725da18ac6788dbe815f32146fa84071be602dc0da80cd015d02de6428df50006254a057c7e31be1023e30e8563253607e411284c90eca1b9cb7b83b680c7056c031401b859e155416f8215003500361ce93fc800b0014006407b800a02da032c005075d018e002881280c3001420c405f800a2a6a028c00502e5013e002965e809b0014493404b800a495a024c0050a2100ee00288ce8073001434c4021800a4b5a00fc00500f50076265829e800b001401d89830fc6261a002c00f0582017c00f801d004201940278005273602442fc862327fa00e432c805108ce296c0264039a7fa00ec02f802100ca199c23382b70ad9001602780050b4a0b04030805f003e)) (q (ReplayFast.packedGroup 6 0x229c4268209041a08c415282ad1eaa3a8c07193f71df906760a18f43028e3e241a4866f0cd63d941198209108e2284b0e8ec3033a3dfc0cfc499029d06761a48f6502863d0c119866f0cd6082442381471f12213c49081511f1a58747618bc9107e06541778f32832b19bc334831f03c5054633586690f6a090425086b4829f19b4334859308c105267b296971f19051e2dc96631df9050e1b2836b1eca10847be4139848a00ea023c5bb1f06011c02b80ff092a5ae207fc66d0cd616942dd8f83092a11e202cc231046a3d540308f8c80af19bc335805700b23c640a4814f02863b0c7b28ee102720d241b2928d1e8653cc07f413980b23c640a18ee102923b0c0a78f6502a23e2409f813880b3016477e82bb1dc20504b8c8ec281ff19bc33480fe80b3015c337866b0cd20d2402c8f89029a051c0a98ec31dc23d941b28f430412211c41f928d01ff0c7419b80fe80b30d2402b866f0cd601647708141028a3b0c7b2819d1e860824423883f1dfa19bc33484d7126206520cec0591dc205147b281411d860d9c06a4195863a03fe0f18f3280b3016407f8efc80b30d2402c8057027e19bc336866b2b0653f496e85a50b663e0c18c8479116621341048f4306ca3d94946814b1d85006e00d8e0483232a7497084cd004e03a414b92fb057206ec282820f08cd05fe14b92fb12265e8438b833882db198c056416ba7fa32c2099d3fd1cc104969fe8d66821f17a408781710036182c00c8091001618740fc87150e2e05ac208824722dd043e00c80910cf2043c00585630c3a07e494782252e0a0accbbd410f803202442f48269059e18e42f4827e805f158c59b927e803300641d5810f003617a408a83c9024a2d5c62182b5005e20b434588572e5a2f7413f8d70824b0eac04883c9003604543058019017a0e441799751005e1a2c30e93a91bce432a00cc01902da5b441e983b9286e379c33c81250d8217a41d5801b0122182c08a837f2e3e0ad401781f510561a2c46c861d032a42f433d90f0824b024400c813304de1c7414f84cd024a05b61c697550756006c04882a30c16045430e97c6824b1c741378403044223fa00cc10f1ae202441d5801b0cf21df400c8b95024a34bc2638723053e095c0ee83c709ce21544548871131648dca6e9840824b043c048801b075635c400c8b951e624d2c3598d728033006419f8cc91a5e182c9c2865111f5043e00d8091024a2b845ab830107860d4c0878ab910da166c00c837b15dd0496092801b0af219e43be860b194205b4180811506a6043c43688d50b3631ec2ce416d824a32ec650839507ae024400d821719521f6c01741258036024409280bd1975049618083c3021e209c15a410fa60615bcbef819e8037024433c810f04e634f46888b2b0bd206b400d861d177a0a2c61287b91b91043e2f4808e812302442f4810f011e34f2048c12508b602440b688fb11b206520b6c211024b15e4087816d024a1a9c0488d2504d2182c5898307270a17c4af38d7f096e367418d947f1b6a1aa46dc410f824a0244087867b02fe23540c88d8f032b15e430589c6832305fc46a8125021e19ec04881910af218244e341919656065420d417f833a02440c8817e833b0244abc817f8ade4c0c6c784f10dbe067a087c17f0dbe043c981819d1b1e067e2bc860b0be106760878091103206461ca85e90c1a0f0c174410f82fe098413186d501220c04092877f1216209c43681910d021d34649845708a2290c30683c316560c9c191810f021a09043f58d450fdd05fe048817f0af201242788195911a1fdc1a8417f82fe02440c88d0b106e13c20c8c86d0602363c1e1923082ff02442b784f082db024433c816d04e605fc5d0818386a634920bfc16d012219e40bf827282db02442f4816d011e05fe306928904da2ae20b6c77f1b1e2e845898115079a077415a882b10e20ca41c38dba824b049402480910bd2023c5958d3d0786183418086f7147e290c3bf8275035a0f7c48588272b6219f433f8191021e043422b845103ae076c04b8d58824b02442f486170c162c4c15a83c9105a209c092934b1a4a48dc14d8ba0812331dc048863f0dee3234304845b097627544ec82110c2e4cfc40c88fd11f608ec250821f11b213a4bf3878f01ae05343fe805d107e24840b684752692298465b86b682db071c13d81de812332a4646860318ed023e2d58025804a05fc04781931c19023e0b6837702fe023c13f8091009205b40578d1f036606b41e04091a53618743c18b710c79023e0b6837702da05fc057827f03060e3443f808f0e2e0bb40fc90230c4e4f0c08f839d012229aa047c413032a01240fc82252e0a023a0c1c27f02da02bc3138183073a4ff43e28195009207e41128563251e5c14bbd85e525c1065642c8d1f0e1a0abc5fa41838e2e0bb4a1b81f906b505b60bf80af02da383c59581ad191a0f4c5d981b31b1e060c94d81f907061e0c38b8e091c0a3094355937083070f9c707417f804a02bc0b6800b001a0f4c005817f191238045d786690df22c9c0c18ce502ee18a46f44183964e51c43158c210b8e37120bfc713271207e41c6887f009218341ce80cd074a457a0b7d7a52ec105b60058127873a1f12012c01507a61f1400a829b0c3a003a00ac5ab02e600941bc887f0f4210141888371002a4c2c007862904ee) (q (ReplayFast.packedGroup 6 0x3dfc0088ee1008600cc07a80690b4a169c02f8f831d46128c669833b25a20344287807b00fe39fc77e96cb02ce188c007407b8cde19b4275406980223b8407a8033093a001c7bf80430cde19b433589370262207c4128f830fda23d403e80630c823e2cb4d8e7f00fe3a8c3a78efc80c7015c05f82ab0cae3e2a025c7af1eca48ac7c64047808e3b0c2e581a70095017e0038f7f00223b842d285a72c863e0a023c00f0b96011a026c66d0cd6169c23c4047834e02b47c581811cfe3bf407c8de72f323d943a5846d07d60132003cefd000e011c7c4819f1d86017c0ae86690cda1264230858f1f16117c26d8061815a5ada02fc0471f12001c0cf807b1d85014e28780930a4e3e0a023c0471f0a12c40298f1902ca0182029c0471f0a014476180530cbe016e0be8f8a806f004401b8ee080a7011c7c284b108724fc47b2404d886a3d52023c66d0cd2001c24b845f09be39fc0288ec31432165c7c580470cc23c62023c66d0cd2001c24b845f09be39fc26d804729f23bf2023c0e901ed00de0cb8efd2dfa3a8a003c0111dc2229c44f884d101a011c78c8007091a016c24c84970936123c7c48f851f1a3e0c01b8f5500ca3b0c02680e501d63a8c73f81970b325a2415282a90a1e3d0cb7f802d17b501360088ee10cde19ac0b0805f13463d942238f42806f001c24d8f8d092e3e1424c8f89008e3c64026816100c5001e0038f89006e3b0c028d64f1df900de01b8891008e3c6402980071f12227c40e88ab00223b8402180570cde19b433580f50fd624dc2d280a700ba032402c8ea31eaa01fc73f80e900d23d9400280511f0a129c7c1851508ed01a60088ee129920d2411c823300d23ccc7a189df1ef9029e0238f1901b6029a064c0111dc2014c49b85a50086015c02e80591eaa03247be83451df9032607180111dc253241a480f502560d3c7b28f43057e22bcaab8f8d04763cca02cc23d047e0522029c0111dc2010c02b819703323bf47518f7d068a3d5406c805d047a08c411f82371eca3d0c7c68f3303920d7c16493fe800f011c78c85cb000e3b0c025c17d1f1602b400740078cd60044770889f1156014c7c180371122011c78c8efd103a203445389031086010c02b807b00de057c7b281511f1a012c02e8239046608f47998f431eaa072434f8bdb126a0a9415f8f7d1d46066409580070169014e2d3843e809719bc334805301b2034c7aa8e7f2d920fac13c81e11e65011e453884d0096011c02c8f890b2602760228ec280f70da477e4059914e213402588a31016224444f803700223b8402180570cde19b4b778f850ee2032407680e101ce01747aa8ea31cfe016411e8237013a01fc7a18f651e6609e43f5831501ea3b0a030c6650bcd012e0088ee10cd6126424b849b091e3e247c28f8d1f06059407782fd00f6147c7a18f6514b23cca023c89f115600dc0088ee1008619bc336866b008a3b0c07a87eb1dfa011c73f807f1d465b3c070850f08ee59147c14047808a224440d80111dc23b0c01b8043146e3bf402b837d2d963a8c95481631eca0c7c79982951eaa08f4067805c808b54ec07c8efc8023018478c804b008a011c02583971d8600447bf80570932164c0a788a111da17542d292f31df9011e02583971d86011c053c0651f09011e025864b008b0cf47c440119dfa012c1cb8ec30066011c7aa80a71f0a037402b82bb27ea4cf49798f191eca3e242d2864b047a127407f88f311e2210c4818011263a06540a88f83008a3ccc7c68f4303925a8a07bc43b1ea9029e0308f1900960e5c031c0651d85018602582bb1df9011e0258061095604e47b280631e32055c4a3804d045a092c7c68f33008e3e240a8891d107e065405340478096011ca14406380c204e407b8f64808f03c40ad8063009a2894116824b1f1a3d0c0238f32827309440d440ff8b96015c05f82ab015a3e2a07bc1a701ed01960bc817d1cfe3bf4b798f8a80c301947b2806101ef10e478c406180ca3d9402580f71f1212b4030803b02723e34572824b1e863ccca148047806a19ac33480ff008e217445940f781da055c0328f651f0a015c337866b093a03dc512801f1e8608b4129824b008a3e347998151006a246c490890300ba211417a80d1040e39fc75182a52c4903de24e8157009619b433584af09463e347c181512d26246a053c3971d8501960ac804b27d61e1409d404b82863d0c0ce815903463dfc07b8ec300ca08b411a82311f1a3d5402580ed01d23c640bc8e7e80cb03dc761803303463dfc0ce815902863d0c02281471f120d2402b866f0cda19ac104884f108a213445a8065049a029c7aa81a91f0a1274a9887ff1cfe032406889fb1d4654dc7c141a9895603c403540a7833a019412683490cde19ac0a18f430412211407b8ec30066068c7bf83611efa01140a38f8900ae5b8c7c284ab128e108c78c4065869219bc33581431e860824423883f03463dfc0ce8159028e3e243348f330c1e09e4032849d09423e147c6804d04aa3d54053827d1cfd01961a4866f0cd6050c7a182090cd2067407b884f12422134761803303463dfc0ac8045028e3e2402b87ff019201947c687af0d6903de0ce81431e860d24337866b0cd203dc946952b063a3ccc11794f48347068cb0e8ec28347051c7c48499033a0d847be81431e860d24337866b029e) (ReplayFast.packedGroup 6 0x84097882511ea05948bf816314d6004c00f80108043276c0b2917f02ae440c03b85a50b4e26ec8bb401f846608e41209145227e460c1f887c0802718fc02a85d8802304fc4ed8157220642647f7800701ea04bc411863f008605948bf816314d601d401889891af2590424e8493230645d48bd917729ee1f02004c43722a5001e08580950026001c1a4810b012a5e444ed4007812a042c53589db0042001cae69103069a451482e801106925da4b5f81b9037a05948bf8009102219740164009869a4514065804100220d2401988212df224dc1828034800f02540858a6b0296276c0c291670042417403f80cb008200441a4803300e601c407680ef006e454c8bd863f003e01148a28009055231f42cc85a51022001c400917f092216ec8bb4045821602540c2916700420d2400f917b029641740658041002200cc0168811101a20044ab80452dc612448c1910322fe45dc2dd85c2805b45ec82e807f019602d4b3382a522ee088c209802d12ed01160a580cb008200441a48033104220044ab8937092200d601a9182806f025408580448043008404a810b22de276c0b181b9012a276c076842522a5008604a810b22de276c535802101da10748a94021821602544ed8a6b0696573488140118042417406580108043042c04a801393b603841a496bf03724aec0ab8a6b22060d341a5914522de0b244ca4011821602544ed80450022196c8bf4011821602541a480450c7e417403f804113b600dc0238007220619748bd80210026454a003c10b012a276cb5f9769029a00cc0ab8011026a251cbb08a6b005645ec8a9823d1af2001c40191831012164c8ba846329f6136c143913e808f0f948b74045837a276a01bc5a5069204a463e91028043042c04a905d0082035c0c2916713b600cc0769761257606f409f815702ca29ac31f910316be45fc24e87b3006e5b140948020806f08cc11c9145227e0af4149957c804301040198321265e220c08a838880270254085905d02462d7c24e80d700264514010803706be10dc53540378026451404a810b0e660b5c4ed818522ce06f431f80d70a7a03d40a0803318a6007c3a29267131200d68bb85a50b85008604a810b13b606148b381bd0c7e5afc0a0803300860d24094801f2d8a1ecca088a6a803f276c11e823714d6247c89f4013812a042c06589db028210dc53582a9046200cc02181bd257618fc077865b22f645fc399849d00ba21ac469809b0aa10046a6180712575001e0a68033093a1fa2002c013000a011401b81bd1e3100160028f890042004477080351d8603d400f8013000e3dfc021866f0cda012c0e0881f0fda011c03e83631cfd012e00980370cba3c62023c005006a3b0c009818702da3e2a022c0111dc200d476180f5000a3e2401081c1103e004c33580530cda19bc0088ee1006a3b0c07a801f00861fb40038f7f002612ac4db8e7f030e01fc7c58ea309fa5b92002c0351d86004c00280651e31001602280051d46001c7bf8013095619940454045802600142978ea2800b19b433780111dc200d476180f5003e010c0228e7f00fe1fb440f880f0fd6011c7c1801300ae012c0268937299216642d2846f06920a9417281fb1e86555c799805904723d540028f64809b004c32c80372aa23c62025c66d0cde004477080351d8603d400f8043008a39fc03f87ed115a032c0238f83002619ac03d847d006e1694b3e8f18808f004c00384411efd01160038f7f002612ac27f80eb008a1964009404586ba0c2a01ac0510026001c7bf80451cfe00d47c584fd2c7e00aca9d80611df9011600980071efe13fc5db8efc806b06040228f188043169400980071efe004477085a705ee3e0a00fc0071efe004c0198ec3006a3ccc0188e7f003e3e2407584ff0cd6055425580111dc2377c0f68bcf29b23e0c01089dd1f1a169c7b287b514a1007e07584ab02c207b400f4013800e3dfc33580131f1212b4023803302aa3b0c0b080d50f46178a023c0471cfe012c78c80131f12003c32981811f15011e0258f191dfa001c7bf804701be26e47c580131f12593c0be8ec2808f3bf40258f191f0a00447708ea3032e013476180f5012601fc73f805b00263e247c280071efe0044770850313725a3c7c180470b4a194c943404d8026593c7c4404b800e3dfc0098f89095a059432d85e6808f19b43358a7c8027004477080471e32004c07a809c8027011c78c8069014e3e1424e80111dc2010c337866d00be01147618efd00263a8c068864900c623ac47887eb116202c403f854b1cfe136c5cd4013808e3c64b5a8f85008e3c6402f8efd00ae0114761837d1cfe5b3c28780d7014e12740038f7f00223b84021866f0cda0134412801300ba27dc04b8afd0702012a026c49d000e3dfc0088ee111a622d42a5804d09b65a3c7c140a78066027202fc0471e323e140038f7f00223b842d285a700be3e0c75184a319a60cec968850f1dfa5acc7c580ad0066029c76140ad8c82034424e80111dc2010c02b97191d86061c73f8b9b2d9602ec26d828f065a5dac72b8f5480d33e1402380691e31029e0238f19006239fc07380351e6605740038f7f00223b842d38f8313f6147c1258f8d0e8a0b0c7aa409381a2001c7bf80111dc2010c02b866f0cda1fb403d881f0a1e14540968f830b4a334a034c09d000e)))) (q (q (ReplayFast.packedGroup 6 0xf4c9fe985b0c4a188453a8b310225013602080030f8a0084148804309b62edc1ab86e51c2a02bc306913a8083000c3e2802105320a5c910837d00a6010c13c84db27fa185402690af20d246845ea918b0222045402080cf046e01548e698672dae015e333800a80ab116c22a81e4809b185400187c500420a5c02984db24424ff4bb497a910ca11acbac8047886e4842010c05300061f043e283d309b648849fe802102e25edc54384690016189431180470c2a0134b5f97692f520154bb0803b02ae5d6402b82e700da467c5248b230209015ebac8411023a06bc08085da80ab197432d878b086e5d62026d22100061f0402187c507a600840b884db27fa5edc234800b008e18543128a8700a601548e690af1482116c08a8e6d02d6015c0c94047a442000c3e283d300422a1c0b880530f824ff4312804700aa2904736826500ae013414e40558086136c00193fd0f8a0f4c01097b708d20c340b88053051201542fe82b8808f000c3e092210f8a0f4c01081710c4a136c9fe97b708d22a1cb5f97a92c7619742fe86210416011c198811d10fe32fc1139222808f0a749b5811280434ff402989db09b65da423581bd004245d4023865d09c245c2010d3fd00a6276c0de976909b611ac01084e5008d00869fe80532442276c0de96bf2ed25ea4535805f0c7e008402d917f02a61ecc24c808d26820e1447883211fdd017e26d846b0c2a45d402d805da2fe164c84c405b89b611ac4ed8665007610dc3c5405995aa0e1c594405380861f043af84db24424ff494695c505a2379c090811f04ba002c03a806f0052008c018963b014a5ac468284371a0e5c2439887b100a62ca45a686150d61014e51989ab09ca3f6a021c7c10ebe136c91081a700860b446f38121023e01bc01180a50399010e00187c10f8a0f4c9108043128205c4543805300ae0164312800a80b3069c20884271f91015e71586c526e5014e02180030f8a0f4c910894102e2069c029800f0cce188453a92f508720a12029c0431282069c91080530016015600193fd2e1214343e2828909b603c418483d302e21f043af86250c46467c1ac894f0c4217f407d8cdb294203043564053834e10ec520404d8d8a56e42868aa30509010e0d380030f8a136c9108297009a002c021866680a3069cbb78d031546292c8c1404d809a003a021c1a7176e010a026c4db00061f1414b83d3009a05c4a7c862114f501360d3804388765dba001c4db2442000c021843b08a5010e00181a7009a136c021922127fa10e4142958900a2014c02a98672dae199c007405580aa06c40d58aa680ab026c3a3902908b62b6a029caaf15aa496459240518c2a05f40c08aaf15aa2c940ee8fc0809b013400181a72442572c0e6404da442379a021c1ad000500de9fe804280634884a5c86668007000c306861509b648849fe8031013600dc00780af009a1f141eb804300a65b5ca5c80510311014e3e292210cce01446f38fda80a3276c2fe83a90572156a026c0030c2a136c3068031006e003c057862524420134333862111a2188c8cf81211cc6276c6f596fd2942030459387dd1655013600184db006200dc00793fd2dae013432c8188809b4884a5c93fd09b65b5c3068615015e0df4b9e88d10156114c3c38a8b00de1ccc08184dd14662c9a01bd3fd2ed206f426d9109013611ac01b80478cba3f9c26e8fea806f1f149108deb07ae0e9c26d9109244206f43068615015e1894bb493fd09b611acbd481130f8201143af95cd06e221fc32e82268063000c3068615006200dc9108de709b600dcb9e80030c2a48849fe8a4d07ae0e94016855b08420a14023830d2bd611aa023c0f11b6e0cbcaf5825100d6030455740378006185426d922127fa00dc02388d1015636bc0548a8b00e6009c26e84652265011e91089db2b962dac6828387176100de3068615006306f40578625008d000e26d93fd006e025404d81b1000600c4bb4804d08d64e740ba404da4425da49fe81b109b60114bd481b92b8a11ac0b28a6b273a45fc3d98bb0809719740054031800600dc01884db013602549fe81bd2ed211ac3e283a50cba196c033804b2ec610943c5404b89b64ff4910976908d6135c06697a9008e1084bac404797621f645d94031a4420f5c3e24003806e026c0188003008e025491093fd1bce00b402583e907ca0fb45ad8b7928e22eca025c1b109b6116c8e6842108d657ac8d84047a4422a9c55781151bce42ba001c037012a136c91089db04ba488401b809b012a000c4ed928d13564ff402381b0806344ec91093fd006e026c0d8809509b65edc54381f5231611a418691cd0d62115c22d84512e12468411b809b012e026401888e51bce264c0eb90af021a2452023c5fb155d00de01b93fd09b6010c80196bf27fa011491095c51fa207dc80381b902c6059480f90310f660c7c046404580e601c407780ed17ad010e468977d0156408c3a2807300e22b8a01bc4db006e4884884976320225ea421b901e806f0d548014035967a354c1ef825b0d7e500a019c145022d00b66768a4c8043000c82e401f8236216a009c65f02d9001e644869718c5000e1be800705a6001c0c58003066a457c008c4392275000e003826703165ac4008866700050046a5c800793b603840dc89db037a04fc4ed8157220642647f7800701ea) (q (ReplayFast.packedGroup 6 0xd41eb82171b4500ce3f380850fba011c00c87010066016402d8cc1178a02bc02f827f1aa5017e04683bf0602106c444887114a60c9467b843728e230c4059827080b71f9c04287dd0c4a18645ef80bd000636ea02cc31d244218641b64033806600f61ce9220806717a402f806100b200cc9fe805b0c3a06d401e8d2280c32f7c13f8d7280bf02341ef8905111a1fdc9e095a50c02007a02cc08d0bd200cc02d94710c52016413f8b81177605dc0d8405b96c209fc08340338bd200cc13f892b1a7500ce1f480b3097e06b401986291775015625f83c70e02171c02a94710c5201641ef859e80b3331c6b281771a91015660281cf1879011e0f78a03003218941ce862916664ff45a686f1167a15ec910808d097e1eec594860b270a23f447d8901027a12049848b5115da1c64991949307b2241458040198032011c3f380850c562c6a023c1ef00331c9c00c80470546330431187dd1bc1011e00c8a030c4a18ac6e9401980321f743f38085008e34b43158d72808f1f9c042804700aa0f7c3158ba51b8e239c04683bb035a182c0db40558c560f7ca01888d0fee0ef412f88511b8e518c300922127fa02342d18ddc808f0f7c3f380850fba378402a888b111a215c3fb882f00b22f7c17083bd04b61bd414180951c0e36ec25d958b008d0166473808d056a383a02ad403120a01545ef40198bd21c9c3ee87e7010a09fc1ce922127fa023402c801902650166393862b0c522e946ee8dcd05c207740bb8cdd080a524c6bd831128e21e844718c1905e6090c1f491e2805723242c785972159008e54a80232496165c87740238b22163c873401182324ff4090811f00ee00ac233806f01fa008c6f395cb2972199c00f8011254e029419f84f51cca4a6c54b89c10ebe05a2008cd051c6200442c784392265015e6d186251b750156473808c80a7359c7028cb107be06da027c7d9009b0ddc1ce808d07922ca42bc860b009a2c0404f83ee809b0ddc2f4827f009a2ca43058377009e2adc594808d27fa00845a696bf03ee26b2027d5c5004101360018b1080971e4c1084009aec25da40de96bf0372013c004812100960e7402640519c82043c72f404d81de5da426493fd00061a544f481a0809706e407797692d7e06f4bb08ab50e8a4dac41e800d0d8d011e3138e28801306e407797692d7e013c0de804b2ec20e7432d862509920bec9fe800308d60124bac8047001248bc3058c4c808f5da40dc80ef2d7e013c0de839d0992196c17d93fd08d6012c00180492eb218a4312976102e252845168cc30c16011a025d6bf0725010e05b8cb2805f4a6c3b1802127fa49e42b28585004a00bc2334041a442575201dc0911b6500e63ec808c80675094ac5402f80e6157c9538027005e0b1a012c1712f6e132cbda40218f821d7c00f922127fa2714010802513b64a3c16880d50242047c68280770d865f4401584671a0e2a8c55091df239e163c8ee40258f8a271491093fd004a0894014c1f9274a5c140c84025804248844e28daf0f8a009401392e1254e07a4bb74025804248844e28daf0f821d9400f93fd004a0edc01486e5005e13fc01c976f00661f4c70e4033a86e1c741c686c11a062a8c019403981f60bca019d18314960ec48e7402fa4424ff454180568053008491089c51b5e0df43e2863f27fa0b1c195831303fe4a9c02b8a8b2ede01c4afd869514f61ccc0fb8d03068e01442dc85b5040242ec4d387b123a6499c8354025a4424ff437386ed06561414bbb805680431f144e29221074a008428b96c92bf607ca010d2211bce27149fe928f244203cc3e2401f800648849fe8049003e002c3128021251e044a010c01f2442000c024800b0c4a00842b181128043000c02487c10ec6007c93c80830042488400586210f8a4ff402b8d6914f65ddc95383d32f6d008691080030092007c00587c10ec649e43e293fd009603140738517279a5b2c98385850141007e91087c5004a0f5c91080030092003c01281710f821d943af87c527fa007cb5f97692f525714014887f00b2008421b802f02261b2c315947122aa30bc46e87b1209e02cc6114029aed25afc535829710ca00bc8a3915d0d960b0c8b04021aec203b414b8157251e04745318372803f4884012817100061f043b287630ebe1f14014801f00420b444e8402184f200940b8804913b60df414882992096449c0678237086e10948969131071a0d7c1b083492252074408482a9038a081401c8845068621a43e9817305c5007e9108021004a1f141dc93fd003e00ca014d221004200943e283b927fa007c019922100060124007802502e21f043af87c527fa44ac14b928f13b64a341688121023e44b4614802900da21fa019c17d084e06b421c8ad515e60c04b7089048043488401281710f8a0084c2d84390876457c8a98dad2bf605fc4ed4021a44200940b887c527fa06f4b5f97692f5257148af909900421ec43d9918322fe1b2c332803b16610086046831f086e44fc1499152800748849fe84db00061f14029802106fa0a5c14c804100862e6c07397692f5221940dc80a508d6055c0438e15015e183482e9153227e45d484c915f22fe440c06784990065010e910800b24421f040268057008200843b184db00861834057862114f653e42ff4043809a4884001805700821f1401082970086) (ReplayFast.packedGroup 5 0x9fc009800d0022085c30e801d251e2ef40fc8383052e1044bbd8745095e2f5cb3896bf03e500461ce80010021004e0008013003a158c008c003002100260048020803b488400cc001001a001428e8050802332646d240018c3200d43e2801d005e0094910800d0c4200dc00880010cce00c453a8b3114f6276c17885fd05da0f5a000c00d005e188400886190f821d7c31187c5008a48841eb97692d7e2f5c60b816f0e2e0bb439e800125a21b1c35283b2802318640178025001a000c30c87c50c42619c32e86590ace00dc31192210092069400889db00324f2401f8401033600b41eb401180921864910961d1bce572c090839f1c6201d429285cf162200441788ad8806b064c00e402f804a18640178003008100be30c8025003e18643e283d30c461f640018d231afa1e4431081a4804b00bc30c84cb1c2a627c00689c50b0a009414b81931ad6158c4a4401d8c3248840068003003e1df400e87c507720f4c3118585006a188426580bd2f6a02541a1804716ae2c0c57093a103d62cd458e83830e2e1ef418081150d72030c61f4047a44206b40238c67197632041fd8a92808f06b408a818d105a209c48c856f083604946b98d2f1a9635c46ea83830d9d00d663b8b1307323494c438dba803b1864006801f000648840178c77174236cc0c1800d0c32000c0178db3003e188430c8003005e188c0d28619000635fc2bb861900062c4c910800d006a00746da8dbb0b9e253201acba1182a05ec2d68cf0805f1864265802f1c2a1974bb496cb0991007613780890e3a00745898cd7049e31da019c7d900b100ae0158d55031e2cfa015c5791a1600ac4808b03106234da015c07906de0b5c37e8742804f2c9c5878aff15ba012c59d40238fb2028c005c5a10099002600481652b8a5ea4b5f9769001609fc9fe86cb004611ac23380272d2219742644023aeb2008c0028a98801754140054019805623248e58591214d00561f68136800b1f8c39387dd0fce02140198279000a17a4312861924424ff40018057005e39943e697692d7e5d8c32e86cb13cd001601987e7010a1f740238019000a33040d681b31b76485c30e810f0265001601a803d000a003417080150cd21b7433587571cb21e7499188c307b20a3461e4015807a1bd42e3808d05c209e439381ad0366015430e8021002a5d8cae2975280ab304c6d894710c521dfc66a80b90349001604683c70dea09e41eb9295000a015201ac2e10796016c90b8da30b5600d202dc2e10e4e023402d805f1b46000c30081b50eb230c202fc08d04f24a6c30e80210f0602bcb5f97632b8a38dc08a81f703ba42ca02dc3cb04f2))) (q (ReplayFast.packedGroup 4 0x173c2bb894d1c764c8ca068009210e572c8964009ab8a5ea432d90d4800f0014004801f0012001c00086250c02023c0248d3906a2002c4808baf2612239c644841b004d0026003839d0c1648840018c7304262c3a003c2010002189490b929b0c3a1dd43c1801f0af2182ca3188fb12022364984800902e218a4006932307b200440038c630ad6314ca388be88023182c2f989051a8d003636091830f5e4a0402140098c3a007c90b80010c4a0022005c00100f20b64610862928e250bc0638c528003003401e80010016004430e801e8023049c006803d00020ee40098015009218343ec804d002234ea005c7d900150056006803d002a0002005c00b0119004e00085e9011e003401e8022801b00f4000800d0026043c00d8cb10c160f245a781ad00a5004e01e80010bd20034087801b196209fc5a782b50026209c0109303042200ea00ac0150b42013a00ac03d0071004e01e801880234f3c41b8080800300040098011003a488490b8601015e16ac0128015178e00ac6d24015803a485c00092210b5600cc1ed80150c0206b43ec8da303fa354a012c0011a1d00760008025003a1f649b3401d80020044012800d015e00843ec801c804b0044000800d1c86064c6898021842e18741128029251d007671c8c9f1b4a4a245e340118002) (q (ReplayFast.packedGroup 2 0x33431287c5281a07e49fe8c2d003e07c400589db000e572c00b400b8c16571432d805d22e9001e0008005073a18ac066803d0c4a1f14a06871303f207c44ed8121023e00c403a806f27860cca002c03d000e0004312800519362cec0d68201070e0e749fe80031c6a368410b80af0c5604546e886291c26) (ReplayFast.packedGroup 1 0x3c0008625000a18a438981f903e200f41ce80030f8a033400f81a5281a001c6d18c6f0b9e04541c380091a0a572c4ed4007800a00041ce803d0e26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35788 : (runProg 6 (evenMask 217) (s35788,get4 s35788 0) p35788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h13 h14 h32 h64 h78 h79 h96 h106 h111 h118 h124 h126
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z6788,(R u1 Z5 1)⟩,⟨Z930,Z4406,Z7638,Z930⟩,⟨Z1573,Z5228,Z1573,Z1573⟩,⟨Z2348,(R Z5775 u106 106),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z202 65),Z3579,Z7040,(R u65 Z202 65)⟩,⟨Z1098,Z4674,Z1098,Z1098⟩,⟨Z1808,Z5372,Z1808,Z1808⟩,⟨Z2585,Z5990,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z427 65),Z3741,(R Z7183 u13 13),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4976 u79 79) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1965,Z5493,Z1965,Z1965⟩,⟨(R u53 Z2809 53),(R Z6258 u13 13),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4106 u79 79),(R Z7390 u13 13),(R u14 Z667 14)⟩,⟨Z1403,(R Z5099 u124 124),Z1403,Z1403⟩,⟨(R u121 Z2123 121),(R Z5663 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2956 57),Z6538,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,Z6837,(R u65 Z27 65)⟩,⟨Z961,Z4524,Z7700,Z961⟩,⟨(R u64 (R u32 Z1613 32) 64),(R Z5273 u106 106),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u111 Z2428 111),Z5806,(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z270,Z3633,Z7071,Z270⟩,⟨(R Z1127 u118 118),(R Z4726 u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u4 Z1838 4),Z5397,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2660,Z6058,Z2660,Z2660⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3799,Z7263,(R (R Z492 u78 78) u106 106)⟩,⟨Z1305,(R (R Z5013 u79 79) u106 106),Z1305,Z1305⟩,⟨Z2004,Z5528,Z2004,Z2004⟩,⟨(R u117 Z2847 117),Z6322,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z729 u13 13) u47 47),(R Z4178 u124 124),Z7430,(R (R Z729 u13 13) u47 47)⟩,⟨Z1474,Z5137,Z1474,Z1474⟩,⟨Z2161,Z5683,Z2161,Z2161⟩,⟨(R u121 Z3038 121),Z6622,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,(R Z6901 u13 13),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4586 u106 106),Z7772,(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),(R Z5307 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2465,Z5834,Z2465,Z2465⟩⟩,⟨⟨(R Z328 u79 79),Z3682,Z7098,(R Z328 u79 79)⟩,⟨Z1163,(R Z4925 u79 79),Z1163,Z1163⟩,⟨(R u53 Z1887 53),Z5423,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2713 u124 124),Z6126,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3840,(R Z7323 u13 13),(R u4 Z548 4)⟩,⟨Z1337,(R Z5036 u79 79),Z1337,Z1337⟩,⟨Z2033,Z5552,Z2033,Z2033⟩,⟨(R Z2908 u118 118),Z6406,(R Z2908 u118 118),(R Z2908 u118 118)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4274 u106 106),Z7455,(R (R Z809 u79 79) u96 96)⟩,⟨Z1505,Z5166,Z1505,Z1505⟩,⟨(R u111 Z2228 111),(R Z5710 u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128),Z6734,(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3539,Z6935,(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),Z4634,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1736,Z5335,Z1736,Z1736⟩,⟨Z2493,(R Z5861 u124 124),Z2493,Z2493⟩⟩,⟨⟨(R u68 Z365 68),Z3718,Z7143,(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),(R Z4951 u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1939,(R Z5467 u106 106),Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z6193,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3884,(R Z7351 u13 13),(R u68 Z587 68)⟩,⟨Z1373,(R Z5070 u124 124),Z1373,Z1373⟩,⟨Z2068,Z5572,Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z6486,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z887,Z4334,Z7501,Z887⟩,⟨(R u32 Z1557 32),Z5193,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5751 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u64 Z3281 64),(R Z6768 u13 13),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z6807,(R u1 Z13 1)⟩,⟨Z941,(R Z4476 u106 106),Z7655,Z941⟩,⟨Z1597,Z5247,Z1597,Z1597⟩,⟨Z2353,(R Z5782 u106 106),Z2353,Z2353⟩⟩,⟨⟨(R u65 Z212 65),Z3593,(R Z7055 u13 13),(R u65 Z212 65)⟩,⟨Z1104,Z4690,Z1104,Z1104⟩,⟨Z1816,(R Z5378 u106 106),Z1816,Z1816⟩,⟨(R Z2607 u118 118),Z6006,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z436,Z3763,Z7193,Z436⟩,⟨(R u121 Z1265 121),(R Z4993 u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z1974 u118 118),Z5498,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u53 Z2819 53),(R Z6274 u13 13),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4118 u79 79),Z7400,(R u14 Z671 14)⟩,⟨Z1418,Z5107,Z1418,Z1418⟩,⟨(R Z2131 u106 106),(R Z5667 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2999,Z6549,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6859,(R u65 Z31 65)⟩,⟨Z968,(R Z4542 u124 124),Z7707,Z968⟩,⟨(R u32 Z1617 32),Z5281,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2433 111),(R Z5815 u124 124),(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3641,Z7075,(R Z279 u78 78)⟩,⟨Z1135,(R Z4906 u79 79),Z1135,Z1135⟩,⟨(R u68 Z1854 68),Z5402,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6074,Z2667,Z2667⟩⟩,⟨⟨Z512,Z3805,(R Z7294 u13 13),Z512⟩,⟨Z1314,(R (R (R Z5018 u79 79) u106 106) u124 124),Z1314,Z1314⟩,⟨Z2009,Z5535,Z2009,Z2009⟩,⟨Z2865,Z6342,Z2865,Z2865⟩⟩,⟨⟨(R u14 Z759 14),Z4206,Z7436,(R u14 Z759 14)⟩,⟨Z1481,(R Z5149 u106 106),Z1481,Z1481⟩,⟨(R Z2210 u47 47),Z5688,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3057 64),Z6654,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3501,Z6915,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),Z4594,Z7804,(R u68 Z1006 68)⟩,⟨(R u65 Z1700 65),Z5315,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2471 64),(R Z5840 u124 124),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z334,Z3688,Z7112,Z334⟩,⟨Z1172,(R Z4933 u79 79),Z1172,Z1172⟩,⟨(R u117 Z1903 117),Z5430,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2717 u124 124),Z6138,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3859,(R Z7333 u13 13),(R u4 Z557 4)⟩,⟨Z1341,(R Z5041 u79 79),Z1341,Z1341⟩,⟨Z2044,(R Z5556 u124 124),Z2044,Z2044⟩,⟨(R u57 Z2916 57),Z6418,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4290,Z7462,(R u65 Z840 65)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5172,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2239,(R Z5716 u106 106),Z2239,Z2239⟩,⟨Z3211,Z6739,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3545,Z6942,(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),Z4650,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1763 u106 106),Z5352,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5870 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3724,Z7154,(R u68 Z372 68)⟩,⟨Z1215,(R Z4958 u79 79),Z1215,Z1215⟩,⟨Z1945,(R Z5472 u106 106),Z1945,Z1945⟩,⟨(R u117 Z2747 117),Z6206,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z644,Z3890,(R Z7360 u13 13),Z644⟩,⟨Z1377,Z5076,Z1377,Z1377⟩,⟨Z2077,Z5577,Z2077,Z2077⟩,⟨(R u121 Z2937 121),Z6495,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z899,Z4354,Z7512,Z899⟩,⟨(R u32 Z1561 32),Z5204,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2295,(R Z5757 u106 106),Z2295,Z2295⟩,⟨(R u64 (R Z3285 u62 62) 64),(R Z6772 u13 13),(R u64 (R Z3285 u62 62) 64),(R u64 (R Z3285 u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3385,Z6825,(R u1 Z17 1)⟩,⟨Z945,Z4490,Z7678,Z945⟩,⟨(R (R Z1603 u79 79) u96 96),Z5254,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u14 Z2361 14),Z5789,(R u14 Z2361 14),(R u14 Z2361 14)⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R Z7059 u13 13),(R u65 Z219 65)⟩,⟨Z1110,(R Z4697 u124 124),Z1110,Z1110⟩,⟨(R u4 Z1825 4),Z5383,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6022,Z2613,Z2613⟩⟩,⟨⟨(R u14 Z453 14),Z3782,Z7200,(R u14 Z453 14)⟩,⟨(R u121 Z1274 121),(R (R Z4999 u79 79) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1978,(R Z5503 u124 124),Z1978,Z1978⟩,⟨(R u117 Z2833 117),Z6298,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R Z4150 u106 106),Z7414,(R u14 (R Z676 u13 13) 14)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5111,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2149,Z5672,Z2149,Z2149⟩,⟨(R u57 Z3010 57),Z6570,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3458,Z6874,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z4558 u106 106),Z7714,(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5289 u124 124),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u111 Z2441 111),(R Z5820 u124 124),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨Z296,Z3647,Z7080,Z296⟩,⟨Z1152,(R Z4913 u79 79),Z1152,Z1152⟩,⟨(R u68 Z1862 68),Z5407,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,Z6094,Z2675,Z2675⟩⟩,⟨⟨Z518,Z3823,(R Z7298 u13 13),Z518⟩,⟨Z1320,(R Z5023 u79 79),Z1320,Z1320⟩,⟨(R u111 Z2014 111),(R Z5542 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2878,Z6359,Z2878,Z2878⟩⟩,⟨⟨(R u32 Z768 32),Z4226,Z7440,(R u32 Z768 32)⟩,⟨(R Z1496 u125 125),(R (R Z5154 u106 106) u124 124),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u111 Z2216 111),(R Z5695 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 Z3070 64),Z6694,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3527,(R Z6921 u13 13),(R u4 Z152 4)⟩,⟨(R u68 Z1013 68),(R Z4609 u124 124),Z7838,(R u68 Z1013 68)⟩,⟨Z1718,Z5320,Z1718,Z1718⟩,⟨(R Z2476 u47 47),Z5846,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R u4 Z341 4),Z3694,Z7119,(R u4 Z341 4)⟩,⟨Z1179,(R Z4940 u79 79),Z1179,Z1179⟩,⟨(R u117 Z1911 117),Z5447,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2723 53),Z6154,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3864,(R Z7338 u13 13),(R u4 Z564 4)⟩,⟨Z1363,(R (R Z5048 u79 79) u124 124),Z1363,Z1363⟩,⟨Z2056,Z5562,Z2056,Z2056⟩,⟨(R u57 Z2920 57),Z6442,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z859,(R Z4302 u124 124),Z7470,Z859⟩,⟨(R u126 Z1533 126),Z5178,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2248,Z5728,Z2248,Z2248⟩,⟨(R u111 Z3256 111),Z6744,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3566,Z6980,(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),Z4657,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1773,Z5356,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5966 u13 13),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3729,Z7168,(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),(R Z4967 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1950,Z5481,Z1950,Z1950⟩,⟨(R u53 Z2754 53),(R Z6233 u13 13),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4066 u79 79),(R Z7371 u13 13),(R (R Z648 u78 78) u79 79)⟩,⟨Z1390,Z5081,Z1390,Z1390⟩,⟨Z2081,Z5583,Z2081,Z2081⟩,⟨(R u121 Z2944 121),Z6513,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z913,(R Z4382 u106 106),Z7537,Z913⟩,⟨Z1565,Z5210,Z1565,Z1565⟩,⟨(R Z2320 u13 13),(R Z5764 u106 106),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3331,(R Z6777 u13 13),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,Z6831,(R u65 Z22 65)⟩,⟨Z952,Z4510,Z7692,Z952⟩,⟨(R u32 Z1609 32),(R Z5265 u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u126 Z2377 126),(R Z5799 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u14 Z243 14),Z3618,(R Z7064 u13 13),(R u14 Z243 14)⟩,⟨Z1119,(R Z4710 u124 124),Z1119,Z1119⟩,⟨(R u4 Z1833 4),Z5390,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2636,Z6042,Z2636,Z2636⟩⟩,⟨⟨(R Z487 u78 78),Z3789,Z7229,(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5006 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1998 u47 47),Z5523,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2843 117),Z6309,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z711,Z4164,Z7425,Z711⟩,⟨(R Z1470 u13 13),Z5129,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2157,Z5676,Z2157,Z2157⟩,⟨(R u57 Z3014 57),Z6606,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3465,Z6888,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R Z4572 u106 106),Z7728,(R u4 Z984 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5295 u124 124),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u111 (R Z2451 u79 79) 111),Z5827,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩⟩,⟨⟨Z304,Z3672,Z7086,Z304⟩,⟨Z1157,(R Z4920 u79 79),Z1157,Z1157⟩,⟨(R u53 Z1874 53),(R Z5412 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2692,Z6114,Z2692,Z2692⟩⟩,⟨⟨Z543,Z3833,(R Z7302 u13 13),Z543⟩,⟨Z1330,(R Z5030 u79 79),Z1330,Z1330⟩,⟨(R u111 Z2023 111),(R Z5547 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2895,Z6378,Z2895,Z2895⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4250,Z7448,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1500,Z5159,Z1500,Z1500⟩,⟨(R u111 Z2222 111),Z5704,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3533,(R Z6926 u13 13),(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),Z4622,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1726,(R Z5330 u106 106),Z1726,Z1726⟩,⟨(R u111 Z2485 111),(R Z5854 u124 124),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3710,Z7129,(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),(R Z4945 u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1919,Z5457,Z1919,Z1919⟩,⟨(R u53 Z2729 53),Z6178,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,(R Z7344 u13 13),(R u68 Z580 68)⟩,⟨Z1368,(R (R Z5055 u79 79) u124 124),Z1368,Z1368⟩,⟨Z2062,Z5567,Z2062,Z2062⟩,⟨(R u57 Z2927 57),Z6462,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z877,Z4311,Z7477,Z877⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨Z2267,Z5737,Z2267,Z2267⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6760,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3572,Z7007,(R u68 Z173 68)⟩,⟨Z1076,(R Z4664 u124 124),Z1076,Z1076⟩,⟨Z1789,Z5365,Z1789,Z1789⟩,⟨Z2560,Z5982,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z418 65),Z3735,(R Z7179 u13 13),(R u65 Z418 65)⟩,⟨(R Z1233 u96 96),(R Z4972 u79 79),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1957,Z5487,Z1957,Z1957⟩,⟨(R u53 Z2760 53),(R Z6249 u13 13),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4084 u79 79) u106 106),(R Z7383 u13 13),(R u14 Z663 14)⟩,⟨Z1394,(R Z5092 u106 106),Z1394,Z1394⟩,⟨(R u57 Z2089 57),Z5656,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2949 57),Z6519,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z917,Z4394,Z7595,Z917⟩,⟨Z1569,Z5223,Z1569,Z1569⟩,⟨(R u111 Z2325 111),(R Z5770 u106 106),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3339,Z6784,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,Z6789,(R u1 Z7 1)⟩,⟨Z935,(R Z4410 u124 124),Z7639,Z935⟩,⟨Z1590,Z5231,Z1590,Z1590⟩,⟨Z2349,(R (R Z5776 u106 106) u124 124),Z2349,Z2349⟩⟩,⟨⟨(R u65 Z206 65),Z3585,Z7048,(R u65 Z206 65)⟩,⟨Z1100,Z4676,Z1100,Z1100⟩,⟨Z1813,(R Z5374 u106 106),Z1813,Z1813⟩,⟨Z2600,Z5994,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z428 65),Z3756,(R Z7184 u13 13),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z4978 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨(R u53 Z2810 53),(R Z6262 u13 13),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4108 u79 79),(R Z7393 u13 13),(R u14 Z668 14)⟩,⟨Z1404,Z5101,Z1404,Z1404⟩,⟨(R u121 Z2125 121),(R Z5664 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2977 121) 126),Z6541,(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,Z6843,(R u65 Z28 65)⟩,⟨Z964,Z4526,Z7701,Z964⟩,⟨(R u32 Z1614 32),(R (R Z5274 u106 106) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 Z2429 111),Z5807,(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3635,Z7072,(R Z275 u78 78)⟩,⟨(R Z1128 u118 118),(R Z4728 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u68 Z1848 68),Z5398,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2661,Z6061,Z2661,Z2661⟩⟩,⟨⟨Z493,Z3800,Z7274,Z493⟩,⟨Z1310,(R (R Z5014 u79 79) u106 106),Z1310,Z1310⟩,⟨(R u111 Z2005 111),(R Z5529 u124 124),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2848 117),Z6326,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z730 u47 47),Z4186,Z7432,(R Z730 u47 47)⟩,⟨Z1475,Z5142,Z1475,Z1475⟩,⟨Z2162,(R Z5684 u124 124),Z2162,Z2162⟩,⟨(R u121 Z3039 121),Z6630,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,Z6902,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4587 u106 106),Z7782,(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),Z5309,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2466 64),(R Z5836 u124 124),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z329 u79 79),Z3683,Z7107,(R Z329 u79 79)⟩,⟨Z1164,(R (R Z4927 u79 79) u106 106),Z1164,Z1164⟩,⟨(R u53 Z1888 53),Z5424,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2714 u124 124),Z6129,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z3841,(R Z7327 u13 13),(R u4 Z551 4)⟩,⟨Z1338,(R Z5037 u79 79),Z1338,Z1338⟩,⟨Z2035,Z5553,Z2035,Z2035⟩,⟨(R (R Z2909 u118 118) u128 128),Z6409,(R (R Z2909 u118 118) u128 128),(R (R Z2909 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4280,Z7456,(R (R Z810 u78 78) u96 96)⟩,⟨(R u14 Z1506 14),Z5168,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u111 Z2232 111),(R Z5711 u106 106),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128),Z6736,(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3206 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,Z6936,(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R Z4638 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1760 u106 106),Z5336,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2495,(R Z5863 u124 124),Z2495,Z2495⟩⟩,⟨⟨(R u68 Z366 68),Z3719,Z7147,(R u68 Z366 68)⟩,⟨Z1205,(R Z4952 u79 79),Z1205,Z1205⟩,⟨Z1940,(R Z5468 u106 106),Z1940,Z1940⟩,⟨(R u117 Z2742 117),Z6194,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3885,(R Z7356 u13 13),(R u68 Z589 68)⟩,⟨Z1374,Z5072,Z1374,Z1374⟩,⟨Z2070,Z5573,Z2070,Z2070⟩,⟨(R u121 Z2933 121),Z6487,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z888,Z4338,Z7503,Z888⟩,⟨(R u32 Z1558 32),Z5194,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5753 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u64 (R u32 Z3282 32) 64),(R Z6769 u13 13),(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z6818,(R u1 Z14 1)⟩,⟨Z942,Z4477,Z7661,Z942⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5248 u106 106),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u14 Z2355 14),(R (R Z5783 u106 106) u124 124),(R u14 Z2355 14),(R u14 Z2355 14)⟩⟩,⟨⟨(R u65 Z213 65),Z3594,(R Z7056 u13 13),(R u65 Z213 65)⟩,⟨Z1105,Z4692,Z1105,Z1105⟩,⟨Z1817,(R (R Z5379 u106 106) u124 124),Z1817,Z1817⟩,⟨(R Z2608 u118 118),Z6009,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨Z440,Z3775,Z7196,Z440⟩,⟨(R u121 Z1268 121),(R Z4994 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z1975 u118 118),Z5499,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u53 Z2820 53),(R Z6278 u13 13),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z672 14),Z4122,Z7407,(R u14 Z672 14)⟩,⟨(R Z1441 u96 96),Z5108,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2140,(R Z5668 u106 106),Z2140,Z2140⟩,⟨(R u57 Z3000 57),Z6553,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z6865,(R u65 Z32 65)⟩,⟨Z969,Z4550,Z7708,Z969⟩,⟨(R u32 Z1618 32),(R Z5282 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 Z2435 111),Z5817,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3642,Z7076,(R Z280 u78 78)⟩,⟨Z1137,(R Z4907 u79 79),Z1137,Z1137⟩,⟨(R u68 Z1857 68),Z5403,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6077,Z2668,Z2668⟩⟩,⟨⟨Z514,Z3806,(R Z7295 u13 13),Z514⟩,⟨Z1315,(R (R Z5020 u79 79) u106 106),Z1315,Z1315⟩,⟨Z2010,Z5538,Z2010,Z2010⟩,⟨Z2869,Z6350,Z2869,Z2869⟩⟩,⟨⟨(R u14 Z760 14),(R Z4214 u106 106),Z7437,(R u14 Z760 14)⟩,⟨Z1485,(R Z5150 u106 106),Z1485,Z1485⟩,⟨(R Z2212 u47 47),Z5689,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3062,Z6658,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3503,(R Z6917 u13 13),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),Z4598,Z7810,(R u68 Z1008 68)⟩,⟨(R u65 Z1703 65),Z5316,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z5842,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z335 4),Z3690,Z7114,(R u4 Z335 4)⟩,⟨Z1176,(R Z4936 u79 79),Z1176,Z1176⟩,⟨(R u117 Z1905 117),(R Z5444 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2718 u124 124),Z6142,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3860,(R Z7334 u13 13),(R u4 Z560 4)⟩,⟨Z1347,(R Z5042 u79 79),Z1347,Z1347⟩,⟨Z2052,Z5558,Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6422,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4293,Z7463,(R u65 Z843 65)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z5174,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2242,Z5721,Z2242,Z2242⟩,⟨(R u64 Z3220 64),Z6741,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3550,Z6944,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4651,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1764 u106 106),(R Z5353 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5954,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),Z3725,Z7159,(R u68 Z373 68)⟩,⟨Z1218,(R Z4959 u79 79),Z1218,Z1218⟩,⟨Z1946,Z5474,Z1946,Z1946⟩,⟨(R u117 Z2748 117),Z6210,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z645,(R Z4052 u79 79),(R Z7364 u13 13),Z645⟩,⟨Z1384,(R Z5078 u106 106),Z1384,Z1384⟩,⟨Z2078,(R Z5578 u124 124),Z2078,Z2078⟩,⟨(R u121 Z2938 121),Z6498,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z901,(R Z4358 u124 124),Z7514,Z901⟩,⟨(R u32 Z1562 32),(R Z5205 u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2316 u47 47),(R (R Z5758 u106 106) u124 124),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3317,(R Z6773 u13 13),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3386,Z6827,(R u1 Z18 1)⟩,⟨Z947,Z4493,Z7683,Z947⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5255 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u14 Z2363 14),Z5792,(R u14 Z2363 14),(R u14 Z2363 14)⟩⟩,⟨⟨Z225,Z3614,(R Z7061 u13 13),Z225⟩,⟨Z1113,(R Z4698 u124 124),Z1113,Z1113⟩,⟨(R u4 Z1827 4),Z5386,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6030,Z2623,Z2623⟩⟩,⟨⟨Z456,Z3784,Z7202,Z456⟩,⟨(R u121 Z1276 121),(R Z5001 u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1981,Z5505,Z1981,Z1981⟩,⟨(R u117 Z2834 117),Z6302,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R Z4151 u106 106),Z7421,(R u14 (R Z677 u13 13) 14)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5112 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2151,Z5673,Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z6578,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3462,Z6879,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R Z4562 u106 106),Z7718,(R u4 Z978 4)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5291,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u111 Z2444 111),Z5822,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z301,Z3649,Z7083,Z301⟩,⟨Z1153,(R Z4914 u79 79),Z1153,Z1153⟩,⟨(R u68 Z1863 68),Z5408,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,Z6102,Z2677,Z2677⟩⟩,⟨⟨Z529,Z3826,(R Z7299 u13 13),Z529⟩,⟨Z1325,(R (R Z5026 u79 79) u124 124),Z1325,Z1325⟩,⟨(R u111 Z2018 111),(R Z5543 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u64 Z2879 64),Z6361,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),Z4230,Z7442,(R u32 (R u14 Z770 14) 32)⟩,⟨(R Z1497 u125 125),(R Z5156 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2219,Z5697,Z2219,Z2219⟩,⟨(R u64 Z3071 64),Z6713,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3528,(R Z6923 u13 13),(R u4 Z153 4)⟩,⟨(R u68 Z1015 68),(R Z4610 u124 124),Z7844,(R u68 Z1015 68)⟩,⟨Z1720,Z5323,Z1720,Z1720⟩,⟨(R u111 Z2481 111),(R Z5847 u124 124),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3696,Z7120,(R u4 Z345 4)⟩,⟨Z1180,(R Z4941 u79 79),Z1180,Z1180⟩,⟨(R u117 Z1913 117),Z5450,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z6162,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3866,(R Z7339 u13 13),(R u4 Z566 4)⟩,⟨Z1364,(R Z5050 u79 79),Z1364,Z1364⟩,⟨Z2058,(R Z5563 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2921 57),Z6450,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z864,(R Z4304 u124 124),Z7472,Z864⟩,⟨(R u126 Z1535 126),Z5179,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2254,(R Z5729 u124 124),Z2254,Z2254⟩,⟨(R u111 Z3257 111),Z6746,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3568,Z6982,(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4661 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1782,Z5359,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5970,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z387,Z3730,(R Z7173 u13 13),Z387⟩,⟨(R Z1230 u96 96),(R (R Z4969 u79 79) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z1952,Z5482,Z1952,Z1952⟩,⟨(R u53 Z2756 53),(R Z6234 u13 13),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4068 u79 79),(R Z7372 u13 13),(R (R Z649 u78 78) u79 79)⟩,⟨Z1391,Z5084,Z1391,Z1391⟩,⟨Z2082,(R Z5585 u124 124),Z2082,Z2082⟩,⟨(R (R u121 Z2945 121) u125 125),Z6514,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z914,(R Z4384 u106 106),Z7567,Z914⟩,⟨Z1566,Z5214,Z1566,Z1566⟩,⟨(R (R Z2321 u13 13) u47 47),(R (R Z5765 u106 106) u124 124),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨Z3333,Z6781,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,Z6833,(R u65 Z23 65)⟩,⟨Z954,(R Z4514 u106 106),Z7693,Z954⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5268 u106 106),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u126 Z2382 126),Z5801,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u14 Z248 14),Z3619,(R Z7066 u13 13),(R u14 Z248 14)⟩,⟨(R Z1124 u118 118),(R Z4711 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u4 Z1834 4),Z5393,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z6046,Z2639,Z2639⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3793,Z7238,(R (R Z488 u78 78) u106 106)⟩,⟨Z1282,(R (R Z5009 u79 79) u124 124),Z1282,Z1282⟩,⟨(R Z2001 u47 47),Z5524,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2844 117),Z6310,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z713,Z4166,Z7426,Z713⟩,⟨(R Z1471 u13 13),Z5131,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2158,(R Z5677 u124 124),Z2158,Z2158⟩,⟨(R u57 Z3015 57),Z6610,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3467,Z6889,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R Z4574 u106 106),Z7744,(R u4 Z986 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5297,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z5828,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩⟩,⟨⟨Z306,Z3674,Z7087,Z306⟩,⟨Z1158,(R Z4921 u79 79),Z1158,Z1158⟩,⟨(R u53 Z1879 53),Z5414,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2693,Z6118,Z2693,Z2693⟩⟩,⟨⟨(R Z544 u79 79),Z3835,(R Z7303 u13 13),(R Z544 u79 79)⟩,⟨Z1331,(R Z5032 u79 79),Z1331,Z1331⟩,⟨Z2026,(R (R Z5548 u106 106) u124 124),Z2026,Z2026⟩,⟨Z2904,Z6382,Z2904,Z2904⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4254,Z7449,(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1501 32),(R Z5162 u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2224,(R Z5706 u124 124),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6727,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3534,(R Z6927 u13 13),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),Z4626,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1729,Z5331,Z1729,Z1729⟩,⟨(R u111 Z2487 111),Z5856,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u4 Z352 4),Z3712,Z7133,(R u4 Z352 4)⟩,⟨Z1186,(R Z4946 u79 79),Z1186,Z1186⟩,⟨Z1924,Z5460,Z1924,Z1924⟩,⟨(R u53 Z2731 53),Z6182,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,(R Z7347 u13 13),(R u68 Z581 68)⟩,⟨Z1369,(R Z5063 u106 106),Z1369,Z1369⟩,⟨Z2064,Z5568,Z2064,Z2064⟩,⟨(R u57 Z2928 57),Z6466,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z879,Z4314,Z7479,Z879⟩,⟨(R u32 Z1554 32),(R Z5187 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2268,Z5739,Z2268,Z2268⟩,⟨(R u64 Z3272 64),(R Z6764 u13 13),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3574,Z7010,(R u68 Z174 68)⟩,⟨Z1082,Z4670,Z1082,Z1082⟩,⟨Z1790,Z5366,Z1790,Z1790⟩,⟨Z2576,Z5985,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3737,(R Z7180 u13 13),(R u65 Z421 65)⟩,⟨(R Z1234 u96 96),(R Z4973 u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1959,Z5488,Z1959,Z1959⟩,⟨(R u53 Z2763 53),(R Z6250 u13 13),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4092 u79 79),(R Z7384 u13 13),(R u14 Z664 14)⟩,⟨(R u32 Z1395 32),Z5094,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 Z2095 57),Z5659,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),Z6526,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z922,Z4398,Z7633,Z922⟩,⟨Z1570,(R Z5225 u106 106),Z1570,Z1570⟩,⟨(R u111 Z2334 111),(R (R Z5771 u106 106) u124 124),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3341,Z6785,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3357,Z6791,(R u1 Z10 1)⟩,⟨Z938,Z4418,Z7641,Z938⟩,⟨Z1592,(R Z5232 u124 124),Z1592,Z1592⟩,⟨Z2350,(R Z5778 u106 106),Z2350,Z2350⟩⟩,⟨⟨(R u65 Z207 65),Z3589,Z7049,(R u65 Z207 65)⟩,⟨Z1101,Z4678,Z1101,Z1101⟩,⟨Z1814,(R Z5375 u106 106),Z1814,Z1814⟩,⟨Z2601,Z5998,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z430 65),Z3758,Z7190,(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z4991 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z1971 u118 118),Z5495,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u53 Z2817 53),(R Z6266 u13 13),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4110 u79 79) u124 124),Z7398,(R u14 Z669 14)⟩,⟨(R u32 Z1405 32),(R Z5105 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u121 Z2126 121),(R Z5665 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2979 121) 126),Z6545,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,Z6844,(R u65 Z29 65)⟩,⟨Z966,Z4533,Z7703,Z966⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5276 u106 106),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2430 111),(R Z5811 u124 124),(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3637,Z7073,(R Z276 u78 78)⟩,⟨Z1129,(R Z4904 u79 79),Z1129,Z1129⟩,⟨(R u68 Z1851 68),Z5399,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,Z6066,Z2665,Z2665⟩⟩,⟨⟨Z500,Z3801,Z7279,Z500⟩,⟨Z1311,(R (R Z5015 u79 79) u106 106),Z1311,Z1311⟩,⟨Z2007,Z5531,Z2007,Z2007⟩,⟨Z2857,Z6330,Z2857,Z2857⟩⟩,⟨⟨(R (R Z731 u13 13) u47 47),Z4190,Z7434,(R (R Z731 u13 13) u47 47)⟩,⟨Z1476,(R Z5145 u124 124),Z1476,Z1476⟩,⟨Z2189,Z5686,Z2189,Z2189⟩,⟨(R u121 Z3040 121),Z6634,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,Z6905,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),Z4590,Z7783,(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),(R Z5311 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2468 64),Z5838,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R Z332 u79 79),Z3684,Z7109,(R Z332 u79 79)⟩,⟨Z1165,(R Z4929 u79 79),Z1165,Z1165⟩,⟨(R u53 Z1891 53),Z5427,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2715,Z6130,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z554 4),Z3854,(R Z7328 u13 13),(R u4 Z554 4)⟩,⟨Z1339,(R Z5038 u79 79),Z1339,Z1339⟩,⟨Z2038,Z5554,Z2038,Z2038⟩,⟨(R (R Z2911 u118 118) u128 128),Z6410,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4282,Z7457,(R u1 Z814 1)⟩,⟨(R u14 Z1508 14),(R Z5169 u124 124),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2233 111),(R Z5713 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128),Z6737,(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3542,Z6937,(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),Z4646,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1761,(R Z5337 u124 124),Z1761,Z1761⟩,⟨Z2498,Z5865,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z367 68),Z3721,Z7148,(R u68 Z367 68)⟩,⟨Z1211,(R Z4954 u79 79),Z1211,Z1211⟩,⟨Z1942,(R Z5469 u106 106),Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z6198,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3886,(R Z7357 u13 13),(R u68 Z590 68)⟩,⟨Z1375,Z5073,Z1375,Z1375⟩,⟨Z2071,(R Z5574 u124 124),Z2071,Z2071⟩,⟨(R u121 Z2934 121),Z6493,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z890,Z4342,Z7508,Z890⟩,⟨(R u32 Z1559 32),Z5200,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2293 u124 124),(R Z5755 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u64 (R u32 Z3283 32) 64),(R Z6770 u13 13),(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3382,Z6821,(R u1 Z15 1)⟩,⟨Z943,Z4478,Z7663,Z943⟩,⟨(R Z1601 u96 96),Z5249,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u14 Z2357 14),(R Z5785 u106 106),(R u14 Z2357 14),(R u14 Z2357 14)⟩⟩,⟨⟨(R u65 Z214 65),Z3595,(R Z7057 u13 13),(R u65 Z214 65)⟩,⟨Z1107,Z4694,Z1107,Z1107⟩,⟨Z1818,(R Z5381 u106 106),Z1818,Z1818⟩,⟨(R Z2609 u118 118),Z6010,(R Z2609 u118 118),(R Z2609 u118 118)⟩⟩,⟨⟨(R u14 Z446 14),Z3778,Z7197,(R u14 Z446 14)⟩,⟨(R u121 Z1270 121),(R Z4995 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z1976 u118 118),(R Z5500 u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u53 Z2821 53),(R Z6286 u13 13),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 (R Z673 u13 13) 14),Z4126,Z7409,(R u14 (R Z673 u13 13) 14)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5109,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2141,(R (R Z5669 u106 106) u124 124),Z2141,Z2141⟩,⟨(R u57 Z3002 57),Z6561,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3455,Z6870,(R u65 Z33 65)⟩,⟨Z970,(R Z4554 u106 106),Z7710,Z970⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5285,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u111 Z2438 111),Z5818,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z281,Z3644,Z7077,Z281⟩,⟨Z1146,(R Z4909 u79 79),Z1146,Z1146⟩,⟨(R u68 Z1859 68),Z5404,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2671,Z6078,Z2671,Z2671⟩⟩,⟨⟨Z515,Z3808,(R Z7296 u13 13),Z515⟩,⟨Z1317,(R Z5021 u79 79),Z1317,Z1317⟩,⟨(R u111 Z2011 111),(R Z5539 u124 124),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u64 Z2876 64),Z6354,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z4218,Z7438,(R u32 (R u14 Z761 14) 32)⟩,⟨Z1487,(R Z5151 u106 106),Z1487,Z1487⟩,⟨(R Z2214 u47 47),(R Z5690 u124 124),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u64 Z3064 64),Z6666,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3505,(R Z6919 u13 13),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),Z4601,Z7813,(R u68 Z1010 68)⟩,⟨Z1706,(R Z5317 u106 106),Z1706,Z1706⟩,⟨(R u64 Z2473 64),Z5843,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3691,Z7116,(R u4 Z339 4)⟩,⟨Z1177,(R Z4937 u79 79),Z1177,Z1177⟩,⟨(R u117 Z1907 117),Z5445,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6146,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3861,(R Z7335 u13 13),(R u4 Z561 4)⟩,⟨Z1349,(R (R Z5044 u79 79) u124 124),Z1349,Z1349⟩,⟨Z2053,Z5559,Z2053,Z2053⟩,⟨(R u57 Z2918 57),Z6426,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4294,Z7464,(R u65 Z849 65)⟩,⟨(R u14 Z1517 14),(R Z5175 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2243,(R Z5722 u124 124),Z2243,Z2243⟩,⟨(R Z3237 u47 47),Z6742,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3563,Z6972,(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),Z4653,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1765,Z5354,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5958,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3726,Z7161,(R u68 Z377 68)⟩,⟨Z1221,(R (R Z4963 u79 79) u124 124),Z1221,Z1221⟩,⟨Z1948,Z5477,Z1948,Z1948⟩,⟨(R u117 Z2751 117),Z6214,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4056 u79 79),(R Z7365 u13 13),(R (R Z646 u78 78) u79 79)⟩,⟨Z1388,Z5079,Z1388,Z1388⟩,⟨Z2079,Z5580,Z2079,Z2079⟩,⟨(R u121 Z2942 121),Z6502,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z903,Z4366,Z7518,Z903⟩,⟨(R u32 Z1563 32),Z5207,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2318 u13 13) u47 47),(R Z5760 u106 106),(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨Z3319,(R Z6774 u13 13),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z6829,(R u65 Z20 65)⟩,⟨Z948,Z4498,Z7688,Z948⟩,⟨(R u32 Z1607 32),Z5257,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u14 Z2366 14),Z5796,(R u14 Z2366 14),(R u14 Z2366 14)⟩⟩,⟨⟨Z228,Z3616,(R Z7062 u13 13),Z228⟩,⟨Z1114,Z4705,Z1114,Z1114⟩,⟨(R u4 Z1828 4),(R Z5387 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6034,Z2634,Z2634⟩⟩,⟨⟨(R u14 Z459 14),Z3786,Z7216,(R u14 Z459 14)⟩,⟨(R u121 Z1277 121),(R Z5004 u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1984,(R Z5507 u124 124),Z1984,Z1984⟩,⟨(R u117 Z2835 117),Z6305,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z678 14),Z4158,Z7423,(R u14 Z678 14)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨Z2152,Z5674,Z2152,Z2152⟩,⟨(R u57 Z3012 57),Z6594,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3463,(R Z6885 u13 13),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R Z4566 u106 106),Z7719,(R u4 Z980 4)⟩,⟨(R u32 Z1623 32),Z5292,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z5824,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩⟩,⟨⟨Z302,Z3651,Z7084,Z302⟩,⟨Z1154,(R Z4915 u79 79),Z1154,Z1154⟩,⟨(R u68 Z1864 68),(R Z5409 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,(R Z6106 u13 13),Z2690,Z2690⟩⟩,⟨⟨(R Z540 u79 79),Z3829,(R Z7300 u13 13),(R Z540 u79 79)⟩,⟨Z1326,(R Z5028 u79 79),Z1326,Z1326⟩,⟨(R u111 Z2020 111),(R Z5544 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2882,Z6370,Z2882,Z2882⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),Z4238,Z7444,(R u32 (R u14 Z772 14) 32)⟩,⟨(R Z1498 u125 125),Z5157,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u111 Z2220 111),Z5701,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3072,(R Z6715 u13 13),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3530,(R Z6924 u13 13),(R u4 Z154 4)⟩,⟨(R u68 Z1016 68),(R Z4612 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1723,(R Z5324 u124 124),Z1723,Z1723⟩,⟨(R u111 Z2482 111),Z5849,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3707,Z7123,(R u4 Z346 4)⟩,⟨Z1181,(R (R Z4942 u79 79) u106 106),Z1181,Z1181⟩,⟨(R u117 Z1914 117),(R Z5451 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),(R Z6170 u13 13),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3868,(R Z7341 u13 13),(R u68 Z574 68)⟩,⟨Z1366,(R (R Z5051 u79 79) u124 124),Z1366,Z1366⟩,⟨Z2059,Z5565,Z2059,Z2059⟩,⟨(R u57 Z2922 57),Z6453,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z871,Z4309,Z7474,Z871⟩,⟨(R u126 Z1544 126),(R Z5180 u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2264,Z5734,Z2264,Z2264⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6748 u13 13),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3569,Z6988,(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4662 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1787,(R Z5360 u124 124),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5974,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3732,(R Z7176 u13 13),(R u1 Z389 1)⟩,⟨Z1231,(R Z4970 u79 79),Z1231,Z1231⟩,⟨Z1954,Z5484,Z1954,Z1954⟩,⟨(R u53 Z2757 53),(R Z6238 u13 13),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4076 u79 79),(R Z7373 u13 13),(R Z650 u78 78)⟩,⟨Z1392,(R Z5085 u124 124),Z1392,Z1392⟩,⟨Z2083,(R Z5653 u106 106),Z2083,Z2083⟩,⟨Z2946,Z6515,Z2946,Z2946⟩⟩,⟨⟨Z915,Z4386,Z7576,Z915⟩,⟨Z1567,Z5215,Z1567,Z1567⟩,⟨(R u111 Z2322 111),(R Z5767 u106 106),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3335,Z6782,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3422,Z6834,(R u65 Z24 65)⟩,⟨Z956,(R Z4516 u106 106),Z7695,Z956⟩,⟨(R u32 Z1611 32),(R Z5269 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u126 Z2388 126),Z5802,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z251,Z3620,Z7068,Z251⟩,⟨(R Z1125 u118 118),(R Z4712 u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u4 Z1836 4),(R Z5394 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2646,Z6050,Z2646,Z2646⟩⟩,⟨⟨(R Z490 u106 106),Z3794,Z7239,(R Z490 u106 106)⟩,⟨Z1288,(R Z5011 u79 79),Z1288,Z1288⟩,⟨(R Z2002 u47 47),Z5525,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2845 117),Z6314,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z722,Z4169,Z7428,Z722⟩,⟨(R Z1472 u13 13),Z5134,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2159,Z5679,Z2159,Z2159⟩,⟨(R u121 Z3036 121),Z6611,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3488,Z6892,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4578 u106 106) u124 124),Z7754,(R u4 Z987 4)⟩,⟨(R u32 Z1627 32),(R Z5300 u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),(R Z5829 u124 124),(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩⟩,⟨⟨Z310,Z3675,Z7091,Z310⟩,⟨Z1160,(R Z4922 u79 79),Z1160,Z1160⟩,⟨(R u53 Z1883 53),(R Z5416 u124 124),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2695,Z6122,Z2695,Z2695⟩⟩,⟨⟨(R Z545 u79 79),Z3837,(R Z7305 u13 13),(R Z545 u79 79)⟩,⟨Z1335,(R (R Z5033 u79 79) u124 124),Z1335,Z1335⟩,⟨Z2030,(R Z5550 u106 106),Z2030,Z2030⟩,⟨(R (R Z2906 u118 118) u128 128),Z6394,(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4258,Z7451,(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1502 32),Z5164,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2225,(R Z5708 u106 106),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6732 u13 13),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3536,(R Z6928 u13 13),(R u4 Z158 4)⟩,⟨(R u53 Z1033 53),Z4629,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1734,Z5332,Z1734,Z1734⟩,⟨(R u111 Z2489 111),(R Z5857 u124 124),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u4 Z353 4),Z3713,Z7135,(R u4 Z353 4)⟩,⟨(R u32 Z1190 32),(R Z4948 u79 79),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1935,(R Z5461 u124 124),Z1935,Z1935⟩,⟨(R u53 Z2732 53),Z6186,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3882,(R Z7348 u13 13),(R u68 Z583 68)⟩,⟨Z1370,Z5066,Z1370,Z1370⟩,⟨Z2066,(R Z5569 u124 124),Z2066,Z2066⟩,⟨(R u57 Z2929 57),Z6470,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z882,Z4322,Z7481,Z882⟩,⟨(R u32 Z1555 32),Z5189,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5740 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u64 (R u32 Z3273 32) 64),(R Z6766 u13 13),(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨Z175,Z3575,(R Z7037 u13 13),Z175⟩,⟨Z1088,Z4672,Z1088,Z1088⟩,⟨Z1791,Z5369,Z1791,Z1791⟩,⟨Z2581,Z5986,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z422 65),Z3738,(R Z7181 u13 13),(R u65 Z422 65)⟩,⟨Z1235,(R Z4974 u79 79),Z1235,Z1235⟩,⟨Z1961,Z5490,Z1961,Z1961⟩,⟨Z2806,(R Z6253 u13 13),Z2806,Z2806⟩⟩,⟨⟨(R u14 Z665 14),(R Z4094 u79 79),(R Z7386 u13 13),(R u14 Z665 14)⟩,⟨Z1398,Z5095,Z1398,Z1398⟩,⟨(R u57 Z2102 57),(R Z5660 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2954 57),Z6533,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z924,Z4401,Z7634,Z924⟩,⟨Z1571,Z5226,Z1571,Z1571⟩,⟨(R u111 Z2336 111),(R Z5773 u106 106),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3351,Z6786,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3359,Z6802,(R u1 Z12 1)⟩,⟨Z940,(R Z4474 u106 106),Z7643,Z940⟩,⟨Z1594,Z5234,Z1594,Z1594⟩,⟨(R u14 Z2352 14),(R (R Z5780 u106 106) u124 124),(R u14 Z2352 14),(R u14 Z2352 14)⟩⟩,⟨⟨(R u65 Z208 65),Z3591,(R Z7053 u13 13),(R u65 Z208 65)⟩,⟨Z1102,(R Z4682 u124 124),Z1102,Z1102⟩,⟨Z1815,(R Z5376 u106 106),Z1815,Z1815⟩,⟨Z2602,Z6002,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z431 65),Z3760,Z7192,(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R (R Z4992 u79 79) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1973 u118 118),(R Z5496 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u53 Z2818 53),(R Z6270 u13 13),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4112 u79 79) u124 124),Z7399,(R u14 Z670 14)⟩,⟨(R u32 Z1407 32),Z5106,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 Z2128 121),(R Z5666 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2981 121),Z6546,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z6852,(R u65 Z30 65)⟩,⟨Z967,Z4540,Z7706,Z967⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5278,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2432 111),Z5813,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z277,Z3639,Z7074,Z277⟩,⟨Z1134,(R Z4905 u79 79),Z1134,Z1134⟩,⟨(R u68 Z1853 68),(R Z5400 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6070,Z2666,Z2666⟩⟩,⟨⟨Z506,Z3803,(R Z7293 u13 13),Z506⟩,⟨Z1313,(R (R Z5017 u79 79) u106 106),Z1313,Z1313⟩,⟨(R u111 Z2008 111),(R Z5532 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2859,Z6334,Z2859,Z2859⟩⟩,⟨⟨Z758,Z4198,Z7435,Z758⟩,⟨Z1479,(R Z5148 u106 106),Z1479,Z1479⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨(R u121 Z3041 121),Z6646,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3500,Z6913,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4592,Z7787,(R u68 Z1004 68)⟩,⟨(R u65 Z1698 65),Z5313,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2470 64),Z5839,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z333 u79 79),Z3686,Z7110,(R Z333 u79 79)⟩,⟨Z1169,(R Z4930 u79 79),Z1169,Z1169⟩,⟨(R u117 Z1900 117),(R Z5428 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2716 u124 124),Z6134,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3858,(R Z7332 u13 13),(R u4 Z555 4)⟩,⟨Z1340,(R (R Z5039 u79 79) u124 124),Z1340,Z1340⟩,⟨Z2039,Z5555,Z2039,Z2039⟩,⟨(R u57 Z2914 57),Z6414,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4286,Z7459,(R u1 Z817 1)⟩,⟨(R u32 Z1511 32),Z5171,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u111 Z2234 111),(R (R Z5714 u106 106) u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u126 (R (R Z3209 u118 118) u125 125) 126),Z6738,(R u126 (R (R Z3209 u118 118) u125 125) 126),(R u126 (R (R Z3209 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3543,Z6940,(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4649,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1762 u106 106),Z5339,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2506 u128 128),(R Z5867 u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),Z3722,Z7150,(R u68 Z371 68)⟩,⟨Z1212,(R (R Z4956 u79 79) u106 106),Z1212,Z1212⟩,⟨Z1943,(R (R Z5470 u106 106) u124 124),Z1943,Z1943⟩,⟨(R u117 Z2745 117),Z6202,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3889,(R Z7358 u13 13),(R u68 Z592 68)⟩,⟨Z1376,Z5074,Z1376,Z1376⟩,⟨Z2076,Z5576,Z2076,Z2076⟩,⟨(R u121 Z2936 121),Z6494,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z895,Z4346,Z7510,Z895⟩,⟨(R u32 Z1560 32),Z5201,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5756 u106 106),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u64 (R u32 Z3284 32) 64),(R Z6771 u13 13),(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,Z6823,(R u1 Z16 1)⟩,⟨Z944,Z4480,Z7674,Z944⟩,⟨(R (R Z1602 u79 79) u96 96),Z5251,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2359,(R (R Z5787 u106 106) u124 124),Z2359,Z2359⟩⟩,⟨⟨(R u65 Z218 65),Z3596,(R Z7058 u13 13),(R u65 Z218 65)⟩,⟨Z1108,Z4696,Z1108,Z1108⟩,⟨(R u4 Z1822 4),Z5382,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2611 u118 118),Z6014,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u14 Z452 14),Z3780,Z7198,(R u14 Z452 14)⟩,⟨(R u121 Z1271 121),(R Z4998 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1977,Z5502,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z6294,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),Z4142,Z7411,(R u14 (R Z675 u13 13) 14)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5110,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2147,(R Z5671 u106 106),Z2147,Z2147⟩,⟨(R u57 Z3003 57),Z6562,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z6872,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R Z4556 u106 106),Z7713,(R u4 Z973 4)⟩,⟨(R u32 Z1620 32),Z5288,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2439 111),Z5819,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨Z289,Z3645,Z7078,Z289⟩,⟨Z1151,(R (R Z4911 u79 79) u106 106),Z1151,Z1151⟩,⟨(R u68 Z1860 68),(R Z5405 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,Z6082,Z2674,Z2674⟩⟩,⟨⟨Z517,Z3809,(R Z7297 u13 13),Z517⟩,⟨Z1319,(R Z5022 u79 79),Z1319,Z1319⟩,⟨(R u111 Z2012 111),Z5541,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u64 Z2877 64),Z6358,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u14 Z762 14),Z4222,Z7439,(R u14 Z762 14)⟩,⟨(R Z1495 u125 125),(R Z5153 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2215 u47 47),Z5692,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 Z3069 64),Z6682,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3506,(R Z6920 u13 13),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),Z4608,Z7833,(R u68 Z1012 68)⟩,⟨Z1712,Z5319,Z1712,Z1712⟩,⟨(R u64 Z2474 64),(R Z5844 u124 124),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3692,Z7118,(R u4 Z340 4)⟩,⟨Z1178,(R Z4938 u79 79),Z1178,Z1178⟩,⟨(R u117 Z1909 117),Z5446,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),Z6150,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3862,(R Z7337 u13 13),(R u4 Z563 4)⟩,⟨Z1358,(R Z5046 u79 79),Z1358,Z1358⟩,⟨Z2055,Z5561,Z2055,Z2055⟩,⟨(R u57 Z2919 57),Z6430,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4298,Z7466,(R u65 Z851 65)⟩,⟨Z1531,Z5177,Z1531,Z1531⟩,⟨Z2245,Z5725,Z2245,Z2245⟩,⟨(R u111 Z3254 111),Z6743,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3564,Z6973,(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),Z4654,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1770,Z5355,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5962,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3727,Z7165,(R u68 Z378 68)⟩,⟨Z1224,(R Z4965 u79 79),Z1224,Z1224⟩,⟨Z1949,(R Z5478 u124 124),Z1949,Z1949⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),Z6226,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4060 u79 79),(R Z7366 u13 13),(R (R Z647 u78 78) u79 79)⟩,⟨Z1389,Z5080,Z1389,Z1389⟩,⟨Z2080,(R Z5581 u124 124),Z2080,Z2080⟩,⟨(R u121 Z2943 121),Z6510,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z911,Z4380,Z7520,Z911⟩,⟨Z1564,Z5208,Z1564,Z1564⟩,⟨(R (R Z2319 u13 13) u47 47),(R Z5761 u106 106),(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨Z3327,(R Z6775 u13 13),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z6830,(R u65 Z21 65)⟩,⟨Z950,(R Z4502 u124 124),Z7689,Z950⟩,⟨(R u32 Z1608 32),Z5261,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2376,Z5798,Z2376,Z2376⟩⟩,⟨⟨(R u14 Z237 14),Z3617,(R Z7063 u13 13),(R u14 Z237 14)⟩,⟨Z1116,(R Z4709 u124 124),Z1116,Z1116⟩,⟨(R u4 Z1831 4),Z5389,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,(R Z6038 u13 13),Z2635,Z2635⟩⟩,⟨⟨Z464,Z3787,Z7228,Z464⟩,⟨(R u121 Z1279 121),(R Z5005 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1987,(R Z5522 u106 106),Z1987,Z1987⟩,⟨(R u117 Z2836 117),Z6306,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z710,Z4162,Z7424,Z710⟩,⟨Z1469,(R Z5128 u106 106),Z1469,Z1469⟩,⟨Z2154,Z5675,Z2154,Z2154⟩,⟨(R u57 Z3013 57),Z6602,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3464,Z6886,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z4569 u106 106),Z7723,(R u4 Z982 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5294,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u111 (R Z2450 u79 79) 111),(R Z5825 u124 124),(R u111 (R Z2450 u79 79) 111),(R u111 (R Z2450 u79 79) 111)⟩⟩,⟨⟨Z303,Z3671,Z7085,Z303⟩,⟨Z1155,(R (R Z4918 u79 79) u124 124),Z1155,Z1155⟩,⟨Z1871,Z5411,Z1871,Z1871⟩,⟨Z2691,Z6110,Z2691,Z2691⟩⟩,⟨⟨(R Z541 u79 79),Z3830,(R Z7301 u13 13),(R Z541 u79 79)⟩,⟨Z1328,(R Z5029 u79 79),Z1328,Z1328⟩,⟨(R u111 Z2021 111),(R Z5546 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2892,Z6374,Z2892,Z2892⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R Z4242 u124 124),Z7447,(R u32 (R u14 Z774 14) 32)⟩,⟨(R Z1499 u125 125),Z5158,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u111 Z2221 111),(R Z5702 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3076,Z6716,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3531,(R Z6925 u13 13),(R u4 Z155 4)⟩,⟨Z1023,Z4620,Z1023,Z1023⟩,⟨Z1724,Z5326,Z1724,Z1724⟩,⟨(R u111 Z2484 111),(R Z5851 u124 124),(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3708,Z7124,(R u4 Z347 4)⟩,⟨Z1182,(R Z4944 u79 79),Z1182,Z1182⟩,⟨(R u117 Z1917 117),Z5453,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z6174,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3875,(R Z7343 u13 13),(R u68 Z577 68)⟩,⟨Z1367,(R Z5053 u79 79),Z1367,Z1367⟩,⟨Z2060,Z5566,Z2060,Z2060⟩,⟨(R u57 Z2926 57),Z6458,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z873,Z4310,Z7475,Z873⟩,⟨(R (R Z1547 u78 78) u96 96),Z5182,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2266,(R Z5735 u124 124),Z2266,Z2266⟩,⟨(R u64 Z3269 64),Z6749,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3570,Z7005,(R u68 Z172 68)⟩,⟨Z1070,(R Z4663 u124 124),Z1070,Z1070⟩,⟨Z1788,Z5362,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5978,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3733,(R Z7177 u13 13),(R u65 Z415 65)⟩,⟨(R Z1232 u96 96),(R Z4971 u79 79),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1955,(R Z5485 u124 124),Z1955,Z1955⟩,⟨(R u53 Z2759 53),(R Z6246 u13 13),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4082 u79 79) u106 106),(R Z7379 u13 13),(R Z651 u79 79)⟩,⟨Z1393,Z5087,Z1393,Z1393⟩,⟨(R u57 Z2086 57),Z5654,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2948 57),Z6517,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z916,Z4392,Z7586,Z916⟩,⟨Z1568,Z5221,Z1568,Z1568⟩,⟨(R u111 Z2323 111),(R Z5768 u106 106),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3337,Z6783,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,Z6835,(R u65 Z25 65)⟩,⟨Z958,Z4520,Z7698,Z958⟩,⟨(R u32 Z1612 32),(R Z5270 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5804 u124 124),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨Z264,Z3632,Z7070,Z264⟩,⟨(R Z1126 u118 118),Z4718,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u4 Z1837 4),Z5396,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2649,Z6054,Z2649,Z2649⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3797,Z7261,(R (R Z491 u78 78) u106 106)⟩,⟨Z1302,(R (R Z5012 u79 79) u106 106),Z1302,Z1302⟩,⟨(R Z2003 u47 47),Z5527,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2846 117),Z6318,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z728 u13 13) u47 47),Z4174,Z7429,(R (R Z728 u13 13) u47 47)⟩,⟨(R Z1473 u13 13),(R Z5135 u124 124),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2160,Z5680,Z2160,Z2160⟩,⟨(R u121 Z3037 121),Z6614,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3489,Z6897,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R Z4585 u106 106),Z7764,(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),Z5306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5832 u124 124),Z2454,Z2454⟩⟩,⟨⟨Z317,Z3677,Z7095,Z317⟩,⟨Z1161,(R Z4923 u79 79),Z1161,Z1161⟩,⟨(R u53 Z1885 53),(R Z5421 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2698,Z6125,Z2698,Z2698⟩⟩,⟨⟨Z546,Z3839,(R Z7316 u13 13),Z546⟩,⟨Z1336,(R Z5035 u79 79),Z1336,Z1336⟩,⟨Z2032,Z5551,Z2032,Z2032⟩,⟨(R (R Z2907 u118 118) u128 128),Z6402,(R (R Z2907 u118 118) u128 128),(R (R Z2907 u118 118) u128 128)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4266,Z7454,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5165,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u111 Z2226 111),(R Z5709 u106 106),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u126 Z3203 126),Z6733,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3538,Z6934,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),Z4632,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1735,Z5333,Z1735,Z1735⟩,⟨Z2491,Z5859,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z361 68),Z3715,Z7141,(R u68 Z361 68)⟩,⟨(R u32 Z1191 32),(R (R Z4949 u79 79) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1937,(R Z5465 u106 106),Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6190,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3883,(R Z7349 u13 13),(R u68 Z586 68)⟩,⟨Z1372,Z5067,Z1372,Z1372⟩,⟨Z2067,Z5571,Z2067,Z2067⟩,⟨(R u121 Z2930 121),Z6474,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z885,(R Z4330 u106 106),Z7484,Z885⟩,⟨(R u32 Z1556 32),(R Z5191 u124 124),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2290 u106 106),(R Z5747 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 (R u32 Z3274 32) 64),(R Z6767 u13 13),(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3577,Z7038,(R u1 Z176 1)⟩,⟨Z1097,Z4673,Z1097,Z1097⟩,⟨Z1799,(R Z5370 u124 124),Z1799,Z1799⟩,⟨Z2582,Z5989,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z424 65),Z3739,(R Z7182 u13 13),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R Z4975 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1963,(R Z5491 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2807 53),(R Z6254 u13 13),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4096 u79 79),(R Z7388 u13 13),(R u14 Z666 14)⟩,⟨(R u32 Z1401 32),Z5096,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u121 Z2121 121),Z5662,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2955 57),Z6537,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z926,Z4403,Z7635,Z926⟩,⟨Z1572,Z5227,Z1572,Z1572⟩,⟨(R Z2346 u125 125),(R Z5774 u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35788 ok35788)
