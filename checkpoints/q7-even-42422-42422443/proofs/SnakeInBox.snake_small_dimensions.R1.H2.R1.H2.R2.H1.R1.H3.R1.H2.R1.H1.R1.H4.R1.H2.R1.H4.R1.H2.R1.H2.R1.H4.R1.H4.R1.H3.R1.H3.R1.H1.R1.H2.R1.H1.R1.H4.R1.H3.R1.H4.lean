import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s36917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 6936804525309719674918) (lf 90117)) (node (lf 95119098552483) (lf 1008923973335646294) (lf 95119098552483) (lf 95119098552483)) (node (lf 15369543875) (lf 9372026952319524274228) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 15235153968) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1384593) (lf 3359067) (lf 8560226106682844512324) (lf 1384593)) (node (lf 11745452171) (lf 95663551791132) (lf 11745452171) (lf 11745452171)) (node (lf 61029271347279) (lf 8855401038958056620110) (lf 61029271347279) (lf 61029271347279)) (node (lf 1958059) (lf 666609714825691148) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 94567060045852) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1135032458745249820) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 675621312126959636) (lf 958563) (lf 958563))) (node (node (lf 12550627467) (lf 98964972421172) (lf 12550627467) (lf 12550627467)) (node (lf 34638576115739) (lf 9297996778346138517550) (lf 34638576115739) (lf 34638576115739)) (node (lf 191321466421276) (lf 1022439171270885398) (lf 191321466421276) (lf 191321466421276)) (node (lf 14093884496544902529086) (lf 118757322850326) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597573) (lf 3408183) (lf 101166881374256) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 138546787336199) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7896134315035445444742) (lf 123151745499190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1130522266342981692) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 97318390243469) (lf 1135006070465789980) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945487) (lf 9298194954321929224270) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974509) (lf 7305649320498383061004) (lf 1974509) (lf 1974509))) (node (node (lf 83417800140907063963435012) (lf 125351036682247) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1022420478901846028) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056371) (lf 8191093040436098662420) (lf 2056371) (lf 2056371))) (node (node (lf 2214830093) (lf 113258623778870) (lf 2214830093) (lf 2214830093)) (node (lf 33539064504365) (lf 8486511175887282241582) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 1044959918455324698) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 828746997992718362) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3309887) (lf 936849882932035640) (lf 1155205)) (node (lf 7046766631) (lf 1080989263820882020) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 1144046255204073526) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 1022425980218163268) (lf 15638257893) (lf 15638257893))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34637770711055) (lf 1026922976333217820) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 9298185951520720978006) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735119) (lf 7674512145478718750734) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 810742494416699399) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 8855364991469339918380) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 1022425976594284558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023655) (lf 103364025614356) (lf 2023655) (lf 2023655))) (node (node (lf 87971266216078) (lf 139646903238710) (lf 87971266216078) (lf 87971266216078)) (node (lf 139100906021037) (lf 837768492777685044) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288977) (lf 747687706351681572) (lf 6510288977) (lf 6510288977)) (node (lf 3260687) (lf 828750296527601696) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335889) (lf 3408207) (lf 114361826410556) (lf 335889)) (node (lf 15637881001) (lf 94561624227868) (lf 15637881001) (lf 15637881001)) (node (lf 1663115) (lf 1144016568389943354) (lf 1663115) (lf 1663115)) (node (lf 893003) (lf 15235481688) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 3416479) (lf 2214731789) (lf 2214731789)) (node (lf 1071952929991475342) (lf 1035945568885194780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16175079633) (lf 1144039658134208602) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 8191147080333092323342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393365) (lf 810743599498428462) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9298185928430976794668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 1022435872601735188) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 6936723451720333836310) (lf 1040507) (lf 1040507))) (node (node (lf 15100813465) (lf 963883578881130574) (lf 15100813465) (lf 15100813465)) (node (lf 12617973936) (lf 1008905279020679220) (lf 12617973936) (lf 12617973936)) (node (lf 827491) (lf 137999849865254) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 7305658340891777351716) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3457325) (lf 846767993571999782) (lf 155655)) (node (lf 99517413531813) (lf 1135024762902249558) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1008908577555300406) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 124806918291512) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1646761) (lf 3490139) (lf 122059079008326) (lf 1646761)) (node (lf 1417261) (lf 1080959575597105180) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 1026933971449757774) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056363) (lf 6051207673089068548108) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 98964972404764) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 1144040757645852700) (lf 16174686353) (lf 16174686353)) (node (lf 14564237461) (lf 9372081023002843512934) (lf 14564237461) (lf 14564237461)) (node (lf 974931) (lf 6493947549655459119124) (lf 974931) (lf 974931))) (node (node (lf 33537319477275) (lf 98964972716084) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550600218) (lf 9298086850338686091310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034775) (lf 1022405086678351898) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204511772910) (lf 8191075029336124031002) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1204363) (lf 3178809) (lf 11811668016) (lf 1204363)) (node (lf 127004935774371) (lf 1026943869269082208) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486466157489704943750) (lf 138546787336246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1044959920737026108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624369291) (lf 3424613) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 117653515976732) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491847) (lf 9372081009808703979598) (lf 131406606491847) (lf 131406606491847)) (node (lf 15906676909) (lf 747674508118507532) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876947) (lf 131950321729564) (lf 10268876947) (lf 10268876947)) (node (lf 33538661720085) (lf 9371756731943835041836) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 1022435872064864268) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1126035161941164210) (lf 7674593213570546450452) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 4093878293) (lf 8926216246) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860077) (lf 8486529190285791756334) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114603743) (lf 1022408385615937568) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 103364428267546) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3195205) (lf 114361557975096) (lf 1105927)) (node (lf 3825606697) (lf 1144039658738401380) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 8855364999165921312826) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 1022435875957178438) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593105863866925062) (lf 3482023) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318524510375) (lf 1144016568389681180) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716465226540187664) (lf 9371981935014948159574) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 7305586271203111387150) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893719) (lf 927836090164428844) (lf 5972893719) (lf 5972893719)) (node (lf 828761849185206420) (lf 8855401020266358947884) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061472918) (lf 1044959917650018318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 108861583835156) (lf 16577781975) (lf 16577781975))) (node (node (lf 122056529330318) (lf 102263641817146) (lf 122056529330318) (lf 122056529330318)) (node (lf 139100905971885) (lf 9297996781644673400884) (lf 139100905971885) (lf 139100905971885)) (node (lf 12986944728738332016672) (lf 124805576114212) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227925) (lf 8560136014899087638560) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598057) (lf 3178833) (lf 122058407919676) (lf 598057)) (node (lf 3959791659) (lf 94564040146972) (lf 3959791659) (lf 3959791659)) (node (lf 14027366541) (lf 9371954898024021098554) (lf 14027366541) (lf 14027366541)) (node (lf 909355) (lf 16846143582) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672337) (lf 123151745499164) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 1135039055815114842) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 8191201123528620867598) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14564139161) (lf 963865986829303854) (lf 14564139161) (lf 14564139161)) (node (lf 1405154423310975000) (lf 9372080991117006307372) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777865) (lf 16845537300) (lf 1777865) (lf 1777865)) (node (lf 2089211) (lf 8191147084731138834454) (lf 2089211) (lf 2089211))) (node (node (lf 87650737709102135901454371) (lf 1008919575289135182) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103366442483872) (lf 1135006070466101300) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 1022439172344627238) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 828752495550857252) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 999890383050096678) (lf 548875)) (node (lf 8412490009117514285188) (lf 123154362794074) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 113255738097718) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029808136231) (lf 1022439173552586808) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812045835) (lf 3244381) (lf 127558247841886) (lf 1812045835)) (node (lf 59926672416781) (lf 837768490630152220) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 1144027563506221134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194661) (lf 84671790792716) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 102263507337244) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 783720896786710572) (lf 3959857203) (lf 3959857203)) (node (lf 14094467220) (lf 1022398488668962828) (lf 14094467220) (lf 14094467220)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987))) (node (node (lf 1946378261) (lf 1035926879268028468) (lf 1946378261) (lf 1946378261)) (node (lf 103916399648923) (lf 9298122879135705120814) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701911) (lf 1022418280818081818) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162371) (lf 6494001596149522546714) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3309881) (lf 114361021104176) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1080987064797626464) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286983) (lf 1080987063388209206) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 124807857881150) (lf 1908841) (lf 1908841))) (node (node (lf 9887580933094851559428) (lf 3424615) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707655931444491223180) (lf 126450682740764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 1080981565830021206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 846753699920838668) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 138547391594524) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 1144008871808253996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653084887) (lf 16845471756) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023543) (lf 8191147083631627206676) (lf 2023543) (lf 2023543))) (node (node (lf 14966595739) (lf 125353251864630) (lf 14966595739) (lf 14966595739)) (node (lf 68723570810909) (lf 9371981913024715604014) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621446862) (lf 1022425977802244128) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195149) (lf 122056126218266) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3342661) (lf 936852081955291196) (lf 581639)) (node (lf 11879653543) (lf 1144040758250029158) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 8855401027962940342330) (lf 15638077641) (lf 15638077641)) (node (lf 132506789388489) (lf 16845946950) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892706443) (lf 3473779) (lf 13892706443) (lf 13892706443)) (node (lf 131403519221903) (lf 1026933971449659420) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206735) (lf 1026943867054456922) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 6493947546356924235790) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825475609) (lf 1026915281966759980) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 1026915279752085548) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691792317210438467608) (lf 1022401787740766228) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 15638143161) (lf 6051225692985136201750) (lf 15638143161) (lf 15638143161))) (node (node (lf 10625756950164750401552) (lf 1026922978682372154) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 8486430114392524308532) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1022439172210409508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162391) (lf 8191291205416773091360) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3342673) (lf 13288128574) (lf 1253511)) (node (lf 3959775267) (lf 1080958476085461020) (lf 3959775267) (lf 3959775267)) (node (lf 1062963874826322060) (lf 9371972912422530613306) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1958125) (lf 639588117061419020) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3473791) (lf 11879456911) (lf 11879456911)) (node (lf 11879702701) (lf 138546787336220) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 8855464099248444571744) (lf 5839151171) (lf 5839151171)) (node (lf 132506789224625) (lf 8191246159524894654478) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 1026916381612605486) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622761) (lf 9371756733043346669614) (lf 12416622761) (lf 12416622761)) (node (lf 6376087579) (lf 1022408384944848918) (lf 6376087579) (lf 6376087579)) (node (lf 16980590828) (lf 101165136543766) (lf 16980590828) (lf 16980590828))) (node (node (lf 11476983971) (lf 1080977169192976462) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8855446060660679245876) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1022418282294476848) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 103365099356196) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 126452897726554) (lf 1368103) (lf 1368103)) (node (lf 118211393151171) (lf 1008923970718318646) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1022425979681292348) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9597722763) (lf 3277151) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 1008905279020367900) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609573945543) (lf 9298167932724164952142) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 87970325725196) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161240211) (lf 117656804573212) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 9371729710346070769708) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1022407284762116108) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 8560009907512451268628) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 1135006071204577332) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486385306) (lf 1080959575597465646) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 69825364451407) (lf 1022425977399590938) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293443) (lf 792718200973688858) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106501) (lf 3473723) (lf 846777889176649784) (lf 106501)) (node (lf 1384489) (lf 1144037459580928096) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1135032458745249846) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 138003608223806) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11610988683) (lf 3359083) (lf 11610988683) (lf 11610988683)) (node (lf 1433647) (lf 927843783054671900) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 8486511197877514797142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 9395748876) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238889312262) (lf 139647037456412) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103915996995733) (lf 8855274919476792344620) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 1022407284896333838) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 101165002326036) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111055) (lf 138546787041285) (lf 10403111055) (lf 10403111055)) (node (lf 12685107373) (lf 98962086740020) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 1044959918857977888) (lf 6510338081) (lf 6510338081)) (node (lf 3326221) (lf 6789149504627947126816) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1630343) (lf 3260743) (lf 8191237177614407335996) (lf 1630343)) (node (lf 12416524453) (lf 1144052852743716988) (lf 12416524453) (lf 12416524453)) (node (lf 6107521091) (lf 1026922976333479994) (lf 6107521091) (lf 6107521091)) (node (lf 16175145161) (lf 15235416144) (lf 16175145161) (lf 16175145161))) (node (node (lf 1140973581) (lf 3187075) (lf 1140973581) (lf 1140973581)) (node (lf 1071953480082866342) (lf 1144027563506122780) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 132506252353743) (lf 1144037459110920282) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 6125057700878335901710) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855654) (lf 8486511174787770613804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 1022418280415428628) (lf 14564384969) (lf 14564384969)) (node (lf 135255501242552) (lf 6789122477532624715798) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10625756950164750401552) (lf 1135009369605242938) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685090977) (lf 8265105214304626065460) (lf 12685090977) (lf 12685090977)) (node (lf 123709957996704) (lf 1022413883576811558) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293463) (lf 122056528871456) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3178841) (lf 1044957166320730174) (lf 1253509)) (node (lf 12550774955) (lf 95661135872028) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)) (node (lf 1941675) (lf 5903624713299868942348) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 126452897726469) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 1080987063388209180) (lf 16174686383) (lf 16174686383)) (node (lf 1761491) (lf 9298194964217533874272) (lf 1761491) (lf 1761491)) (node (lf 1085498367919390896) (lf 8560289127390813863950) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404368996933625331722) (lf 1135002772535476270) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1531963) (lf 1135002771930923054) (lf 1531963) (lf 1531963)) (node (lf 8389402715) (lf 1130506870629826582) (lf 8389402715) (lf 8389402715)) (node (lf 2089087) (lf 936831191234363414) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 1144027564110495822) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1022435874480783408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 122056797306916) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 828753595062485030) (lf 155653)) (node (lf 99517413499043) (lf 1026938371710943318) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646789) (lf 9372080995515052818484) (lf 1646789) (lf 1646789)) (node (lf 1062977070778040516) (lf 11812167728) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1646737) (lf 3391835) (lf 122058944790596) (lf 1646737)) (node (lf 12550758563) (lf 1008901980485435420) (lf 12550758563) (lf 12550758563)) (node (lf 52232238784527) (lf 9298122896727891165262) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 7231790286609372577804) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 95666437472284) (lf 1543675923) (lf 1543675923)) (node (lf 16174686381) (lf 1144039658134208540) (lf 16174686381) (lf 16174686381)) (node (lf 14564352197) (lf 9372026978707803340900) (lf 14564352197) (lf 14564352197)) (node (lf 958547) (lf 7674521155976508391444) (lf 958547) (lf 958547))) (node (node (lf 102264984453258) (lf 837768495663366196) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576050203) (lf 7896134300734210031662) (lf 34638576050203) (lf 34638576050203)) (node (lf 1567320846489042972) (lf 1044959918186889238) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 14093884496544902398014) (lf 122055857782806) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3424567) (lf 8191201142220318539824) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 138547525812314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486430125394151096454) (lf 125351037190198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 999902478013808700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 1144013269854748700) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405666967695) (lf 9371981930616901648462) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177901) (lf 8191093036038052151308) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182728842672787832836) (lf 125353386082332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286629) (lf 8412526040109193527340) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232641372183) (lf 124803965501452) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 90169885884436) (lf 1859795) (lf 1859795))) (node (node (lf 4093911069) (lf 113258757996598) (lf 4093911069) (lf 4093911069)) (node (lf 33539064504349) (lf 8855446057362144362542) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321431) (lf 15234973722) (lf 15101321431) (lf 15101321431)) (node (lf 3178761) (lf 101165404979226) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3350935) (lf 999900278654746680) (lf 1220741)) (node (lf 3288670245) (lf 1135032459349426276) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 1144052852273938486) (lf 14027399367) (lf 14027399367)) (node (lf 128108608659657) (lf 15235317828) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9961593089371192508422) (lf 3408241) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 1035930175722176540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192777) (lf 9371972927815693402198) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735087) (lf 8191020979543525720078) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910037) (lf 810742499986800684) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 9298086849239174463532) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 1022431474152505358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023639) (lf 999880487445446676) (lf 2023639) (lf 2023639))) (node (node (lf 999887088542466190) (lf 139647037456438) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12685058221) (lf 8264979113515059462196) (lf 12685058221) (lf 12685058221)) (node (lf 6510288929) (lf 1022413883442593828) (lf 6510288929) (lf 6510288929)) (node (lf 3326223) (lf 101165807632416) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598033) (lf 3440975) (lf 8191327249606954909756) (lf 598033)) (node (lf 8560118009301034123428) (lf 837764092583575580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893198019) (lf 8412724206189379584058) (lf 13893198019) (lf 13893198019)) (node (lf 892971) (lf 16846094424) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1080981565829988380) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 1080990361923141722) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 96766553096206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563877013) (lf 95666437537838) (lf 14563877013) (lf 14563877013)) (node (lf 1405154423445291032) (lf 8855473077860397006892) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101272265) (lf 1022439171136667668) (lf 15101272265) (lf 15101272265)) (node (lf 1007707) (lf 7305658333195195957270) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 963883579015348302) (lf 15100813457) (lf 15100813457)) (node (lf 12617973920) (lf 1026919677798596660) (lf 12617973920) (lf 12617973920)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 91270471270436) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3522861) (lf 103365233573926) (lf 548871)) (node (lf 125906229469349) (lf 1144031962022789206) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1026922976333217846) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062975421309026468) (lf 1022425979412856888) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7379454317793767374980) (lf 3539291) (lf 118761215164496) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1135002771930857500) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 1035941170838716494) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 5903651734897633214476) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 98959536390151) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1135039055815114780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14497235140) (lf 9372081028500401651824) (lf 14497235140) (lf 14497235140)) (node (lf 974899) (lf 6936669407425293664276) (lf 974899) (lf 974899))) (node (node (lf 2214830107) (lf 1008905281503756340) (lf 2214830107) (lf 2214830107)) (node (lf 94905178115550791936065562) (lf 9371873826633658515502) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 1022407285701640218) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204511772894) (lf 87971265249306) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1335435) (lf 3211577) (lf 107763951239216) (lf 1335435)) (node (lf 127005338443943) (lf 1026943869403299936) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 139646433181750) (lf 1646665) (lf 1646665)) (node (lf 8781695141208057757862) (lf 12617277500) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7453250302387237781643) (lf 3457381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 6040240156) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439662223) (lf 1008923970718351446) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072813) (lf 8191147079233580695564) (lf 2072813) (lf 2072813))) (node (node (lf 12147925139) (lf 131948911755271) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 837764092583657516) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 1022439170599796748) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566565) (lf 91269397528596) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878285) (lf 9060433974) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860061) (lf 9371972905825460846638) (lf 68723570860061) (lf 68723570860061)) (node (lf 14967038159) (lf 1022413883174158368) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 10335272986) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3227973) (lf 118759604551736) (lf 122887)) (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 9298086856935755857978) (lf 14564270277) (lf 14564270277)) (node (lf 15638257865) (lf 1022439174492110918) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745239183) (lf 3359091) (lf 11745239183) (lf 11745239183)) (node (lf 97318524510351) (lf 963883575726948380) (lf 97318524510351) (lf 97318524510351)) (node (lf 101553901350691461298454544) (lf 9298239994716249522262) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 8191029986742780477454) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214797333) (lf 963864887183458348) (lf 2214797333) (lf 2214797333)) (node (lf 846776247694688404) (lf 9298122878036193493036) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 15234875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798361) (lf 114359142055956) (lf 16577798361) (lf 16577798361))) (node (node (lf 122056126677134) (lf 1008908580038639674) (lf 122056126677134) (lf 122056126677134)) (node (lf 1135011022429913260) (lf 9371783757939645825076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123710025179345) (lf 1022425978070679588) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277077) (lf 103364830920736) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 127555966140476) (lf 79791760605869320014184452)) (node (lf 3154468899) (lf 1008900880973791260) (lf 3154468899) (lf 3154468899)) (node (lf 15906513037) (lf 8486529196882861523002) (lf 15906513037) (lf 15906513037)) (node (lf 811051) (lf 15571116136) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 125351037190172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906933904) (lf 1144046255204073562) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074449) (lf 103363622961166) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7969822190145161576596) (lf 95666572050478) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 810743596478529582) (lf 12416622761) (lf 12416622761)) (node (lf 1777817) (lf 1022401787874983958) (lf 1777817) (lf 1777817)) (node (lf 2056379) (lf 96767089967126) (lf 2056379) (lf 2056379))) (node (node (lf 11208532131) (lf 1026933973664432206) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1144013269855060020) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1044959919260631078) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 101166076067876) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3178801) (lf 11140579366) (lf 286739)) (node (lf 8412526037914533249156) (lf 125353251864666) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520195) (lf 1008919572671742006) (lf 127007083520195) (lf 127007083520195)) (node (lf 65427854647335) (lf 1044959920468590648) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812062219) (lf 3342685) (lf 1812062219) (lf 1812062219)) (node (lf 33538124849165) (lf 927840484519739420) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300615) (lf 8412724217184495861838) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 6936696424625011425292) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 102263641554972) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 6862972516317008347180) (lf 3959873587) (lf 3959873587)) (node (lf 14497120404) (lf 1022399588180606988) (lf 14497120404) (lf 14497120404)) (node (lf 111830139851395718072385586) (lf 6936696429023057936404) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 1035926879402246196) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 9371909855430677545006) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 1022420479841370138) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 747682204699901978) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3359035) (lf 118759067680816) (lf 1597603)) (node (lf 1035920284480454790) (lf 1080987064931844192) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 1135030259721961526) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 124808529051710) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 131948911968284) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 1135024762163773526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211047) (lf 8191201122429109239820) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632912558071889926) (lf 138546786828295) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103916265447603) (lf 7600896322462261133356) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881943) (lf 1022398488803180558) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 96766955749396) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805764239) (lf 126452763508790) (lf 10805764239) (lf 10805764239)) (node (lf 68723570745373) (lf 9298239972726016966702) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1022431475360464928) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 127553684439066) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3162439) (lf 999902477678002236) (lf 1171591)) (node (lf 12416524455) (lf 1135039056419192944) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 9298122885732774887482) (lf 15638143177) (lf 15638143177)) (node (lf 132506789388457) (lf 1022435876628267088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892968591) (lf 3539315) (lf 13892968591) (lf 13892968591)) (node (lf 96218744414351) (lf 1035941170838618140) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948559) (lf 1035951066443415642) (lf 16174948559) (lf 16174948559)) (node (lf 16040911023) (lf 693632412101591054) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 1035922481221517356) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 1080958476085837868) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549287205854838808) (lf 1022405086275698708) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16510681304) (lf 7674539171474529533974) (lf 16510681304) (lf 16510681304))) (node (node (lf 1297089471455658008) (lf 1035930177802911802) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 69823216672815) (lf 8855364995867386429492) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958062288) (lf 1044959919126413348) (lf 123709958062288) (lf 123709958062288)) (node (lf 3211543) (lf 114359947362336) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3408215) (lf 999913472794427454) (lf 1384583)) (node (lf 3959775243) (lf 1135001672419213340) (lf 3959775243) (lf 3959775243)) (node (lf 129756332376204) (lf 9298194943326812946490) (lf 129756332376204) (lf 129756332376204)) (node (lf 1941731) (lf 8190993956846249820172) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3506559) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 139646433181724) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 9298185957018279116896) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587536) (lf 108861181181966) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50031738707987) (lf 1035923580733145134) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 95663551856686) (lf 12416622745) (lf 12416622745)) (node (lf 6107586587) (lf 1022413882503069718) (lf 6107586587) (lf 6107586587)) (node (lf 139105000063164) (lf 846759197478977558) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12013854883) (lf 1135020364721520718) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9298167918430513791028) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 124806381420592) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 999889283538468900) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 118758396592166) (lf 1138821)) (node (lf 56628540153895) (lf 131950455947354) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486173379) (lf 1035945568885194806) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 1022431477239513148) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 1026919677798285340) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967751) (lf 9371954909019137376334) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389500973) (lf 6125057699778824273932) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 9060433948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 6862999537914772619308) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1022408384273760268) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023603) (lf 87970862596116) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 1144013270325116980) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224218816401005428890) (lf 1135002771931217966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364418639) (lf 1022431474957811738) (lf 69825364418639) (lf 69825364418639)) (node (lf 3416479) (lf 7674638252865355120666) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3506491) (lf 7969840217733447778360) (lf 172037)) (node (lf 2751782949) (lf 1144037459715145824) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1144039658134208566) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 127558583386174) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11611021453) (lf 3391851) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 963872580610506780) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 8855446079352376918102) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 114358605185036) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429659287) (lf 783720902088310828) (lf 14429659287) (lf 14429659287)) (node (lf 99517816152213) (lf 9297996777246626889772) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1022408384407977998) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 846758097967349780) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966546583) (lf 138547391594550) (lf 14966546583) (lf 14966546583)) (node (lf 16980091067) (lf 1008905279020384308) (lf 16980091067) (lf 16980091067)) (node (lf 53332690018385) (lf 15235022880) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 747685503234785312) (lf 3162383) (lf 3162383)))) (node (node (node (lf 139271) (lf 3293511) (lf 107764756545596) (lf 139271)) (node (lf 15637749925) (lf 1144052852877934716) (lf 15637749925) (lf 15637749925)) (node (lf 6107521035) (lf 1035930175722438714) (lf 6107521035) (lf 6107521035)) (node (lf 16175145129) (lf 16846028880) (lf 16175145129) (lf 16175145129))) (node (node (lf 2214731791) (lf 3219847) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 117653784674332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595473) (lf 1035953265466703962) (lf 132505178595473) (lf 132505178595473)) (node (lf 9372026984762097385646) (lf 8191093037137563779086) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730989123407855638) (lf 8855446056262632734764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777879) (lf 1022420479438716948) (lf 1777879) (lf 1777879)) (node (lf 15571026104) (lf 720658407912374294) (lf 15571026104) (lf 15571026104))) (node (node (lf 1319065) (lf 1135009369739460666) (lf 1319065) (lf 1319065)) (node (lf 12685025441) (lf 8855401024664405458996) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 1022418281623388198) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326231) (lf 6789149506826970382372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3227993) (lf 14898937918) (lf 1384581)) (node (lf 11611234443) (lf 837765192095219740) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784587) (lf 963883575995449422) (lf 52232238784587) (lf 52232238784587)) (node (lf 1958115) (lf 6051198665889813790732) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 131950455947269) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849681) (lf 1135030259721961500) (lf 132503030849681) (lf 132503030849681)) (node (lf 1728707) (lf 9371981940512506298464) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 122055320911886) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10404369013426366930962) (lf 1135002772669693998) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 34638710399003) (lf 1144009971319881774) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510305309) (lf 1022425977131155478) (lf 6510305309) (lf 6510305309)) (node (lf 69826975096895) (lf 999881586957074454) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 88253503491431971867082756) (lf 117656670388310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459205866317692932) (lf 8855473082258443518004) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 107598678076773038304280612) (lf 1022439173015715888) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162407) (lf 792724798043455526) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3375405) (lf 7674674288259443916838) (lf 548869)) (node (lf 125905692565667) (lf 1080981567239487574) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 963872580610506806) (lf 15369576645) (lf 15369576645)) (node (lf 1062977070778040484) (lf 16845766704) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1384601) (lf 3440987) (lf 8560226107782356140102) (lf 1384601)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 52232104534087) (lf 9371909873022863589454) (lf 52232104534087) (lf 52232104534087)) (node (lf 1859755) (lf 8191020978444014092300) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 95666571690012) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1080990361923141660) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564352149) (lf 9372081021903331885156) (lf 14564352149) (lf 14564352149)) (node (lf 958515) (lf 82473304375316) (lf 958515) (lf 958515))) (node (node (lf 18143888236565) (lf 927840488210939956) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 927837186790375470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 191323345518620) (lf 15234940950) (lf 191323345518620) (lf 191323345518620)) (node (lf 14093884496544365527102) (lf 6493974574551758274586) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3473719) (lf 103365904662576) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 139646903238746) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 126450683035702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 1022439173821022268) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3375461) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 102258474139676) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609439695047) (lf 9298239990318203011150) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484325) (lf 90169349013516) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 126450682527751) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286613) (lf 8855247897879028072492) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 1022425976460066828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 6789149498030877360148) (lf 1859763) (lf 1859763))) (node (node (lf 33537050976269) (lf 117656670355510) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 9298167915131978907694) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 16845586458) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 846761396502233114) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3547567) (lf 12348538936) (lf 1351813)) (node (lf 3825541157) (lf 1135032459483644004) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 927843783860142138) (lf 14564270279) (lf 14564270279)) (node (lf 16175145191) (lf 16845930564) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 1080966172666970140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 8855473100950141190230) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449731119) (lf 81373390077966) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214797335) (lf 94566925910060) (lf 2214797335) (lf 2214797335)) (node (lf 846777897163571364) (lf 963864884297777196) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798002144061571222) (lf 1022435872199081998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 9932619796) (lf 17114783975) (lf 17114783975))) (node (node (lf 122056529363094) (lf 927843786745823290) (lf 122056529363094) (lf 122056529363094)) (node (lf 16980091061) (lf 8412553066105004310580) (lf 16980091061) (lf 16980091061)) (node (lf 6510223393) (lf 1022418281489170468) (lf 6510223393) (lf 6510223393)) (node (lf 3178773) (lf 846764695037116448) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335897) (lf 3457359) (lf 118759872987196) (lf 335897)) (node (lf 1400875) (lf 927836086473162780) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 8855446063959214129210) (lf 13893197963) (lf 13893197963)) (node (lf 909411) (lf 1044959923018727518) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 1135024762163740700) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948497) (lf 1135033558256894042) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510992432) (lf 8191183109130111352846) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416458905) (lf 95666571755566) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 9298239971626505338924) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843417) (lf 1044959918052671508) (lf 1843417) (lf 1843417)) (node (lf 1007675) (lf 7674593214670058078230) (lf 1007675) (lf 1007675))) (node (node (lf 1335331) (lf 113258623877198) (lf 1335331) (lf 1335331)) (node (lf 12617908384) (lf 1035926877187555380) (lf 12617908384) (lf 12617908384)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 8191147092427720228900) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 882796790993633318) (lf 155659)) (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1135009369000722486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1022431476971077688) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3178845) (lf 122059750096976) (lf 1138699)) (node (lf 26941055082509) (lf 1144009971319816220) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 1080977167783510094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023323630321834) (lf 6936669403027247153164) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 98965106622492) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1144046255204073500) (lf 1466419) (lf 1466419)) (node (lf 14497235092) (lf 127558583541864) (lf 14497235092) (lf 14497235092)) (node (lf 811091) (lf 8191048004439824875540) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 1026919680013271092) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124557991190806554) (lf 963865983809404974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701915) (lf 1022408385213284378) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204511707358) (lf 6125057707475405668378) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1597579) (lf 3227961) (lf 108863462883376) (lf 1597579)) (node (lf 127005338427555) (lf 1035951068523839584) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1026943867054456886) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 15235252284) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 123151745204252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 1026938369496268886) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484269) (lf 96766418878476) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147957909) (lf 131950455947292) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 94564040228908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 1044959917515800588) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 7231916391796985692180) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797015) (lf 123154228576310) (lf 10805797015) (lf 10805797015)) (node (lf 33538661785629) (lf 8855473078959908634670) (lf 33538661785629) (lf 33538661785629)) (node (lf 17114587351) (lf 1022418281220735008) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 114359544709146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3260741) (lf 122058139484216) (lf 188423)) (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 963872580879171642) (lf 15638012101) (lf 15638012101)) (node (lf 15638257833) (lf 1044959921408114758) (lf 15638257833) (lf 15638257833))) (node (node (lf 13892722831) (lf 3391859) (lf 13892722831) (lf 13892722831)) (node (lf 97318524477583) (lf 113255738097692) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078722576) (lf 9372026971011221946454) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 82472901722126) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410069) (lf 94566926204972) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163456660) (lf 9371909854331165917228) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777753) (lf 16845488142) (lf 1777753) (lf 1777753)) (node (lf 16577798329) (lf 122055723565076) (lf 16577798329) (lf 16577798329))) (node (node (lf 1318945) (lf 1008908580172857402) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 927840485325258804) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025179297) (lf 1022431475628900388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293461) (lf 10737926176) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1106053) (lf 3260753) (lf 999906875724562494) (lf 1106053)) (node (lf 3959808043) (lf 1026915279751708700) (lf 3959808043) (lf 3959808043)) (node (lf 129756332376260) (lf 8855464078357723643962) (lf 129756332376260) (lf 129756332376260)) (node (lf 614443) (lf 16846225512) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3408255) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914795094032) (lf 126450683035676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 1144052852273938522) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 999877188910563342) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1008901983103090734) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8264952088618760306734) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 1022405086409916438) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 6936804516513626652694) (lf 2072701) (lf 2072701))) (node (node (lf 11476967587) (lf 1026933973798649934) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8412724202890844700724) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 15235072038) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 846766894060372004) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 108862791794726) (lf 548883)) (node (lf 8412526040113556504708) (lf 125353386082394) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393167559) (lf 1135020364117164086) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 15235219512) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2885902347) (lf 3162463) (lf 2885902347) (lf 2885902347)) (node (lf 90673421238059478307651620) (lf 963869282075574300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609573945547) (lf 8486511193479468286030) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194605) (lf 720652910354235404) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 113254932381701) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 783720899202629676) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 720657308400746516) (lf 2056439) (lf 2056439))) (node (node (lf 1946378253) (lf 1080962875541815348) (lf 1946378253) (lf 1946378253)) (node (lf 1126003273486450858) (lf 1008901980485795886) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 52232909938767) (lf 1130506870898262042) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227907) (lf 7674593216869081333786) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 122057602613296) (lf 7158066364012550996100)) (node (lf 1035923583082487942) (lf 1135030260326170720) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416069) (lf 1144037459110920246) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 124809065988158) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887652997286160605188) (lf 3539303) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709974640019669132) (lf 138546787041308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1144031961552732246) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523751535) (lf 103363488743436) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 138547525812252) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 8264979109117012951084) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 1022399588314824718) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 828743699457835028) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966595735) (lf 126452897726518) (lf 14966595735) (lf 14966595735)) (node (lf 11658617006051033448476) (lf 9372026949020989390894) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510338137) (lf 1022435873407041568) (lf 6510338137) (lf 6510338137)) (node (lf 3260685) (lf 6125057710773940551712) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3211591) (lf 1044938474622795836) (lf 1237127)) (node (lf 15637749927) (lf 1144046255673950320) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9371909862027747311674) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1022439175163199568) (lf 15638241481) (lf 15638241481))) (node (node (lf 7600842263877932630150) (lf 3252619) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 1080977167783411740) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1080987063388209242) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 7674539167076483022862) (lf 17114718415) (lf 17114718415))) (node (node (lf 5973155865) (lf 1035922481355735084) (lf 5973155865) (lf 5973155865)) (node (lf 65424767508503) (lf 1135001672419590188) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054346862616) (lf 1022407285298987028) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16510681272) (lf 84672461881366) (lf 16510681272) (lf 16510681272))) (node (node (lf 1297089471455658000) (lf 1035930177937129530) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1432179320012849198) (lf 9298086853637220974644) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1013431976446263456) (lf 15235055652) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 8191327234213792120864) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3424599) (lf 13959299134) (lf 1646727)) (node (lf 11745468587) (lf 1144008871808172060) (lf 11745468587) (lf 11745468587)) (node (lf 129755929673868) (lf 9298239979323086733370) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056429) (lf 78074720927756) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (node (lf 11879702697) (lf 1026943867054456860) (lf 11879702697) (lf 11879702697)) (node (lf 6107586627) (lf 9371972933313251541088) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919587504) (lf 114358739402766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 50031738707979) (lf 1035923580867362862) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515689) (lf 1008901980485500974) (lf 1515689) (lf 1515689)) (node (lf 6107521051) (lf 1022418280549646358) (lf 6107521051) (lf 6107521051)) (node (lf 16980590780) (lf 8191201127926667378710) (lf 16980590780) (lf 16980590780))) (node (node (lf 8338730055520019054755) (lf 1135020364855738446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9371954894725486215220) (lf 14161600707) (lf 14161600707)) (node (lf 64328745918533) (lf 1022425978875985968) (lf 64328745918533) (lf 64328745918533)) (node (lf 3227941) (lf 11006361636) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 122056931524646) (lf 1204357)) (node (lf 30239724199971) (lf 138546787336197) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 1135024762163740726) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1130517868296405052) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476770955) (lf 3342687) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 1035926877187244060) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858267791) (lf 9298185947122674466894) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177957) (lf 738667308863750156) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 123154362794012) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 7896017206044386557996) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022413881831981068) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056419) (lf 6125057704176870785044) (lf 2056419) (lf 2056419))) (node (node (lf 2214830101) (lf 1144013270459334708) (lf 2214830101) (lf 2214830101)) (node (lf 1126002723126591642) (lf 1144009971320176686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12913153249393756520526) (lf 1022435873004388378) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3482023) (lf 8191147086930162090010) (lf 3482023) (lf 3482023)))) (node (node (node (lf 303109) (lf 3522875) (lf 8191201146618365050936) (lf 303109)) (node (lf 3288670247) (lf 1035953267547095140) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1135033558256894006) (lf 7047094345) (lf 7047094345)) (node (lf 108807456308923179341512744) (lf 1859646) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 774698310208405636) (lf 3457387) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 102260621656092) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843434569) (lf 9298167937122211463254) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927759) (lf 122055186694156) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429642899) (lf 783720902222528556) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 9371783753541599313964) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1022413881966198798) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 8191201126827155750932) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966546575) (lf 138546787041287) (lf 14966546575) (lf 14966546575)) (node (lf 103916399665325) (lf 1135006070465806388) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690018337) (lf 16845635616) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 91270202834976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 139269) (lf 3342663) (lf 108864268189756) (lf 139269)) (node (lf 12416589993) (lf 783720896249823260) (lf 12416589993) (lf 12416589993)) (node (lf 1695947) (lf 1080966172667232314) (lf 1695947) (lf 1695947)) (node (lf 8855486620552901755048) (lf 1022439175700070488) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473615) (lf 3375485) (lf 3288473615) (lf 3288473615)) (node (lf 1071953480082866318) (lf 1008923970718318620) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 15101206729) (lf 1080989262411497562) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 8191102044336818536462) (lf 1974385) (lf 1974385))) (node (node (lf 14563877015) (lf 1144008872412823596) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730988573316399126) (lf 9298167914032467279916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 1022425976996937748) (lf 15101272279) (lf 15101272279)) (node (lf 2056315) (lf 87970996813846) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 1144016568860000314) (lf 1319057) (lf 1319057)) (node (lf 12416589985) (lf 9298122882434240004148) (lf 12416589985) (lf 12416589985)) (node (lf 123709555343520) (lf 1022420480646676518) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162395) (lf 6936723459416915230756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646725) (lf 3277145) (lf 7674737355146901635140) (lf 1646725)) (node (lf 11745452195) (lf 927837185984806940) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 8265105228598277226574) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056431) (lf 6493920523659648335884) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 138547391594503) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 1144037459110920220) (lf 11879686313) (lf 11879686313)) (node (lf 1728659) (lf 9298240000213807661152) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 6124994653782087483412) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10404369013426366930954) (lf 1144009971790233646) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 33539064487963) (lf 837765194242801710) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389353501) (lf 1022431474689376278) (lf 8389353501) (lf 8389353501)) (node (lf 69826438225983) (lf 10066837526) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 88255274378863047984037892) (lf 117656804606038) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 9371981916323250487348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 1044959919931719728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 8191147093527231856678) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 101166210285606) (lf 90119)) (node (lf 125906229436579) (lf 1135024762768031830) (lf 125906229436579) (lf 125906229436579)) (node (lf 1876165) (lf 102260621656118) (lf 1876165) (lf 1876165)) (node (lf 8707908163813707907236) (lf 1022420481854636088) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1646745) (lf 3473755) (lf 114362497499206) (lf 1646745)) (node (lf 6862972516324592599178) (lf 1035923578652311580) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 1008919572671840334) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056395) (lf 81373255860236) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 98959536390149) (lf 1812127763) (lf 1812127763)) (node (lf 16174686377) (lf 1135033558256893980) (lf 16174686377) (lf 16174686377)) (node (lf 14161584277) (lf 9372026979807314968678) (lf 14161584277) (lf 14161584277)) (node (lf 974947) (lf 5903651739295679725588) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 927840488345157684) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 8265069182209072152622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 16845553686) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 6936696432321592819738) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335431) (lf 3522871) (lf 999895880608235568) (lf 1335431)) (node (lf 96218610196643) (lf 139647037456474) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489772093574) (lf 131948912263222) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 1130525564877914172) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476885643) (lf 3391845) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 113254932594716) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 9372026966613175435342) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941733) (lf 6936723446222775697420) (lf 1941733) (lf 1941733))) (node (node (lf 10182836931263069331460) (lf 126452897726492) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638464533) (lf 9297969755648862617644) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 1022431474018287628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 747678906165018644) (lf 1728691) (lf 1728691))) (node (node (lf 1946329101) (lf 117656804573238) (lf 1946329101) (lf 1946329101)) (node (lf 33539064438813) (lf 9371954891426951331886) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101321423) (lf 1022407286104293408) (lf 15101321423) (lf 15101321423)) (node (lf 3227913) (lf 8191201130125690634266) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3178821) (lf 107764488110136) (lf 1613957)) (node (lf 7046766629) (lf 1144039658604183652) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 8265069188806141919290) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 1022431477910601798) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105863934074886) (lf 3457393) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 91277957943849737030778894) (lf 1135009369000722460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396644407632502259728) (lf 9298194958719975735382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 6124994650483552600078) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410071) (lf 837764097616855084) (lf 3825410071) (lf 3825410071)) (node (lf 846777897163571348) (lf 8265105209906579554348) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9076770979996205891734) (lf 1022439170734014478) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 107762072190996) (lf 17114783959) (lf 17114783959))) (node (node (lf 122056529363086) (lf 963872583764852794) (lf 122056529363086) (lf 122056529363086)) (node (lf 16980091053) (lf 8855274923874838855732) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1022420480512458788) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 8191201133424225517600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598041) (lf 3490127) (lf 8560289152679581302844) (lf 598041)) (node (lf 3154485291) (lf 963864884028997660) (lf 3154485291) (lf 3154485291)) (node (lf 14027415693) (lf 9298167921729048674362) (lf 14027415693) (lf 14027415693)) (node (lf 909387) (lf 15235530846) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672361) (lf 1144031961552699420) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353737) (lf 1144040757645852762) (lf 132506252353737) (lf 132506252353737)) (node (lf 111225344864161882050265136) (lf 846754799432466446) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14563942553) (lf 837765197128482862) (lf 14563942553) (lf 14563942553)) (node (lf 1405154423445192728) (lf 9372026947921477763116) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101272217) (lf 15234924564) (lf 15101272217) (lf 15101272217)) (node (lf 2072827) (lf 91269531746326) (lf 2072827) (lf 2072827))) (node (node (lf 2617548835) (lf 113258758094926) (lf 2617548835) (lf 2617548835)) (node (lf 12349472928) (lf 1080962874132348980) (lf 12349472928) (lf 12349472928)) (node (lf 811043) (lf 1022435873809694758) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 96768029491236) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286731) (lf 3440943) (lf 936839987327385638) (lf 286731)) (node (lf 6641602578041397330052) (lf 123154228576346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1144016568389681206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 1022435875017654328) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1006739467) (lf 3195229) (lf 122060286967896) (lf 1006739467)) (node (lf 33538393350157) (lf 98959670804508) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 1135020364117262414) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 8191048000041778364428) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 9060139036) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1144052852273938460) (lf 3691421747) (lf 3691421747)) (node (lf 118761350267028) (lf 1022395190134030348) (lf 118761350267028) (lf 118761350267028)) (node (lf 811059) (lf 84672327663636) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 1026919680147488820) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648939) (lf 8265105211006091182126) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001999) (lf 1022413882771505178) (lf 53332690001999) (lf 53332690001999)) (node (lf 1148555360443678942) (lf 90170288537626) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335443) (lf 3277113) (lf 8191291214212866113584) (lf 1335443)) (node (lf 783718705347707014) (lf 1035951068658057312) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5436416071) (lf 1035951066443415606) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 16845865020) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 3408231) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 125351036895260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 1035945568885227606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941677) (lf 101164465455116) (lf 1941677) (lf 1941677))) (node (node (lf 810731505810817156) (lf 138546786828293) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 1135001672419295276) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 15234859020) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852564533) (lf 7674638249566820237332) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797007) (lf 123154362794038) (lf 10805797007) (lf 10805797007)) (node (lf 68723570810925) (lf 9298194936729743179822) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587343) (lf 1022420480244023328) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 118757591285786) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3293509) (lf 891816085010497596) (lf 319495)) (node (lf 11342766245) (lf 1144040758115811430) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 8265105217603160948794) (lf 14564335817) (lf 14564335817)) (node (lf 16175145189) (lf 15235334214) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222795) (lf 3424627) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221927) (lf 1008919572671741980) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 9372081014206750490710) (lf 14027448521) (lf 14027448521)) (node (lf 17114718439) (lf 6125012664882062114830) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893717) (lf 1008900883591462956) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 1008900880974168108) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 1022399588717477908) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577667257) (lf 127553281785876) (lf 16577667257) (lf 16577667257))) (node (node (lf 1297054836503805968) (lf 1026922978548154426) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705591) (lf 8265069185507607035956) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 1022435873675477028) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326229) (lf 7969930276531855818784) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3293521) (lf 999907975236206654) (lf 1187975)) (node (lf 3154468875) (lf 1035922479140667420) (lf 3154468875) (lf 3154468875)) (node (lf 114362766885004) (lf 9298185936127558189114) (lf 114362766885004) (lf 114362766885004)) (node (lf 109412288176133264657432618) (lf 6936615359831718608908) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3441023) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914660876304) (lf 131948912263196) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107619411) (lf 8486529217773582450784) (lf 6107619411) (lf 6107619411)) (node (lf 132507057660081) (lf 9529966606) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437539397651) (lf 1026916381478387758) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515701) (lf 8486313017503677579310) (lf 1515701) (lf 1515701)) (node (lf 15101272217) (lf 1022407285433204758) (lf 15101272217) (lf 15101272217)) (node (lf 14020088513050675347516) (lf 7674674279463350894614) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013838499) (lf 1035941172919189582) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 8486511179185817124916) (lf 5570650179) (lf 5570650179)) (node (lf 1859747) (lf 16845684774) (lf 1859747) (lf 1859747)) (node (lf 3522851) (lf 8191201135623248773156) (lf 3522851) (lf 3522851))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 8191291208715307974694) (lf 548899)) (node (lf 8412526040113757855876) (lf 126452763508826) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023060679) (lf 117653784674358) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 16845832248) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5033385995) (lf 3244383) (lf 5033385995) (lf 5033385995)) (node (lf 90673421238057828838834188) (lf 98962086723612) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858300559) (lf 8855446074954330406990) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 8191075021639542636556) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 113258757996572) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 8264925065921484406828) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721043) (lf 1022405085738827788) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023651) (lf 8191075026037589147668) (lf 2023651) (lf 2023651))) (node (node (lf 4093878299) (lf 1135006071070359604) (lf 4093878299) (lf 4093878299)) (node (lf 1126003273486450842) (lf 1026916379263713326) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451415) (lf 124804905025562) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260675) (lf 91269800181786) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3440955) (lf 127555160834096) (lf 1089541)) (node (lf 1035923583015338118) (lf 1135030260460388448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1035953265466703926) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 124809468690494) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940491) (lf 3211625) (lf 9731940491) (lf 9731940491)) (node (lf 8707709976289488437388) (lf 139646432886812) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 8412724221582542372950) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 999876089398935564) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 139646903238684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 8412553061706957799468) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 1022401787338113038) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 7674674278363839266836) (lf 8523800631) (lf 8523800631))) (node (node (lf 14966595727) (lf 131950321729590) (lf 14966595727) (lf 14966595727)) (node (lf 12685107381) (lf 9372080992216517935150) (lf 12685107381) (lf 12685107381)) (node (lf 6510338129) (lf 1022439171941974048) (lf 6510338129) (lf 6510338129)) (node (lf 3293453) (lf 90170691190816) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3227975) (lf 12616974396) (lf 1368199)) (node (lf 11879653541) (lf 1144052852273938437) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 1008908577555562554) (lf 6107553867) (lf 6107553867)) (node (lf 15638241449) (lf 1044959922079203408) (lf 15638241449) (lf 15638241449))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 792729753094504590) (lf 1135020364117164060) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 132505178595529) (lf 1135030259721961562) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718383) (lf 8191048001141289992206) (lf 17114718383) (lf 17114718383))) (node (node (lf 10268893333) (lf 1080958477495304236) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 1144008871808548908) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272279) (lf 1022408384810631188) (lf 15101272279) (lf 15101272279)) (node (lf 16510550200) (lf 6125039690877872898070) (lf 16510550200) (lf 16510550200))) (node (node (lf 1297089471455625232) (lf 1080966174076698682) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090993) (lf 963869282344288308) (lf 12685090993) (lf 12685090993)) (node (lf 123709958062240) (lf 16845668388) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277079) (lf 118757993938976) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3473751) (lf 14496235582) (lf 1187973)) (node (lf 11611234467) (lf 810743593928343580) (lf 11611234467) (lf 11611234467)) (node (lf 129756332327052) (lf 9372026955618059157562) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941707) (lf 5682263784414951669772) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 113258757996549) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 1035951066443415580) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 8855473106447699329120) (lf 6107586579) (lf 6107586579)) (node (lf 8892402629997261095088) (lf 118756785979406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404224881745549475850) (lf 1080959577006932014) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1515673) (lf 1035923578652377134) (lf 1515673) (lf 1515673)) (node (lf 104576584825607806998102042) (lf 1022420479572934678) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105000063164) (lf 103364159832086) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1351717) (lf 1144027563976278094) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9298185932829023305780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 64328208785445) (lf 1022431476434206768) (lf 64328208785445) (lf 64328208785445)) (node (lf 3260709) (lf 8191291207615796346916) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 8191183127821809025072) (lf 1335429)) (node (lf 56628540203047) (lf 138547391594586) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023109831) (lf 1144031961552699446) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 1022435875286089788) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 1080962874132037660) (lf 103915728511141) (lf 103915728511141)) (node (lf 131406606508239) (lf 8855473096552094679118) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980517101) (lf 7231862344203410636812) (lf 16980517101) (lf 16980517101))) (node (node (lf 29139004497941) (lf 125353251864604) (lf 29139004497941) (lf 29139004497941)) (node (lf 837768498751226002) (lf 810742496966901804) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641470535) (lf 1022418279878557708) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056403) (lf 738671706910261268) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 102263507337270) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 8412724199592309817390) (lf 1548349) (lf 1548349)) (node (lf 123710025162959) (lf 1022439171539320858) (lf 123710025162959) (lf 123710025162959)) (node (lf 3514795) (lf 96767358402586) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3309885) (lf 103366441533496) (lf 565253)) (node (lf 3825541159) (lf 1035953267681312868) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 1135039055815114806) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 2056254) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1008908577555300380) (lf 34637904994319) (lf 34637904994319)) (node (lf 62128917192783) (lf 9371954913417183887446) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 127552744914956) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 810742499852582956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 927836087278747692) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 1022418280012775438) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 8560136008302017871892) (lf 2089207) (lf 2089207))) (node (node (lf 14966513807) (lf 138547525812278) (lf 14966513807) (lf 14966513807)) (node (lf 139100906021045) (lf 1144013269854765108) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 1022408385884373028) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 96767761055776) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204817) (lf 3359055) (lf 8191291220809935880252) (lf 204817)) (node (lf 15637815465) (lf 810742494416699420) (lf 15637815465) (lf 15637815465)) (node (lf 1663171) (lf 1135009369000984634) (lf 1663171) (lf 1663171)) (node (lf 909421) (lf 1044959922616074328) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3391869) (lf 5435957263) (lf 5435957263)) (node (lf 1071953480082833550) (lf 1026938369496236060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16174948553) (lf 1135032458745249882) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 91268994875406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805780629) (lf 810743599364210734) (lf 10805780629) (lf 10805780629)) (node (lf 1515577) (lf 9371954890327439704108) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 1022431474555158548) (lf 14564384969) (lf 14564384969)) (node (lf 1024123) (lf 6125057705276382412822) (lf 1024123) (lf 1024123))) (node (node (lf 1843361) (lf 1144016568994218042) (lf 1843361) (lf 1843361)) (node (lf 103366442483872) (lf 9371909858729212428340) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859683) (lf 124805710331942) (lf 1859683) (lf 1859683)) (node (lf 3195163) (lf 747687702258040868) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253521) (lf 3342681) (lf 8560181070686570725444) (lf 1253521)) (node (lf 12550791339) (lf 963865983540641820) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 8412679181188222074958) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958091) (lf 6936642381429482881036) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 94566925828124) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1080989262411497500) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134467) (lf 9372026976508780085344) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 6789077440436839301140) (lf 974965) (lf 974965))) (node (node (lf 12550627475) (lf 1144009971924451374) (lf 12550627475) (lf 12550627475)) (node (lf 33539064422427) (lf 8264979110216524578862) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402653) (lf 1022435872735952918) (lf 8389402653) (lf 8389402653)) (node (lf 14093884496544902529118) (lf 114359276273686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274414891845003001860) (lf 1008923973201428566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 9298239976024551850036) (lf 1614019) (lf 1614019)) (node (lf 130307766132901) (lf 11811971120) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227943) (lf 96768163708966) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a59bcbf707562a6a591c1e10e421c543b589ed0c9e38bc1bb87571c2e059c0b183471ad20c945fb8bc507d20ea41818b2293db1c543a981690ea925c61d78b3683c31c544b8875723a207840b38dbc83c3474438a89710eaa196432d8757237207846de91cd0d0e19f437c8e5b238603ec04590f900a639442598d4d08fe27b28e8c71512e21d543ab91b903c247448ea91d70e2a1d5c2b28cd10afa2bd28ebc5c51cb5475632c865b2399474e2c68caca39b15948e9857909ca47328e9c4e51429474638a8971239f15ac3ab4a15942a284c0454c7f8b2e166463f51cd945228ac04551cb93a2273c8d951c18fe61e92873d19d10392086856882092e34704322865904c246e4344867d07ae0ddc71f86f91c0a139487389711bde0b6415d896e92e31da41bb8a490ed6436c8de89d107a225c28e4c5550f5301ac3d4887ca38f10ec0a985c70aaa13348e2c87b11aa21aa8e1c687008e010423851c18cfa46fe1eb86f4a37b1a2433e9105011646ee02982e08feb23543fa4a49948e292404551b98e2a19f432786f507ae1d528dbc0f3011546d60b4808a83c3337c58081e10af633ca0f0ca451486078286cc5991905078638a86870cfa138437c86f308e6097c32c80f7011615bc0f090d8a3670c24183808aa3630bcc8d7c6cd05b946b612181faa3570fd41f8850aa3530c7418d9150a1bb1da486e51a78ed21d143678788a34b1d941e788a08ee31d9c3b8517ba2f61e2243ac8d710e9228e4518866a1431ad42cb87352141468e0b4825d234303fc045519f908a20f28cec8c91165466e2d4909ca26b19bc89a8838a2631d941e79130a333107c313519791d220cc3c0c7610f021c2c1c25195a19a23723bac3bb0ee9464e2058e4e90bf2374475885ea273178c89c51918e661aec3bf518f881618528c6c31b0a160ffc01a47738d3e1dca8c5c4d30965462622e846ca30f113404543998ed60e623bac76b0ee91f7646c87dca30b1fac8c1c7a900d546063f4882d91aa20b2418c89b106145fe2778526a2fb1a84379517b8e360e528bcc6b50efd45de36686f8917b22f433748df881642223cdc79b11bd1e863d088dd0edd45d63b5827f073145ce13f868ca2e3034c25a516f880e11b28b6c7270a19220647588808f0b1d843c2478d8d921e32450c7370f051e7e3cf88a0a23f01ac88f8368a2d71ad439b877ea2d313ec27e8034a2cf1dac1ce45498ed61e3a2a1c5490e32150a8b2c6c30ec21cdc1e98780a2c71b2c346516188ca118c01a515f901a45763b087330d761e0230cc5e30c31456e22e9146a2b317ac2f78230a14342843bf51578f4222e433751558cde237447588b8a2a70be41f248898f3e2222441c8e111054546230845f006943268648882a29f44fc477514d8bda17bc01a514b8e6a166c3bf5149a12e23028a3c6af2211451635a91438ec21e028a0c1f3046d22ee069883584fe0b72406d12b11d10b1e2f1866f11761e6c40688af11da0b1c30c84890f0d1e762f1883510721e6c3ce880d115e22f41638619090e19ba407c80f227f235c458513d84da0b0a89dc26705ca0b0a84fd09f0cdd44e62058618a26f22cc4648876a2531e1c89482c2a26b232445e50c1a1821e1a899c171218544c61898384a25f09b4189838c8eff1d843bf512d910244ae47588dc902323244085129902223244785127845e1b4c119512580ae08bc36990e8a2470104087812ea2430d9c035911f905e1ea645f87a8a23b0fc4211461d80ae18741678230a237011412781eb042502f602082a5017944660a581050242074c88bc7c702fb236c3f3417b82fa00340bd4f2f81c2073a087c10f021a1ca2796c315072914c679784691e5914ae29585310e51445602181610115444e310844721f944460f58210a21f01641f9845d0841129625283f30841442e885910d084e109424c83f108d94436220844308d9442e2529092a2131dac13c868ca20f1b4422e868ca1fb015c87e510580ae094c0455103821604ba880c24906c143fe0858161025d43f61198033084943ee221849909d543e602c8447011543de02090f2a1eb0aa487650f382160d0409750f1a1da43be35782aea1db010405e50eb87ba40a23f9c8db0fe5439602b90e4a1d3093c8744001801e00040fd869903fd43a602b81eb0465439e02b825321cb08cc00f808aa1c7015c128823490a7236442950e18ed21cfc86e50df89ba022a86ec6d70f11436e1ba8377011543662ee87570ea603e41ba837721af114404550d5919e235c41b50d38aca175a868c6d90971433e3a1855f0a8143364758832a1971d841898737071a42bc3c050c98f3623b2863c419006943163b5827907720e62861c76107a21b0c1368785218342bc1c450a78bc21cbc34c90a6a17f1d9c35683c70ee542f618a834aa17717a430150b986de0d1a85bc44b0ea542d684b889ea1671d9c3ba50b18bd2101c30550ab8e5a1a6c1d7876ea14b1d8485587a111ba429441a879b11da1e0c3c286ff0cbe1dba852c3870e0a4292857c8ed215b238441a50ab8ec220cc47483870e161e0a854c31107092c165828ce28eef1d9c3bb50a783f217f2852c3890cc61dba582c57b1609428e3dd88d910d1428633788ed213f238445d509d8ed21e3284dc3130715426618d8232a12f23ac47450958f3e23ca849c3f30851) (ReplayFast.packedGroup 6 0xb1e34c801b08f201b403b80d512f2007c03d860d0462121c4dd807d004211e4036860d08461ccc13386c10ec2010402283d3043e0b1c894828b051a3a9a243c07b00da007c306823100fa008423c84230e661a644bc8267003601dc06a86c10ec201141cf89bb07a6087c163879d03f244c44cb83b713b10b1e39986c10ec20f4c10f8ed91fc2121c163487b8bd221ea4d5c041008a0adc1cf83c3132e0ac43b0826504f227641e88787062223b48568384916322c446b886290f7193c30141e190f607824b8c36f069125562ad854090f7010c02387ed8e3e14423d3c8c911551d762b2850e8be31fac0eb44e98d761852265c8d50f4e01aa17dc87103a2210c3f641e1a3c61c544b889550cb619f427486f903c20bec4d591f30c8a18c42f8875d0e421c7434486dd1cb636f407484cb0ea20c24045856102ba058c6b4803b1b0e39442178e1706060be410b887b21c607d2722c06b238207ea70bc72b0d2e17841a4834703ee0e7c2fd876f1bdf22a446b88e29b0f35a401d80e9084a00cc1f88e45086a0be443dcd87009a385c0a882311bde0d4c11f91208997396c38a91f31b7a03a4731843b02a6171c265886b11aa21ec2aa51f782b6022a8f1c47903c2255417d84e9135619f437c89710ed21c5418491b321b61d5c2b0856f23c547ce5fb89b50ead47be43c87d191b21f425e2c56f011526d60b28bc4935719f432286310bc21a1c0298059096626ac3a889b523e647ba8fac8e1119a1c4a8f9ce5b1ca211fc6a651ef8e3e015402c87150a8e278c731851d1ca126d602a8d8693571a1c029867d00b212cc02a87690e2a1d5c4d58d87136a0d4c70b49b580ae37ba4d5c54d138626ac4da89a30d7616648f7855d134e13bc2058e6ca3df15e44d74d3188fe14744f144e992aa25c4698871509d21d5c37891ef21b547c60e88de19bc21f528f7ce631c0a1c7c38a86890cfa0154029805700b2361c6a68def05b639442a382bd0a3a25a23e3c8db0f8d34c64b8895509d2191403780d701f203f426d8d30a3db2ca41d28b3ca37b10dc2aa4d319b7a46f469851eb96f21e928dece6302a61c7c2e181a10a1644747288431237a15528f4c7e903b113a68f484e909b6156c3b491e2a3d31d44378865b0ad6022c33e80530d12015c16d80551c2e38146c38d4d1bde0d4c15e8964a3cf040c09a51e38b6239a43b491e3190b479c2c4858b0b1a32128f3d1e71936165465f51e78b2e166463e51e38ed2478c66c91e5990e166c65551e38ed2475c8ecccb50b1e32428ebc5910b2631ea17dc9550cb625c433e82fb0df247648eb481585da0d9c4168814a3c334048efccd70b2e32f23d8c1cf02fb05f43d851db89d2022a8ebc7150eae38fc8eb91db0116059c1f351db81fa0f9a8ecc67d05f61be44b88e3f23ae1a2433e91d905ba03cc86d51d98ed21dac8ec91db18f247761e98b80a3b70f3c1e68bb6a3b31da43b589ed981a27b462151d78ed21dac52d89db079e26fa8eac31106262ef2411c8d71045474639788cf91ae233c38951cd91aa21ea8e5c7e50f7723643dd51bd83a2436643d8de191aa1fa24eac9d521b232ca4eac5970b36323a17dc95512e21c544ea875706ee0bea591c7330d76151c2a2858708121e1c8a7861485f7196c38a875716460bec8de4b238c8a1c543ab8de10ed646cc87189db149a25ec4df83d1164546e68ce88389bc31da452d8377236527564aa86f10c8a196c31881e10bc225c43b486870cfa15344ea8ced14b634242b28d011bc2161c2ad856b199e16c404584ef01e20bec2598bb708121afc7365137879a310a736c7390a4a44dc30a4de18ed233b4343867d1cd2162c2c48ca9199e12bc25a856101e243e24eac56513a92de646d87b093ab1dac4ea8b7918bd27564aa864512e2275467c8e6d0ac232f42cb87330d761dac63382e30eba0c0c17c8b5d174a09a41e88de1225139b651b91b29bc3087c61949d592aa1bc4322863103c217844b8875d0d0e19f43b589d50ad646ca5bccb791c7d375e1a9912097ef059c5e2c0fb01152de61e783d105f22de259bc3cf13db0f445bc49d58b1a014c02c89db149a12cc35d8733137e27d41e7878711e22324459918f0ab628224aac1e112e21c7438a867d0dea1bcc3aa89ed04ba03fc4aa89d50116441402c8629166e29324aac95513ab01140238e6d1bae17cc72249d187520e9449f495581fe1c543aa825d13da1da438e867d0ed6022c882802700b218a41b783d70606274459b89d514a2264c4da895503f20e941e78fec966f39b46f7860f1ca12c8e10f8de083c325c438e87150cfa2c8c0f0864f0dea1bcc30187550c0a097407f80470116009c4e8c25d06de0c0c10741e192e219f45fb81e104ba196c37a49718e2a19f432c86f3089e1d4a0f0cbf7164607844b891b90ed638bc18489d092e32fdc59181e10d1219f43b586f9239638bc4e880f905660dbc59b897117892cde1d28b3693a30dbc4e890db139e0e944c649d193a20e944c751cb94862914272808aa38703f40454bf79646078438a87550cb619645fb51b9948629148d94bf79c2e38bc8e191b907420e8c1d2832516c22fdc6b451c38cfa1dac4e889cf2396470c04551b98e4219f459b8347008646e4522808b2366470e37c80fd07d146e61d483ab14da2fde021867d06061be41f480fd1246)) (q (ReplayFast.packedGroup 6 0x1b44afc9710e4e257a74dc3d1079a27026c3c94512760f344a3480f8bc6203a4afc043008e1442407c6bf0e763ed2036c1e1058e203c023887b13a226ac036895f131a260c4cd8697119b1cac136897280db07844d582c7101e2744023887b0e5a01b434d88cd12de273c523826712e70f447af48cd858e078440789d100da26ac0fc8973119a259c4be83cf241d23367fd88cc92e70784163880f13a201b44b181e113563a6c466c045116707e47fa406d9356203c3af804710f601b44b789cf12a2291c1818d8707a21b0c86a8631215228f441c85e30e6623244598617043e26c2036c72d1356203c020806d003e011403d8697119a08bc6b48fdb1276259c4be897306060ac41e786bb04ca3c7a7edc80f1fb63fee1e683d313b93f6e4078041008a3f6a466c9631356203c4668e9b933e0f444e048cd8d2e1cb44d5880f008201144668e9b0d860c0c15882651e3e203c4cf4fdf83be0f9a7eec6310de93f6e4668e9b06060ac41328ea90d861a5c3968f1f13953ed610f86169397272c2bf891093a30104022839f1f1a27444c183af128d3e3618182b69ebf1b0c78fc75f1e3d3c760a691209d53010c02391b89d371cb43af804710f624ec4a3895121521a5c3d048cd808e21ec523895b060643544668a4e901f203c47fc31512e1203e036807b003e08bc6b4804500824824023887b1356484440788ff075e257c4cd899107a6087c7ef82931d5123fe02180451276256c49f895307a6087c7ef83291e4d203e036807b003e08bc0208045008e23fc74d87371e3a257c4c689910d86099c1e985e1043e40347ef8ea90be60a3430b880f05853c76036807b003e08bc0218041008a3c744b78a3d07a6087c7ef90091d523c9c14683271ff60f5c8014f1d83f20c3c396873700da01ec00f822f008a483c78e832b069e3f8a78ec5e10ebe010c023881f108a234c38984ed0a213a6e0218041008a25f44cd8a47149e07e410f8fdf1fba3c7474d8937031a06647c68fb5035a0f647af83511fb523fe02180411276256c4a983d3043e3aa479381a711fd48460228041241226c44c08963128a1a5c0fc8267075e484414a896300da01ec00f822f008a483c15d8fe2a4231d7c405884511ce42aa907c0451fe920662f088a5103217ec195863106be1d52906c72b24171a5c3b7c75f0edd35a62f58d68a4130c0c13c82b0a40f178445288050bf60a5431882e30de9480e40e8809919220228fecff11e820c9c81f51b98aca144a8cbc041008e138423b50a984da42a26b4c6450e8235a289ad0d504320b8c161512b9e363a640c68f8a89b31b2c26c86f8a1ab19147f4c6c70de93d460fc8fe69e3f1dbc895919690cb23244324e9d8b2e1dfa6e0c9f31d2606347c349f3830a066474648cd8d2e17843af8041008e233422a84748f431e8441948cd93ba25f41368311070a1afc89a42c7808e21ec52185e1058e18c43228a4b119a1c94342867b12e2265c39791b923d60be4870895914b21a640fc87330d7617ec45288eb115a185c10c82d892e3010c0228970919b0b1c3228a4b0c62011c43d8a4300f201dc0218041008a01ec03e91fd119a1b348f5895905f2438437c8a5913e637044cb836f069a26ec87283b705be276449883cf1fbe3c7c74e8fe9031a0d4c0d781b31ea1370635d87330ec21a642f0872f0bf6229445488ab11d6235c4648833115a201c40e861704320b64132827f13b20c441d0920293e7292c8708a590d761ccc3b0807900ee010c022807b00fa07e44cb836f069a0d244dd90e5073e0edc38d82d905be27643ab826522620f3c2e8883d146a211406988f513e6164c3c348cd858e19145258631008e21ec52185e1008601b400f804500f607844bc82310d7e43544dd873b043e370430b88ad115e23ac47088a5119a481c1b78349062a27641e68fdea40f191452589bb0e7618c4023887b148617840218041003a007c02289970e5e0c3c2fd87130d3213b44ac83030562143c13c874b240b0c7c394520387160a5c197818d12614356163864521aa292a900c76504da0f341c251ff91ea45728fec2c70c8a292c318804710f6290c2f091b90d9a47ac4ac869905f2438452c87330d7647f44cb872f03f217ec45288ab11d62324456881d0c2e08641f283e705b20e7c1af827f065647544ec51fd86de0f9a8fdc32b23f322ac464881ca3d7010402282f304ea0ac28dcd1b900f601b41638645003e08c44bc8a4b008a26ec10f8fe2a3c70a548e0c8a911ae201a8dcc2c70c8a292c4bc90d58d7e18c4023887b1486178402180452372265c1b7834d069226ec1cf83c3076e0c3439d821f12b2276430b82670eca0f3486a51b9858e191452586bf0c62011c43d8a430bc2010402281f912b20c0c15882b704ca09e41cf89d90eca0c444dd873b043e0f3430b90d5a3720e127f0c6810df13b6640888389d4f435438942c7858e01146ea82c7008e21ec5218e430be639aa731c23b1bd50e76165839c9ca301ac8f580b49c2f23ac41983849b0f010402286f50d020ac26b4c6c70c510b1e0f082c714b226ae39f879d8d921e22163c2c713e61b2c26986f2858f0b1c2c9859b146a281c3a1855d0ea50b1e16384878d9a0be437a42c78d8225e416389bb0e6e0c0c4d542c7808e21ec521806d003e01ec4ac82c714961d04363822f0c51) (q (ReplayFast.packedGroup 6 0x142a90ac7930f79484e20384f90aae142a908c4d108ba45be353916ea41f15943ad520b85ee0bd404551e78dae42728e3c6a7080e42ea8d6c74721b9463e35587708b4b16943c7518d8d4a1dc28bdc1cd07cd44ee12b8216a25f097c32e512986020bf404551238f4a205c17751198e7e442e36a878ea1e7218c43a8524a197099c44e44b18cfe12c2854c3f10849427e84f88ae90331cbc40c4b238ec22c8a850c31d2319394601c8e509fb71d848504f8d8ec244a2736c5e91fb527ce2f18e6c936b057c89148eb830a4462301c5e90c05238607491c691b71ce48c748d98ed245ea46bc059221523561e790ca873b1dac1ce48d3833627ca468c7652151232e02691e691931a8c7c648c784ba26d245fc03d235922f635c913a915b0f3489748a18ec22282454c16121e50e263b283888bf317842fc41218076048230ac5e30c2907f601e81fc83ff00f40ff41fb807a07ea1fdc03f07f50ff601f83fc816700e405940af807202ba058c039016102d601c80b4826f013409b4135809a04d209cc04d027104ce0268132824b00ec09240c180960302062c04b0189030e02580c28193012c06440c78096031a111c04f044508860278220824f00ec0934225809e0892091c03b0245103e028840e88230144208440d80a210323c1c7610f05185e2f18616914f238445347ab91d61eaa436c8eb1159006645f8018909b22fc4264801917e20023fbc8bf0fed1ed645f87b48f8322fc3e04859917e21b242bc8bf10b11e5646a87949097235442547ff91aa1ffa3eac8d50fa91f2646a87c8908b235442b41e9908a07a2413c845104d207e422881e90172114405489d919222f244dc8c9118d206e46b881a912b235c454484390862272449c84311252146421885090ff210c43f4871908621c242ec84310b9210644d8840907f226c41f48179136205a401c89b10051fe644d87f88f27236c3c9488f91b6223a424c8db10911f7e46d87de8f2323643c847fb91b222523f7c8d90ff51c4e46987128f5b234438947ab91961c4a0f4c7ef03d101ae3d6806a8f4b1eac03547a38f4a01aa3cbc7a300d500663cb80188f331e6400c47958f2a00623c9c793003143061e886c30ec205c413690c0870b1d941c2438d8eca0e321c3c765070d0e2e3b2838a8f0f1d843c345778ec615da2fdc5e10bf517f62f085fc87e701641f949d18bda27424d5c76913551e763b4879c933f134c4cf483d8d4220f28cbc6a1232d07863b381e0a36309d48d8478d8ed21e323b9c7670ee5450602b91408c3b094430e5125849e4492893c057224d02f607b80bca23b016488e48bb8db222ea8a5c6c122953cb63b58f2c894b01642525111849e444287fc04321fd444e12a9112a207010c88150f782c243da904c09b21e908be02b822e8463015c118423380ae08ca11bc057046d109602c842488530164214442380b2108a210c0590841109e02c8426a1270164849478b8ed21e2a3c4c7690f111e3e3b4878e846b015c11a4211808a084284cc057213107d62f781f487ef17b41fb412f808604ba06ac05301a918be2f5862e827f015409f46058bd21812304c5e90c1118b62f5862c8c5717ac31546298bd618a2313c5eb0c4d083e022820e842f011410b4213808a084a10ac04504290e563b58394872f1dac1cb439b8ed60e6a855c75f2155181e2f486068c1717a4305500d8ebe4032474c04511d121ee34e887aa3d71a8c8f5515980ae4562903c28f05163a923c8c791003147fe22e8472814b02943465199884a17b41fa87288a031ca408d886689ff13fc2808034a12b3f2c83085c720c9219e342868301564532249c7610d8212343c3909510cd0fce24983f30845457e38b8752a16f193c3a9509b8d3207e414a500d8ec61d8467650038e861b2c2f5864523313fee02c85429fb717bc342821305613ed677782bd20253d7e7af85930b22320a7afcc990b3632f2301d0b70c05385e7cf81871d592f163a1855b0ead293e4d985dc88cb119406880aa93a3111422583f6936715b45e2499f8d96117425a4971833a068474248e980e6009c10948b99dda41cc23f906e916717740d885d291573b5c761818d1ce520f636584d30df120ce2b48752890b1b2c26d86f8858f1b2c32c84d70de501b603e807b008a010c03b8079058e01b4243864512e212141cf89d1103b0dbc1a6448592be12123d0c83d108a47fa337c75f0f4113a60b88a24890b01f403d807700f201b4243864512e24384163804710f63d7c34d8485139e26344d88a3d148e09a439683cf1f69121603b807b00f2121c322807d21ca0be436689710c62438416f82d904ca1214274866f13020f3c459466f8e56178434d875f03f20c4470b9207079e23ac4d9883311961ccc1c587130ae626a2274c72b0bc21a6c3af89c11336293c187873b03f2481c47588331196426c38985731449121639585e10d361b343af898313a627744cf81f90e661aec18780d30bf6481c4e288ab11d6232445688b911d2207427486170cde0cac242834f0f0d264684b88a491671a6c3af872b116609a470b899b13223ed635d8f1e9c2f09a40fc83111c2e481a459c0451166260a7afc07d00f601dc03c806d090e19144b890e123d60b1c49f8953128e256c3968945079e457c023887b241625424b8c2f90d9a09fc87282d880db) (ReplayFast.packedGroup 6 0x2a1c2f587410e52043c53c83150e6e488c3bf875911e218c43d393a2a74b142c8c78a8b0d262e5c8c888f10f4e4dde9d1863326ed4e8e1fc918d0bf24dda9bad3750eea2a2a9d0d27f1519441e2f59106a73f0fe42fc539da33e23d48a15393a28619a41c2538784b6085a8c6d18d150a1cac3978a8b0d5629da8c6d3931506240c48286a7231a2a2c3968a770aca101c285860b0a2613f41039386a73719043ac53998816452c2cd88f110ca122a4f9c40b13e54e5e13483848d571aac95f53958c620b8c3725393a6ea463c545538f880e21ea9b8c631238d48a626881df0b4e17621bec8ed0f36220c477875f073e240c48284ed0e4e13e453f8a810e6a166c22b857702da48a453b926514f64dc41be938d119e178454252658e4e4d4c932839aa4530e7c1d290ab14f648a452e4b978b322a025becb97241a0ecc1d883ab0afa4e3c5be539187fe0fda9c7cb6b24d22c529c6c20d0d5242c29c5c71b06894e2620386a70c160d0c288528d8686144a5cbd3750d2615f4946876f0e5a2dac5cb84070d4e182c0228207172a25ac2b2850b0a2613f49c3c12d22a24e0a946c57d07660ec45b58b97080e1a9c9468b14a70b083435482ae932326442fc53838d4e11b423a90bb01f2195c32a808a84070adc159820304f600d29c0c6330bf14dfe4c885faa6fb1cb41d2876ea6f745243bf52f78b224bda9bcc6af08da4dde2038a84a6eb15fc9b9c57915014dc653d83a914b94dbe2038510a5331aa494c4b05a2921b8a45acb0519ed209e407821f116a209c1ae536d8cb601b4045536b89d6191421353698e961ca29b3c19526014d96033806906ca4d3c0925363858208829b0c15b0e9e4d7e09f935d822a044c394535b88ba1b6495c485d90ba1f0a9acc27d045a4d5e36982d8a6ab040c09252a78ce219fc2384477a54e1972237c4770cee11ba17dc0e905f6131a9a9c31b05060e6a9a8c12106c24d3e41887cca69b10b41f68123264e0fea9a5c60f04454d2607491e8a68f001c05853458fa204ca30dc61b095a108a9a1c0e10072013408187a30f8e4cf29a0c6790d1611ca99fc02f0056060a05ac19901694cf60cc8122a67704140c28122a67321743ed44b787da0fea258c4b1096d4cde2e3908ea66b0fec42887b8a66703e427553318266004c110532f8e7e1d52996c447084d4cae38c850ca65319c433f8472a5731abc95c532790a21f3a992d3250b12163c5c25325971a162c5c153238dc24242990c089010213aa98fc43309954c76233846b0d194c6e122803d009a051c8c153198e821ca298bc5030e514c5624e80d4a627045c04d839103054c4608b8728a61f040c091530d83de084a985c33b025d4c26127822e8f6f019c031806903f61fe43e687b7260f048400680aea60b14dc09f53038aba04fa980c08f018602c45bc87bca5ff048496f81348f0305e43ee87ae8e1f425c86687808e0f1c1c38792fda2864bae8578384a18f13fc9758541027a431a97dc2570425461e0239186a5f3460c03587d710ba04dc00a840ca5ef16345c652f58b22165c6684def9bde17e2979c10702654bc604980c2a5df10ec72b52ed9c92379c3078e5ea5d713fc2a252e9823600d2854c44121514b9e0f381faa3a70a841084cc39986474c65b52e5861a48a2971c27907314b8609092df8f8e1f4a96ec6c30f0d4b6e1df83150eee19e41cd52d9848e460a96bc71b22cd4b561cb83990e361a043c452d38f6a1f2a968c27f22cd4b3e8f785528d5b1b0c5d143c18d5a0f043bb52cd8d02459a7c6c6c31f194b2e3688749083e189a964c1f90e5e17ea963c66d07194b161d288d0a5870ee493652c18c6217ea93fc3bb24fe1dda41fc83f0f314afe1e28776a57b09d415952bb84ea0b7295cc2750d194ade0fc832aa56b15943a952b387221ca2958c55d254149f63c5909d0e3649f2957c4d108ba497e368925ea55b1cfc3c552ab813200d2954c6d70f1d4a9e3a0862e975b1b0c5d652a58e824a72951c2f107c94a863a1929ca4870f8c1f28377248644a294fc73f253b0dbc3ab529b8d02497294cc20d0c094a5e8a7880ea52b178c39d88cea5270c541cb50cb8d8a432a948c28507314a3e3188628a51b0834305528b84fe4972944c7ab11b946168c281cea50f087c809528586260e1a941c0f508e14a061298234a4ff19c433c88d8a4fb1a041ca527b8dae09fc46c4bff97fe0ec41d68b6497ff2ffc1d98b24a4f313e4286527787fe142a93ac315068d49ce10692718d52182a937c6d90d1949b613c8394a4d70c54394526984f24972933c28324cb0a148b45263813a43b2930c203055d497e20f84aea4bb0edc796525b8c82471a92cc6410ea5495e3a286cf0f1d49561b78754a4a718c43a9525180560c7a927c80d0edd49363698626a49707bc10752498e8219043a987550a9a0dd429284090c4e18b4338912703d61812923c3f1084148ce6139233248b463c61f52438ada192c3a9524189f2142a91fc85510920ff291ec255045d48ee0879239866e04ba91bc3fb10a201aa91ac6550c0548ce2be8ab2880b1a9c20290baa46347d4476522f8ad21d5a916c1e321b548ae130865ca45309e41cd522785ba0b7c13e8232a44b205c3d2522382c204ba910c27f0729487e087812ea43b1e9440b82eca43713442ec52199efa147483b5217880e)))) (q (q (ReplayFast.packedGroup 6 0x4f629fdd3fb1ca616f472a53fb8b8e16fc72e53f98fae04d29fbc6f1245535860a2814b1afe4f146b053f58292146c9f9c13523de15429f8c0d923054fbe43e8554a78b055c9e253ed8f7603020bec17d03a14f4e2f485ef27a54fae6c88d8b064e35429f4c14502694f9e028804d1af54f96014812ea7c71c5c39185eb0bda151c2a2849908454f8606684b4a7bf17142e18e52a7bb17a42f7825b04254f6e12d82b09cdb01dc04080f901fe39b29ecc5eb0bda14bc21253d7921224340454e619cc239642e38dbaa79b010c9e64e139ba635941938e12a7ab17a42f5807500e619723d0c3d10f4223429e0cdb9031606749e08da11aca01c488153cf833a06846884a3395ee18cc57c4a2b8bd217ac5178a2b0c6628ca9e0c18b279d489626593c085d7489417553d384b2084a8f2c779190a47929e8ce4b1cba14746c053cf9b4206740d08d651a5a4f36085809b22994f2e2f485eb2793021c042865ca78f1144378936181fe13aa77bc5970b1a313a766cc4d0b22315a312c04d0c4a3b323d4c7a90aa13536338867905b918966a68d4b00a2013c7798edf1dee188431287530eaa14dc9b050fd8d5242ea77bc04f1dbe01447798d4d1a963bdc119802f03e614ec87e813ea60b05749824ef780a23bcc0448085278e3bdc29b8425006204fa9e3c04f1dbe094c12a854d0eb54f16084812ea78714ec19b8bc4909b213443e453b8a7614fc39453c18fd2075a87ec087010a43f29dfc25304654ef60848157027d4eee0f5820ea77303dc87653b584a2097c316537f8426446c12d8628a6eb0c6c1418394a5cb057c09752c18c5e48f431352838c16096c85d51098d5e0ad27f7c163220538ae39f878893e703f407f83e492073acc7f7828d2045217e07b80ff08e11bbe07e92828ddb1a8427284d981ea11ca1e0c6ef0dda1a321bec05500a6072a0f1c37d15120f0442f8a7f0f1a2a340f185971501078e9da8a8b10be29fc1e0837d15122a04481890509de15e454186a109c2174c2ec854d0ac6159c0f191b301161be426c86fb1c561b1c53e863113e62a1a715c6b10d761bcc3248a8694ef436c045865b0eb5217e9ba8a8307820df4544855709c2174a385c73722850f067158a7f0782180e2ad92a0878329dc9728a8d1c5629fc1be8a89120624143018a850782297438593b315151c2e34c81f90e86161c8c690ab075e239447188dd0f4e206c84b85fb232218c454386c72006189c53e852f0d821d6c9d8835f0e160caa1e0ce2b14fe1d0c9728a8d0b0e0df4544918d0d460f04545869725822a1c2f586c7200619149db8627221229f425d937f08121154360839f0916217c3b752c187822a2c34b827925ca2a342c3837d1512463435d91910e664ec447888ed073e1e9c3cd937f25814ede36386450de54dfe1be8a890d4609e47158a7f0e864b945468587231a0f0454586970ab61d4c31886450de22a1c157919103ee4dfa301c7430ed617a434e864f216e18143aa86030a56158412c831b0116083c1dc830304f20acc07c86faa58342ac52e86a3231a1a5c18182af0df607dc96053b586fa2a249d9c69f07761dda9d7c5eb0e924e829d5c7c10fc54e8627c87289c5738ac54692e58b522a0c9d58a809c5738ac54192e526e62a2a972ce2b15060eec1be8a8926e61dcc5454e2ba742161c2d38a7d1502115c27793af1c5605b42bb888911e6452a715d18f151638ac1cc827914ba0ebc9498a769c5713bc8c78a8b0e6a1d848c6877f276238ac477869b119e4b9452e53af8e6a0e7c8c78a8b06fa2a248c684e1275e297434d93b1a49e1dfa9d7c37d15121a841cf877f11da1e6c9068a85080e42c4154846ea7434e8454685af234e29f435e8a86a7430df454486c114fa169c5408a830af22a2c9bcc69f0ee11bf68d986fb8dfa19c437d512d8d42138437948db8bc6236a2d2c57915150df6540912d0b0e169438c837d151a152489685a506fa2a3436a8a7d0b2a13e453f512da31e2a2c2d287190e4e13b41be8a8d25861e2452e86810daa459c92e8a7d02da29dc22b8577225a42aa3d5c6d50b5e15222d2d3a115162a041be8a8d0e7e1eac22b8a7d0daa15e42d28a8290c315e454147ab86fa2a3439f878927422a2c54093af14fe13bc3b1837d151a463433f86b10cf61b543678a7d150e165420585e30e724ec4186831523ea29dc43088af0f56122c46d8a5d097618cc9bc53b18e7e1dac39447ab8e72178c3d588dd21554ebe540837d151a4ebc2d08a83275715e49d553af86fa2a349d6c7470f154e861be93a0a75749fc545537790da237274ec8e511361b8a1beca8106fa463c5458693231a1dac74e876f073e11749bb8a870bd61b448a38a5d215629dc18a9319120624149d653778d6a4dd4541918f15160df48c686931d3a4eac53f8b9711e21e9c47684ef0e6a1dbc1cf8761120624142f1856523ea0c349bb850b275b499c1ca53ab8b3e4ea62ab925e9d3b1ad49ba8a8311ba425c5cb8a7f06fa23943d38e9ca4bf077c2eb4e9d8b3e463c5458693231a117426884f90aae497c2858a8707f2101c9c08a84972f1cd474e437da31e2a2c349918d14fa2e5c27c8a7f229623b41be93a78f361dba1bed18d06f92e5e5cb8a7ca74b132c8f44b97a6ea2a0c2b28b96a7471aa41594b97a31e2a2c3498b970d6a1dac286850b274a) (ReplayFast.packedGroup 6 0xd960a38364a6a305349a8519980b246629cec737273954760aa8366a9ff10eca7f54fd887e53f2295c76b0a5547c608391f0a86f0514a1b546f81c251baa24c5b928513bde04994489d9b3bdc766536781b24d9a9a1c14526854e663609398904f1cec41347078cca1c1a475c03b11d5546618995188e171ad438554f3829a53ca8e1c055238550f60a6943ca957037ca5540b381c602caa25c0df2895513e06f944ea88b10e4a22543f829250faa07c23b281d35860a98d60a67b052c99e530181b24c02a81c431096d536e0a49354a69709049a552a387724a8a0f4c5e703d14be60ae92f8a987096ca81549d877e536aa02c46129850cd612c8334a7db0954a4e52e784764b9a736c6731cd9474e33994048c37111c30d48db8d7a236a465c25723a522b60a188ca91531d944564813808622a2176c0dd05da4fb44094a7b83c629eaa21c0992885028e07880a28c4b012c31253fd81da4ff2923c441248d0fce22183f283c319d40f0512583d6449288ec441223944460229110aa371b6406982e0a73b0f3c9ce9130aa3309a41e78384a9d30c64a745517a49e1c2aa8ac2f32579198e86683848cbf197c33192fca36b09748da55138da618aaa88c257041d4be629c813e916f212445b4137888612642134005a5f2001400187d7026d543e0448087045e00bc09f550d809a0524265550ba1760842a84c2410be6079c0fe550785020b5405255058db212caa81c60104255406082814f0322048aa7fc5bb0906131aa7ec24d29f70554265400b807e212c265800b07f553e607b94c8a9ef428c26354f58d021a2c25c54f3864e049a9b5c4990a5e4daaa78c6710d020abaa77c0f301a9435e12f90d6a9db02a4053868ca9d703fc12f86f1061502de05b8034a9d30c5c01a530983d64c22a73c6cb08ba1a8434651c382b2470a410c31306ba20841c2484d909a0feaa72c7470f3949ae3b5926aa9c70c5c18c9160a9c31c643ab54df8bda17ac39187170a825376221842285bf1eec3e880c3001a04ca16bc2df0d020b5a162c6b90589536e79686790eed536647a8784a9af23b48569284a9ab1cb49d854d3862a0edc85c54bfa97e11b2a68c3a9157d533e8a683f10e520c6c01a53818d224e0285ad179216a1722a66c2f9235d0e1e1d18386a99703d4a64c09b21d9531e350825f0de2461c23654c58d264df2a61c0b904f602aaa60c26d11a93d7e7af8d00a97f1abc876846ea97b1c643a954bb82f21f743e2541182065042a3ac43507da11f4a3a530f82864c3a1b2c365262350bc099411982324c42a5cc08f297142c635390b0a97303640584017802e07f2a5bc5b70ae21672a5ac1e7044152ce01f8435230552c6012801d02c6113c04554af82fa02c2a56c445011552ae049944aa8c30514a3054a98e9e043aa53c443093a108215bc4450a5e4c6421242ad855a19e415b54a5a6721042a51c321024952860b384aca93f1834119484d909a1542a4ec6210465526e0909117a22e073aa4cc0f521d9525e07280b0a92b02440585429829650a28f8c14523e204d2a49c261011552460a3824d291f04cca46c367285f20c43ec5411828650bca08548b8cee12e2a44c08f290f036406154858c9e1a7437a5483839e46041b3548182d24412a3fc445084151f63f381d8a853040ca14547b822204faa3cc7e703ad51de1f694758a461032a39c25b21f151c60849304a8df2de442481a107f60044058546d813643c2a35c051263d14ae18a852aa8d30074012808aa8cf006c011808aa8cb10bc23e84c6a60f2de4983534fa69e049aa31c015001a4cd40585461809a4612a2fd1f5115e1862a2ec44f093214bc210545b801a02c2a2cc7430e821092a2bc05107da48da19ac335042551563688628a8a70cfc911533b82964ceaa28c1190305027e19f90fe813b027404f868c801300ec0ec87e70fd21f1c26580090245513e24180c2a89b0b0406053bb849e4eeaa25c47f0185512615e80c0a81b00eca0654478076053c21d940ca88b0fb4307840ea88703b4876544189f2152a256c04101ea022a24bc49709461a32253c42d07da10341fd884910a90b4625384ad0d190b2e16582d10d1950fe28e8134a87b0414193812081670a340595403847e500a86cc1d121b21542a1dc04f0f4b1e944188360a5b300f40a4804d087e4b62a1cc145020e47c40995437848a0d441b05435884e10a4041802d01a950ce11d81e703fd50c627c855b0a1d50be96f8122800b215c8c18005081948960739224a85b13aca15c6a108e9028e05182cb01a950a60ce942783a2445c0915425888212ac92350d781fe435aa11c03f086e460aa10c0930181234e4698e77031239faa0fc51d1b0550762fd941b914e22ba05ac0e10169505e050914c946728cc57a54058d0a505a6ebc1511bad381ea028dc51c0e0ca46ac541981b6350aa0bc2b528120aca5e8c60f17a15056192814d0241504e0a19411820604caa01c34f06c1398ea018e631ba507ee00981faa81f0ca4973540da3061f2c091540b808a010415a54098bd217bc97d540786a20d4c6ef5405a80a356c1918d54a80b0c941938dc6a807091c1208dbea80350040cd81891aa150066ad81851b25349e07080e91a4d4c1e3e39306a7ff0d049e953fd813203526eccdd91bfa08f46f54dd9849609046ec53d9888a)) (q (ReplayFast.packedGroup 6 0x23c060564f854a53e2b26c44b008e014c07891b4ac97057c88156498f960492b23c45d09a611b2b22c0f708dd45ce35092d10e4a46a48b9526f84fe49ba946d0b1080e4a32b1cc6a12c71590e081940ca2e71dac8b9557d887255f2a7fc0df29fd5476126951c9def037477b55bb878656eaaf8c7352be15676399959cab131a84ac452c98d324b2219ac69f257d07be0f78334ac8343e404580530961490e1dc9242a99f0164a67543b807a50eab03c2f12c0d47ee34c92c903f247eab1fc6a10de9563e5c88baf08162e2274bd58f01e207224b8c9711e2e069c74b41d5862607542ea563d827e00a406a563b8ce21ddab1cc4e10df158de1e18fa49117221444588cf233e19ac1c556358dae466ab19c25707d11a963529586ac63034c868562f913658b635b84bf0dc548061b591148bab0c4c900459f8b3e175297fc10325fd58ae1368384ac53208c389562784ee08ba963d0ad11064b1ab12c6312532337a824d0490b8a3f0ab11c6312bed588625f86e8ac3f1ad4371561d81c24612b0dc57b17354e7e318939eac3315e457756178af22a5ab0ad1c719e54fce0a493f2ac2713042455395809e01341ae5385a5324e549c256098a1614342019608870f05c41c3561188664e92963d2c70aed583e0f594c2ac1b19fc23a554b88961442896c6a109c2114c225954b2259582e224850aac1304b4045560784ea0abab02c0d305e21b6495d5603a23a151ab00c43f099557fe5f483c316a957f617c8fdeabf709d436682f305b157e68cf88f51076222427785970f0e199e3338576abd71384af5517d8d9645f2afbc6a3090d57be13495eeabeb1b042cc8786abe71d447ef55f18d82166c3c355e98d8657a2aedc313079e197c3b795db2bb957be35a939cabdb19dc33f86f4abd71a848bb42a385320a8c34655e98d822e22af3c2f12a45579632387490d8e105c31355e385f2548aa60c6c329814abe2cf92aeabc31a2416e53a384f24e8aaefc2e514cd577632f91daabb7237433490cd226118fe36387490c7e189aaecc7e503a5575e5d3919517e9545e35a9516abab2cd48558bc2aba719c49948475089213aaae8c25d2229573e03f830aab9b1ad43608c96ab97015402981c0ab770bc4add558d8e8e5632ae4c3a72a31571e134939c83ab087c41b882306b1074e0e9805f03a945f6269917cab8b20348a5552f84fa54baae1c4872b830b5c12a9226ab7f0ebc8ed55bd82b604faaddc275270956e612a8234a19343245cb55b78d6a2e5aadac2f9107956ce181883ca9db53b40c151c18d220b9496491c1213556c61af83e6a3f307e496491f9065d45de17c9176a5fb0f44361826d25f956be06986d922e21a2c16e557388ae55caad6c30307c93a9e753838aab57034c0e455a98d020acaad3c4bb0919569634e90baab471a8c15855a191ba425c8669392ab3f1a8c159559d8d7618624b9c3a904d21a6c4b9528986224a249be559b8d222272accc0cb05ad565e128830aab2b0114021834aab27107c3a486d12581564606982d68e0f1d84383558189a65604ac54713906e5642383c7070e26233c8cf959191de4e4a383c66b0e0d563e0e481c5014203528b9c6cd22e55076366941cab1b16b43c5499f89a6267aac5c6a109a647faac4c4d308ba11c2970c10302864b82885c5af2215558ea7695629d1706947455587808e01143055585823a0cb2ac1c5e30d7a115c44e481f903e239aac0d4430965175626885d4aa9f169caa7552f845a54baabfc6a708e155f62f983fca60715bc981557b887a132aaa7c4d12a9d55e63a08626aaef1c6c3ac55758d4e1812ab9c6c5113955c602b80590c5d55be11088010fad55b63ef8176aad7087c45e5569a3960742a57c09101c2061ca575567820a0482970d2e10265557e2f1955e8f33200c3cc5205806200cc902556581d247c2ab1c1190305558642087d8aabf1ce4467555d8262152a947c81111360b0c3728219251d556e3189298aab3132c9a45557808a0104156555589a247faaa9c4570aed554625d889b0dd1553e22e9170aa9b19c4aa5c67f08d93e861fc846c9e233e840c88f349e133c240ce8f10aa931ae437255478c823e163a086289e233c240c88f849e133c240c58f10883b016420e8034aa8b094c118554381f25322aa0c6331a1102a6054809b08e554fe02a8053039154f66538ceb2a7716546664cc999ce33242ca8ca2aa73182c941820eaa6f0a347f951718db245c24cfc45d0d42267ca218472aa6b0c0ca99c6a30df120961368313043e0d641618811104954c67fa82931d71498613b92608bf71e9c44d85fb05161b92a97c6d305b24e54314552d84fe3cb2a95c6970e5617eaa94c6af08e9437e27190deaa4f1a8c13c82aeaa43099c84d466391ba19a43315135a26a35a2a0ec2750d461a3297dc6af22124bec15952c587425482927c6910c665074a92480b875e099c17290ab2136202c47351dba49e450a273c4e723b546569be919525895496319880eaa47077c1f2539786220e849cb5521862209a41c28839106e202440d872f03f2426c19582e32a3f0d7c1f0545f8bc6517a004c14b00114db632c936ca63317ac98c4005809a0012863c5ab218d2c8e2f18b22a1431c9c85055178d26545a9b5c5cb26d5213621b884ca84f052ca1342b7a7b20adaa2bc42d28ad) (q (ReplayFast.packedGroup 6 0x47cc72353f788f24472977c25d0d061c8c33984730a1a03dc88a5203a40610fc21e8e52a4074bbc72f51fb886610c472f51f39cae183c6f25193a32639aa8f6c5eb0bde4efa720ce410be6372a8c9cded0c1e393a5b8ca0d25a129de2f485eb2a8129467358e430be63752506c17f0302453237cc5eb141a1d442f486f92456114453b83d90bb92836506836f27ba1a143398777055e29445b88e2c98b7340c9018c0096e317a45b84a518d0a1c941ca4a0d8df217a42f5922b08a229dc3a883dd0bb927e62f48bb7180631e417896fe8df31d443398c5b1cc227e41bb83090df25c5a4fcc7170cf61a0c39185eb00aa014c02c8a510966151c4fc91931419316e53b867b2c7129de33d8a770d0a17ac2f7826104660b6462d8c350bd233d4318835f0e4a19cc1b783d705e22fd43bb839516be0c3c3978d0123da47ea730c5e90bd6398262dcc5b14ed398622893f698b717ac2f78261046619ec34285e905b2398417c8c5a94ef1d442f585ef04c208cc2f4836f06ee4f748f98e6108a248aca1d8a772e3638f253bc5e9175625f453b8dd4ae3717a42f5845124561bc4b8cc2bb1c015c5e3bb936ca87717ac2f78261046637b28f9c7250bd217ac67d8cf5174e30d45fa821f1bbe36fc1e681f918d24b0c5af4e6d84c21c5c2f485eb245647ccb874e6186de4f743a886850e4a17a43398e6107b20f743bb8395055e38b45b8d43b1ba929de5b8897f03f229dc7368b1893bf277c63c83b31591277e1d483a7161d26764ce832b13bd5c56a3390ecae2717a42f796f08df319ec33983d70df146fe33d8673237d50ee8f6943b180547b68f69711875e0ea45e5570f8cf619cc37c570d9a2e36ac1468da6867b084419e82b2ae17095411857099b16363c1468d14ae0f09141248dc2ae0b1c5c3ab57038b8a391ab80c5eb0bda14dc2125541aa823412b7fd43b16d20e846e3543b9a0a07e45b44bf98bd217ac5fc535181c650ea5fec32726a12fe65fc863317f9328e35986b71945567e46288950e461cacacf85f8adfb3754700828d1a5d5bee6ea8e15064e359ab7cc5e90bd65bde04180810cb95a562f585ed2d295bd62c48ce0ade71b84700429f8bd217bc14f96f184ae0842901c1f916cd0cae188872f04d207e484d920306554cf6006933caddf1d5c229912ea82f0444a0b56ed8e2e17a42f582552dd71d5c229865cadd3352471d82c11bd55b9e22784eaa3631b348d851c184ce4702b72c6790d021bd22d0c5a10f155b8e070814b0332073a748ce911f16065474c4e918316068474856dfadbe3c6c0d08e86adbf0674b6f51b7889e46dab70cff9206a0a3475e56df834e3a62b6ec043008201147918ea503323edab6dc931075a265ab6cc6a90c821812b6bc5c50b86422ab6ac55b0ea55b4e32c865b0115522e338948a9deb3bd42449086ada34234844847f1df527264e485652da227328c5c6cb00b2014c22e918aada315ec489562f8d2e4644319962f11e15b3e3198ac28e8b1b3c3a29570ad9b111422784aead9745c4b589630ad931914abc55a787625a9a8d8c6a305e646c437c80bf2b4d51ce0229472ad8f1114982853700621082b62d6c50b22165c66a56c599761634658559d80aa01642a5555d8e66087c8b283d311e223bc8ce88232aba5672b61d5470d5219049848604ad8311642bb56bf8a3214747c154ad80b252b2b5ec0f701fe4d02b35c3152cd520561248814870f0c441c3568791da42b4477881b11e220243d3869904d20c441d0872f03f24b24898829506565a1c19785fd0872092c78e56bb8bde08dc6f456a18d7e5a82b5cc3a904d20f44b5bc6c31e3d5ad612e830aabf30ebc9d8551f87564292963c1991d610e362cb84ef2bf24b1c1c688ed0cd21e1a89ec3cd062644f42ea835905c60e7ca8f56b389de554ab58c443084944e639c9138ad5f1ccc3c341d58e760752b56d397215e57c2acdc5e12b3545562f0869722aa4832337c66f07154bae38685769e3f3c7cb56870525d55ab68a186ff1e3d5aae1d49518ad530f3c38556a78d261dba41dc8f310760c4cb52c73727255a8e382838aad430f342ea821f1db20b0ab4fc25b04215a7618d828322cd199e84b888109de165c3338b96a2731af489c569b8d6a4ec246cc6c911b1577604d80348cc7197caee86630edd5a660e280a10391476664291d8a1df09e41de90eead2f168c92f5695888e108ab41c5e12d0554563519514ad27168c2eb5691876e0f8ab47c68b08d95a3681585f31fcd5a2e1cf920cad13425c8b25687852e038c14a568589c21772b41c699219546060a881d923020d82b40c3a7165d59fe357846cacfb4a2c0f1567b901a1e12b3cc3a92bb559de1e88784aceb09b4ab9555d86ba1024aae56738d6a1e12162c2e5058959c631988daa937052ca4d52c188364b02b37c4092b3959b639b95daa50f0f4c943566b876e0e5ab34c6c10b321dfab33c5a90f1559962b28756acc712bcb30c44508492c1635a8b0522f1567e1fc850aa46b0c0cacf51a38d3a193ca4290b7246a1bcc8d18754a9271144a494ac3a31e2b0ab2fc5af223159762c8965b8e6a45e2b2cc6c9233531ce0b3808b088a113c2584c5b88a248aa561cc731586316a20ac4150961595e27c855b0a892b0e2be8ac2acab034c259565384a207c4164822ea6631f543ff9330aca3) (ReplayFast.packedGroup 6 0x52aa9e5cd9f279606446b153cb9b3e392c2348e55085e037c2a485091cba4b962e091d7a9ee36b606f92f08a9311a42a48e589a6311a472c45498bd611e488e847f1c9d15161a89490800b02fc721867b0d0617ac00285450a9236b423484b5223a34c438b8dad0d661c8c2f58e430cf61a0c05f8469096a44742a594cb217e475c9e592e52e214f2e38b86b30e46152ca6590bf1ac6392c0d48e252c9e37ec05f867b0d0a17ac71b82dd057e563c2be8b84a5cb1de42f58e43223a279c2b28daaa3af19ec34180bf096a31ec2be8c82a37f0f441954dad9ace069c6974dab86561c5c39185eb223a152c6428da9a3ae47926d3cd63034e34aa698d6ef1917395423f8e4a93cf4f444f385190a3635ea4f3ce490a4635fa2a4c545000a02fc721867b0d0636dc6a98549096a36cc24185eb223a354c2a48db31b6e069c2db8d1713ce1c8c644c5650a191ace02a86b293cf1c5c391971713d2152c359c1111281152623481a71a2d15160d88dba818b1c8c28640059c86011c33985090216152400280c503621514054914c8a8b36cc6da80bf0cf61a0c02a80592c5e35b42598d311b6103160028db702be440c08586830ce611cc054895d016749a40c140058a12012c2f58469000a44740628e5d1a5636dc7258039011e03640d5815f08623894881809f068638446e88155048a132c3d980b307b637ea062c1b11a2e06ac6d7809f2e0900162348509017e11e42698545093206c438b8db51a2e36c401c808f01b206ac6d7809f000a4f2c3ac4005813e36b40aa8431009617ac2f7910303760d0c6b68da70a3a091426580050f7e0d4c0628da9057208da2a2c5090e2e19ec34187230bd636dc25c81ad0a8a42a22a4c5870216390c38b867b0d061c8c35993cd01360164ace8469030612bcb77854913c6279c2cb832a8d67390c28486730bd65bfc6d5955509c244742c394df09761c5c33d85e90ce617ac3b8878f065627542be91bf191a322c64486910d6618ccacf86e2a37f12247274dab8892161c28487170bd636ac88e94df237e12246d88e4901fa16d427591e50f3a0caa6d5c4490b0e142402580bf008e1c5c33d86830e461a1433985eb0972135402c90a90a2a15140ab93c5011608e40d68db51a2e16d401c80d9035636bc04f83431b5a05543d4843f1b72435c53b8dab05625c3416d8da9057a2c5a8dfc5870216537cb8b85b5237e4b946da57178b0e1c5c33d91e52e231e3c19551bf8ce615fc2bd91beadff1a0c3398472addf120c2448e46ad9f4eac0bc56b18a3a47c2b17c7170e46015402c8546949b28645178579149925961ab8964a557014c95555dd87b25c129f7d2d927dd54ae084914ca60f0dec1ab8aa49003051c1a9822106ce200441751e399562b6c2bf8cb2a37f4afc64751bb8b7206840a281d09763014c5d84dbf8bd617b4b5849418bde17b402095dc8f6f09441669158815f00ec14680af260e250400787b70f45340e3f387c729e531de2f485ef2d3e0f0c9ee4c71849651aa62dc3cf1585310607481d09877013c12087a298031c9414f834728112eae154944296f7026405e4221847e0d4c1104b678e2e5bb43aa49c18b2658ba412c67b0d0a014c02b82e086570cac70a89c11c7a0d3c2f585ef104a0cac5d58e6b0cf61a1453b82d905f22fe24e1c3571ae927062f48c3b138242fc59886991756316c17186730eee4afc1cf83bb18822efc60792c904d2478a4e0cc5b1382270c1958725180231c414f830916ce2efc1a487170eaa1d5c0b196d296cf31dc5bd8c5b188631c41818b3104ce30041cf82e30bd230ec195871703f2426c403889516ce54aa63bcc5b05f231c662d832b17f1316e2f585ef18b608dcb8c8b7a98b70cac38b867b0d0a0b6453b8754988317a461d90bf078a2cc40fc8bbe980327044e1832b0e2e1c942f485ef0eaa1d5c5fc825f0cb20c0c184808b0422058c1a28e07177d2fe638b85e90bd65bbc3aa4bb58bd617bc128823296e32dc402b867b0d0a46ec5b8c72516e12ec602185ef0bda0284085803497570cac38b8b678c621d5253bc5eb0bde27e612a823293bf1f940e7499d933a300c5e583ab154526764ce83b1074631e24cecb0f074a2b224bfcd711b06183c6bd495da79a01bca644825846e37b237cc9df14e90cae37c8e6b175647b437c867b0d0a17a433985eb14ee0cac41286f51a0e31041b7821f27a636fc1578c5a904b0cac53b8bab06be1a1439285eb05c60e541b7895d1a0e310463b873b0d7e0f34412495d84ba5c6c0b4872517561a141ca82e30ce61ddc37c835f0cf617a43798303061201b422791b31492296c4ae971113390cae53b8bb106de1c945d58685072a0b8c339877706be17a4a0489f912fe340c5da8c7718020bc41d2832b16cd25fe3398bab0eee5c6c37c867b0de6121c184806d089e25fc86d4bb194ee19cc5d5877723da1be433d86850bd217bc37a8bb1176a0dd41b797170426300463b82af074a316c6e34a7786de2fe42f4867317561ddc53b86850e4a17ac1ca91bf074a5b3c63851bf9c5a2eae37c8e6b23da5bfc1eb86f9237e2eacb8ccded2e3238f25d8ca771a152eae2f485eb17622ed43198baaae371be48af56ff8cf61a14b7f57178cf61a1439292212dff0f5c16c56398aca457aaa0cdb71ac634ac9a18d80a87733d43198cfea3e7))))) (q (q (q (ReplayFast.packedGroup 6 0x263c34c83a911991406703890c85db1b74391850d02ce17ac23c911d017e011c38b87250e3a022c2808239236606c448a86ed1bf6023c17647f5889203f423c85d109d611a40d680550bd611e488e80bf008e219c0da86ed29721ebc3dd87dd027a036404781b5017e015443381010f1a0cacb2887f51b3e38dc1e88176922b02fc33d86850bd60b746fd82bd2d751fd623c859323c91bb669284891a5501967218469017e011c0328055021206b443340659c861424224846901fa17ac23c911d0e2e1c8c2a380650f6652e469284890dda34aa032ce430a1217ac23c911d089211a402387f500ca27f4b1c406593ce1c8c38b854715b62b742c58e4b1a56019472e47f58a1217ac88e87230e2e151c22480fd0ddb173c275879d0b61019606c8039239a057c07e804b017e19ec342867308620194a8689411aea4ffc8828d6f1ae2079c37684c904c20b6c6b982b101160a3415e893c8ddb35c43ff8d8326960af41608d9080cb019421894f70aa515262f58479223a011c6d8847f091236cc6db84691a2e52e43d987c9239a15242848db508621bb46b6851d0292154a376c0bf00aa04240dd88668a931c5c33d87231aa6143498785cb1ada14cc9e5411f800a390c08f85491b6224542f5911d00b202fc33d86830e4636cc25a93d91b6a10ecb7f850d279a17044ed8d888a93390c2a484690dda4c0469246ed889217ac88e90a908d202fc97281ad0ab64f8a2a4c0bf1c8619ec34185eb0a921a0c33d80bf0966390c3fa844d008e1c5c48b8a1b1cda473c721844d0bd217ac32e89170d061bb48c34a1b817e19ec342825f04aa37d46f182db057a29f23fac0bf0cf61a0c50d84b31c9a19ec2f486730bd62b4c3fa8ad0943719ec34185eb223a12d49ec915e823f0014721811f1cb24c0450d4d9187ba37ca644c1432c85286e2348d2e93fb1c5c2f485eb09c217444d3d22b0ead13262f485eb0991250621894fa922b11a49808d1689931bc4897411f881210bc0028e43134e132434184bb0ce6047c23947f58c661bcc56a411f9c861a0c204867b017e12ec259842f01be012c4a08acd0fea15e408f47f59436245c48a8723159e32242848d9d01ea011c20184c7095a21ac11c87f5099654340aa8d6b1b224f149ff88c7220a0c8419f8d8b1b1e36346c9828b25cd250634184090cf602fc25989170e46532c9e690bf15ae143456685790aca2b3a264c6830cf602fc25d84b301be012c2f485eb1b1227f43598d6d15a22b4c48b93cd1282354c0808143018a112c987940d0f9608e431a88591b72132436e865c93fb12ecb7f49a78d06102433d80bf097612cc4d389fd0af22b324fec683081219ec05f84bb0966047a4d3c42f01be4f4208fc6730ee22b5a002ce43000a047c6c489a708d236cc06f81911aa614246da85c10876276c6d8847f27a1276e06f85eb223a11e48eb49a79b12065468b411f800a390c08f89a708925bfa4d3c9db0d06011c38b867308e603f44d385090ba213ac3ce89fd238631f42ad85b098fb36ac6d349fd81fa1c5c03990db0cb61d524d3c5eb13b64474391804b017e011c28689a700e608e44338101021227f46ce8d151b3235ac218803901b205243cb87d1287d27f60ca8d2e934f1c8c28686730d0611cc07e8a1b0bd6276c88e80472386174c04593e313fa015c0cb81951a42344c6928d291a360cfc28e8d1f06a6269a4fec04b1b3a34546cc8d6b086200e406c81ab029214746c989fd067e0d0c2bd8d911b1609143d44a1b808e1c8c042807100fe059c63e49db817e19ec34192e5096603f44ed81671b59276e341867b017e4b9425984492b1612e407e8479036a286c4ed8d9d1a2a36646b584310072023c06c81ab290e364c3df83d907b654346c882491b1d276e05f86830cf64b94259844901fa562c25c85cf036a286c342872522ce16ac023867313b6219c08081951a263494694851d08624fcc3b88a198af6478a4edc67300e6174c95f8a1902e227342bc89da943320949ea805700e617a42f58a1894371a1439291670e46011c38b871d0bd217ac284850100e6015c9ea88251392537c0b88a19943625ac50a8a190c665ba2a6fcd15034e3542972c6850d0602ac02387170e461c9438e85eb0bde01648548867027a431c2848500823f02fc721867b0d0617ac234811f0a93447485485ab0969047e72180050a9211a408f8e471b32037c0c88d5d0a12392421d92e4823f001408f94df1c8553fe35d93b0a9ef14746c254df8d0611a433d80bf0966152433994df0b9a1dc4643c8bf190e15f464c54df8e461a0c234867b017e12cc2a487171a62037c21781b50a8e51a42d984c710d621a43ea87bb2956512c6ce8d6b001a50faa34c7170cf64f2e3c485b09b5b011c391808500e231f6b0485d2917f15fc2bd8c8e8ba71c8c201850d02be51a4097411f9c8611a42a493cb023e14242e987230e2e1504341867b017e12cc45f8e471c9236b485194fe917f22fc72985190ae231ea45fc0df29561f0c43885b728c9174e39187170a821a0c33d80bf096636746cc8d9b0a3216dc2e98c7c823f390c9e584690a9203d402594df1b32366c6a880df0b6e10bc0d484c71b2621ac43488710fea1eeca25803b011a003c87680bd05120aa46c78d8b048622fc08f806aa9bf06446af8d5d01be16dc21793d1a9ee) (ReplayFast.packedGroup 6 0x97c0949186816f1c8c05b850c8ddb062c0ce8d508b3f06746af40b7816e390c23480050cf61a0c2cf8bb10d664f3402c962f09661bb44348d490a921ddc4f1486980b21acc4fe920327be21a4438887f0aaa394c6a28e4908fe131a434c6830cf60164259805700921acc4fe92030ce617ac43486f71bb201ac47b88fb11f2270c8f948698d6627f42f485ef1196593c731806b034600f46e346edac5e016402b85e90bd6249c491891925da47cc2a4863311c1167e7218469016e480c00293df10d24ffc63e8d61278a167c3768c8b1b411bb672184692406001437691e9239a15546bf8dcf009a00f412384ca8b3f00146b0920327be167a645c5eb1b3a362c6b5803d048e01343d485150a3a42a46cc486f831621ba63ec36f10d1250e02a952a8ddb390c2349203000a011c2f785ed1cbe1bb40a980550212250c01a80991a9121a605b886890df068c6c946ed800a390c2f58d830dda47c428a90a890d31c5c3ac459f839a390c02393c1031636746c593ef1ad502de38b80c5016e05848e742ef8e5e47e205bce43018a001423493df039a17ac1778153016e016488e90a9279a11e42cf8515102e366c0c591f115d235f42b8853d1ca9205e21d84c7238a154205bc00505de054c721844d018a11a49ef80b71c8e10ec40b80730472095412d93cd1bc6372c6cc804f007a062c9d240b785de390c22680c5000a11a49ef81cd0e2e1c8c05b8869102e366c35993cd0a8e35f428e85dd140121a6218805102a601cc11c825b04be4f346c78d8b007a489205bc2ef000a390c062846927be062c05b48178bd217ac32e86dd11c102de0b6843100a200140a985e90bda390c2268469008e17ac2f7881710d2197436e8c7d00aa042405b918690d308e412d88691b99205e002843102a615548e6934885df17a4721844d018a001423493df039a17ac7298c8b279a36740c588171c92014421782ef0cba48ac11c825b131e373c434c03d2749205e002818b039a390c2f5911d2152167c28a8ae923e215c46bf853d1cb90bbe36e8e43018a00140e6846927be322c9e68d9d1ca61a0c21784cd10d221bc3dd8817295635140769443230e531c144823905de37e2645ce5300a601649ea918b1a8a392423f85dd13d131f64708d9b1c8e5ac46be4b67800a054c721844d09922b4c2f585d31a4a014421893a4963b343c6948d131a4a2ec42e1851d00ca3452569c0e701c23472568c9fd274a1e8c5bc80b10b8634a250dd1fb1c9210fc72649fd82a605146bf49c992c24f9c6a48d451a72343c69a8d41087e054c2e1824701c214743d449c38dc234f423f8df4934701440278de2931f054c0a88e0e92c300f401c8d189287012c0028e430bd625040e882b90fca1fac3dd92f108f244744a19183007a3734a558dca928708e48ac8e62928355a4a10493d81d25062466cd331aba357c17dc47f05f51fd601d803d1aa91bb66d08e571b0655942a4ce5f283e393226ccddb13863822232cd83086635ea032c10727e5001600280651b750bb61309114815f0d0c9ee40659c860194057915f09b2152208fd6f31cd502be02387170cf61a1428482ed08d2174408f8053036e06cc0d780af0f1e31f4232914c89b31a0c33980fd09b1047e69981a71a1d01967218047023e112c03282ed01fa1c5c3aa90db00a6352a2e9c49d22390bb628480470d0619cc23985ef0bda352c0298099006a02be3918725036606bc08d40658cf61a0c2f5806505da156c85484b3036e12ba032c44b231e14240b380650d0a1c942f486730bd603f423484c90ea2156c2e990a90cba2d9c11c825b06920ac405781b7036636146f68e150d0a19cc158872506921bb472796fd2df6148c58e46ed86a6051c6b18d2b1bf63744193810326ca4d422e9c67309a64db402a805300ae34d469f8d3b06a6268a08fce4300ca457c08f80fd0a931c5c3ab826106de174a08fc5e9089a011c38b85eb0eae48ac736918b122d01962a4915f023e352c07e844908f227f42758717036e06cc3ce8064815f34cc6878d3f1a7a34e40a694f3064e038c96980ae8a93047c0238479089211a428480fd0ba213ac2a4875102ce5b4c02a805300ae34d46998d3f119a34ea2a4c67b0ce61bd40b3894123660f6c49e86ec823f011c34187230e4a19cc2f785ed023e14242398d4b00a602640d981af25d10bb6339868308e6112c33d86850bd217ac3a882ed225e5bb46a582d927f90bb62b286730d0611cc07a8167008e1c5c33d82ed2da61e3c02a80531b56351a08fc7170bd217ac08f915f0eae48ac1ee970e823f11348af40659b56399a002ce43000a047c2a485eb1c8611e488e87170cf61c8c03296ef19161fd428481df036a151c9e5493d8e2e19ec3c447f58e4614342f58479223a5bbc1768c8a8eef395c23f8e4c85db17342ad946880cb390c03282ec8ddb1ddc19542ed8e4614343fa844901fa11e42e884eb05da161c3c68daa85db1c8c28687f5089203f423c85d109d611a42f5911d0dda0bb248ac3cf065523361a99410904b050c97f46ed81fa11e4391850d0ba213ac38b867b0d0a19cc3ce8825065625043bb83db2c7e31dc2ad82b128d21bb46fd8dd1122a0a3449e4777904a01cc34287250bd219cc2f78777072a27241a3821323a6381c46649418cf619cc3a883dd0de923364b089431332)) (q (ReplayFast.packedGroup 6 0x34bc6d18e4f01c2086a39dc00505f6031405b87f527b21f0c39d8d0f1a6e219e070933b25a617e239dce430ce602dc34180c508e61bb422584c9000a23ec17d814b01fe011c06d873b00aa0574433808b020208e4091940d0f961ed4a5c8d2d086634923fac0050b72399a3e1c2fb1c8602dc22586730d06031423984c901fe001402393d903761cec6878d491a8234d42199343049a090469f94811a751cee17d8e43016e112c3398683018a11cc26486ed000a036c39d94b90f661f249878d848e774f9c6968d251a2610cc6448241176a346a17dce43016e14246b340c5818a2294002421b8866086a062c73b2c9e390c23486ed016e142400280470e461c9417d80e9127a357c6cd805301324cec8a687cf0236224c2c0857101890bee39d964f1c8611a437680b70a12001417d8d5f1aa21fd469988690f861eec43887e503a2019c26389db08fe3572434ce43016e14242f594ab25e24fdc6ae47f58bde17a44658e43016e142417d8d5508d2357c39d964f0fea1bb42258005008e1c8c392805301321edcb26914d1aae356408d804f04760544b808d5d085e556217dce430dda001402382fb00a602648a68101284d0bee39d964f01ee17bc2f488cb1c8611a437680b70896001402382fb236a24ac43488f71ad617bc2f488cb1c8602dc28480f7008e112c8da873b2c9e4fac2348d9b0e4a0d2433d86830bd60574b80808b0966097c1288d8d1b32368423f8bd091ef0414a134869800a052c72180b7089634fc69b8d431a7234d412297011a820144217821a85f700140a5805500b223e449280051af634d421782fa8e7703dc2f785e91196390c23486ed016e112c2848005008e19ec341872506961cec434964d236a24f402a8059096623dc47c892b1af634d46b78d7708fe0ca44c3492b800a24960a587778eee4c3a47cc005127a50a46be48f78d0619ec02c84b300aa00140a58e43016e1424392834b0bd65c0c47b8dcd1c3635f419492ff1326102c4c348f78b8a0012434c00510d222962e288a4919b10bc8c148a59a62390a436c433230521a672180b70e761bb4002814b0bde17a446585091c0e049c3d4c7c70fce074a3bbc7c728f91cee72180b70a1217bc2f488cb0fea03dc23486ed089600140238d5f0b8a03a439d805502ba5c048da808b1aba356411c8051085e05449d2473b800a390c05b850908d2357c07485c50bde17a44658d550dda353c39d8e071ab22ed41228d5706a6460239dc005028a390c05b850908d2357c2e280f70dda112c023964d236a01646ae842f11991bb672180b70a1200149e786ed2c9e1cec0d18d5a8e77067400246ed9c8602dc28486ed00090cf634285e90ce617bc6e1833d27a518d63d18b790bf3061ca4a4549a3da268a10dc185020a503205bc21b000a068405b8d2e84371c8c72187770892143405b800510d2152453b86350436170c47b85f9222a5c122fcce43089200142e18d1b009e132468e823d15a6054c12d896116ce4e946878431057a17e4692421b800a02dc3bb8e43089215242648ad314ee21a42f487170bd600e410d89a68bf319ec34286730bd644742e9955505b62a0a10dc631000a054c72185e90ce617ac27084d30ee244744d185c3155a2bd45678afb15ee1cec35e86970e5617e4452886d0c2e236c30a821b08621ea231ac4e52df115264348777016e00142f585ef0a92020407f80f3124a08cc31a88f88a931c5c2a491ed0eb115262a488690e46390c3bb84490a1a02dc00287170bd618d46968d1d11f210fc02980bf0ba61d6458e911506e24f1231acdd9000a02dc569886902a617a4721877708921c8c28680470bd617bc01c892b27c642a450d89a30f4639445bc8289016252e404680910c6a4534095810b042a5c2231ac5e90bde01cc02982111391152643480b70bd217ac5da89c300aa0164b178927124624644bf85490a3a18d44c78d2493871c8c72187770892143438b95d10eb1263e5da800510d2054c721877708921c8c28680b70bd600e4070892b27c642a450d89a30f4639445bc8289016252e4b89809113922ec46d085c3191524ae00280e102a6390c0238943011a02c45bc87e70b860742492c5e90bd603fc27284e31bfa170c51949218bd219cc2f584d32aaa28ca47dc5e90bd601440258921124a35046a48633223a134c49548f98d0a19ec17182db0bd217ac6968d0f1a36170c15e8a85150e2a0c31984e1151123de9ea84e1123921a6721877708921c8c28680b7000a34a407088fb0f5e1eec43484c91bf223dc6a280e114ee379c15e965091ef1ddc72188690e46143405b8d29000a038447d8b790fce014c07988f70282263c130918691ef3cbc00248698e461ddc28680b71a52001407088fb16f221a401c8e5f11ee286c9768de711f230ea47dc0b1297202446a28bb11b3923e669486850ce617ac6b0898f067e4ffc15a8e1f1b9e0a4c53748f78eee02dc69488691436397c7248051000a038401c8e430e461434023805711f235140798bb10f6e36746fc8091049602c456887b3278a23dcb0448f981c200e42f585ef29721ecc11988f78472094c4c7946a90d3390c2f5911d0ba611e49808d448eef02dcb7f40c5837e395205bc0051c86011c23480b701ae03a4073893d1bee014c04c914d018a014c234871708064bbc3ac40c5818a) (q (ReplayFast.packedGroup 6 0x51140f3860f10b61e3c8b38d971586200c19583d12695076606985ef001217a4465809900a601048a6810108f2128424e87250e2e1edc0e6805f000a0fe433d86850f1e07148b3832b128607646ae8de31b9639040c282fb0fee1f2c090943d0652086a17dd43306520c9c10dce1907ae382a0ecc053008202648a6810100121edc2f785e91196016c6f6800507da17ac3079445158621540be8dc907a20f3c5bb417d800a00fc2f485eb03ce17cc3c9817519b5047e39280090f6e016c002803f0d0a17a42f58de91ba2367c7258e6503ce0fb42f9860f288a336c42a879322ce05d463540b788a21322024c0090132014c020914d02021edc02f806301ae001405b80d508f2128424e811f1bd2378c1f68523009204d208fc7230e4a04c408d81010012017c06b811f27d204cc4f383532962097470885231c15047e00480630fae1f4442b87e5023e062c0be8e4b0b72074a0bec131000a0fb420694450a46279c732844f0991047e0028d9f28ee3662062c3ed081902de2f780090bd2232c04c80530082453439187250262046c3db80610572047c3ec80b7100636346c580c52969047e08080090f6e014c02f80d727d204cc28a8dbf023e0d5c1a98e311c1250fc12e8161236e38d208fc1011bbe378c1a8943f1bb6379c12e94b0816f062c00482b9013202f40298041229a04043db85ef0bd2232c0318061000a1f643e988030fbe212405b80c51bbe37741bd817700220fea062c5ef0bd2232c020806101ae0d5c1a98dc91c12079c12e8e6102c2088c0458e3b0886183c71840b79082200c06280b71b9252d46ef40c59bba52d46e340b786f60f5205ad56f026501263eb8857081900260738e00800f1ea499d40059c860014003800915a611a40244009800a390c05b8509023e4f3c00482fb000e16e4062817d1a5e219c05a823904960934123833d1be1031608f82fb016e001406288671a564f6469240c5800a390c05b8509023e4f3c06287d30ce61a0c23982fb0bd621a40ec8103261e1f2c9f487b50a2a52e48548d2483b3390c05b844b03b2392cb808d8083b34f646bd81bb1b3105f600280090b72390c05b8509023e4f3c06282fb029600ec02887a3086634bc43380b5816a1ecc3e4930f1cce36140dd8da2816b001472180b70a120bec0048d2f10ce16e49e780070bd217bca5c80b5051205f4b4f96fc82fb36846a481bd1cc9047e7218469001200142e28e58818b390c17d80050f8e4cec00480c5261e047c234817d0d6617146be417d801200142e28d9a823f00240028d151a2616e40dd8d2a8013001417d814b0076001c72180b70a1200242348ad3279e047c0be81d90fce1fa40628d1d18e234920ecc0051c8602dc284800908d24f3c0038ad305f6052c0ec417d9c8602dc2f5855b2151047e0028e43016e14240048469279e001c56982fb0296047c0be947d000a390c05b8509279e001c56982fb02961f1c06281271a3e0c8419393dd1a3105f60028e43016e14240048469279e001c56982fb029634b4062947c823f02dc3a88e6a818b2de43e3933d0161002672c80b70ce6159433d800700121bdc08f8af9000a067417d4009816e1d440248e43016e001417d844b0bd217ac10d865d0ab608e412d90a9018a067400282fb0296076400487e7085e1f1c0be40c585f6390c05b8509000a167c7068dcd1a06031210dc0072e1d05f617d80051b96382c0ce94f2818b012400282fb0296390c05b85090b3e0762024c007000a03a40738df6800f390c05b85090896011c3418673018a11cc07f84c9000e35940be8d5d009209341208d592902355a0bec0c51c8602dc28480071a2219cc34184730dda17ac88e85d308f24c046994049800a001c72180b70a1201246ac8151018a34440708039089619cc34184730992359410d86ed00a25842024c005018a390c05b8509000e34440708039089619cc34184730992359407f86ed008e59348da8d3300aa012402c94b91a9e35743d98145263d001e10d8e43016e112c33985090d06031423984c9000a1c942f5800701c2036c6968d0f0ba61edcb268d251a3630041a48d1f0c1e3464193856517dd001e3768007000a052c10d817c800f086c3398e430d06031423986ed0bd61fd43e180071a4a248488e40078fea1f0c39d80050296390c05b844b0ce61a0c062847309921bb40238867297202c40468007001a5034434944908ca0154b80914d02223662232c5eb08ca174c69a4869816e390c2f588a50ba621a46cc48a59a824f646a348698bd6174c0de8e4a8feb390c05b844b0ce61a0c062847309921bb400280471a5a219ca5c8da11a92014c0de94171cca51246c147c380a200140a5803b0ce6390c05b8683018a11cc07f86ed0896011c219873b19121e8ca0687c7001a049c05883211a26502402a8d19236a53cc68f473b8ce6390c05b8683018a11cc07f844b008e093412382410e76347ca408d1a8e77390c05b844b0ce61a0c062847309921bb400294b9016a0a24b898e630f6e34e210dce43016e112c33985090d06031423984c9000a073402385eb0b721cec02985d30f6e59346008e63043606f4a0b8e651c9610ccaa0421b9c8602dc22586730a121a0c062847309921cec3db964d1802398c2f585d313460bec002814b1c8602dc22586730d06031423984c91cd6) (ReplayFast.packedGroup 6 0x237484b87b510d225144d291eb136e229635a8b97135121a646e90cd212e238c41187b50e6e216c1e796a906264e4c8ae8359073e086426489571ad2254a42dc7b5008e010ca1888dd212e216c4a389c7229658144e2485b8f6a1cdc02380432862238c2f087610f6e4a2c4a5893f061e1cbc46784ef1299213e4c6928b139d174e34993b089b31de426c85d290830be445d47fd93e247ac4a447f78d824ec23fac57914711fc602280470d3a182a3dac7b50fe228923bec77d08e91fc63da8ea91472463c2bc8a588f9b0f1440e47c38bc247423dbc3b909911ed686e87ad8086011c3c7c7190a211df622e84ea830f39fc78981871e151dee4e786a513b11cee34b869b12a11bde2ae85d68ddb280c2cb8a128d6717848ab8805213517de4c285991311177e524859b13d5174e4fd859b13c9136626c85970b2a27da26cc4d91415167e01096cb0cee561a26cc59913c113261789556802f17cc00b957c88cb03c4acb439d82fe0c74968439b8072012c9f84381810202149f290ec867b449c95d822e85f7037ca5941fd8a0a1ca20eccac702fb15e455e40639b0a00141fc872303b20a7c03185d10a15018e17d81d9012e017c031806101ae00141fc872302fa43b4a2194c9005207f400481670a2204bc19081cb27b20cf41f6838083fb0a7c17d80b70e2e1d520bec2fb053e076404b8041000a0fe439187250bd217bc004844f02ce14440be88cb054a44a41a28025025d05f600283f90e4614440ec800902ce0bec14f805f00c601842ad8dbf02fa0cf41f681fd020204bc190838187f6213c41883691be2037469f41fd867a0bec38b81fd0ea90cf66fa80dd1a8107f653b800507da0bec02f8063000a0fec42387d10266501c26c417d853e00242ad8dbf03b2035c0b3844f012e01042f585ef00a606dc0fe84eb08f2034c11b817c84370d4ca48417d843604046f68e4f00c600141f684a707f6148c423817d1c6d0bee0ec82fb000a0fe439186850ce60f641ee82af27fe144217dc1d902ca0a7c04b80d7000a0fe439190ed004600a4288850b025e113c900405b800a0fe402d429f8ce61a0c7d08004843701042f785ed255507f633d86732da61bd20ecc0011b75025e00283f9012b1a0c3398474801300141fc87230a15000603180d7000a038406d80090002349c68780b70f6e34b468d80951a4a0fb430780971a26076468a810703fa104499c93e883fb0254692800507f21a0c291851d1a5634a425085cb089e50b20ecc005012a34941f68bb1037a34446958523023f5294456409781c200040048d27016e34b406d8d0f0f6e346c04a8d250c1e047c0299417012d047e00285e90bd6011408f8a3c812f0004070800901b6343c3db8d1b1a4e02dc69680951a4a183c34287250bd6345404b8d2107362b0c1bd8d22823f17cc68c4097812e010c4a1800101c2002406d8d0f0f6e346c69380b71a5a0254692860f000a0a7c68c85f30e2e19ec34287250bd217ac6919167158606fc067878f237e2ea204bc0e10002002406d8d0f0f6e346c69380b71a5a0254692860f000a1c5c33d86850e4a17a42f58097053e34642f98d2322ce2b0c0df878f122a30da04bcd151a2206143db8d1b016e34b434287251a420e6c04b8d230bd60dec561860f01a2047c69240978f6e346c05b8d2d00a617ac691837b12222b0c8a6860f027a36fc6924001801203a402f80050bd217bc02088cb000224f45bd8dcd00a602643db8e1b229a379408080970be6395c0fe82fb1b36086c4a181d91abe38cc3e68329106223aca0181bf1c1a1d449fd42fb8bde17a44658dcd279a357ca07828929f1086e07480011afa002449e87b71bca2dec70d86850e4a366c1cd8189260e38ca0ffc37b154907f607480010bde00242f488cb1b9a24f43db8de500a6010404c914d02022dec02f87f10fee1f2c0ec8d7d02fa38ca0ecce1b0082076204bc0e90bde00242f488cb0002373449e87b71bca014c0208099229a04045bd8e1b00be38cc04b87f10fee1f2c0be8d7d03b31acc4a194011abe0ca4090417d80be0d5c9a2409783ce01840fe82892771000606d80011a95025624e811e8003000400283f900a64f3402dc7230a21012639b83130719000602980410132453400487b7016e17bc2f488cb00b6035c39280490002035415c839d012a047c0be80971ba905f608080050bd635ac6b78d711af625fc0f383ed26962b0c0be87fc823f17ac2f694dc812f001404a85f30132035c00080d50012014c020914d0f6e1c5c2f485eb128606fc09e92a91b7e0cac08f80971ac6355c0ec8d5c812f026438b80d701aa4aa419580050be6014c020914d02021edc2f485eb012e0ca45bd8e251bba38640eccc7f0c1e336a08fc0bd2801025e02f80610bd204843e287cb0fba1fdca1981ff1b1a37a40078c7f02f1025600480b71cd500060248053008202648a6810100121edc05b85ef0bd2232c02d805f00c60184002803f0e2e19ec2ef84790942127408f81d91c9a360c6f58da11ba634341f6894303ce35943c78e3b030a0cac3bd877d043604843e287cb10a61f743c887f7081a025c04a80012866147c2cb889d0bee05ec1c087ac843735942f785e91196374c1948e1307ae38a20ecc5ef001217a44658479094212740ec87b7000a1c5c33d86850e4a17ac6c68d8b1b32)))) (q (q (ReplayFast.packedGroup 6 0x1b0c00d891f12220f44188870f051e1cc440c401b877601040228ea500863c8c00e801b031a060c7c74079808201149034037806e0e7c3b98037073e167c021804500f220744cb40798b3e00dc03683212db500de36e859f050e00dc03c428f86224bf201bc59f050e0f1c4cb88fd10d201b41338043008200dc02281f92136201c44a90a7259210e41478fe71e463a941eb83db1fd65b747db814d049a5872147c0451fe10a1e3b988690d8601b413383c70d4a167c1dd8287131a1dec1e89397062220e497e88110e660b0c1478a3c850f008400f801b00da0a243b088690d86099c1e3869f07760a1c3b38041008e56241e48909130626242fb913287931a640208045008e07e43598fe71baa11541e08470878f0cd41dfc86900da099c361859f11fe26ec9ce89d880db167c036877300820114464895880db167c1df89590d4601b21dfc3c7077e1a7c1cf88690d8624fc1dd894707a209b418888d125fa20e43998811226a254a1dfc39f10d21b0c1e483bf114b251c136939d128921a6010859f231e25e2427c045008e1822420c3a50f6d1ff6020804504f20ee488447b787a22102313c3b90559167e7548043008e167ca1888ea8b3f011c020846f09763aa42cf8693008650c43db961f0c62189a3dbc59f1182425cb2d89ff0af227ea313c04700863aa403b859f0dba010403e846f09d6117423a867108f2011485887ad0ffa1edc319884f0c4e43ec24e8ea31e423b6c0d393008ffb167c36e80770f6e18cc2f9884f0c4e43ec3fe484f945a15e450b47fd808e420a3dbca290af2284a3b6c7350b224ec22cfc76d0b3d1ed62bc89888e771b1cb64459f8e76167c0218045008e26544ab90b10d5e290434b87b70f6a1cd4a188a048f6f00844bb83d3136d1ed6396802112ee1b0c8ca91db13ae0e7c13c940a8e77167c02280470f6e1a84305802111fe1ff41cf83c30f6a1cec49d8d87108309b4b5b47fd8086011440e47b78b3e010c0228957078620722cfc021008a1edc2cf897721622904395897311fe275a2cfc7f1004223fc3fe896f12ce258c395859e8ffb1a6c3bc86c304ce465c4e58e9b0f9b0ea478f47b78d3600843db87370eda25dc4ca83d30d861cb4adf47b7936e1db63b686a100d91ed61e183b7128d1bb618787c28ccb571c4c045df91e2226cb0f459f8e6e59e226cc6b50dc91326022804724e10b9e02180450f9900863fe82e7231e0082173c045216226c2147c2191ad101e60238a4310f6294a010c079008e010ca1887fd0f6a01dc022807b00fa00845038a430c1221ec30586310c82294c33886790d1e439435a82d905c61b944609097172e287a010c7b50e6e1ff4010828b12a21edc26483c3139e0e7c4c6872d2bb50a2e02290b08043011c02194310ffa1ed4010828b11da0a3c8d28ea911d50a3e3da82e70d821ac433282890e6e011c02194310ec20114147832121560c3c396886911c6233c276875d122a1364320860889b329044f582f92d92191416e849d0df50b9e3da8737008e010ca18877f0dda1ed439b877f0b0e011c0219431008a1824320859f09b10a3e023884f10f6275c945899485171ed402390ad0f365aac855884110f6213a010c69b00f200740238043286204fc3fe87b50042011403e86b50bbe22941cf83b30752213c30486410c62109414586e51182425c48a875d0e4e4884488428b80860104022804705ce0ba4145828f1d3e3a2473d8ea1085a23e60268c88914b1ed435a869b00f201dc022804700f601f4ae3884f0c121904305863121ca19c433c88a50dca0b8c16c48a5808e010ca1888c1212e3aa448a45df8f6a1ad434d82890e6e011c0219431008a0c8485583af0e5a23949d895db113621a42ef86090dd9177e3da86b50c621b8c37284bb05c6177a434c01f008e19e413f9539139d177e3da801f008e177ca9c86ec8bbf161c3da877900f201dc00f807b00fa19c433b82d904664fb432084af0bbe280a3fecea90ff9216e3a086450ea51ff642d87fd135a26a48c7857913751ff6023804328621ff44ff87b50e6e144c288854d09da23ac434887311da149448a877f08121b4cb6486b5146121a602380430a221c9c27687b50e6e17843b0918f146a1cac90691f5073e0c3caca898a8ffb1ed439b87610ffa23b4434918f143e15ec49848698bc2010c023872b241a15e41cf851109da1c9c8fa9595061e26223fec7b5008e010ca1888eb122a1b4c3da8737008e010ca18802100fa46943bf91790d821ff48c788412d92191417c848708421bec24e8d4c9083275c529928b215626523fec7fd2c0a251c420895690b721a447c835f11ba425c3da8043008e50c445289150e821d5432288eb0f6a1cdc02380432862237484b91a50efe216c35a892091f321a41af8043008e1d7438c966490d33aa43da88a50e6e21a402380432862237484b891511f2248435a88eb0efd24863da873711ba425c4728809140a28c48a5859113e246943bf89d70cd222ec171928b132a426c1d68928922b1ed403c807700f601f487288eb0f6a1cdc3bf9191122a1b044f748eb91d627fc2c689fa922b1ed48d2919113a623ee13f951a91f30104023807d0042010ca1886cd2d92562421048eb8b22165c50748a5808e010ca1888dd212e1ed402089a5229626844529589136d21a602380432862) (q (ReplayFast.packedGroup 6 0x1cb4187945e92b70f4c4ad49d783be17724c2c37706ea26144d385dc8bfb00f401f872f0bf9274e0a38351129250bc88049cf820e05da4e5c35325c1272611a8237011200cc21149c78e72102c35e859508ae13bc879848a8037006c8db49c580362dc24e1c01b141926ee00d96d2936f006ca5646fd80361bf24d9c01b22e526c600d8c72935b006cb0449a98036590220ec01b0839269e00d90de89cf006c27349a58036470a4d1c01b29c5268600d94e89337006c8da49978036533a4cac01b21ad080e00d82029327006c933498f803649924c6c01b2705262e00d90c69313006c92144ff803613fa4c3c01b2415261600d922c9307006c89449818036293a4bfc01b136525f600d8bf6918f006c4634979803646a24bbc01b236525ce00d90a092df006c8b04967803645424b1c01b22d1258600d910492bf006c87c4035803600d2045c01b0115256e10f895492b32ccc5a183ab14c9255e75a828d1fe1255689c914f2be1254e11a928104aa1d6a4a8c5e10e5e0c3c8fa494dacf65a9a4a5c01b089e46824a4c1470265251e24185b7098e428ca4448cd80a223321ddc43b0775206634d88189017202c9844017848e005a4a2c0e12375200611f880092871d7c8aa438d8e6a0e324a0c5b323b124fe3b1967485df1a6417749218d96248249ec76b24dd0bee02582fa90770f3c41d493b8e5a569a0eac3cd03a904860a18120878304141e040c5885a031203ec44500f9119616684648e8f08eca5a45a18e8e168227ac4f52d8124de06c9650909f13e44274931809a3e0a495c3030772549a2fdc6910bf524a633f95d292431174ac0491f8d6e584a48ac7632ae52446228936a921300fca2b48ff8036114c12f8bf68243040c09048fd854253e2466c0e9119923ae0a181030a461ed49fc43bb8b760eea460c3b3075e2a8a458c7432741229600d840709fa45a48a880b908e9225627c855b0a1921a633886770965213e02c80550ab61d0c2a3481d8b823f4240cc26907525a8c3b7480b80361b3487487410c8a57dc8d191108783063ca0a40778d421cec6b485eb03c243549db80772ca6443c1e046498c923fa2403c01b21b51ff600d94928feb06240e94799809e1e641114635807218d23f8c0db12811ed63e088570186004420647ad829a0c9c1b0479782c248e23bdc03901b21e5a3b9c4690a250f56099956107a91c3e27c874312a9185630a86b39162122a2fcc0e10bf11a9621a843d20fd1a7e11f83530ccb0d9ca1781388c8f1d0cb6a462785e24aec16b912529e10a5634a826705ca0a52290c5210c3106667a081991d6918160168031030517de07993148b3f10dc1fd44e98d5e09ec05c82b0814302840c144df83365052264c319069511c60a481348793006c04591b504be1d521e3c01b01fe435c8da8754877f1a7432786048777053c28d855123de22b2148c2c126c6003c0644287803601548fb407d8a6e4c14018842480f70d44a0940778d421b1c26f86470de5011e98296c7093a044424c81c6808b19c434082b48037257c00d40418ce2583200dc01b050e01dc03e8ea909d60104023846e80430b94a90401b80360084b2f897d008a2774136918f14b20a441d28311050e2954349893700f64df2022c01b050e597c52a8291008a0eec3fe895a8777463c00d8a590d2600844be86b92156202c4728a4711361b94318884e808b006c010897d05c60b944ad8041008a189a173c69305870f348ca42918522262c8c787b5132d0a46148801b2cce266a148c01b0e7e266a145c73f2ccd0a1e14387ad0f390a1e00d8a25231e006c52c91970fe901ee46e90cd09d20e2a03cd0251d5a0a4c7f3406d84da5a82021c72f256d007e10f9138803b1a64359401b803e42fc00f88690d86006c00e90b30776229200ec01f073e42ca00dc869003a01b4021807b003e0a1c133869903f201e400d407b932a0b9449f4043803a01b403b802100f60c2c021804105163ccc75681a712110a2e03b801d004201ec185801f008601141458fe71e660ca481283bb1b0e40a2145c869003a007c036828700ee008403d830b008a3d42143c077004201ec18586a5008601040228a4112a226341728fe71e663ab41438327204a40841ec891f03323efa143c04300820a4c1948e7c80db0b9c00fc2870b3e007452988690086011c00f82e305ca2564aab839f07720f0c4ec8997051e1cd4a188a06806f06347cf401f90d21b0c2cf8043008a007c4cb88ff06de26ec4ec834d04da0e7c9ce401f8b3e007452988690042007c03d806d12b213245218691006e099413689d90772502c11789bb0ce24594478919d1136549426c8a4b0c623e1201bc59f003a294c03689590992290c3488043008e0a2c01b88c109b217cc7a38329064e416c1eb90468517167c00e8a5300da25642648a430d2221a43618043008a011c79995572d1a0ca41dc86e513b223041e8870e80db167c0fc828b148500de2cf88692d1226ea00ec59f00da007401b83bf132e0a440fc87f114850a4600e82878b3e24c40218041008a3c8c0d38ea4806f00dc03c806c803b00dc03688690b3e010419a8079003a0a3475a83bb050e07e43bd83d11d710a1e43486c30cca260a00ec06d006e01e419a886904ce01040228ea51fe20a441dd801b13060f447fa401b808a3fc41dd86a510d2) (ReplayFast.packedGroup 6 0x120c23e8ef29ad73b1423f8f4892af09141248fe680f301e49038956806f00dc7564d6784be257a66dc58d15b52b0618a8ac1062a336c55f87270e36159428683372cc935961b796649ac70ffc01a49a3866e0f8a18bc31513462a9418b8a7b07a62b246b18ac7157a1c6cb338579157d358e38d83c52c761e2266dc31502f92b063558ac6862f0c544d18d63158a463c563869321c22b2435a836f12260c5c38d8755253a114c66d8abf1582473c4c34ac1954a43845648737231e2b1c48983e107ce0e7c0ed81dd1ace340c56095910e562ae42c993b09ac7268c18a871b154a1e7456483d314f6358c55f83351abe2b1a545c8c52c59268e38d89a322161e74b3390e1231e4a7c545854d0ab6469c6ac83cd26e62a0a6accaa7155a2acc5548aab156212fc4e34a8b956a0f345454d47880218224d1c9a31ab20f3c6a38333079a35945464d678caa190432b89f92b32022a6b2c9390e360f9c3aa875708a615ac4c349a39ab20f3c4d18d651619268e6ac83cf1a8e0ccc1e28b0f03b607746b383db078629d434d839f13462bf41e68a8d0e361dbc472889b0eaa1d5c31884532c5a340cac88ad89acf24e438d872b16061d5491786570115351e6ac83cf13462bf418a90b31a8d35966ac83cf066a2c3c4d18afd062a357a6a3cd5f161d268e0ef89a319130dbc1f149a39ab20f3c1e68a8d03be24e418c87270672322456c85a71346034cb1881c9260a1432644cd59079e0f0c53a8269078a2c3c1e68a8d1ac62c3418a8727073e32246a393891605358eafe83332bc535866ad8ab49ab31aac6ac8d5c9abf15e46444d5d956a2ab46adc5791555356655b83d114f2243c38d836f0eae355e2b68cda9aab0cdc87f4d5383563a626a8c1911e3527164a888ec927b271449e4d4f92ce451a6a5c16501fa1ff23e6c2690f993526866909706260f3cb524d4788ae1adc4a14d458d6a35026a1c69b2d71350613483a9273934fe94b91648037014c00d4d3d8e9e4c5a446c5811122223442587dd07f600440bc4d3b83da083a69cc43b00c934de393850a881f11fca55885d081d0bb602c844705d934d6325808a9a67054c86c460183d6187402b86012222259c1514d318ebe4a22696d30904aa2902695d3990dc22782694c6d32a8d349e04295ce9a4b1b64b2a4cdb8ade261c7ef4b138db2336a588cb111625348e0f982329a430f3455b4b7b9f060d4482647798ef22d345bd4bbf86220c4c5df4a53810e04bc5294b7b96f62d3a68fcadd0b2e2ba268ecb8f0b2e2e525a6cb4d0b1a16445a24b4d96ae16245a64d1b805e04ba60dc7370e661cd460d4d0d8382071406985b0967b0c446864b1396262cf262acc550b12318268cc0f101152f7e08c8bde9a2f345c74281911d1d345e0ca81a71e1934562ad84f90e864f1490f96570a8e16acb4a4d138aba5a5a688c37d03960714077808a9a1f09b49ce4d0d861e3022681c05704aa022a66dc0d3244d2f7e92881828be73d0c8298eb7034a17ca5bdc597168d2c8e591858d0b222f5a591cbe10b2e2f6250dcbf517d616245ef45f39e86414c7f98a1b0be52b2e2cb85991595066e0cd8e951f8a069478a419b96f6066c5914c9ba66e4232645c3d314f532265798abd079e2aaa63fc71b072917ce1948a5e85270a4c2f98a6c98fb040c2a24c73810602241854c718e86595a481c903240e40d2635cf9f1f5a1b847d94c3d81a6353261dc18306f92c6658c8c37081630641e78cbe986f304c1e78c9a963330bc1e78cfa96272c4c1e98b2a96232c4458c4c0f807e00f401c8e9e980330046348c35079a2e9a600cc0116fe0f4c6044c0187a20f3c5ba4217a776085c17a82d886b31cdc1ac4bf7928241ea5e8c2451e3925066428940979741b483c85f31fe525066d4894119b12cc6607830f17950bbe31882ee96332cc41e68b1896230f441e78b10976b201c1f34bb18e5a0e94b364bad87460a3a5d4c1db03ba26ea5bdd2c71e752d869fe81c096a30e5c1cc828512e529b65a88b6114d92dde13683d107112dc6394850b07f200125b0c57d231e2d825b3d4d72d512cce18e817f072d2c8e78a819f1d012c76117825304aa1d52569c8210a461862568c73f0f3a469cb75875494ef096c130834894b30c443e14a558b22165c66b4a53aa961432527c4990b61292e35d86b51759292613a9626948f097412c82ac948704145fe4a41868a0c5c1174a3d86a2075c6f089489473170c0a9884c946b4cd4a4b40b5820e05e2007c23d26621efc060800d001e02d2518c3d125b928b61f082570689285e39b87430ab62f1427c864706be18c41ad813116451e0e2c688f3142e1e0a170c74106be0ddc1ba8359043218bc31482e105b203c44af4a298e8219043aa4a178b1a23ccb398579142e1cdc9194a258a5e16c250bc8f30b1a1e14512937911e61634360878311421cd450b4a25a6f216344798a13114230f250fc7410c9620ca50dceb705263fca50bcc1d20063052509c6bb2d5d283e0aa87a4941b55b43de4a0b819a07740e44a0789b64f8230fc61f21d128160ee81db0115280e85484b293ff0b94aa449fd80a603b417649fb88be0fda4fbc96307ed27c694d8e2a93df05b48b3464f8c9e1bca4f5c205114a142a4f3c56513cb1cfc3ab49e38c9e4a624f0c8db229e452a4eec0f70615276e1718fde93b3))) (q (ReplayFast.packedGroup 6 0x4d84a34878907ca34f41c88bde9bcb40a47b58fff1bca3cca724d4111e6534f633d8d3d008129362d781b1278e0f9a466ca4d119a1d4401381b1142b28541f14db983020c6c01a4a4d8e7e014250ad64f07cd2336466873f0f124ca48c788330ad61d541ba91a7238e1e2433d80270ed2553498b931307ca3a8c07b8a15148b246c48e8579126928567248a4d0c6628542be8a44919b06c4013c5a9004d067e46693a5033e36e26b8cd711aa2062c7874e9f83e208ba73ec6af053a1a3273dc45d2a091bbe37790369cf314242374da39b76062c6d14e77833a062c0d08e769c8339e46a84d71833a35466a88f8a9ad706340c78eb491d31abc15946ef9ffe183c816431f8d5e09dc1584027863e009c39f86ef0ea239f2377c73f0ad615a4ae5808b06ea1d5218fc56b0e7e1da43778027063e0702377ce7b0f110c7e040856b0e7e006c0768051a6521e22013c73f0ad216bc3b486dd1ae21e240da81b70d0219fc33d86cf00a24b5437784eb004e1d441f0916f225d009e2b58569238e1d5474f880706de0f740138023004a23a418f90f11c811bbe07e80f52651014639f87890d9e19fc338856b0ad21b746c983d90eaa1bbc2758d0307b6014423645319fc63cac80990071ece11ce1938d7c80a3463c2a686dd07f2101c239865d0472096c0288e091ab235ac75f85310322050c7cd8ed5001f037400745318a623cdc76080dd028e003a75fcf5303223c0a6b5cf9503223ca2028c6dd00a235642608d6b1b970d5c1a990449ad73f8c7958dcb200d13067be8f67069e3dc2028c051190e35ac26084bd007606447d58f551f463e5c0a1834f22411bbeb7b84070ddd3aa61b783449d470f941f180f713353a861a2812e9d3f487c19b81fc9d3b03dc1e44e9b805a598274ccead1d7e1b8475d4e8f9e663d3c3708f4a93973d7478d8fc31f7a272c7db4e8d867e1d526c9c1630e7e1da43c4867b1b253a2e4c183ca9d135a3481b4e8584b6492a741c0f107912976530880f14b93a0651490e89cff19340454e7d8ad615a4ae583c907cd39ee33d935e9c83016c7204e79833a068c0c58f0a9bbb04bc90f802921da02521c7c38f050a0a0c6ee4e6d8c6629ba6bac1471ae9118623080aa9cb7068c72d4e67a1d2348c1a44e658342067473e4e61887248da6b1c6730d0611b24fbc9671ac627da72fcb33027d234e9ba8b3311a5397614280349c3726841a34d7586a6003a028c04d00a1067e4668e1b2749061e0cf81871aea3a2c7834e5b8342062c7464e5783fa0ce471d4e5584be34626d7ca9915f60e9455f4d899b5e065c6c44e5388ba54a24e3cb87171e2e844e38b949ca3054488f4e4d84a2348a15ac6730d0a0ad26c9cd93243d392e2f485091c96182a153c29b054e1a32725c163021e4c2c0fe4e499c92068c0ce8f3e9c933f240d48f189c8f19c4ad441998332391c0d481ab1cf106660d181989c8f3a4c0d38f129c8711142134e41a62e11ba71dc163243d38d604d94509c671abc2394e31a8f60722714c1ed0429328e35a8ca29c4b3db481c83572001387e017823693ef27dc01a4e1b887210cc83e4e1982ba51ea709c6931d3a384639696a69c1f0544a414e0d807600fc01c8e829b734214216908080a301446dc4e0b807600f401c8e7a8d4b10bc3524e099c1241047bc8353201d38267048f6f069e3d92704c35106ae4012703c35106ae3ee2700c5af27f937ee6fd84229bfb19e4b4749df8126277a6fdc5ed240937e69dd90fd223537d60268df488c712c42318424919b03a40e887e90fd6132c46686a49bef01346fb46d7a4ae1b5c9134011869e3d5a005c00b1bf200fc26587b30162004491b4df98f664d1a10dc1070435372e12283271b95272e19389ca9bef01440278f629beb013c0258ec68987130c8c14df380ae09440454def83763e7a6c1cd830a8d37ae33c827d04ea542a6d8c24d1b6128d621a8a349bd3381470087289a33014c68c4de780ae022a6f2c35728210d9608383649bc708241b5834c9bc3095c12e834c9bbf25bc8684ddd92c6144408d8d629bb7014c076808a9bb3171483a4dd384ae09741a44dd18b8a40c26e7d20d0e5637ba6e6c6d32ae1372e0a6934f06d1029614080a505b5372602c84410115371e08393f49b8714d49d04dc18296073a6dcc04b1d9136de923842107eb0fd42884db582b651ea4efc0c30f76277a436c05110d936ce04981789b6310fc88f4dad8eb215ac2ad813e93a7041c4e94221802608826d5c5790afe2bca6d4c6a12c8d369e24382f91a9936862c8858915e52c8e0a58185222e4cea50dcb231435367e4568d9da5be4c3a6cdc03f246d365e6cb8e5a9b330f741a288cb054200aca4c4a2d86d628b238fc71f0e2a114c223854086cb0d441b24b1192062c426cbc5b71cd1364e19c81fc90bb11fca55885d01893646803823d2041363e0e791cb0181363687686a70139362e126957a9b0f26dc229924c9b0706ec2a04d81859a35fe128822e83f709141a89437105220ac3e887f303f604ca6bec14306a201eca17836091a74a4401a419f830e067c4694d7b8e92151a6bbcc3107a62e8a6bac18f032639e20c3cdc1030d003e15e800e91d71224475469f828e1a7a64acc95188e2e1c0ea8c129ae710bc23e88ea9ae31cfcb2f87890b5a1b3c2134d6f9dc611fc8164d6dada2) (q (ReplayFast.packedGroup 6 0x101c4d68212a2d3042c5274dfd8216026c527c18326ea3b344b989f707fe0e545278dfca2c744ac2d88c9b099e0f8a8b0c51307fe026c7668e350a193b369ba8b33006905ae1ef816b130531567668c54a267265404582572265291e9dd8d3b2a35232638c850a84ef0c0c35188c90566291c13b821287432b1c55083a114e5133e26a84cf100d354e0d18d52a2bb298c1e78a60a2b31cd439b8aa8a2ab1a4c34a8a72a2a32c3c4608a748bbf177cb394f6d96720ebc5e344779eda11da6d8c1551b61453e13f94cca1734a7438d90b889b70c0c73b43f78892110c1fb42db89b6135c16d507f8d3641fa16dc807229e1d6a116c22d05b5453e37883e89d3f094c74f4b1b87662c6a852d0a5079e430c53c514d87520ebc54851498e6a1cdc60c47078e5e1c1a89bc6b5219215da52cc76514b1421634b93b086e70dcc8425133aaee0d127e7c9bb0ea520767e7881c9faf09dc01a4fd58496460a7e9d0770b863f3264dd6d71fae17047e9481d993620747ea512ba25644ca7e7c5b50b7216dc7e749df81b6277a89ac587133e2502899cfd90b86423a897ca6d14b22c9a895c5b50b723f5a894c5c31f95448666c857d15f9447e33388dc9fe73b346344f439e86410c1938ff2a2371a8c8b149c38d0a1c944e19166a22f2edc89b8c7889d313a44fb511599b244162be8d00a0e702e44fb502fadbe2be231fd11b0c7e43a280bc57f1f2715ec6744f5d860642847ae4ed3a05e405c15d90729d9f3b4c15d82bf1d9d3b4e76982bd1f25440690690fd8afa334287ccc3319f234fc5d250f38d4e54e272ec11b2d3a39748b348679f623af47a688671fb1439636695c29ebb09d4afb86cd1eb90806a028200a1b71a6c86d50dfabaa319a86dc2690cdd4366229844f0df50cee225833aa1af0c4c61850c7a33e5362182c05300b212c217fc2ff060a022a85fcc5d1732175461350a38ec21ccc9189190a1431b3406592baa123312c60a94c11711281e6338ba5298230ca242ca070cee1212842c371011542068578a308f431e845d2507f8d2e29b283ecc5d079e309a51fd193147d411ea2181c09d07014c74150418d261eda807c3511e7140168028fd30b724232802c5b70b8a3f62801c5091ee2395a7dac3271fcd3b7e7da82bb057e3b7a6bed0211ed63ccc6be9028881f10bc20750019e8a3ae40c68faa806f00dc799441d883a51027fac3ed085a10427f4c18d18d53f8ea2194c903953f7e45687b50fad3f463f287e70fa22de4a2d81349f9305140e74fc3820e4fa27dcd2a709691e866808c6717e61e8467c4fb7800a0fe499980949f67036c0e8494d8d6a25326dcc17f1b71373e3b19582977f1a5c6e74b31977e2cc2503c6cb140d27fe34a89fe9017015c4054797821a1e5a3bdc04b0ef51eb612287ac9f37050c9aa4de38786378a7cac6b9251d26263a08988878f113c1e346158d7a185231ac0e10c69265e3b58996851b3af41468ff89f172b0c3198c6e9e7f027479f4f89a8860a7424b4f798cfa1a1c25c4f718cea1a1c23a4f6f8cae1d527b6c25b03e93d9607e84ea9ec71cdc5474f5d9a060b627abc10b22060edc0c14f499e9a3d248264f55a0523dac1a89020939318844e44f5381e65b9a7a8c76b25653d3e3b5839113861ca27a5cf4b1e9e2b642c68acc9e9f162c2c98af29e972bf4567859915d102d604980b4988317146204f47a09a3d347a38f49864e3fe27a3d04d206a3ec483d89d31f053cfe73e90ec9e771174a5f4f37a11a4c8c81a4efb8e421c9472b400f9f063d348268efb20f640d480e814306a2003a63ecf831e9a413483d8c7d21213cbe5af82e5174d3ca67a281911f553c861c791669e3f3e7c0c88f328f1f51641f8878e9e3b1de45a68b5e8a23016401a896307e21442565cf1d15962b342cd8ada9e3b2b9c579859515b1330e66192f52dea33d278dd1452292136278cd3c503893c5e2f685eb0d0619ecb314f138ce219e416c484195f61a4c4204da18afe586a68fd3bd0385336e66d8afd1b422b9a66dcd1f1b42336a786cf0d032e068c7c44f0d9f8e062c7d34f0b9e163e240c88f169e17062c0ce8f0c88db19d4343846c9e0f431493191669cdf036c0708e6e90d31174434846c9e07042c7f7831503053bd6a7c81989de71cd41474ed5a6f61ba2764c6910d2a29b2420cafd15062bec55f884115313b1e599966b025d39b67368a6c83e300ac0f890f09d8b43149318398940711749948a0308dd3b0604d8ebf8216060a73bc36f07d135b607e85d12dcd34f66b68ef52da129365268d3d1e3529360ce8a4c8c1708143054bdf98ce0e8c5f9431f81be03ac771420193ee080418f48cd81c60394818478b919a1e2a568ce772255233684e871b2599009e95686dd119a009c284873f0aca15a45ef954d0f110cee227846e804f009c3a88ad10ad2233428285090e7e1da436e91a70f1219c433d87291cae0cec89783e08677195c305833b2495009e39f875506de23347f7802695a3009c46686dd1d7e1d442b4873f0ed2469c3c486710d02392c568912f27b53afe28285090e7e1da487e8755013e1e24523867b008a1ca41a0930c9d4734ec34648cd8b52233269ec1a31e8129360d48fca919b1b74466844f149a2f7eb2f9332949b23340138bdf0ea229325efc73f0eaa0dbc01388cd089e1da436e85af0362) (ReplayFast.packedGroup 6 0xf840b385690eaa471c6f9871b1802086c46b8b351b3238ca10dcfa520723dcc82a821b2011125617a89b71cf5118673785b08403300482b40ab836206dc0da858702ce0f6c50180fd089e463c2308e6f0b62125424c87ed0402134c786808b1ede1a3c78c969d1e420c7405589f68d1f025c8014201889e463c1cf85870e361cc43a0874b09a6471c786808b04021424729877d0cf21a3c8b38c011d260f2c1a18263043237f452587871cea23c447788ed174630c46328811104642b489e4e758d6a012471ed3b10afa1cac668420189a61c6438d849902363c841008e748fdb280c0d88e6f0b62125424f816707b6113c23080fd1cfa11a423587ed1df63c1c6008e3d180238fc79f47ed80b61fb479f4e7d8e2a1c5c73e91809e3330048008e929e1b284451b857d123911868c780fd036206dc16b80571a063a6c0458da70e364c84113824f21f64b44786960508c20f2c4fb812b06913a4e8068e9315f93a9e66c817118d13a665088a3b12da43044e64e8f9d1e3fa474c4e75980240046a243f5acc242a41fa4a039cde280c2d84e71945e28044d78a3b13d2256c4b64a039ce206dc0ee93291cea1d045014e9ba45e340c3aa4e719cde0f6c0db80f50b623c3473885092a9a3a9c3a088691d363cea786d6050db2498c16e4e71836203d473783db0b0e39c438d8f07231e1d2c37d871918024dbc766d00d1bfa3ca47494e719cde16c40db8e711d4f03d473ac16708ba12cc4db87550c9a5984854802d1e7539c673785b1036e12a436886cb073e21a41fc8503231e4dbc3aa8631146637f487c857d177e3342737c0271356396e57c8cd50afa38d68c78cfc9c4f08fc1248ffe9c47264c8b340ab850a02aa5b8c7250e462dc2329c259041d01fe043807f09d5194632986510115347e04880931ce91186140846096a34d4c1cc828513ed263e923910f285524a62e09074889b1134681474d81c6037473844db8e9a1ca216dc1052976559a05ac0b527564bc20b5c3511291011600490b302d6011416d81c519b64ef47204045808a05ac8b182db1e1a403457e8f0d15ba2ba48ba81e30d862ab41e987350f0e23b4277898f09b623869de81c489b74cac9b7926b15ea254454c42db808a0b6c9ba84db021621060c0850792c649dc01a44db8a2649d485e850d0806101c1b5836d1326258c1088983013623a216dc04505b643fc1f142db8a260ffc0c08ecc84ef46a45a891b2824f1cb4046c6c3276101160b59163008a049c66d8e411a3e3fcc66d91e10756023442042139cb62bf2093c04502d6458c78682131f4e418c7e3815303a652bc3f38eb30f8e540479e8f19024e510c68f4213a2c601140b588d7166a049e7868afb0ebe2bf49c684db1d2501160b5916302da01147f9812723c23c741348cdb128237f42be899f2d8a1ad446a8c20824f458c046804481535b1467f40a79a3a2e9a046c9412c0a3fcc66d91e1075637f416d8d1d20825b12022c16b22c6011419080a9166a418c7e380a702a6074c3f38b790f8e049c79e810b03060284046809b1cde02c475940a9808a0dbc3578605267e42e4085818312ce026c05484750406112407f9108808b40340b6816b22c6235c7118dfd008a029c57d8add157e29ac5748a9909de1cd413483110e5a3a9a053cfc7033a44847608f3c808b235c713933f0d5e09dc05385132656143447084072ac638d41ba82130089029e357933f0216440c0c194ed00fe029c04d89290a0e0aca470d33f0a264cac28687592ac638d4a61804484ef3f1c83186dd06064e3c47083e904ee417c87f8772a05f0c4c8175147a156477a890cfc703423aca72dcadd0b362b3a0b5d0b302d536be8e592f097bf01246804b51a3520ec41d98b20966b45a4490c92107660eac59a492196ba0e9c63348d79b5e2f7c173cdaf07560ec45e1416ba2c605ac17388d716a237f46a28e41277a343460080490afa315c5a78cd518420eacaf74841a886396c42048d785ce16c4350892111ae1a8426993b685cf37f480685b10b0e4314b0282db18020b9c9c68e93009215f462b8cd5172a3e1e1d590408093335c65e8c67186605c40244e9395f62b7455f8aad15f22ba457a84ef0e6a0c4cb2d85e10e5648c26fed1211a010b9e8d08dfd0afa315c66a8c21172a0b9c5f04dfd99ae319c0b891b690833a4c0ca8f868d531b44aa38cf285b71b2c16d95348c171aa4305416b82d606044204a4f83423f2a420c17f149d05ae0b58dfd02da161c8b191471a8a2104890857d18ae30841e7951e9a8b2bec57e8a6b157e2be46a28aaca2d32beca688a6aa28f562c2d8502f879e465a420cb5d18ce09a40cccc671a0233f461986b511a905ae6fe81990b6206ec729840307ca260c1b6812d02d506666fe91630b625814729845d2b1638cc203849f228e4cfc97d80a722d20664420902ea36f2bec6338bf31a022e941d190c2a36b318c5cf94c118594586197881f903e1dba6fecdfd22c128ce57e8aad14662a0c69f8af6a3672a641d78a6aa3532d7457d83ad17e5468e67e8cf921f218cc67951a190822be28cbccd7071a32f28cac98718010a8e6618a1b03f22d320f6c25705465bc4888830b03da546a8c0c0f92301464e18b8346a303498c98e51738af615fc6d08ced07a2317a899c9732585442609691328a0f394c88482fd0a0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3acc82c814701b239821c4cf0d13ed008e1c48023004a30ea1c4d18f255a113c4ca808b1306261c1e48a03238e095c59a87412716125208cc037089e03f427580ab02ce046445d8477035e12cc4db83e1076e440c3c7838907e912ce0d6844f01fa13ac22e85310ed6463c956816729ea522c92e910722060f841cf83b90722550c259874b238e12e663e84958152029c78e8a1b198647040108495101223948a344b3a62e11d2251c57d142111de3b5844f01fa13ac0b3837d138611dc0e5935f027e1c6c3a0803122ce5984a7a4477ad3a431422780fd09d606cc068849d288627dc4b1831d0236459c28486790ef9046601b844f01fa13ac22e80ab231e4ab425d816708ee06bc0d686050a62128c1f0839f023226dcb309459071319343aa411998024cfc22e84b91ef21ac43688237023206667769043204e3dec80880dd1ae90466600816d1fe6029c13683891072226c08c874b238e066208cc0a9267e1d5408c86310306008ca338f6f04b6330c274869109661b9a0cccff319b602a40538cc304da1a440cc83ab0f6e37f2259c0a9014e0b9478e44a3ab224344b65822b136d11de01b844f01fa13ac22e918f01564ab40b3837d0116128c0e5853108ee195c33b87550c9a01f4259477b857e0b047fe46778e964ef460091c71d99195e22784eb08ba0df404581cb08ee14c49568cdb0cae118c3aa864d00f9195e1f092ad29ea522c7bc910726be1d2c9de813f180200bc014823704c643d480044a3806e0f84227816701fa02ac1be808b047213ac8c792ad0366034c24e84a31802195c71c9043204e3dec8378e37028e19dc75b80e3121241b428484071d9919dea21829d2639195e6008ff319b63df48388fab0a4605c465545318cf636fc25c44b39ef24d7a23bd59121a208ac03e44638e8201f2182cf9d1d5606347984201a6be344201bc0ab02ce077401b878d04020b44229865b13510b46365830505be5b3437e4201806e0774055816705a2118c0d7914f0402191473889ba8403059c0ee803705a202ac23186fb060e26dc0d7914f0e7639c4100446386fa2ea40b386fb05be1bf41ed88d313a20e5a16fc6770cfe1bca168c03703ba02ac16881af035a0b7c5d48059140226bc51d89e9139a0f3c2cd88b885bf463c0b386fb1b4e0f6c1818307166a53244db873b046a300482a90512072414c7b98ee720123ac421e824d028e0d4c06f848305be1dea168c03703ba02ac0b3837d137608062b486fc806f0774055816708c608043a584531a060b443b584771e2e0c144d488fb26be23fc11c865704b619341f083b91cae3f8c01b81af072246642584037946614c47a3803720020aec053447785a2118c100845302ce0774681874b015612cc0d781811cf623fc04583e105ae195c326839307223d3c36d8e4308ee258a259c16708c608040ee845305a21dac3a580ab06fa59ac47f808b138638ec12d894126be3d1a168c4630402114c0b381dd015612cc4d4864d05a206bc25886052cc10b462318201015612cc18288ff2b5e0b4434fcc0120f50b46231820108a612cc0b380ab060a23fcad781dd1352193412d82391e2e340c3a58cdb05a2072c03e84b085a30f840d98c011c7e395c800869f28860a7415582d08d3f41c42988f7d208a148c34f44b388c60804229816703ba340c05584b3035e39ec47f82d718022fda259c4630402114c0b381dd01560df404586570c9a390c4a0918f1d2612cc347cc67096b15f462b44b3928241ec58c908888c7009c72d420188c61a3c0558201231e31ac25984b488c3118466a44b5835e0c140bf937512de12d2635d18f08c602ac63584b387b612ca635cc6b0401118e34780ab060a08040548cdb0ed6077463f83db07720edcad781ed1c5206bc1c894c90962111498c846321523ee2714c1dd02ce5a742b4875501161c6c3a08f0722ce08dc747867904c6142485d8e2898ff0804055868f060a2ccc9ba896f18d606bc25ac4b50d0231fc3aa4c6b9ca60e5a100c68f015608041cf83db2b5e31ac79b8cff15f232ec73ecc6517461cd48608cd498d702ac347820107b656bc1cf918f18d606bc25884450eaa1814a2c4c6b9fe6336c0548c6b1d4e05c468e8d67a082335a501d18f0ad2260c4c38b351802414a100c3e1231e02ac347830502ce0802347cd6714060604347937516661d5438d87412442390c73889f69407359c0d7868f0156059c5018e7b80b234f44f44e75868e394e38d875493a31c9c4e84e339b32313c623c59b188d366661b966d0b3630626b3c68f0156059c1f08d6716660e6409f80a30395359e055837d0d1e059c501d18f07c208062b48983130e2cd4100494f80ae0b5c73847ed844e0b5a347c3db015616be8c7894109673cdc66a8af908c315f467e41ed8e321d52055c1670b0e06c40558461089e463c0f689ab07c20be418186f112ee253c3aa8a37123a1c6c39883b3072e3a620f6c461231e02ac0b381ed0e960f8478683c683db06c40558461089e03f427585af093e06d40b381ec84372ccc7868b5083db113c275845d238e463c1f087551be62fe438a871b03da0e5c9c588d71e1a465410d4495a87633ea230c4610b5e02ac1f081dd036206dc0da8167092a0e641cb86810d161c6c3aa8d67096512568c783e1092a3c3447f449582ce0f8424a845d231e) (ReplayFast.packedGroup 6 0x48341cf821b166907d601184950146200405181f50b612006862858715fa2b7457d8af92cb623b43cd8abf298a2a643e1d38d1d25008e8c780228b5f1cf418988ce804737f405180230b5e16c20fac5690ad607d441e47858d9a0bcca99474d8e6a1ccc65c470b87a2420446846ff9c2e3efa354d0d725f9195e38d935e89d323b42be879b09d1181605486050dfe1cd44a68c4f07a22e3a302c0a90cee1a4c71e4023892a028c2c38023231e1814862966b04ee16c432b86a9197632f460c8b8f17b21ab61e9872d2a2d1aa633b87610e6a00dc67e8cd718662e945f98b5d09de0f4c187826705ca1e147c688ef0432087c3e186a919f119de35a86ac806f19dc476879b006e1b9e708869f8afa2f8233bd65b1aee1e12333c22b26ad181605185b1231e15a42b584950b0e008cae586050cae1a3c23bc0a908ee05c466b90411729195eae5856b1a1a1b641c480d305ba0bfc344868526bd11de05484b30e6a11da302d18f166a260c257439187222e8a24ac0a3092a18142d8856b0ad218b648e89771079181624a8add01462be4302817f03022ba42778afd0d6a1cd448e816d0b0e15342b5877f0cce23bc47688dd10ea220c29285770812115425c918f13ee2bd457d968b26e9181624a8add014606f40b68587004615ac2b48abf123a2bf48c78afb2cb61a4c47690ad0f3620649be8a6b1532260c1e184af0c4e42921c8cba507222e3a24ac0a30b6212542d7c5690ad620f48c589768a630f2c77a83e4892b463c2308dfd0146161c0b684b30d6a008c2b585690b6212542a685af0a620e7c39a877f11de21d43028a3719ae319c277817f03024dd4292840913ed18161d9857d1422260c5a745318146161c0b680230ad615a42d884950a9a14c22d7c0a30b0e05b4011856b0ad216c424a854d0a620e7c1f245318966403478687350d6a1dfc47788ed08ba21d43cd84b92202335c6338cf309de05fc0c08525186610244a889f717e60edc9ba44e9a41a334225cc407131912566fe849506f212e459a83ab146e260a25cc4b30e6a3c344c38477a18611dc5d2449589661cd41bc84af092912ce655857d197912be1cf8e7711ad125623b902f186511de86186b50efe23b43cd90ad0afa20645be9605169d11ce5278eb487232e9c5c395c516f90bfe3a783e681474ab405142d18b2a325a0fad18b05fd066e4a088e11e1506667d4818b1f9504568a2870b0e6a306206aca071a01028e2b580a2819b313c6238c688147028c01180cd08a61d2c74180d19c62071a051c0cd004654fc05180d10ad60b42068c56b01a2113c06680ff0146008ca9f918f1296260c4c38df304ae471c06a8115038a5a640e4817f093a27dc08bc283063607d208ac0232a7e270c3b580cd231e51ec09f93bd1cbe4d74b358029073e02f43a0849510cd0356a9f8987130630046a280d5038a5a647f18183022e042c6e98e8b03350356a3d813f277a00a4089847681a3033401180d50ad603443b580a3004606640e2813f022a044c8b393190d021a2c03e84ae8333008ca9f80d10146033470c817f030256ac50585691be6022c12b83e30ad2260c70c876b231e0e7c1db8393072207b47f781f5263200d46a384b881a315ac05180cd004654fc8c78473038a071c09f93bd01e2034c068811308ee31cc0cc83e288ef260c0458d4521da374c745818688e7028c06680232a7e3864b4c95ab141630048c78569130637cc0458b350472095c2398e8b0eaa1c6c75f8dd288e741447e290091ee63fb482a9039087a03a4027803d1bad0b46183894b05a106668c780bd07865b7c8d040a38046033405180d582d20f243a785691d05028e0668023231e06640e281c702ba04fc9de80f1014600a4089916701aa0bc417c94432dbe35120ccc0cd0046463c70c969903923a5c07882f105f253244a081992d223fbc63e43898ad615a44c341998306351408589708233410c08c8f7a819b008c066875107cd0336011953f033205a41ba83c900360e240668569100d0f260e38db503910e2637d85ae8333008c1f340a995f232ec67f80a91cf902ae3938e228047059c0ee802306ea26dc1ee87510e9e15a44b088070c5a014c51782d70dde3b7c4b640378afa3352011c167015600dc07e844f231e008c0cc8389035e05fc0c083c91e1a25da1e4c1ad229e4ab40b383e107720edcaa1910309a61b7422780fd0976059c2a6894100ee24c44a78e43011626ec4fb823903ca271c1e490271dda3dec821906f20f23adc3a682bd028e10cc01c90112246202ca9b43c992620f2440584731d960afc7b4447388ee0afc7f2901f08e63cc223bce0b1dca3be47708ec31de239cc76d83510866038c5e843c98ef63b2c7728ee11dba0aec400438986fa25dc4dd96e525ae1d520ccc0370046113c8c780ab255a03f40b38389035a06641ed82f906060c1c4bb8c01166a26dc500904f20a6148c7b94199806e008c1c481ad035e02ac95684d30d4201dc99f894121ca08dc60081988713008c01b844f01564ab407e816706fa25dc4dd84d32c7e2504366869e82330d4c8084023806e113c8c780ab255a03f40b384eb02320f6c5fc8df300461dac23b8b3326ea23ec0d781ad030237d41c48059093626dc4ca8983079200d48c0823904ae471c3a083eb07fe4e2c6078277092a40f477490671eea)) (q (ReplayFast.packedGroup 6 0x1a544768f1b12a218c4b0a40378cee00dc2cb8a1b1a3a1ab4610451f808649a428f4521a0ca3ddc28d90688a3f010c01190c5077205fc96187270a1a04bc91181db07c5145e66b83b117c1143e205861489d3062c2bb44b98eca222a25ac1712d65010e8c78042895f30645c7880f1971125635f821f107220dc410919d0a42557a23bc0d3187a43921e4c2f92272236c10c86311e26121a1c8c71716e108065d48bb483372eec5b681d517dd035695283908087010c347404986de0c0c1008e768087010c0248d00819b1b3417c94848087010c2be8cd88087066c06a80cd0086008c1c8c2f90d9a0dbc3ad83e70cb2196cae081db036606dc0d78d10865b0c4cb1483588337035401192a481ab033402183c90d9a0be4a4282f922920eac06a832d2cda066c60c8bbb06220e421e4c0430046216a1c8c3ab0ede237484b914b186e034c8d782650cde05c4610432d8d2e43f2100cba90eb5066e33191db06221aec5f740cd8756010c0119149180203341d592a503362dd45d0966d0d761cacae38b9f13c62c5a0cdc3ab0f6e4bf434b8313271e30b2066c0cd062204561898bba819b4bf4331872d16d902a605f82d6808737f4021868e814f18c469f404388c202a402180490e9a161c35a877f11da1e6c1d5857d0dce029c9c684b48153010c3478023019a33f461883ab2cda1cac0548cf0819b008c05480492292161c35a80a70efd02a63a09258814f0eac274406d8e5a34c2021c043014e0dbc0368c691a0204545fa406d814e0dbc46b804300da32f467e8c67186633e43d086b5079e4e74ae3819b0cda2d747af8c991a560bc4813406d814e45241b788d7008601b40cd95cd015203346328bc30d265352054c32d08ee18c4054419b86ea034c58983dd0791029e02180a711ae066c63483ab1a01066e4908391197a33f46338c3319f25aa4478919d03365814add8c992ce233ca0cdd1a32ab643e2053c043014e32f46808cfd18ce30cc67c873d0d6a0f3c189939d2b8e4bf43368b5d174a0bc4b028f5f193234ac81340a7814e445208accff19f6178c3498c35197e1cf439684951a61029e021806d014e319461888b52cda1aec396872b2b8e2fc467895bb16b5029e021806d022a029c318868f008601b4100872b0e0a1ad4257850f0d6a1a4c8a48517079e35249ce96a90e263c6c46e826511da44fc17190ad0c2e4a1410c816d05b20df40cd867f2202076c25c45179832278460940a7808601b408a868f0d6a01b4053850fac0a15f425acc212b8e2d3a053c6b5014e1cac25a8c19196e571cadd8b46896b1ad48e38c2d19260f3cae3859b14da0f0c82944af985e33bcae395bb16b1045623b8631022911de35a82010e5a2f0c5ec8bbb17de571c4f08b212c0a2f3a08ac6b500460454b0283cb08ee313c60c95c7168d11de08a96050d6a1a4c8a4875f08ee30245e18ac321be1cb459e88e511c6545c9d89295233a145c28f903b069e186223bd1c701aa11dcb368c2f0c6630b208ac6b50d2645240548bc3019a5352054c0a7238e0352053c6b50d2645248ed8d99276101b660080a7015232fc6348cff174e30d467d873d062609b435c962b043e01b441c8f2f233a0f0c5699052815345240548c650d522e8a054c677229230048a188ed0f361a4c5be87b70969029e60080a90d26029caeb8c68814f1a4c8a48677022a476c476872d215a2f0c5b685d51775010e05384af06de235c0218cff19fa3194196cc3117e20b86396966c80870dbc46b86d3008634046338c3322921ad48ea83cf273a1c4c132882305c1010e1b788d706ee0d7c3a080230c0a32fc6348c3516622fd439e872d1c22238c40d832d023a010c92c8cf48087206c369804314b22d7c27682f12c0a09d495d850f05b2032c923844d2af118161b788d700460dbc3a0860524b60352302d253040112be05386d30e823734011860512420bc413a92bb095e0b64065875903b608ac69a46058046219c3028cff19fa31946188cf10e5659b2302c02310ce029c3a087590c62200423b8605197d20066808c67009330cc1e780488c0b008c3a087590c62219c053875f08ee31a461a8cf506261cf42f0872b241a238c467849589de336223bc2010e56318c6168d4911ba4402100c6b522921a4c8ed96a7276238cc472889b09b21b8c17184bb2b5d0356396872b17d902a646b80a8814f202c053836f06ea0ddc60087410bd6035471f8a1f0401035646b816d24b60352053cc01014e2f7c1c8c3ab0969029e011886701aa05b460080a90722029c24a8bdf1d4e3b2430284771fe5035660080d5100231a467f8cf5186a1a4c39583130cde09b45d34801a29219dc8da86971001202e65d8cbd197e313c7c38b8e88ef11dc3db91e0892b02a405384950d1d029e5d28ba7014e181224ac4951d4e05c46b344959bfa1cd41e8963709290e464a08391101631a21c8c94107223a9c0b8860519ad0e464a083911032430c66c48678e824e6a40cc39112824414861880b8c0a319a400c72b23b518b666b859519311256861828f1435086e862966b04ed07d69e28d7081473f3482b818b033a06847d58f451d72027c50a40239cde463c2a680a3092a008c2b581f5043615a431685b084372bec57e8add0e6a24742c38af92cb623bc47688750f3616c457484ef08ba149425c840915ea) (q (ReplayFast.packedGroup 6 0x1cd43bf88ed1106323c27781710aee19b49ce8c14815300dc0548ac3066a1aec27888f1233a0e1c2be89e12ce218c48e38c58870f15f462240a9806e008c1d583870bfe18142be859b0d82338c613907d08162554af8821911e223b443290ad2d5644c45a9866d05e202a424846058afa338c613895b173117fe2be8c8c870f077c1d5873519461a4c2be83870b364ec4396872b04362ee46118565251a32221c3c3ab0436304201bc023006e0e1c25acccf0afa32d21c3c4b51966275464186c118a630741e787370f0e23b48568387065a2f7225ac4b50afa32c225ac4b50a2f15f462644b587561ad42be8c172cda571c25a872b168a12e46564037806e008a279c69124b6337a278cb972296311225cc20d2db112d61d5966d0e5a1cac92d8be28967165425a44af97d22eb45cd43358afa3172196c7411ac90b9e9b88ce085c30e8c38542718d5e22920eac57d19d5066e9e28b6080db15f463040378e82183403687090e2213bc27984f1006e066c6b285652cca1d4c1af8ced18be2fa46478ce9143a18c436083cf07462eb49ce865f1e360cb41398271047a1e620cdc7411aca13bc38887090e0613b43a085652cca1d4c1af81d505ce18c4320819b0d82166cb3693b10d2e31620cdcce117d648345df88e307f2206cac2875c80db066c39e874103be15946b29665143e1d4c1bb900d0c8201b42be833508ae16541708171095e15dc1cf83a3074e22141f28999130644ba170c73d18f231bc1708bc8895f05c42bb8885111220ec6828a5918050cd66548c4b17aa32741e7831307461c1a036d00d0e7a01b46768c8f17d2337c170c9c5229501b60ea82e700da2f9c67582e118b90b9e1d883ab178101b635b86930e7a01b46308bc10b365352036c69304362fac67085e100d9086e1e780a283ab2f346488c4507620b820cdc0370e8215946b287530c8215f46068c1518862ef48ea8c3902e2115c2ca873507461cbc19a40378e8215946b287530c8230ac6038c111772308c39a859b184e1ad461483ab0e5a4212011c0372cbe0124011803715ba26ac93f8af9159e469c57b840b0e722bec35b8ae909de2ba43b190e113e22a0c54c8aad043e2762011d18f0092066c01b802315ee43845418abf13ca4a7c556835f11ae0752024d18f006e1cfc024879d006d049e353861681ab49744c9926a809311840248037024e30cc0cd8cf901aa27c45f940d5806e1cfc3d58c99197a1adc66b80d500460c3c64c840b08ae1cf43b184ef0e7e43847158ba50cfe1d4c10f863128be185439784bb22de33ca0cdd1a7006d049e02480370e7e1eac3b4802321c24ab471589f10d6219ec36789e50ea6254c1bb8631243e1a4c04681271dbe1b94461879b12761a7a093d3fd037a06dc5684049809200dc011929e823704ac08d4049806e235c011804881ab18b465e408d8afa2e52024c73f21c2469c88587530eae18c41af8c95011a03540248c65174630c40ea8cf681ab066c5e1408d98ce2e9467c81d51865012649d88e5233a12bc2be88db19a5010e3688f84806f463c01b80430092008c48e83b72cd64dd45998840809300dc55f804914d62bec57e808d1a862a0a046c08d0086008c06a408d806e3514024c0370086008c0248cdb0f85012648e83c30091010e01b8afb15fa2b7439a891d15321cb4093804304364314535869b19b65a6c57c89b3011a2a0a109c71b0ead010e01b8afb15322bf456e8735157e0b9c0218a6b0966084c66d870b2b6a2a0a109c69b006e2bf456e872d0e6a084a259c0371a8a010e01b8afd15ba2bec54c8abf06220b9c39687350ec2010c66d8ae90e1613bc5419605159e1b0422b8add00ee46c457b955f10c5084e10987f7159d049e01b8afb15322bf456e816d15d2049c535911f2155049e01b81270302008c48e9132824f05b401b8afb15321cb455f82e70622049c86d8a6a824f00dc57e8add15f62a6455f831105ce05b43968735024e2a0cb028213159e2ba42778457066b12e42bb412795fa3bcc56e4043806e2bec57c8693006e2bf456e8afb15320b9c396873515f2468435a960504264ec201bc0430eea00dc6fe40ad92560c0c1dc92c307c21c6c85b81ee806f00dc0568335015a010c01183b726ea59ac5998181024e28dc283429789f649da093c57d1422141a056c03700864ecc2598043006e145c2ff80ad04fe1b348a782f911760b64a2189410b624eecb7040ad8e6a010c01b85170bfe1a8413b9135024e28dc5f98ba519ae270c361826709de2e5c47888ed0f4e202444186052d3a185c67985e103f21a648538915052e0fe464c80ad2b11185e20395388c0b335c51b91350ed6008c0b6857708ae3264a73899f072606c402241278d3615f45f08127172917fe2ff8b5c8a2f010c01b876b004609e496190c507721c940c094e7128216c483485170afa28dc4b9451f93f21d4a01bc0370eea010a01bc0430a3e00da2ffc57d169d147e01183b724ba4dd459982851e1a141a01bc4b308c2147c01b827700861ad48a487610c0a30cc5f991e119ae1dfc27788ed12a2220c67984072162471c2ff90f325065a74523816d2aa63262302c6b50d2618143bf880d0dcd181635a85871282286c3bc914708ba22ec472917105c6554201bd14904ee1d84230803718662fcc5d28cd716ba45941e982e509de) (ReplayFast.packedGroup 6 0xeac58d42c7884a0bd425784f10d42134c8c586cb231e0f2c41e917d058e0ec4184897722762ea4403866f074647f40b1909489e31dac350918b0d9611744e1883d0d1a0c2414290ed2b1512bead982f48837407c7f283271e610bd621285b305ea463c50c43ad8b66286217ac5170836463c2129017084a463c33784252cba23b43cd83ad127615ec47690ad231e2d5451184af08ba24f445d88fb0d4e0bd41eb866c875b463c80b918f0cde5974476879b11e2226c404918f127615ec010cb55075a2d545cd89ff004213c220dc517231e109480b8425231e106c337c57f0c9f15ec5f4441b884a5974476879b2c0a463c3278735127615ec20d464fac0a463c1dc90c51666060480b876b0d5e09e48838a4b07724dd411b918f0af6193c5dc8b6b250e2f92327c57b0e6a16443bf88ed0f3623c48ce893b173633946148a23043e59bc4fb43b18d3a193a1d3c3a3074e2f221d1c3ad07460ec459d44af98be5724614441b895e317a17ad37522ea0e7445d88fb2442060417a8db92132106c4fb466d80ae0e243ab875b0e82444c9e489951a49185630a88c107622ca2302c655080916567da90208a2f463c21284e98afe15ec67644e189de44da25ec4bd0b32165c64044bd991a166c6584425852a1dd401b42e78066109214ac023043748a400e419b8e7a1bb2051d1ab08510076011828b004619b400e80a303be296c2e940a3806e0074945866d003a008c0518a0903be174a051c66d014600dc00e80230cee27540ef84e903be27d42e9401d806e008c00e819b062a077c92e83b72cd61a7c1f28a2d29f213820cdc31503be49741db92c3145a0f94b5e830a803b19b405180370046066c52d82e71a1632a45db86c5199e165422b84ef18061d8c10d861516d2181413382e5100a00744408d050aee049c0b6969c8437296c195866e833719b405180370046066c50482e71906115c5c88bdd2bd227543b18ccb0a2e12f45a5869504ce0b9400e8cc1024e42c4b4e81f702da0a54402888125d6455a0cdc66d01462754011821b03be1aa40cd868f05cd1aa64fa82e68d3f077c294421b814619b44ea80370046145c10d851713aa077c274c45709de452c47688830aee13a40b68d511d224f14823421b8e6a2e246528b4304ce0b944fa821b182a32841e9821f1f19145e0ef85168d1f25ec1e989be8cef077c951466f83be0ee44c4937516661b6c6a7466d8afa028a30bc69b219514a61dc95ac8147008c0518a2303be14a42e9d5eb0aca086c2ee84e309ba201c1f3875b29c20bd490b865c8a532e6c6478ced196630a44ad8ce51446086a051c023006e028c18a81df24ba0edc94592c3050a28b41f293b909c35af49a084e106150b9e0ef84e12d0a44b42b386fd12ee57ca051c0a3004600dc0ef86170ba62e74af58ceb03be185c472919d196a324429482e719cd185e5f590ab0a2e2d5a2e9ccb518563244472919d003e339c294ca270435145e1dc90c507c643fc52640a3806e008c051851684371d042b28a1f130a5992051c1df0146174c10d8bd7168a1a6c39685290d82305c39b86172761086e8a588ed0f36086caf58b6b21562c5210dd14b11da1e6c294920d0cda2f8c8e3925b0c62086a336d0ab1c222d4a2e9c6c107724a8c5b983e5171a2dac39b83030b360ec439685d31731028e33780a317ae2d1485588dd212e19b2051c66f0a52077c8a588ed0f36028c1e98b2d21562ee2337c1df0772431493683e31aaa2932336d165182d145e011803703be19b45e68c7b167e145c5c290ab11ba425caf58c8d2cb6185e2c390d28a2f008c01b81df0cda1b0c59f869b18f62f3439685170c2e0f4c608466d87724a8c5e68c1107ca2e141d8872d07a60c0ca8b8c8c8c9b1594858840713d518de1fc93808c5b1b4cabc46198e821b4ca978d4e8c2f1cd48ed461598060eb45b44605852a00840fb90b11a0914a61d983b1163d145e64783b3167d12f65ee83ad169512d636982dc84fb178c8514037a31e00da116c27d045912ce59b9116874f0e8c1d38b2684531d04326822928a91246115864d1f09056e0ad935e806f00dc9148022866b169c90d419b88ae13bcaf888ed110615dc274816d0322065478a819b1d2900de011803704e7077c2b29684843727845f241d5811625dc32440c18b52077c036403780460a2c01b40a9a21a109a036c0270bad00de03684b500da00dc01180a91906332c66389d518a64644659845702e223c447687a7110615dc27687030aca142c1fc840727023302054c06d0046145c1d581df043615f460b406d806e02a40368d091952295c63c8d0b19da102c35e87390bc613bc2ca84570966221c4428865233a21d4248848b123e236c29285290dbe12f431b950d127e373c3df8273018101b60548037004607540368ca3066a15f467386930afa15943028beb06de1d6c31888db227e23144ed86e48c0b0eac2be8e1111ca4674173d67105ce236a19ac57d192102a60548335194a1b0463a8ce9219212ca19ac023006e02a419a8c4b1586278431891c71f150cd665183348bff256c5cd433593aa1cd43bf88f111da4674441833507460e9c2ff84b319ca2fa45aa89e12ce258922ffc3a7073e323c4ac81712bce424219ac9d50e6a1dfc476888311e2467419a84b319ca2784b3884f18c620e1e8e38cde866b)))) (q (q (ReplayFast.packedGroup 6 0x4bc04a9409033e0a4c00080970a010a4e04a8717033e1d54004845317f2016c0b18976833f0254004871702d21d4412e805b27fe067c07f91ed078e26dc00283f90bd217ac5288a3e833f067c0048751052636ec33d86730de639ac72c85c514550a4e00481690e2e02543a8800100b615a49ff8e9d0525067e0048751000a0fe402d93ff012e00fc2f585ef0bda16cc2ae96610a924efc9de8e631b76018c1c8819e85270ad400285e91c5a39ac69782931ba9025600083e906de00240b4800507f2358c04a80f9000219cc38b86850e3a4f4c05bc2af1bba016a000c009000a0fe438b86830e3a19cc000805b02c6358c04a885f016e0a947468ddc872305146c240af8e7253fa000c009053e113c1c887170cf619cc00086f50eaa3edc02d9453004a133a000c0090ab61d4402d85eb0bda598405783bd1c9e36ec002803f0002515c0a88e148cb7168c9de43bd8e0e5c1c1218dc4812f0a7c00e809706de1c5c3aa80b707c1025e00283f90d0619cc23a809700120e442ad8167039a153400283f90e2e19ec39285eb01ea0f648c78755003a1e24024845318ee0f0c19583492886532cb8a8c1b277a072c32d8d630b0e12ec85a8460812f025c2398097077a1c9400e870911fa3aa2384c0971ced0ef64378d88812f025c004805b1b463fbc4ae83bd1d8112ce4f684b323b91c1eb838df08e0716cc2d1803687231c742b283908dfb15e45c246e99f5e3e0483b904b13a640ca373d4db264e540a260d2df1f3506a626083510351194618486810cf225dc32886f30892569236fc3c300391b3e4b1850c8d4b36940c58dbc8cdf389c6c8461b8e363bea2e0c0fb061514c607e90fa88e7354c23944f39f820d4c7dd44afa026372c7be449fa0ca17048304423925241da20fc49f1ec90cf635784d523fd0bb60f8833c850f107c6bd41f5a97a433a0d5cc710c8e1c3c2238286830f234c0c08034803b00742ad801d24f2061c332801c830f061c0d5801d0d4a43fc0fa41ab830e06c435290ff0356463c29842b1848221b20c3c01d0ab60bb400e86a505621dac211818707b25b7a0c3c01d0d4a0ac43b584230e860bb40c38165036a0e5c1ba81dd0e4e13cc3a9442382c2345432342b188460bb40d5801d0b561a948c783cb030e06d40ee82b0884700740d586a502c2191c68a876707960bd471742ed8d4a108c1ec82ed032d108e6b882ed835600743528515278a488c0b0918f0052526487680f90ab6191c68a876b07960bd484a866e83eb05fc257943083571a9400e81ab21fe22520d5c01d0b561a940d581b503ba07d4158c84f0562287c40341f58d4a00740ee81b509f21d0c2ad864705da151a0d5c1f503550ac63a184f92862156cb0141ab9ae20704ae5801d0b561a94911816109f200c401787430c8e156c2a38d15088e0bb4211861b0cea1a244fe898301965b0c15841a986ae401a0d3c1a7035606a474341978d9e065c0d48f0e834f3ad40d38f408d9f3ea40c88f408cef19dc7128f7306a6402235fc07f025d118680b84608d731a7c81846ad846a08dc0428d1a833b3ccc0ce8fbe8d533b7c8148fff05823b8a352cbc500391a7e8168ee3205621747cf468f8d1e08ba34ec6791fc116566be85951e650ac69bf82b08d1f192411b46779c4a0d441a78f608cdf36546bc8e211a723872336c6212e1519969e28c708cc33bfc79283571e69193e27c85468c970d3c3d6404b80960afc90e4623a5a209fc16b84b51a4510661be88d307321064a7a448786a219921d3c0f3090d0e8e910926d06150bd61d383a305e910763a4841c890f127424346198a523e122ffd309224a20d22b0c5610abe022a294c64b1cfd00460088f588a2f03cc0e041f183d607c2279c95f0a8d13c6129912685d71a9407582ea89cb171c69c44af8ab613e43a18d830302265a247d375267d121e22184ea876350c488e870e831b3ce47d1818d1d5d0e1e9c3825b0d4e3a8a170c159027d0b1e89f8661151500768c7801c8043588c4f0401d858e0b8401082c7070e12bc00e89ab255a43848d3857b19d22e6c6148ce5004e12fc10f840b12a6406409b9014870f0b1c28b4021804212bc163864f00390b861d6801c8043008425782c7003a15ec659421787a2431cb15402189e20084163801d0e6a16442bf821707620b84350961b05f2121c8bb84e50402014c02b82d6840319641004217917e085c1d8925b091e3e4c36987410d821644b2e84bf11e2219444d857b143a28842798cdf2c5a1ba4b43863105c60e1c5aa448f8b221cd41708da0876315ec62f4387a49a4aec20480bf091d0086163801d09e20eb400e83b10042145c10b914b11e246742bd8ce518520f242ff4217842e405c25f89e1273218c43198457070d085e2bd8ce4815b09e41dc8529060602b491a83e103b643641ba84ac80430ec400e85b30b62145c03b801d0c32405c2d9914b24b623c444d88090f4e1b043a08591097e3b2437186e90c620b8c2bd8a2316aa337c01081f9214e09fc1ce86d32a5e085c92684b51fee0fe44b394430196110ca164619a29623c444d86c10bd616442d983b925c649b49ba8b33030215ec5118ce91b7212fc27986e905c6353c30c89f71c8e188c5cd841326663b4a28bc8bf003913c616384e9003912be16383b18afe0072051ce4301450b1eb2f82c685eb) (q (ReplayFast.packedGroup 6 0x175c2ec8111099504c67df81fb1f7e05140d090310bb2161c07485b302da52bca1c85811d5a15d42b9852502623b8a292c0e923e250e439e8515020e051462087e710921f943ee87bb0a9a380c6ff94ab01261fc4978902d0a4a05dc362826d08f21114923842110ee21cc189902b07d622748fa84350bea0ff2098c13100a603b48148f5506ae3ffc12989808b033efc0a281a1099640c462087e7111e16cc2c044cb8b9604c40e24371919a0654048878101610c5e2e181111f3e073c81684310a3a01920fdc1111f3d04860a985c3034203840e887e7024240ac3e387e50fa25404799865b1ed6041c8f8943f0a2a40b40e7c499248d048621b946e822306848bd81cf022216e481a81bb037a3dac77180db024243fc7998103293504860888dd10b7240d40de8ee301b607ec0dd8f6b22f606847029029062e0dc43a7875103fa17a432690371e66379427d902b087223e4a2e8247106a3f9a088d17b02223ccc04f81cd07c904460d0917b039e07ec26581211ed604449814121839e06843d481208997381454c80230a2a132c79988251ed614b429c9029062e17a2265c8130a121d443048e8915e907ee0e690330b8607ec26585d70a7731c401144cb83f63dac81985c302a6073c8bd81a1039a06f477180db03a21f9c3e381211e66027c1f241fba066170c0e781a1039a38140fd90290a2a132c18b853b205a10c481985c3034206e477180db1a65132e2658a98839f45ec0d081cd064243fc79981cf2066170c0e987e70f8e4c3c7b5889503f5073e2ad917b1b6a073c7b541d781d2036c818801b1dc5073e8bd8169064243fc799902903ae504c1ab8fff039e035c0748961089e40c20e7cf33029606840d1c1cf03461f9a265c1bb0bad07ee0dd85d70045075e79981a11b39068e3e3930e8343068c812818b1f3e068475681cd033a027c81088671dc6036c31281510216381400e833906863f9c4ab803d03f63dac0dd8157206a16e40eb87e90996034429d8683205a4be4218903283f707340ce818b1f3e068c812809f204200741a189571fce0c840d08ead10ce3b8c06d8131204205447aa902906c207ec41682890fd2550c6e881d690cf2eaca21801d03723f9c14483211ed607ec814486381b621860df8ee290bf040c98d83272c91217608580b3813602cca65484184c2257a153c6f10bb90276350845d0d9620f404e82a7277120e655a8b0f15ca2b5c4ad8b06906f15942ee4835a1d207ac893957890530dec4e74827820e0d5c09943a1857e039217ac2f50741205612888148983130445646178ebe185a410c0551ff516b62d680229037009c94f43bfab1a008a105c20b077d045618685e90ed62cf408a8bc29033168c2d6918f1bf91fde3fb82948fdf0c8400e45a5a32222d2036ca8100da21820f1ca81231e01b42d28a8280db01b46898a7e80db14540ef81e3151a16a43c6806d1511078e39a8a7b0eca078c8c68a790f560c4c3f785870b4e2a0453e84ef2bea23bc43a88cf2abe1784543924915091fbe0ef90d284430d440a39403058220a43e887ef044225221b1c14726220d8a40ad3091481202e76f9028900b1a6c3b7480188ae0e423fbc01d25b600da267c27b1fad0e8626783a08f9b037c23f87b485bf114c16f96cc8f871eac5468d2115911eae2a48aa507a229e23d0d6f106891e660988631104d1e569de83468bcf179c3ca47798e72143a0d5c647178a09840d54657876e0f92000c0010cad0e1e00083868ee300046e1415b8002056a06ac00101a90a9e00082a68ecf000488d475d8002395a3a6c0011f111cbe0008f3e8e5300047a8472580024d7a391c0011a9d1c760008d8c814b00040524601800218020fec00103f91c5e00088b08e2700048ad470980024d6a383c00128391bd600095068de70004935452b800214aa04ec0010139125e000849685970004165468f8002487a346c001295114ee000853a8d0b00049e1468380024e8233dc00126b919e600092b88ce700049b4464d80024c5a2f7c0012639043e000810e8bdb00044da45eb80021a322f4c0010e5115761b5836d09cd10461f684108a930f3c64545018cf21a0437944e18b66168c14a44db876e49d2267d14d14c60e9452f4187a6ea061a248c00102c248ec26d441f80021dac935921e843716cc10d43e9a1ba078a1dec6b50d822b520d5c1ab17890e4e6bf868e8723165c270438f8d5e193210bc6c3042d0cf68e78e9a8153424c054432bab16263a0fdc14503f50ad60a28a3c854b173c20f429f81760cf204ac2f32141021e0438094845b1b4c11642938da612420cfc393071d039606d8d8e816f03944a3409788560fea04ac0891b0d018e34d87cc80b709145214009864236c2002c0ff089e266a000c00900020a7c2e886730ee2001404b8a44804b15e448d4005853e0004031816700b603f4227808b004a19cc00283f90e2e1a14392871d078e1d5412d8345016d018eb82805b80020a7c07e805b089e201a02dc00102ca0a7c07e87fd22bd009600081cd012e1c5c33d87230e4a17ac04a854d02ce156c14f84bb0ba203f4012805b07b61e240118e9b277a0cac66d8ded00c6361460d8e151bd25c640a38353216a205204ad5dd000100961ec8001800202542f485ef033e1c94012834511961a145fc92352e2500961498071004a) (ReplayFast.packedGroup 6 0x48621684b681633e7c0ca809105f501f6a5b8017a05a35bc23e81b72069002e11c808501020224810896104b209840058fbf002e017c03e80b10dde40c40748fe7007a3ffc0278047034237449d28153029640cc79985091d125534304862b19dd02c6810800b1f7e01f481880e904c2005c02f82591fce00f40408089010a25847ff804f047202c48c187eb03423102058c14502a6052c7b5903328e23cca03ed02104c2005c02f800b1f7e09647f3803d0102022404289611ffe013c11c804708d240ac744807d266611ac36e963f0c921b349fe8ee301b602c4a6e80a907d614541fe8a39109240cc3d18537028a3daa058d037205a1bbc1f6863d116e0ff203ed02104b2098400b84691d1240ac02f90370102022404289611ffe11e403e902d07da48fca22407da042098400b846904b20204023800b1f7e20f4235860703423a2487d90350b722bd202fd037087a10e481884692055005e810800b1f7e3ab407082591fce00f40408089010a25847ff81e7009e098481b82392052005c771807d1ed606fc0dc90351f3e1bfc04880b12066068c090814b1e661424815805f0f5e1f74a3182fa834710f421c8433206240ac816849d07e214dca3f412181c23ffc02791848163054c21f85bd274901f611c8081011202144b0826104b23f9c7ff81e7007a002c7df8ead2052005c77180e1206e05141ab807d20664b643eb8139104e023e28d8f9f037a40d203ec14520523ab40708261206e0204044808512c23ffc12c823900fa3ccc73281a280fb3f9c01e804f0a1240ac21c91830f461f5c3f988272a123e7c04f807880bf3ab404880e10161005e0708fff009e40dc04782c1289a1efc3ff936304460d5c30686ef1ed601f481981532c01002e02a8f6b04b23f9c0408089010a25847ff83d921d60dac8128357003a2a3c1948f3321fe3e7c76381fe801308e402a835f00123ab400594cb07c20aa41dc8ec10b29002e11c80551ed63e7c005801d06420d94814400b81120d7c0048ead1c0a002c02a8f6b1f3e041c0a3823901fa017c09987d90fa620c43fc884906c20c841c0846b08ce11a4144902b024240d41f082a90e5e3f9c15280170dd640da02fc35f00aa3d52005c0551ed63ccc78f8f552821002600580551ed6051c11c8085011203f4004903704b6340c7ff835300be3e7c083948e80bf0d7c02a8f6b035e3b8c814859504420c84b25400980720d7c11c80551ed6017c7cf81af1dc63d5406c80091e6635f43f79410801301547b5804d0a12592c004903280bf01547b5805f205110362b882da80bf041c2a2400b847240ac02f90370872002c00e8321081a06547cf440d807201547b5814706be01340d78ee31eaa03643d2400b887208e402a8f6b028e0d7c00580d91dc606dc0d790351eaa3e7c090c5711555017e042808901fa340c7ff80551ed6017c08381031f3e3ccc0d7964b1dc640a4190822080bf01547b58085011203f46818fff06a6096c7f381e70072051c11c804d02661f643e9880310621d1c3d6836105723ccc190964b025e3e7c014809120521e4c16083ed1dc617dc816405582b2048402a903101fa06b40da81b31dc640d47998f9f020a053c78f809320520bec3f087e30f921f04091805f029a51342929020829f3ccc215844f0892110c819902b205a053c1f684890a32103442a87c702461fbc09242fb9f3e40d4170c57102f101560908f3305c20f64810814d205206b47cf803b02b201540ee81b5036640d43128ee3063e120c97887bf105a362c81b82fb04aa096c7ff864b1fcd0bee045918712be114c34f902d0a3240ca170c1211e6606b47cf9025031e0414814837b036606d4771831f206a024c2418a0d25e10486090819d978a4ef2090ce0502424f1419b87168243042417040478242011c819815303be3efa090c557008e077c7df81211ed6052c7998109028204fa088c1111f7d011e2c08fbf03f60bec26885b30b023efc0d0819d206613342e880471dc5174606d8daf1f65133623c819d20661334023c55702423dac0ce90330b020bec2e590350ae2011c81480f3089e057402a813f005253bcb1a839d07ce1ff44b086ef2a26309462d8cc8899b11e40ce903305f6172c81a81211ed63b8c24496c720590bee2c08fbf0342067481981211ed616cc81885d901d2310429987e50fce1fac3dd884910b2174423c81bf20523b8c6b7942128fe491c15c82c100660fac8158fff05f610d41fe866d099a18ec81b45d18b023efc0d0903118821f943dd80e90bb204847b592f110c116060ce90330aae067481985cd206a174481881211ed606b47cf85710b023ccc0c8810503663b8c18f8093090617d6b6780c28b0304849de8f6a833b077c0908f6b0a9a175c0ce865b1e65132e2288d02833b15340908f6b0b6604742658fbf0bae06744319427020a37ba265c581206a04847b581ad1f3e0644a8081050ae21f143ee81b30995160609081b51ed5132e6d98ee28243077c0904317936e40b2098c089047210841f58d9a82433efc26581310b960484819902b0b460c5a098c1310bb904862658fbf028a06842d985cb206610dc0908ee301b607443f491cd2379048626585cb20663efc2d98e05037a12847cf812100ca3ab428a851d27fa40b409b84430da6129433c94428a4b25847ff44cb9f7e))) (q (ReplayFast.packedGroup 6 0x1ecc3d787b916f2142442587dd10e2224c3f3902b02f6131c2c187f507fa0e0c240847b1285014e8198053206210ec09a803d1dc606fc81a800b1f7e16f402381a10161014e09a803d1dc606fc81a800b1f7e16f40888f3302ae014c00480f3011610ac221902d0a3206846994135807a3b8c0df903500163efc0888f3302ae014c00480d701d2022c8188443089240b4815851907da28e2088c00b1f7e047408880e901c240c4756877300163efc004815d03ad0446088803d1dc606e47cf800b1f7e06146e041118fce00f477181b91f3e002c7df87c72675030e0058110816301e4699403d80163efc01e81fa80f31454011405f801606847df403d807a05b405f800b1c0a070403c805e80fb0ce42f4407982121e5c38b95bc80bf002c1f3403d82da002c7df80db1e663c2401e80558f8e1f9c6e0403d9e66002c99d8fbe802f002c7df801d03120cfc8124013828a4bca005c0551ed6002c81a81b1036e3e7c7719029020e005c7ff82d705820d5c00987bf0faa1ffc0b594130e8e40847998fe70682006600e81e2802701547b5800b206a06dc0d88f9f2052004c00b8fff003240cc0b38ee305820b5c0498009008e508449b80c901ae0c7c7568479136e40c4816844f09d6102ca508d6912e900661ab8ee3058214540a4851d104e40b43ec87d710061f04a108061063e0894818860d026d005e009851500aa3dac005903503623e7c08381b71dc601340048057002e017c01981e5045a07ac5898fe7085200f4816851d20660064502405f80ae002450280170572004c02a8f6b001640d40d88f9f036e3b8c02680090856017c819851d205a110c2238441206240dc815831f007e50843df94fd2a1a408412384f11fce37ac16e405f801640d40db800903623e7c771844f08961114818902b205a0fb4a4f840e8033024c227844b206240aca5583ed2429005e00b903302ce015c0059035036e3b8c0d88f9f001208d430681dd140a26dc227844b205a40c481583ed081d005e005903503623e7c0db8ee3012601547b581072052002400b87d70fc605ac8108e9f261208bc01581dd07b24094878805f1051005e009851500aa3dac28e902d002e40dc0059035036e002403c844320620c7c00c407980ae281200bc4470cda18841734013801640d40d88f9f036e3b8c04980551ed6041c8148013206611c43eb87c1002e40c418f94ab289a5084061902d1ffe0ae423c89c9001640d40d88f9f00aa3dac0838013206611c43eb87c1036e3b8c00b9031063e40a4049944d1ffe508415c903700334b649848fe6802f01547b5800b206a06c47cf8107002640cc23887d710ae06dc7718093009a002400b842b08a21124221902b205a00fc1f684110032183437781e50465005e005903501fa01547b581b11f3e041c0099033029240a40db8ee30012076c5028de71ffe0b5c160835712d624140b883d4802701547b5800b206a06c481481b71dc600240b38135002e03f40094017801640d40d881b7026a002400b80591409005e0059035036e40c418f80551ed606c4771902d0d72005c2178fdf03cd002e02a8f6b0012002c819816700f23e7c0588ee300a603bc00d89b7011640c4816844b0a4640aca3a8845112e01f209ac44f0896111435c40b180f201542c380bf039501e6005903302ce002402381af1dc601e4818848301623ccc28485b72056008c21a85150ab202dc2538ead205a016425640b1835e3b8c03c9031063e002c81980551ed600246b9902d00b211145024079a05206bc771800b2066059c02a8f6b001203f422780139bce022c7ff82d705822592005c04700aa3dac0058f9f002640c407e85870a36076c08384710fb621fc0a480090161017e0c98eac8027146c2dd8d38801701547b581af1dc6002c03080690026057c0b28f33204219bc475824d12ae40b481b81eb27d9004e02f964b002640844ab834307c1004e02f858700aa011c4098fe7048e08ec81b8fff00ae352c81885bb0a75002e02a8f6b0a36002c81081dd02ca017cb2583211026027c81481af1dc601547b5851b02920134004814f026a04e400983571ffe2584215807905da532a03ccfe7007a3ab403c80d91c89053e02a8f6b0a3605242c38009008e1f6c43f80b18b6a15340118551104210ac045405fa05206bc77180551ed6146c2a6858700123ccc08183bb206203f40a7808b1bce20847ff82d7058225a2005d02900aa3dac0a4835102721f64418836106420074b258e48801308e400581a31f3e00248198155205202c402a81b11ed640d428d84868013068c7cf805f00160d7c0238e05016206c41f0903503fe3ccc3ae80090a6a40c42db802283ff02c402a8f6b001608e408181fe84470c8426041a383463efc02a8f6b020e002c11c81ff9ed6051c1af90291eaa52340b541a3839a02c204cc09908ce0e9c38385f680bf002c1af81a300bd079e2848f32834701541f3405f80be02c6ad8800a80bf002c7b58147205a0d7c11c80b11dc6068c7cf81b120523d5481a8523091204e43ec87d710061f0442b9489052203147568fff20560954234805f0f9a40c20d1d02d01623b8c7b58107001640a40b587d70f8252ac00490308163002c7b58147205a0d7c0db81af206a3d547cf8523020e04e43e987db0fbe2124421807d206202c475684692056) (q (ReplayFast.packedGroup 6 0x12e494c95bb15c218c469f81e288032aa48c78ae50e561004945801703c607dc92784c715c20cb456e440186de463c572872b15762aa4b5488f10f4e116c56e96650aca0cb4464863715c10836939820d270a10049c580258d120092263d18f15ca116e2bc8ada85e70bcc13a95a288b3116422d8790895b13f418e85e88957117449e44a3803a2bba24ec4bf0e66164c5824037893a078c01b857f16fd00de2d98d13006e078a24ed18f170109f6277859704f905ee05c817a890f1b4496044818b665b146758589199911ee00e8cda888f1b2c7ee438f8d3a0e3cb724411861207ea207c15d04750ff6361967687e315943a08a1f04e259921eac74300c30184323438586260e12030c4f9178a124444a4025804a01821e3c025099d0eee012855c830f00940c34005804a00121d3c0250ca10e3e0128d4a871300943674383804a18621c0c0250a510df6012856086e700942e94371804a28121b2c025071d02b601280ac840300941004361804a0e2206ac02501a9075601281d486af00945a840ab804a02aa19cc0250a0d0ca60129072863f00947e74317804a0dca022c02500890bee0128e5c85db009470d42e7804a3a720cfc025033d0b5601289f685a700946ef42b5804a1c8a152c0251aad0a460128ba884e300944c24261804a09c211dc0251295089601288fe840700941e341ff804a1ff20fdc0251375079e01289b083af00944d641a3804a269a0d0c02509cd064e01289a0831300944cd4185804a26520bdc025040505c6012918682af00944c54155804a13fa0a7c025130d04e60128982826b00944c04111804a25fa087c02512f903b601288c6818700944bc40b1804a25da050c02512cd025e0128962806b009401a408b804a022a047c025100d00460088e0709e500460088f5a80f337647e64075803a1384a4e8702804b01d401286ab003901d603a802509c2077ca9f4075804a01e403a8a3680f300942bf84a280eb15ec51140738c060072038c6b51da901be7b390150a3a406a036c5912cba169202cd08f2d7e422202bd00b06a640fa012c025231e24d2012c07912720094496805702da246c2bc891d03be54fc2d185a71232200448b405780f224e4012892d0d6a1a4c038806f00e601d4487873700ae59ac862837d27ae24042c3872d2bf1015e48780791272009449686b512260df46a08bb100ae2404486891d25620f0c2d389192bce245c036895b065a249a02bc5b312260df403c8939004a24b435a8d4117625aa4480890d11e246744278057124e0164b02806d2a4a4e3449140598b6616c202bc84f00f2016402b87410c5e1b442d84025804a077ca9f80250b46169c48c891700b2023c39d8926811f243c03c893912b657ac4824025804a247203cc079135624b203cc6dd0e8a249c037805700ea0a2c48e90e1121e01b410f8e2b0daa245c27584bf2031019e35b962080c309ec267810f1c35017e221933280a7092412686e4808f085c0f1403d8ab6009a00bc3b7062a3aa2009c18b23e1002e8d38e428013002c7df81fb00163efc0048ead00be2de42fc4009802e40cc0058fbf001240c42e38012801300f477180090a2a005c81980531ed6146c81a851d205a5094815805f1092529c1f5859e8027011c03c800980121f6c43f80172066002c7df80531ed605140618f9f09ca40c4234902b086e170c2a84009807a3b8c07680172066014c7b5800b1f7e00240098471115a3f0c8148f5506ae04047998f9f1ffe514c87b946d1492510a02fc0172066014c7b5803d1dc6002c7df87d3012e017c0308471115a3f0c0808f331f3e43fc87b80a121de510a030c7d32052014c7b5801306ae3ffc04b87e7002e40cc0058fbf028a00f477180471c0a145428d851d206a40b425593fd05a60b542f7903101d2171c02481d08027005c819800b1f7e014c7b58145007a3b8c009808f0271017e3f3882b00163efc0298f6b028a408402f806700c23d541b340978fce002c7df8ead01c2017c033c00b1f7e014c7e48f6a802f005c0058fbf1ba2002c7df80531ed600f477180090036058c0b48f332042040c8148f5500f61f643e987d110621f1c3f287ad09be5b8c7f3902517563ab200bc0531ed600f47718009002e40c400d816302d23ccc810806700f640a2033c0531ed63ccc0819021007a3b8c079800b1f7e1f4c3e384df204a019c03080e11d5a025c99d8f9e812f014c904859480cf014c7b5810300163efc15a9028802f002c7df80531ed6051401e8ee3001203a400b8f330206019c81a9029056a40840b48097115a1f5c3e888590fca074473280ed28ca0c5a04bc0531ed6005c799800b1f7e03a40a280470a2a01243bb406780a63dac00b8f330206002c7df80e9007a3b8c0de8f09284d005e0058fbf01d2014c7b5803d1dc6011c0339035037a3e7c8148107056a408400b807923e1019e0058fbf03f6058c0058fbf00a63dac0a28067295e3ab2033c0531ed600f4771800b1f7e00240768ddb136e112c816902b0a4651d499c8fc280a700f4771800b1f7e00240df903502223ccc0ab805303ae006c81885bf00ce03b46ed89b70856112c816902b08fa0fb4263886b1096025a033c03d1dc606fc81a81b91f3e002c0888f3300a63efc0ab8009003640c42df857103ae40a475686ff295e0dc403385f9002a) (ReplayFast.packedGroup 6 0x16cc0c58fcb03a63d0423c8fa91c8204140df820d284d06fe0c582cb08f2039483490610bb611f40df42cb8376074c0c58a4d019d080e0e98f4108f2062c7e580e520d214dc101905d1dd611f40dc90611f52390410688f683a7039483481090376074c16580230a6e080c77581b920ae4eb47d4857106ae308462b83cf19b10b2e0e985572779074e0e993c4841b38bc07380e101b6409475a8eeb27fa119c23582ca83a74ef428a90651c5e074c342905c83a706ec0c58fcb02a6039483484310912154477591cd03721fa40e98fa88377062c7e580e50b7241a20c5c1ad1f5203948348571031641942da81bb03be308482b93ad19b20f3c1e98c5722ea2e520ddc1ad1f52062c83280e520d206cc7758093277a3ea47a08105032e54042b894ba8317077c0dd844f134a03f40d68fa9031614e429b815901ca41a42b8848520ae417481f83e1044a37cc9da906b20160d3c3078c24837706b47d4818b0a6e417428a80e520d24184217847d03663bac3e68899296d062e0ac813f035a3ea40c58eb5012204247a08d6b0202039483481b316663bac06c81ba840703948348479091206feb63905c8377033c200858f0b1217d20c5c029035a3ea4072906903662ccc82b818b0ae252645558abd0c4e0f340f1418b81ca41a482b81b31dd603d408481130052007402484c9068e0c5ca4c82590316189c0f3932481cb06d4072418b85720b04a87900a81cb3f2c28380e50b864192072c1bf03763ea47e5818b1dd6024c101905d041a3d040a580e520ae0e84812800520c211fc4ef40e5840641740dd8fa91dd605740c580e520ad080e2878e2f0a4a40fc273902508c605742838fcb0406171483045258e9e056a283c1bb1f5208347a081051f96141c0c59426841b143c9de40e581263f2c81f815113be03941d0847f05824094830820d201514663e3950088bb40fc122845d1fe1143e7e585070316145429990650a7a417421885c31a65141e06d81bf1dd5062e7e581bb03163ea2273ceeb1f9605440dd8fa9012606641d09056828305040a3808b090a40fa24bce2f01d2039c06d9061204a0a6e77594430d5e119c14d849705964ff20e9c18b03a51356050957e88bb40fc717823f04920934805902508ba41aa254c0d9036e3baa242c0890102023a22ed60f0c020c640958346883b41ac30f81eb04aa38bc080867b1eee13f42f48d230ea24fb43069065050e4172208c36b2c660d12031cab1156e298435d80628763114426a808a871b1a9c2039283238e117423a918901f243b42289715005615aca9c812d0a250bbe36e9320856b0a545654287a87e4ce428e8ff484ef15440e885150091099612f8170821f0944087420d84a208ea0d5cc3307563022046c08d019f008cac6805f95fa2ab439b827700be2afc0678af90d6a463c46a866b06265aa447784e70ebe1a4c13283cf16ce2cd40d588f111360e7c9c28af50e56233c276820d03c60bc4574838d0d5e23a456e96070176156c10481d684ef2ab410681e3019e2be457e86b50356017c55f84e71a8229ac13b95bb15e909de0678af915fa017c55f96a911de1cdc18984e70ebe178439588cf0ae62ba2106c05f157e139c0678af90d262bf48c787b7166a0e7c13686b503561d7c55696a929820dbc478889b15d2083457a85752b3506ae02f8abf09ce033c57c8693231e235c0d581e3077e1edc57e41ab84ee139c54c872d00be463c46b8abf03562bf213bd1ad004506aeb368aac80bf017c535876b231e008c3a184f90e2e156c44a84ad24821bcc186811d2446101c54c82770eb20bbc57a40c38e8613e444a86f3278902163b5874309f21c5c2ad8895248212b4379841f278a488c2038403010a0a1c32e957680bf030c02f8af709ce0efc57e926915324b0c393871b155a0c3c396876b15d209f4389870915ba078caae855b112a12a49e2864e8187017c06783bf25860c741dc9375218a0ad436d8627037a06e429d405f819e49a4961831d0e4e1c6c1dc937501861abc3b58279220e496c97d80bb01720ca402f8997297d04569bb8804819f008c06785ad15fa1d0c0d58abf09f2156c94e8aad022a0f3c1d841ab80461d0c06781ab0a564a720d5ca9900462ab40d5827f0d9a1dac3a1855b0e2e0c6c09d82f90a3e0b621d8c0cf0b5a2bf401185ab159e1b042c387370f0e23bc411813b142e2bda0d5c30f019e16b457e8737004616ac56786c10b0e078c2a485070f0e23bc411835906be2f12067c02303562ab43c68afd09f2033c0f1854907622bdc3a18c710de6191c08a87988763008c09dc6450c8d033e0d580230d9a4a2c8a7827f073a0be406780d301960b641d895e526b21074333813b1bcd0ec633283b08357008c3a181e109f2156c638870f0c8e06ac42d92a10276196420884851bf5141e10c821f1ad22bda246c6c10b261232060d58d018113fe2d4802289e7490488e864e89d718cc28744e7a31e2bea270c57915e50cb61b785652cca0cb485c875b2716232409696f704b605c222dc57914d110068c78ae50802116c56e440189c22b8c200965915cd13862638add080203045734401a31e10045718273099d137e8c78ae488031ad455d84df231e10045728a671a822aa226fca951576463c5728bb11551133e56d8add0af22b92266cb33030d1006554840115be))))) (q (q (q (ReplayFast.packedGroup 6 0xc005906101fa057c0038f77009a38bc6f98251088641741f682870f2618340f28231059e0b242f740398126001c7bb81490fae1f043e981070006002c83080fd02be0134a1082b9007240940c2906b25b23fc412b808b0892110c82d905d007e0fb414382b10f26183480581e5046100e60038f7702921f04001800b20c203f40af804d1dee402c265906b087e092ca11839b20b611a475a400b801a01ac7d4800b01ae000c07d800901de3bac07a8eb50072028c832843b016a11e4041847f20ba10840198081016e508477b82b9045e402a05bc003001603d475a800d00d63ea406b80fb001203bc77580390146419421d80b508f211fc82e924720b6020c21083eb0f7e212c2cf40b5800e3ddc08392f10f7e1f54a86943f049608f482e906b0167444c80540a380d63ea4001800b01de03d468f8eb51dd60034284905b26ce065423c847f146a41741f5947e801702cc77580df00d63ea40038f77001a002c83485710b6e120c3fb80b48017028c284905b086a02cc77580df00d63ea40038f77020e002c97887bf0faa212c25b905720ba05ac222808f207d002e00180a30b9a02cc775800d08f211fc2d8800b20b902ce0518003036e41a42db806b1f5215c40038f77020e0034284905b086a1fdc44640a38976127c006800303be008a035c003036241a42db810b0006592c25d800d004606bc4598eeb0a12416c21a80b701663ad2006c00d00cb156c92040158b6a41a2009c0032c960c840af80071eee03f4045836b035e40fc82b83e11dd60884087900a801b14240038c71001a3ad48328515000600540038f77020e024423887d70f82000c0af81b71dd6415c06c8937289a0afc805902501f609446f38dc908924174a259060801b419400680130a2a000c0038f7700ca00560d88fa8802711a424f400d887611a48304003800e3ddc7e5800d0026145403590610006416c2849065212a10ec27293f31f52040404d8ec126ea0ce2001c06b20c2004c7e5800301b6001c7bb814501464194297905d0b8a0fb400a406b80263f2c00180db001a001c7bb814501f201ac82d80a320ca058c29785590116417411c890880d711a40064013801a000c7e580c720ca142482d80130b8a418407c806b087210b4835891120b901ae063906502c600347e580130b8a418407c844f011608e4284905b007e000c06d80071eee0514026806b10a204841fd905d07d65172063cfcb0b86004e0098022814715347e5800301b600340038f77028a0fe4051902501ee031c072903f02c2054c42081ff20ba425428e83ed1099054e835824704823fc480583411bf1036e07480db20c23bac250820c81cb003407b8e2f049a091411f906b1fe2402c15081eb0c3a1c7488840a39f96039c0638249014640fa063c0131f96170c0038f771f960514026942310fa1fac21b82768147092c121823d1fe2402c1a0841d244500367e5801308e6003485980130006142482d80a31f961714830844f1d6a11cc0038f77018e3ea408380910bf21ecc3d787d510961f747e1812102f2145482e85790932289419580271615031e7e580e1000e3ddc0a281bd1dd61ec4a5c40a388e6033c009c00300263ad42398fcb029616cc0038f77028a028c0de94af1f5103160e7905a8147001c7bb8fcb028a3bac0e887e716f252e2009c01320c21774284905b0aae158c7e5814b0b66000c0038f77028a00541f583ed20ba169c2104015886a0fec424947880273f2c2d98003000e3ddc0a285cb20ca004c234905b109a10dc00a93f28027000c2e59065000e3ddc28a851d20ba126422191ab0841003683285c3019d000e7e590690b7238bc001800d0a1214140098199009211cc085809b0146060c4fd818681473c0c3b84013819e00360018557001a41a4859921b0146495c15a400d800614242b185051f96052c0b19069000e3ddc82e852300263ea47f780c513f6026c0c9800c818b001c7bb8fcb028a3ad42398fd1128900362ec80f90822022a001c5d7000e148483480230a863f2c83280cf000e3ddc0a2804d08e64904234844120c203a421d855110f221f43dd87d108e2000c0069183289e08e422e8eeb02c2376a003c007031603942eb81bb018a008a003c1bb018a062c7e580c7277a38647a080071f51052e07481d320c1031e062818b1c320662062c0c524820394834818b1f96031483285bd040614540df80c720c211a423980ce818f054c0748816818b14540df818b1f9614dc82e80c502963d0428484a720b503160c58fcb01ca41a406290610b7e03a418b853720ba080c28a81bf019e06640dc8eeb0f6a17c2062c18b1f9638bc06280c701ce038406d902505363ad2062c53720ba14b429c8515037e062c7e580e520d238bc0a8814b207e3d0428485e920b616e419b80c5003a214caec40c783163f2c07290690b7214dc82e85390a2a062c71780c7003a29344d181fc818f057406343178a6e4174101818b1f960394834842d20b6142452685b9019d0b2e07084971d69080e0c580e50ded074e268820c818f06fc0c58fcb01ca41a40e887e50fd61eec3fd859d0ae23ea40dc90571dd61ed40638433057e41ac0c29024837f0b2c2d981bf0406062c16580e50bad06fe0c581d308f2039483481bf03723bac241848920c241745268443084e469c56541bf8596) (ReplayFast.packedGroup 6 0x161c10c82e30b6211e406482b91f1a0262051c3dd208a0f6c00183c10f8a1eec0ef80cf064a05340da81b320f63bbc04982db0b12162c2c684010192563415c8099902a2a8a048c05507b6000c1ee9045064a053425781ad036a06cc01d8fab20f63bbc049840c80af01541ed800307ba411419280fb09b64dd400e8057095e06b48628ec52a2254c452f405787ba136c00e83db1666061c9ba81db03be03ec12896531afe0b3402b82331be60e641ca82f124f6104c0d681b10e361c9c54b94cb05a617cc2a58c8481030f6c1ee8e75044a42e2035c73f00d6279203dc2130e3601ae112875480bb4c2433b405580aa3d141ee834f1e710156795805507b60f74035805d1e8901ae07d81591be609440da801d102a0d1c73387210e361c9c0008417010e150202ec3db07ba464c02b805c80d30f34564405d87b6000c02a81ad1e1e0dec1ee8f392ca60e641a68f2306462a4202bd30905e24eea02acf451e0a0f74807404d8cc2013479383531e0101361a8834f1df9012e17a800680773eac0c78f4480733ae40d28f44802b101c8b786a72506068a005c4531a05001e009800305963f2a001c0130016000c0038eeb01be036483087731d69001e0059065000e3ddc0018f41020606bc7d481b70a4211c428c87d28027002c01d849f0076002c8328015000e3ddc0018f410206050c01c80131f9500e601d85b30096015482e8443001641940038f7700063d040818143009a38bc07e85310d4200e428a854f248e108409b84a520b60fac36381311b360fec2f5808b10a205943e7903f024a0924126832123fa40948358299070d00e60038f7700063d046cf81b1007101560059065000e3ddc0018f410206050c02684310a3a01ac02b80fd00aa416c02e87ef0dcd01760038f7700063d0408181432699015e0018f41000e3ddc5268d9e8097012c003800b20ca3ddc02e905d0a3a11e477580031e82015c7ef405d8076002c83284990029015e01d800b20ca000c7a0800700ae3dda025c00b20ca00ec025801480ab112402a40578a9e015c6cf4055847211740b2808a809700ec0059065036e44a201dc00b0006001c02a807b0a42012c01d81b7037a3902025c00b20ca001c7bb851d20ba148428a843b086e01a201dc0031e82001c7bb81431dd60154005805d009640fc42f8ff120ca00ec0268197034e23f400482492391012e0059065000e3ddc03d851d20ba148428a805500063d040a1803b02ca01242e781a720c203d4420905707ba41ac00486e10496012a03dc055001641940038f7700063d0408193f300af002c8328003087610dc830905b08d2069a02ac055001641940038f7700063d040818143009a1454290851d20ba048c3e58057288e508c034c0c520c1015e0038f7700063d04081814302461f3c43f800b20ca01a42aa400b80ae000c526800b00ae3f2c0a585b3000e3ddc00189251e8101760018a4c80af077c005c0071eee015c834800b20c2000c7a08103028601ec7e58081003a048c6cf87c50f96148c3e8905d088a017481f816b20ad02060038f7700ae41a4005906100063d041908f9b09821f143e585150a461f4482e9413088a017481f8e7506a602ca03dc10301d216fca138049003a1454111405780ae002c83080031e823ea403d8fcb01d22c8a03dc00b20c2000c0cb8fa9000e3ddc0018f410206050c09194110f8a1eec3ee81b71dd6415c049807b079a273a03dc0df2841015e0d8805680272934009406b807650348c1801d0f96528a02ec0071eee000c7a08143007601340768751001241ac075843d1fa9015e0018a4d001641847e585c5019d002e02b8fcb0016000c1658fa916463d0202bd057089e03f40b3808b011e08e40038f7700063d040a1903f00f60d44a4640398006065a005c44f000600e4005851500ab000c7a080071b3e3dda005c00300aa463c0054055889e00e6526816701fa022c047801d1bc20f82005c00b03623f2c16580071eee000c7a081030286004e02a8122801741a40038f770016417429184ce801b2b942bc91e28017000c0058fcb0b72008a005c44f02ce03f4045878f1b6e0fd424d822907060a4c58e40038016418401c8fa90006113c0094003801a015c00180391f52008c0d890690b6a419202bc1df000500e60038f77020e000c005906101fa00e402e844f0282023c099805707c10176001800b20c203f4006815f000e3ddc8328471287e148482e85cf088604dc29886a103a9015e00590610006001c7bb844f000a043c02b40398fb220c401c90650006002c83080fd02be113c0458239000e3ddc0a0808f207e0d9c1a8905680731f4c3ef80071eee052401c8eeb00ba416c21b87db10fe002c830806b0886417428e855280d71f4c3ef80071eee052401c8eeb00ba416c21b8081007e1f5c001800b20c203f40af804d011601ac11c91828103002c8308003000e3ddc2d985cf1b8e41a2035c8490fbe002c83080031c5e01ac75a94430132048482e406b800e3ddc0838091032a12a40bc857120d101760038f77020e002c830800308d23ad4048819502f215c40db90688073001c7bb810700164184049803900ba036406e8eb5204a01ac234905a80d7002c830800302be061483587d910621f4c0038f7700d6402c040905d088603b481f83532a390206307828680d7)) (q (ReplayFast.packedGroup 6 0xea45608ea90c6218cc888804315d9015602a958b03c20272054c4ab03c5015602a937915e101565348acd13562bcc02a801f2156237484b914b15b613e444a87430c8e2f140f0849080ab26ac56686a100aa09cc1b790d51e962f1457680a915b616c446f4103a38e2baa04bc2970d5e498404b827b078e04ac1c440978d5e498415782b3041202e405d809703ad007e00f8aa3152e040c54986c10b32043c54880fb231e2a840888a9f07e22a74547919106260f3c6a088f111de297c8ce882306ca2a6cb388a171529044613980fa821f044400f8aa3152e040c549811f153e1a4c2bc80cf0aca043c38d872722da34dc547841f02c20fe420387372aee2a6cb3486310e562642087ca97023e2a7c00f8aa302062a4c08781e304fe1dac22b8717152a27bc1c8411f952e09cc07b410f823e1dd45508a97021e040c5498457003e2a8c3b0966911e223b43cd90c514be185c34d96830e021dbc54d839f26ea049a08fc77515422a5c2bc80cf021e0de40b6811f04e62a7a08fc01f15462a5c0818a930b32115c3608761120e242c8bc839111e223b454a88830f36484c2bb84f5153613dc906959b2d060ed4137826b107d04463ba8aa0821f007c7b18aa28207040c8c78aa082072a5c2bc9229019d03de2bc80ce803f007cb2f8a92803f040c07b8a9f004e007c06784ff24bd007e54790e103c6040c54a858f01ee2a7c25f86b7234e2a7400f8457152d007e20586b3003d03de07b86c92336033a081c5a101f7033c07bd18f2c2e2a82077c73f0ea5012e1e5804a80c7018c04cc36f00f5018e1b780f7241e03941b783e705720dbc1db80e501ee1d6c30180230eaa1d0439890d90a9a394caf683c3073e26ac8c78371041603bc0318263069208dc284802b293250aa031c6c305720e7c19093090686018c687809880c71b0c08183d101f6018c55a4103981a3014605907f0e561db207dc0fb0afe307207dc3d10d8616443c388ef11da21d48568b772c5605b40b787111e220d8c29340ef81de03ec55b40ef857203bc034840115922c3c5818b090eca09b42ea83130e561252077c02301de22bc081857f199e007c41e8ca8820715fc68440fb988615fc61a40f786de039414883e681df42b42ea8c790afe0a52076d011204e0af477640e98cae03964d5805481bf12cc88b40db8eca16ba06cc61522a1035e01984868193093c41a40c588be4e4205bc76b095902d62d485ac80031c8400040878106021a03dc3e100060f8a035c5ab08310156184830700aa015e2b4856b0115015600180550eb61bc464d8309060e01ac02b802280d70444153875a80ab0c24047865900d614041eb8055072a1c6c419405586de0f5c181805480d70ddc1eb8057060e000c0d0823b0089015e18383090e860df45e28377063d01568c7804a8073144416a400380060f74035400383b601ec00e80390d56000a01cc3db07ba4dd4945926924ba0c5451683450b820e9cb78400380f6007419081db00aa0f6c001803903be0f740d580b505e20bf41818139102a10ac2bf89bd137230fc4f690451efa404c0a3823f0f4a131402b907480f7463c01c81df1ab901561ed8003007201548c780b700f60bc45528ab50752298203dc05507b6000c8c780b700720f7406280c700f60d12062c1df00aa033c0d681b3036a0f6c001918f016e00e412b83710192031455b87ab1e9641ea064ccdb1f6241ec1bd81d8818f2a9454783a5156902de01c83db035a4a4c8628a61151e0ebc55a4055835a0f6c02a8196816b02d41d59680816b2cac1d98c0c80ab0f740ce403987b60f7401c8055003a02dc1788815016903162ac84f92c16105205bc055007200741ed83dd00f60d1405980b5833a00ea059ce812221028e826834f203902669438ac281032dec83d40558072057c1ed80fb07ba01540d6964b007637cc03d8345143e43a202ac08107b6000c0ef8055019e00e40af83dd1d8e026405186f900f628b41b8805703b20f3c2b484228147015401c815f03be0f6c7638099019e0f74178813900d2205401d93bd036a156483d85b520ed026604083db000600e40af83dd278a04bc17a803b005e0bc46bf4091945a022a040c3db2165016666d907a80af061411d875a80ab469c01c815f07b60f74ac693bd007609441198e4d21d200bc750403b835212ba01cc05507b60f740018039007606a40d68057031e3e5c1a78fa280af0f7401c803b035206b41ed80032326015c02c9175218a15243ba915080b349f40d892d480af0f741ed80392326000c03583db00ae01a201dc03907b6000cb29803b00b20e5405a808100d3078c2a4806881030f6c001803b2ca601641ca83dd0072464c02bc2f100ad01661ee83db0072015401d919301f6076c6f9842b2ca6094400181df0e361c9c0f98d231afe18348d382f1010e015c599818707320fac20981ad0362360c23d908900b2047c7c14057a1660bd201dc081003900e61ed800303b6015407d83dd208a0c940488251007606b40d88f7d20f6015c412801d007223f41a640578a36148c83b89b720e100ee048805700aa0f6c00183dd208a0c940ef803b1f56033c08283c10f8a1eec3ee80a31efa0d544128515016a02cc0e5907b059a164404c40b3800606dc777809302ee0dfc05940b584a20f748d3918f21c6399c17882f48167) (q (ReplayFast.packedGroup 6 0x463c597857f14c1055e36687850bde5452006d18f075a00320aacc1f0b1230aa082c5910295026e082809a81af1d0406b41538d86099c0fc86990bc21d84187873707a61e1c47888ef11ea1e9c44e88230dda17f496490a707de4e5427b843907f6211c22c821d03d1052e1e79519215e2282076c7570eb64e7c4644039800600e2052c45101fa022a043c15301d901ae0a581dd00f60dd4047837d0806490202ccaef0af2004e8c78b0a8003077c00181ad0366016404382d70002004cac68145003a59ac1e280a48027004c00081b30006021c16b8059035a06d40ef8093255a1f0c0358f4a8127053403d40138366000c04382d7036a01640a981e3003a180c000c1b30006021c16b8059036a076c009809302a6078c00e8001277a0d2c1ec8348820b3b3c7c882c11da103762c885931705004e0d98003010e0b5c02c81ad036a076c0ee93bd027e00a4049815303c60074b358037020a004c1828f9d21ea0dec811401383c604fc01493bd002643d468b4013806e004c1bd8fb08027037400941059dae22ac1bd90f51dd1024e0ef81b30006021c01182d70126597c35493248127008c16b86a90221021e0ed809307b2021c1e18105277a04fc000802f0692093c874821106e2190c20241058c06021a052d1731801021e0ed81b5012604141ec8059036606b40ef800303ba00740a093c502c6021c8748f4908f60554045822702ae3d2a043c0030366077c0da81ad00b2024c1ec81db020a4f140b18009003a077411586d3096a0dc431192bb1a76498c04380a508f60a320b1c141003a4c243e181e302c25a740b74105a3ce495c9d6810482c3058415f841a82c33b9476183271db504f633e95e0812706d40498161027a024c02c81ad036a000c0ee8163045e094c03d4163a61207c4b4e82ad162104f604981b503b607740b0813d247a56e468181f32a1e1c7c9d74161a4ae4a0403d413d812606d40ef81db03ba05dc09e8237005e058c09f413d827a056423d413d8e8204f4965816102d505de4b092812a1e105c2af81f482df08dc7a5959308f505ae00e8f4a82af04f436c82d305ba14dc29f828102ad055604486d7010e2c4c7a54087896a1a2404340a5a2ba29d2043cd4d0da608b43a48417014a021c0aa8540829b0dbc00e4059829a00741b7805900f5059606083b122dd058e3a1870f1b5a09544af41619a5a36b20acc0010f29053600181b300b2024c0f181dd03b6202c03d825312c208d4117950f03e638fc9d7409380f606cc0d691750c4e463c1b7804a80b3016400e81b3036a000c0ed8093275a479c92b8159020b387c09f40938006077c0da81ad0366016400e93c5001241ec7d58eef1e8a3d2c06e8093020a11e497887bd0fbe0b8202cc3c307b206cc0d681b50006076c0a5800100b242748f393bd069244940a681599016078a02cc1df029606d402c814b078606b40ed814da77a04fc80080292931052e1ec8bc4824f049c55786ab187215f46114127803a2aba048c14b0122049c03d83bb008a000c1c78f2c82970c543ce88d900f628b44f987190d160db404583f70999024679682850506055434584cd07ee0c540a5814d01fa02420a9c77b1dba0aec770414d850a0a0c0aa868b099a0fdc0a580b107c9052e1b6807a82234bdc0884127862a1dac9348f2d25260a140a581fd0a121d2c43d96e50e9e049a0a5cf2d0d024dd49348315068e0d2c0028259290a08420a2c2d70d52078a0a1c1fb0df5050600e801e8267000c00441319d0e0c9c75240a58502029437a82dc81373b3c7cc403984f20e5409890c50ed60c5438d85ed06360c7404d8038826301ec13c93a3055a07bc1ca410da1fe488c0868396824f058c881848f1e061e82092c0e507cd004600885c51c1104861788627035e0f7a08fc11f191a1624640411f8b1e162c6584111973a16245c940eb90ba592a071c0eb01c63aea042c085023e29c2060d1c7080e1a9c8b7847508a24cca042c085013b044401e4085810a030453a4085807a047c53880850b3216342cb8a65019e299caa79211255e04940f14085807a463c5398085238e18c41c6925b14ca29bc2bc89e1019e484c53340858206033c0428121013904965308a6f1cda34fa04eca6d0206033c8c78a730e56047c531809d2cda2982090c11f14e21dac1f883d514de39b4090408594da040c067918f14e61cac2f0811f14e200f43b18a65024a23b43cd96a7073e02740428a6709de1cd48fa830d2442047c08180cf14e200f409288f1233a0fc45378e6d14b90496adb919114ce4abc53741238af200f2090c9e114cd047e01e937904e603dc5394103820600f2088c0cf020715e4061d18f14e502761cf832d05e901568c78af0807b01545778a69231e2bc401e8af301860e3404e8aab15de2bcc35a87371a8245948bc8abd03c60214aa78cda807b463c578805515de29a439f803d0eae1d4c318803d0e7e1da4870929f06ee078c00f868f075e144c8e0840715d5030e56686b7231e2bc408880cf07e215945768aab1a822af40618adb13c218c4319810281871d0c06184f28223463c57886950b26044457589c1023e2bb41d483af0e822af406a801e823f463c578872b0d6e4ec439b8aaa8223496c8e38aed0c62127204ecaeb14d2463c578872b0d6a23c4476879b2156483400f839f0bf6) (ReplayFast.packedGroup 6 0x226c02181e3073e23bc41186b50b221cd40d581d70e820a4c082821906b20d74029814706d220bc0e586310c5a1d64222837106c20f7a0e5c4d90bbe0ba426141058da61d04694862902ee18c42fd404385ca27fcab588bd00ce18c40dc8219008606d2081c09501d605f404e8099020609a41d4880511ba43340678ab71abe0e12081c3a9100a237484b80cf2cda59745594099813a033c075817d0132040c1d4872b0395040e380817d013a09a404a80cf01d61d940d280130d6a07ccb2e88f1113a040c2ba805481330254110801303e605f43b28701013a09a407581a50d6a033cb2e88f101322272081c8d5037d026602a8457071a06d204ac1030132030c04a872b03c6033453640998206033c04c80eb02fa012c10a81cb0e56069408281be842b018c06681e283972c0c0828126812b033c075817d0186058c04a80630415040e0678103039602661cf80990415072e0be80cf01d6048c2c8814b037e072c406880480d303ac55b806903cb077c1b94123819e048c0d241cd84d2034403d80bf073e0b1476c85d483771d0403040eb82fa06ec075873f21ba078c95680b52c321454349881b003e0b0c6ad41bbacbe06d414580cf0b1e469c0dc80eb002612fc02a845703761de49b8817683771ce427541a3a38e190431881a2831712fc2c885df13c21a440dc84b902ed03ae39f8060812b17548cf88e711ea48348b2938f1605018613981e102fa0394030813b012a1004301818b0d461e1438380eb21aa0fcc31f95fa831709cc030813b02fa02542008603003e03340bb89ab034a06fc1e780c303164b1204ac9ab034a06fc1e780cf0b22025400f92550c6219140dc8a1311e2467446d95b5036902564d581a5037e0f3c07295b5036a5ab406195f7012a080209dc9ab034a06fc39b80e5019e05f40f18063003e04ec20085910e1628c410588f10d46467486a81b9041a111c407413b935606940df83cf0e6e0c4c02a858d146223bc09d8823142e06e2030c1e10376018420041bb935606ec13984e1019d06ee13980cf02fa16440dd8d5a8397452c1fe8aa72b6a078a0ddc0cf01ca46945d888ed003e42b4031836f253a5aac0f190d9239e3d7422d41b3841a078a0d1c779037105f60be80cf04e6020e0418ac902fa033c0e581bb158a009c0d189e4810706ec0be80cf010606cc3a781a38bba0dd41bb81a28367072c20080830e822b0c0d98ab902fa033c4f08631241d020e0be80cf03761594b32808304e1072e0be8d13019d06ee0be81df019d06ce0be80cf0aca05f406789d702fa134406741878aae5a4a0bec17d037505e6b0287c28287101c30582610a15043639f83e881031e2cb4e81dd2cd643140ef800300023f8c00e847b004602041ec810d0ca645d42f9890303c6058c1e98a74810359ac00e8081043504be0a783e6823715ec0ea40fd87ca06bc35440e9a1560212048d25d076e024434e80e907ba01ea075c6cd04ea1e142f782f280db018cb3e4059807e033a020c0e5290900c618c811a8037006c28480fd01ea11ba00dc1df0a1200c4236801b02be01ec1b7868d025d00c600d844f011e01ea00dc0030a1201040af81cd0c360f64282801b036e00c46c980590e2a0cf40a24059a63212ec2c3854d0b62033c0068da90b92227c84b806d007f36ac0d24031819e000c0a18031004e0162018c1b70b623cec016918910d219d415b401b800201041ec80030a12057c0bc80eb1fc6072c14482a905560a741e1812f006200bc01f844f00364ab466d818705223d741c98262830f35b4734874c807f000caa69189213a4ff4565947f05720b64498904d1f06420c004908d02de09240a3803f05d505e602080cf0a0a186c284818708de000c2278179263219cc0d9877d187a35b20d9d5ed08ee50b20c3c0010082033c28283d90c36000c284815f03c639e422792ad00ae05e498c8673030e21ec03196e52bda04bc356942d005e098c3b38214830f113c3be86af0012336c042808105ca2aca08fc11f19aa0b4465d40418082024a044c57b030d01060ef801d076e14241a1861b0a0a010407581b1255a02220bcc6751b2e07843be4089804600742bf857b27123dc400681f5035207540bc867303de0f3c5e540419b26000402081cb003a0edc0118003064215ec2bf839f0b6207d40d481e503aa20f41114041803a0c8430d839f0a0a06dc0d981af0112000c28480232cd60f0c2bf857b1fc606a40f280411ee219cc95681d52c7e07d4111d5ef03f104d6132844d05ad02262d987f681070224041813508a24ad2110c123019d065e0cb85791731012e8c7804a843b463c37c40c7a31e031a10dd18f1ac108368c788388417463c17a40d9a31e0362101d18f133907ee8c7821a83f3463c23041f5a31e13a206fd18f01bd07ce8c7915483e3463c6d041efa31e29520f5d18f190d07a68c791e283cb463caff41d9a31e2ffa0ebd18f125d07568c78c2883a7463c60e41d1a31e2eba0e7d18f172106fe8c78ab48377463c56341b9a31e2c1a0dad18f15ad06ae8c789328353463c62f41a7a31e33920d2d18f161d06868c78ba4833b463c5c44199a31e331a0cbd18f176506568c78c748327463c676418fa31e33a20c5d18f0795061e8c78b548307463c5b24179a31e337a0bbd18f160105be0b3800a82d7159c2b1813882c7)))) (q (q (ReplayFast.packedGroup 6 0x20a022c0110052161c1eb82e3073e011402583b7077200740a08a7115661cb4074869b0e6e23949d888090cd21aec84d88b514522bfa025c0030096033c562802115660f3c2ad8fd2809700a42c38045003a180c2bf8022808b0e7c9228013003a0edc1e1818302960652008c029002220640114011802201140c9857b0349011600883d70afe2f140278122802326acac683d7009e43846398d27265e097c8d3865d13ca15344ee965f26c238ac338873f0ed2000c72580112dbe0082008c3bf0e7e4384b2f8769000627c400e90e30e4a00446ac4029800600a49d6878d23ce44640278e97008a349c078963c8053000c014808100960be474b84d32009012e031800300520714b2781c92d32012c027808107ae119401d8073200a3d4c02d818500d2095c72995751eae095c11c8dd31396025470780e11d7a04c450d407380060714b279699003a0edc75f96de8053012c040800300523864895402980520574031c0730101016e031807e809f0ee404c40298006071c040804b07ae0e7c04b813f277a00bc01481010226360404d804f025e346472a82571ba600743aa873100b6043c66d8f4880b70074043805b02223c742408c5514360a3c0aa83cd0399016e83d904d1e9a3fe4051805a809f012c04d8003038e0f5c2158c7301a6013a04dc3b905e2026c09c404f92823ec48268fd9203a0544027823f017a18d475e409b98e6026636f8020812f03c4040804b00060be4058963d0d96135c16f881c812b41341518fea810f3e5c7d18f0f1f563e3c11f834f17f90206025802280c7034c693404b80c6012a039c003225501a607f830b081e56aa031c0030ab644aa025c0cf00e6008a022d58d0f1a349c068404380d600d6005802103ba006c0018167006a114c0b783810e96022c05b825b07ea045c16a8181010200f60db8144806b002c010803d00f60ee400081dd03be006c26d80fb0ed6000c0b381ed1ca6010c0459319265e0fd40cf8cdb018a459c0d8817f035e060401a87ed03c6021c2ff81611e85010e225844513f60beca64833a801700f400d801d03ba00040ef80230006002c0258045036e0b5c021404580960114000801b03ba077c01e92ad1282007403d83c31fc6345a025c045003600740ee8001001600f40ef81b1035e012a029c6a901ba34f45c5404ba55a25040294045803600740ee8001001600f40ef80230006597c41e9591008a06c40d781e71bc6014c025811080a7000c007404d8af607c40f4857f03ea07bc0434045803600740ee80010016000cac8965f007a136c0ef8023008a06dc2bd81e90afe07d40f780df02320752025cb4d09020b940994045803a0774000800b0006564401e80438af607c42bf809b03aa0644026400b807a059c00580430192093c4db40439ca60d2201ec1dd06ea015a018c36f076e01ea012c57d0109008620080eb004201640ef827301d600840d2803d161a1a4c19a8ad90aca20dc1b283f109c613745818b09011e1cacb38941b01d9008601e8031037e010c01081772b764a6425c804503c500860258031037e05f401080132d5223c48ce803d004a06e4a928052804b012c01e802500a758140f14025808600c40be81bf0042004cb54804b0da21d04348836f007a0f0c47883cf057209b406b8f95004a0b8c35788e924c202e4029404b80860dbc01e83c3064200c40df817d0042004cb5488f30f3e23bc41188f1113646741e783130356075c39a80eb0a2a06d42cd804b02ee1a44b3881b90e820cb4067818b00ce12fc318824b0c721d642a685c901ce3944a30835a809756ec25c81b2808700c40df817d0042004cb5488ef0e6a00f400f8043036a166c02a84ef08ae29640bb8365034612fc0674043803e00c402a817d0086078c01881bf0042004cb5488ef0e6a13bc52c817724b6471c022c0a70371010eb02803c804300c401e80eb037656cc0dc8515041a06d401081e280631cd401e80eb02fa00c4021801f018e0c4439692fd0cc6078c0bc8aa70d82166c9d886930d2e2acc0668126808700c401e804507864e34196821b019d00c601e817d1762007c02283c3271a00c402140458786078403181e304ea055a021c32d01ee2bba018c17d1762007c01e938d078603ac28a86dd065a00c417e80030602015c022403182fa00f439a83cf1762007c28a938d07861b74196914511da012c0f1826d06de42b402188f1233a033c47786b50d5e1d9404b85690ad6056403485e10e5615e4a92959b01b62bb422a84ed0062025406b83ff2cfe4ccc23a40958d5e49840bd803480d305f45d8801f007a4e341e186dd065a033c2bc8aea80a700d409582ec80971abc1e182f1257a581c05d820900ae025a021c03d02fa05b4454812103c500f6029804b008616cc0be808504d201a40eb81ab002607cc01e9229036a115c2c283911fb622440b981750bca179a034c043009602140be873501d6145491483bd0d360ea4134876515961dfc9d888f111da1c0438290ad113a0e2c2ba803c80a709cc021404b81d608740d280430096001c029920d160615949464053808603ac10e8a7511ba433455b817d04d201a41c2404382fa027404a80cf01d6026408181a5002607cc0df95ef04160dbc07581a502fa004cb2e88ed215a0f3c9cb95ef0626010c0dc827d00a9010eb2e88f11022) (q (ReplayFast.packedGroup 6 0xa44009405f80ee004a02ed63f0025015e8a9801280a35394009404f8d9a004a025c6cb002500f64d580108033024400e40118e7e4374008873f01aa006201cc1e303e202340d04011857227c400892c30772469c8629141003a03f41dc802c802327c4145801d002600e40048011005900e61728084806f0394100400d8b660032017c3b90071004e01e801315aa48a402540138026012c0ef828b0b66061c212802114e20ee400bc00507c9004e02580130b66344c2128ae28027004c02585150b6610940f281e28027013c23c804b002e159414581df03f600bc41b84bb161a2acc3628013002e115c3af873707a61e1c24988f111da02fcb418617110642b438685772d5605b401b80ab03824ef4286404f9a26012e00b801301ee00f600b857d002500de01b8c6c804b0b5c09e8d230e2d005e009801700a2128c00992690095005e01e8c5d004a309c02784a3076e0dbca698017277a0172027d28b094500f601e8027009d00f61bc8c2720fa0f3401e404f99d6309c189802519621cf4ad0804e80a3014462e4025804a13e425187430de5009662e8025002601461d58aee804b013c46e90cd15de317400983ab004a46b485f402598ba309c0098ceb15de0eacb36872b112a009466e404f8026483401b8cdc80972bbc1d98b52807b2e648708cea806f009401b90b1040a09849b74037804a101c8dc8015003a08840094025a162471c12d8025071a0a7c02b8142805f12f401e4025802a00dc85891c704b6009425e811f06ca083c017922313ce54f201ed53b194d009601b91c724b64cb430280152162096c203802506ca00f408481290216022c05d804b0e7e11bc2d880a501e6070a025c0b7003a008201ed0b1040a101c19486bf09a9009600a8013007a00940ec8085075e043a012c013009600945a9404b807a0054009804b17ce15f4087404b80261a6c01e90b1238e096c00a820f005e4eec742925b023a00dc0fb872d0096013c1af881f0661013e996863100a216c445a80130e5a1a6c855901d2112239446e86130c22467484b93b1009e3332028c76b0e7e07f44f2404b80261cb492d8015006e471c318804b115e23b491189e7009e33348c88cc4809f004c0278ca7015e327a027c8db2296341a025c72d274d00f692d8015006e471c3188013007a012c5618bc718a22ce462488db0e5a0452025d25b023a005401b91c70c6242c40fb80130ebe012c34d8269009e2f6c5f38bfb17a6178c35e88db08ae427a027c69b023a42c40fb872d06224582025c013164a2d8c5a08b490e5a0c4419790e711b500f67b683a507522c9200ad0b1040e471c12d84070d4e00549b7851309fa02848b7847501f2015a00ad0b1040e471c12d812b025a028400a8164806f101c0324013802607e401b85a3275200de0c780371c6a15ec00940378b661094009402d806e2ccc266937501ca0014b2f828b014200b407f932100961c9c1d1402d806e4dd459980a1099a00b41ff9645297d00de002958d0041001603d825d007a00141808056800b0014003807b007a05a412e823b0006017c03c803706de007c06c854902c60ebc0df400580f600f40b4825d04760014266803701ca05ac4ee83ff08dd00f600284cd006e01ec0728003007a033c2ee80ff2d6a4b0c9718d5522d900f627d80e5000616cc64d912b01fe43ec0624005806e01ec0018021030e017c3e18079000a3f4a01bc07b05ee0bc401b8021000e180c1054037899a2ccc910952d09f6488c8b68a53031100d641b94eb241d00ceb4980750041009e14589ab2b1a00cc01b8027006a016c1b7803c806f26acac68033006e1cfc94e803d803a2b8a01bc73f253a00ccac690dd255a469c01b800912a6007401e83e5009e577c0f1403785161cfc86e91a712a6000c019958d004600dc0e78579171900de01b8051033215e46574051843e3ef42e1901a806f305c2bc81d2806700ccac680370e7e4ab486e89ab234e0a2c01a805b06ea08d403186a91c021e2436a828b1ea60142031c28b2b1a00d402d873f02d21e24002856905ce4ca202dc07b00520f9a019c73f0ea61d5c019805b006e56343c486d521ba469c145876900ce056c03482bb00c60022033c15b12a601ba031d3c700c500ce02d80372b1a1cfc3c486d521ba4ab48d38137286a10a499680330eb6551435480638006326a02dc28b077d00deac6805b004e1cfc145803721ba1e24338867f0342469c5d086d5170e018c46d88af114e1ac4349913f118a1b8c25d8067173e26ac06040678e563e849c040638c6203ba01bd58d00b6009c39f87890d624ab42c390dd234e018c01b806700e601fc929807080ff12fc0e88b6f074a494c7094073ab1a206c02d4071897e1de416388da80cf1cfc86e87890daa019a034d21920e1019e37e819c80c700c400e810c80b71cfc86e89ab0516065c5d1404b87ee4d82023c06b004101161f38213178a00d2014c0e50023004402286b50052161c1eb839f008e1a4c025801d02821cb49d88bc522b1012e1db8603004615fc0104047873e011c1db86030786008c010811b0046008404495ef0af606a2023c0290b0e0f5c00182e3003a050406781bf061e45ac39b88f111de226c43a804703e601c403384d9097606d431885ab0eb6131c02a854d22fe01e41a89048808f0e7c1dc82f1008e) (ReplayFast.packedGroup 5 0x24c19980290089001e00e836f0126009c01f8029000e180c02283e700460d2402181ad03ba076c0d881af01661d6ca3982d7001e29dc05284b100a5001e0498007001a024c04f802900221d6ca7083e702be07740d781350a15004603a800d004a4a7c04980110e82254c0248029013e0f9c0d781b10099004694e8024801b024c2ad801b1fde14142848029076e0bfc03e86750d0e3b0423a4009842219541b84007876e0074002c005003200340048011034a001c0618005019e06fc036801f002e012c03c804100aa078c0bb858d02a5005e0028009002206940df8737019e01c40da86c10b26005c3c38549009e019c065803700b9005e00288f1233a018402f8009037206d4008800509be083403481e28023004401e8020802300140284007805e001a006c00500e50026002800700de01cc1104007803200160048005019e01ec0108011001a5974476879b0062007c016800704420e7c00b402d80f60084018801f000a033c10d8009001a5974477876100220154277819b02ee1a9c8e38605080e496c941863103720dc469f80a90065002603d802100220164002c07b004200440ef90d3005a011c0f1808505ca002400283d7006901ee03080758c060092030c76b07a900ce06781b5097e069426f965d11e2219402a85b108ae0e44246816d017e071a016c1df004200b413f91670e361dac01985dd0eae1d4c0ad83770a2e07fa019c39d260615b415281c10196023a016c02104fe00cc0d881bd116615bc2b6802d029e0b7417f954d0a061ca2016c27f005a4dd416e82d709e20f7a019c4dd09c600cc17185cf011e0f9a019c009006616cc05a80750b96173c002804707ae1d6c1b994ea80af0524a1f84310a3a4b3a017d269003a00ba023c03d007e0014a91402f807a00fc00bc02f002d00fe1e1803e8067173c2e58032807f0ee40124007800e0ee40744025803a0504010817d0622011c1cf958d00c2161c2d585a3019e00a400c855b00ae078c01f86b500f606fc0da80550e860f3c39b883b097e115c32f85df0926228c2458631017e102431682d7004a1fb428f407b82fa2ec410d40578622085c01f4047800e00740be802102820e94ac6820300c2161c2d585a3036a01540678047097e031c3a184570d820f3c3c188a309f2156c24584090a8e4f142864047808e015c03d4061803a00843328894803300843a180608027006400940118dba004200ac6dd002901b6036801280c30184009407b8276004a03cd5b5002501de092801280e709cc009407181ca004a037c0ad002500de01b801280d30f2400940418082004a033d14f0025019636e96f680c7))) (q (ReplayFast.packedGroup 3 0x43a185e9000e1a940358001804e0074049802300020cfc004801b02be1d6c3ab80030c621d04007857f0af607d40ea81a70a16005469f840300ca00e46819590801f0074049833f00361d5c3a0875b277a008c996815f0126007419f875b001e001c00890871efe3eb4845810700ad004625f81ea801f0bbc05240098002024c00e833f00b500060048001000e2b42000c043029a002400181dd001a00743ad8a7706e210ac0ed80a500020d243ab861f0642001ca3981711bee383409986e9007619bc0c680e3141d0026006801d0126003c02180f507b20d2415490f500561d6c53b8008801f001c6b8400d803a) (q (ReplayFast.packedGroup 1 0x4003400380020094035800b06de000a003c36f00ed000e031875a800300042d984250002061c0ef8001803a000438c836f00b6010c94e4001801a) (ReplayFast.packedGroup 0 0x280030002004a001c0250006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36917 : (runProg 6 (evenMask 217) (s36917,get4 s36917 0) p36917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h91 h95 h96 h102 h106 h109 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7578,(R u1 Z4 1)⟩,⟨Z891,Z4596,Z891,Z891⟩,⟨(R u106 Z1746 106),Z5414,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,(R (R Z6490 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z169 68),Z3733,Z7806,(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R (R Z4776 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1985,Z5721,Z1985,Z1985⟩,⟨(R u117 Z2745 117),(R Z6739 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,(R Z3980 u78 78),Z387,Z387⟩,⟨(R u96 Z1222 96),(R Z4892 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),Z5852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z7044 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4254 u91 91),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1459,Z5233,Z1459,Z1459⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6222,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨(R Z3233 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3574,(R (R Z7642 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z938,(R Z4643 u109 109),Z938,Z938⟩,⟨Z1813,(R (R Z5481 u91 91) u109 109),Z1813,Z1813⟩,⟨Z2649,Z6552,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z212 65),Z3762,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1114,(R Z4797 u78 78),Z1114,Z1114⟩,⟨Z2012,Z5745,Z2012,Z2012⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6799,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z461,(R Z4027 u78 78),Z461,Z461⟩,⟨Z1288,Z5081,Z1288,Z1288⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨(R u121 Z2941 121),Z7092,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4326 u91 91),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1505,Z5293,Z1505,Z1505⟩,⟨Z2433,Z6286,Z2433,Z2433⟩,⟨Z3341,(R Z7344 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3611,(R Z7699 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4678,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5505 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2694 124),Z6602,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z302 u15 15),Z3826,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1146,(R Z4820 u78 78),Z1146,Z1146⟩,⟨Z2040,Z5805,Z2040,Z2040⟩,⟨(R u53 Z2820 53),Z6895,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,⟨Z1328,Z5144,Z1328,Z1328⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7136 u64 64) u128 128),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4366 u91 91),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1535,(R Z5332 u109 109),Z1535,Z1535⟩,⟨(R u46 Z2465 46),Z6351,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3386,(R Z7435 u95 95),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3682,(R (R Z7758 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1016 68),(R (R Z4753 u78 78) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5565 u109 109),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2724 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3875,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1181 u95 95),(R Z4871 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u102 Z2070 102),(R Z5827 u109 109),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2878,Z6979,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z586 68),Z4192,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5181,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u124 Z2278 124),Z6150,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7217,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4518,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5390 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6416 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,Z7494,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z7588 u95 95),(R u1 Z9 1)⟩,⟨Z901,Z4616,Z901,Z901⟩,⟨Z1765,(R Z5424 u91 91),Z1765,Z1765⟩,⟨(R Z2610 u122 122),(R Z6498 u95 95),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z173 68),Z3739,(R (R Z7831 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1076,(R Z4780 u78 78),Z1076,Z1076⟩,⟨Z1995,(R Z5726 u109 109),Z1995,Z1995⟩,⟨(R u117 Z2750 117),Z6750,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3986 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1228 96),(R Z4897 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2177 106),Z5868,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2921 57),Z7056,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z655,(R Z4282 u109 109),Z655,Z655⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨Z2402,Z6234,Z2402,Z2402⟩,⟨(R (R Z3259 u95 95) u128 128),Z7304,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u65 Z28 65)⟩,⟨Z947,Z4650,Z947,Z947⟩,⟨Z1817,(R (R Z5486 u91 91) u109 109),Z1817,Z1817⟩,⟨Z2661,Z6562,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z219 65),Z3778,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R (R Z4804 u78 78) u91 91),Z1119,Z1119⟩,⟨Z2020,Z5752,Z2020,Z2020⟩,⟨(R u117 Z2786 117),(R Z6809 u95 95),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4034 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1305,Z5087,Z1305,Z1305⟩,⟨Z2215,Z6010,Z2215,Z2215⟩,⟨(R (R u121 Z2945 121) u122 122),Z7101,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4338 u91 91) u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1509,Z5298,Z1509,Z1509⟩,⟨(R u79 Z2437 79),Z6298,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3355,(R (R Z7361 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z7722 u64 64) u128 128),Z88⟩,⟨(R u4 Z987 4),Z4692,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),Z5538,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,Z6634,Z2699,Z2699⟩⟩,⟨⟨(R Z307 u15 15),Z3830,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1156,(R Z4825 u78 78),Z1156,Z1156⟩,⟨(R Z2053 u38 38),Z5810,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2834 117),Z6910,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4146,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1338 u122 122),Z5161,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨(R u121 Z3039 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4392 u109 109),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1544,Z5338,Z1544,Z1544⟩,⟨(R Z2479 u64 64),(R Z6366 u95 95),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3415,Z7451,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3689,(R (R Z7767 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1032 53),(R (R Z4760 u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u102 Z1963 102),Z5571,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2729 53),(R (R Z6708 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1198,(R (R Z4876 u78 78) u109 109),Z1198,Z1198⟩,⟨Z2076,(R Z5833 u109 109),Z2076,Z2076⟩,⟨(R Z2883 u64 64),Z6998,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4220,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5192,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z6168 u64 64) u128 128),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7235,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z833,Z4528,Z833,Z833⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5395 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6438,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,(R Z7513 u95 95),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R Z7602 u95 95),(R u1 Z14 1)⟩,⟨Z913,(R Z4624 u109 109),Z913,Z913⟩,⟨Z1789,(R (R Z5456 u91 91) u109 109),Z1789,Z1789⟩,⟨Z2632,Z6522,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z180 1),Z3745,(R (R Z7852 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1092,(R Z4785 u78 78),Z1092,Z1092⟩,⟨Z2003,(R Z5731 u109 109),Z2003,Z2003⟩,⟨(R u53 Z2754 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3994 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5058 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5958,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u57 Z2928 57),Z7070,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 Z659 46),Z4294,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1479,Z5283,Z1479,Z1479⟩,⟨Z2407,Z6250,Z2407,Z2407⟩,⟨Z3317,Z7320,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R (R Z7677 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z966,Z4658,Z966,Z966⟩,⟨(R u4 Z1827 4),(R Z5490 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R Z6574 u95 95),Z2666,Z2666⟩⟩,⟨⟨(R Z250 u38 38),Z3787,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1125,(R (R Z4808 u78 78) u91 91),Z1125,Z1125⟩,⟨Z2025,(R Z5792 u109 109),Z2025,Z2025⟩,⟨Z2806,(R Z6839 u95 95),Z2806,Z2806⟩⟩,⟨⟨Z493,(R Z4042 u78 78),Z493,Z493⟩,⟨Z1314,(R Z5101 u91 91),Z1314,Z1314⟩,⟨Z2221,(R (R Z6028 u64 64) u128 128),Z2221,Z2221⟩,⟨Z2999,Z7115,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z735 79),(R Z4346 u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1519,Z5306,Z1519,Z1519⟩,⟨(R Z2448 u109 109),Z6322,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3373,(R (R Z7396 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3641,(R Z7735 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),Z4708,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z5555,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2704,(R (R Z6652 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u79 Z322 79),Z3839,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1165,(R Z4853 u78 78),Z1165,Z1165⟩,⟨(R u102 Z2058 102),(R Z5817 u109 109),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2844 117),Z6920,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4166,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R Z5166 u109 109),Z1347,Z1347⟩,⟨(R Z2264 u42 42),Z6106,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u124 Z3098 124),Z7174,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z780 u15 15),Z4400,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1568,Z5368,Z1568,Z1568⟩,⟨Z2498,Z6390,Z2498,Z2498⟩,⟨Z3422,Z7476,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z161 68)⟩,⟨(R u53 Z1041 53),(R Z4764 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u102 Z1973 102),Z5576,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2737 117),(R Z6722 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),(R (R Z4881 u78 78) u109 109),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2097 57),Z5839,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2904,Z7019,Z2904,Z2904⟩⟩,⟨⟨Z609,Z4232,Z609,Z609⟩,⟨(R u124 Z1435 124),Z5207,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2299 46),Z6182,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R Z7247 u64 64) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4538,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5399,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3488,(R (R Z7530 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R (R Z7622 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z917,(R Z4632 u109 109),Z917,Z917⟩,⟨Z1802,(R Z5474 u91 91),Z1802,Z1802⟩,⟨Z2639,Z6542,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z202 65),Z3754,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1103,(R Z4792 u78 78),Z1103,Z1103⟩,⟨Z2008,Z5736,Z2008,Z2008⟩,⟨(R u53 Z2760 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4016 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5072,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z5974,Z2194,Z2194⟩,⟨(R u121 Z2937 121),Z7080,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,Z4308,Z663,Z663⟩,⟨(R Z1497 u95 95),(R Z5288 u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2415,Z6266,Z2415,Z2415⟩,⟨Z3325,(R Z7334 u95 95),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,(R Z7688 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4670,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5497 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2678,(R Z6592 u95 95),Z2678,Z2678⟩⟩,⟨⟨(R u102 Z264 102),Z3801,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1129,(R Z4815 u78 78),Z1129,Z1129⟩,⟨Z2029,Z5797,Z2029,Z2029⟩,⟨(R u53 Z2810 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4048 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1320,Z5111,Z1320,Z1320⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4361 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1528 96),(R (R Z5319 u91 91) u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2458 46),Z6342,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3380,Z7412,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,Z7745,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),Z4730,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1888 53),(R Z5560 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2709 124),(R (R Z6670 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3866,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1177 u95 95),(R Z4858 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2064,(R Z5822 u109 109),Z2064,Z2064⟩,⟨(R u117 Z2848 117),Z6946,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1363,Z5173,Z1363,Z1363⟩,⟨(R u106 Z2270 106),Z6126,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7191,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R Z784 u32 32),Z4414,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1644 96),Z5383,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6402,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3428,(R (R Z7487 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,(R Z7794 u95 95),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R Z4769 u78 78) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨(R u117 Z2741 117),Z6733,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3954,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1217 96),(R Z4885 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5845,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2909 u128 128),Z7034,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z621 u15 15),Z4246,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1447,(R Z5220 u91 91),Z1447,Z1447⟩,⟨(R u46 Z2351 46),Z6196,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3211,(R Z7259 u95 95),Z3211,Z3211⟩⟩,⟨⟨Z882,Z4552,Z882,Z882⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨Z2581,Z6474,Z2581,Z2581⟩,⟨Z3495,(R (R Z7565 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z7579 u95 95),(R u1 Z5 1)⟩,⟨Z895,Z4598,Z895,Z895⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5417,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R Z2607 u122 122),(R (R Z6491 u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z170 68),Z3735,(R (R Z7816 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4777 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1986,Z5723,Z1986,Z1986⟩,⟨(R u117 Z2747 117),Z6740,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3982 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),(R Z4893 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2164 106),Z5859,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2917 57),Z7047,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4258,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1461,Z5259,Z1461,Z1461⟩,⟨(R u46 (R Z2372 u38 38) 46),Z6226,(R u46 (R Z2372 u38 38) 46),(R u46 (R Z2372 u38 38) 46)⟩,⟨(R Z3234 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3575,Z7649,(R u65 Z24 65)⟩,⟨Z940,(R Z4644 u109 109),Z940,Z940⟩,⟨Z1814,(R (R Z5482 u91 91) u109 109),Z1814,Z1814⟩,⟨Z2658,Z6557,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z213 65),Z3763,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,(R Z4798 u78 78),Z1115,Z1115⟩,⟨Z2013,Z5746,Z2013,Z2013⟩,⟨(R u117 Z2783 117),Z6803,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4028 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1299,Z5082,Z1299,Z1299⟩,⟨Z2207,(R Z5994 u95 95),Z2207,Z2207⟩,⟨(R u121 Z2942 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4328 u91 91),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1506,Z5294,Z1506,Z1506⟩,⟨(R u79 Z2434 79),(R (R Z6290 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3351,(R (R Z7352 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R Z7702 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4686,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),(R Z5508 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2695,(R (R Z6626 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R Z303 u15 15),Z3827,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1151,(R Z4821 u78 78),Z1151,Z1151⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u53 Z2821 53),Z6898,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4128,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,Z5146,Z1331,Z1331⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7142 u95 95),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4368 u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 Z1537 96),Z5333,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 Z2467 46),Z6354,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3390,(R (R Z7443 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3683,Z7760,(R u4 Z154 4)⟩,⟨Z1018,(R Z4754 u78 78),Z1018,Z1018⟩,⟨(R u117 Z1909 117),Z5566,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2725 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3876,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R Z4872 u78 78),Z1182,Z1182⟩,⟨(R u102 Z2071 102),(R Z5828 u109 109),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2880 u64 64),(R (R Z6981 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4194 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1417 u32 32) u60 60),Z5183,(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨(R u106 Z2279 106),Z6158,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7220,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4520,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5391 u109 109),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,(R (R Z7500 u64 64) u128 128),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3534,(R (R Z7596 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z905,Z4618,Z905,Z905⟩,⟨Z1782,(R Z5425 u91 91),Z1782,Z1782⟩,⟨(R Z2611 u122 122),Z6506,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z174 68),Z3741,(R (R Z7836 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1087,(R Z4782 u78 78),Z1087,Z1087⟩,⟨Z1998,(R Z5727 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2751 117),Z6764,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3987 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z4899 u78 78),Z1231,Z1231⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5871,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u57 Z2922 57),Z7058,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4286,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1472,Z5267,Z1472,Z1472⟩,⟨Z2403,Z6238,Z2403,Z2403⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R (R Z7666 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z950,Z4652,Z950,Z950⟩,⟨Z1818,(R (R Z5487 u91 91) u109 109),Z1818,Z1818⟩,⟨Z2662,(R (R Z6565 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z225,Z3780,Z225,Z225⟩,⟨Z1122,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1122,Z1122⟩,⟨Z2021,(R Z5789 u109 109),Z2021,Z2021⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6826,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4035 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1310,(R Z5088 u91 91),Z1310,Z1310⟩,⟨Z2216,Z6018,Z2216,Z2216⟩,⟨(R u57 Z2951 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4340 u91 91) u109 109),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1510,Z5302,Z1510,Z1510⟩,⟨(R u79 Z2445 79),Z6302,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3357,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,(R (R Z7726 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z5540,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2700 124),Z6642,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u79 Z315 79),Z3833,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1158,(R Z4850 u78 78),Z1158,Z1158⟩,⟨Z2055,Z5812,Z2055,Z2055⟩,⟨(R u117 Z2835 117),Z6914,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4154,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1339 u122 122),Z5163,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2241,(R (R Z6098 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u124 Z3086 124),(R (R Z7162 u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4394,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1551 u78 78),Z5339,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2485,Z6374,Z2485,Z2485⟩,⟨Z3417,(R (R Z7452 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,(R (R Z7768 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1036 53),(R Z4761 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1966 102),Z5572,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2732 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1203 u32 32),(R (R Z4877 u78 78) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2081,(R Z5834 u109 109),Z2081,Z2081⟩,⟨Z2891,(R (R Z7000 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z595,(R Z4224 u109 109),Z595,Z595⟩,⟨(R u96 Z1431 96),(R Z5200 u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6170,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4530,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z5396 u109 109),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,(R (R Z7521 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u1 Z15 1)⟩,⟨Z914,(R Z4626 u109 109),Z914,Z914⟩,⟨Z1794,(R Z5457 u91 91),Z1794,Z1794⟩,⟨Z2633,Z6526,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z186 1),Z3749,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1093,(R Z4788 u78 78),Z1093,Z1093⟩,⟨Z2004,Z5732,Z2004,Z2004⟩,⟨(R u53 Z2755 53),Z6783,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3996 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5059,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5962,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u57 Z2929 57),Z7072,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,Z4296,Z660,Z660⟩,⟨Z1481,Z5284,Z1481,Z1481⟩,⟨Z2409,Z6254,Z2409,Z2409⟩,⟨Z3319,(R Z7323 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3589,(R (R Z7681 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z967 u91 91),Z4660,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5492 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R Z6578 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R Z251 u38 38),Z3789,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1126,(R (R Z4809 u78 78) u91 91),Z1126,Z1126⟩,⟨Z2026,(R Z5794 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2807 53),Z6845,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4043 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1315,Z5104,Z1315,Z1315⟩,⟨Z2222,Z6030,Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R (R Z7117 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4350 u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1520,Z5308,Z1520,Z1520⟩,⟨Z2454,Z6326,Z2454,Z2454⟩,⟨Z3375,(R (R Z7397 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R Z7738 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),Z4714,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5557,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2705,Z6654,Z2705,Z2705⟩⟩,⟨⟨(R u79 Z327 79),Z3841,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1167,(R Z4854 u78 78),Z1167,Z1167⟩,⟨(R u102 Z2059 102),(R Z5818 u109 109),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2845 117),(R Z6923 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4170,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,(R Z5168 u109 109),Z1349,Z1349⟩,⟨(R (R Z2266 u42 42) u60 60),Z6110,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),Z7182,(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4402,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1571,Z5369,Z1571,Z1571⟩,⟨(R (R Z2501 u110 110) u128 128),Z6394,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3424,(R (R Z7478 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3718,(R Z7784 u95 95),(R u68 Z162 68)⟩,⟨(R u53 Z1043 53),(R Z4766 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5579,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2738 117),Z6728,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R (R Z4882 u78 78) u109 109),Z1212,Z1212⟩,⟨(R u57 Z2099 57),Z5841,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2906 u128 128),(R (R Z7021 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z618,Z4234,Z618,Z618⟩,⟨(R u124 Z1436 124),(R (R Z5214 u91 91) u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2302 46),Z6186,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7248 u95 95),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4546,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5401,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z6458 u95 95),Z2576,Z2576⟩,⟨Z3489,(R Z7536 u95 95),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R (R Z7626 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z926,(R Z4636 u109 109),Z926,Z926⟩,⟨Z1803,(R Z5476 u91 91),Z1803,Z1803⟩,⟨Z2645,Z6546,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z206 65),Z3756,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,(R Z4793 u78 78),Z1105,Z1105⟩,⟨Z2009,Z5737,Z2009,Z2009⟩,⟨(R u53 Z2762 53),Z6793,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,(R (R Z4020 u78 78) u109 109),Z436,Z436⟩,⟨(R u121 Z1279 121),Z5074,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R u121 Z2938 121),(R (R Z7081 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z664,Z4310,Z664,Z664⟩,⟨Z1498,(R Z5290 u109 109),Z1498,Z1498⟩,⟨Z2418,Z6270,Z2418,Z2418⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,Z7692,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4672,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z5498 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2679,(R Z6594 u95 95),Z2679,Z2679⟩⟩,⟨⟨(R u102 Z270 102),Z3803,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1134,(R Z4817 u78 78),Z1134,Z1134⟩,⟨Z2030,Z5798,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4122,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1322,Z5113,Z1322,Z1322⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u57 Z3014 57),(R Z7128 u95 95),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4362 u91 91),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1530 96),(R Z5320 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2459,(R (R Z6346 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3382,(R Z7414 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3649,(R (R Z7747 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),Z4732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1891 53),(R Z5561 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2710 124),(R (R Z6672 u64 64) u128 128),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3868,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,(R (R Z4868 u78 78) u109 109),Z1178,Z1178⟩,⟨Z2066,(R Z5823 u109 109),Z2066,Z2066⟩,⟨Z2857,Z6956,Z2857,Z2857⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1364,Z5174,Z1364,Z1364⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6130,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z7193 u95 95),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4416,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1646 96),Z5386,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),Z6406,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3430,Z7490,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,(R (R (R Z7795 u64 64) u95 95) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z4770 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1979,(R Z5717 u109 109),Z1979,Z1979⟩,⟨(R u117 Z2742 117),Z6734,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3958,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1218,(R Z4887 u78 78),Z1218,Z1218⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5846,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2910 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z622 u15 15),Z4248,(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1450,(R Z5221 u91 91),Z1450,Z1450⟩,⟨(R u46 Z2352 46),Z6206,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3230,(R Z7262 u95 95),Z3230,Z3230⟩⟩,⟨⟨Z885,(R Z4590 u109 109),Z885,Z885⟩,⟨(R (R Z1734 u38 38) u42 42),Z5408,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2582,Z6482,Z2582,Z2582⟩,⟨Z3498,(R Z7569 u95 95),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3527,Z7582,(R u1 Z7 1)⟩,⟨Z897,Z4606,Z897,Z897⟩,⟨(R u102 Z1750 102),(R Z5422 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2608 u122 122),(R (R Z6492 u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z171 68),Z3737,Z7821,(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1988,Z5724,Z1988,Z1988⟩,⟨(R u117 Z2748 117),Z6745,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3984 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,(R Z4894 u78 78),Z1224,Z1224⟩,⟨(R u106 Z2166 106),Z5862,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2918 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z653,Z4270,Z653,Z653⟩,⟨Z1469,(R Z5260 u109 109),Z1469,Z1469⟩,⟨(R u46 (R (R Z2374 u38 38) u42 42) 46),(R (R Z6230 u64 64) u128 128),(R u46 (R (R Z2374 u38 38) u42 42) 46),(R u46 (R (R Z2374 u38 38) u42 42) 46)⟩,⟨(R Z3235 u64 64),Z7295,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3577,(R (R Z7651 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z942,(R Z4646 u109 109),Z942,Z942⟩,⟨Z1815,(R (R Z5483 u91 91) u109 109),Z1815,Z1815⟩,⟨Z2659,Z6558,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3775,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z4799 u78 78) u91 91),Z1116,Z1116⟩,⟨Z2014,Z5748,Z2014,Z2014⟩,⟨(R u117 Z2784 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4031 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1300,Z5084,Z1300,Z1300⟩,⟨Z2210,Z6002,Z2210,Z2210⟩,⟨(R u121 Z2943 121),Z7096,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z669,(R Z4334 u91 91),Z669,Z669⟩,⟨Z1507,Z5296,Z1507,Z1507⟩,⟨Z2435,(R (R Z6292 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3352,(R Z7353 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4688,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),(R Z5534 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2697 124),(R (R Z6628 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z304,Z3828,Z304,Z304⟩,⟨Z1153,(R Z4822 u78 78),Z1153,Z1153⟩,⟨Z2050,Z5807,Z2050,Z2050⟩,⟨(R u53 Z2822 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4130 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1336 u122 122),(R Z5157 u109 109),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u121 Z3036 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4378,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u96 Z1539 96),Z5334,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2469 46),Z6358,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3412,(R Z7444 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3684,(R (R Z7762 u64 64) u128 128),(R u4 Z155 4)⟩,⟨Z1023,(R Z4757 u78 78),Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z5568,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2726 53),Z6702,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3877,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,(R Z4874 u78 78),Z1186,Z1186⟩,⟨(R u102 Z2072 102),(R Z5830 u109 109),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2881 u64 64),Z6989,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4196 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u60 60),Z5188,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6162,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7221,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z811,(R Z4522 u109 109),Z811,Z811⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5392 u109 109),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7509,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R Z7597 u95 95),(R u1 Z12 1)⟩,⟨Z908,Z4620,Z908,Z908⟩,⟨Z1787,(R Z5429 u91 91),Z1787,Z1787⟩,⟨Z2613,Z6510,Z2613,Z2613⟩⟩,⟨⟨Z175,Z3742,(R (R Z7841 u64 64) u128 128),Z175⟩,⟨Z1088,(R Z4783 u78 78),Z1088,Z1088⟩,⟨Z2001,(R Z5728 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2752 117),Z6769,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3988 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z4900 u78 78),Z1235,Z1235⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5947,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u57 Z2926 57),Z7065,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,Z4290,Z657,Z657⟩,⟨Z1473,(R Z5277 u109 109),Z1473,Z1473⟩,⟨Z2404,Z6242,Z2404,Z2404⟩,⟨(R (R Z3261 u95 95) u128 128),Z7307,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,(R (R Z7672 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z956,Z4654,Z956,Z956⟩,⟨(R u4 Z1822 4),(R Z5488 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,(R (R Z6566 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨Z228,Z3784,Z228,Z228⟩,⟨Z1123,(R (R Z4806 u78 78) u91 91),Z1123,Z1123⟩,⟨Z2022,(R Z5790 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2788 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4036 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1311,(R (R Z5094 u91 91) u109 109),Z1311,Z1311⟩,⟨Z2219,Z6022,Z2219,Z2219⟩,⟨(R u57 Z2953 57),Z7110,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4342 u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1517,Z5303,Z1517,Z1517⟩,⟨(R u79 Z2446 79),Z6306,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3359,(R (R Z7387 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,(R (R Z7731 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),(R Z5551 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2701 124),Z6646,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u79 Z316 79),Z3835,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1161,(R (R Z4851 u78 78) u109 109),Z1161,Z1161⟩,⟨(R Z2056 u38 38),Z5813,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2836 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4158 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1340 u122 122),Z5164,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2242,(R (R Z6100 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u124 Z3087 124),(R (R Z7171 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z758,Z4396,Z758,Z758⟩,⟨Z1564,(R Z5365 u109 109),Z1564,Z1564⟩,⟨Z2487,Z6378,Z2487,Z2487⟩,⟨Z3418,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3692,(R Z7773 u95 95),(R u68 Z159 68)⟩,⟨(R u53 Z1038 53),(R Z4762 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5573,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2735 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1207 u32 32),(R (R Z4878 u78 78) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R Z5837 u109 109),Z2083,Z2083⟩,⟨Z2895,(R Z7006 u95 95),Z2895,Z2895⟩⟩,⟨⟨Z599,Z4228,Z599,Z599⟩,⟨(R u96 Z1432 96),Z5201,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u124 Z2285 124),Z6174,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3158,Z7238,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z843 65),Z4532,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5397,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6446 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,(R Z7522 u95 95),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R (R Z7617 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z915,(R Z4628 u109 109),Z915,Z915⟩,⟨Z1796,(R Z5462 u91 91),Z1796,Z1796⟩,⟨Z2634,(R (R Z6530 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z192 1),Z3750,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1098,(R Z4790 u78 78),Z1098,Z1098⟩,⟨Z2005,Z5733,Z2005,Z2005⟩,⟨(R u53 Z2757 53),(R Z6784 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4005 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5065 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u121 Z2935 121),(R Z7073 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4298,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1495 u95 95),(R Z5285 u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2412,Z6256,Z2412,Z2412⟩,⟨Z3321,Z7326,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R (R Z7686 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z968 u91 91),Z4666,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1831 4),(R Z5493 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,(R Z6582 u95 95),Z2670,Z2670⟩⟩,⟨⟨(R Z254 u38 38),Z3792,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1127,(R (R Z4811 u78 78) u91 91),Z1127,Z1127⟩,⟨Z2027,(R Z5795 u109 109),Z2027,Z2027⟩,⟨(R u53 Z2808 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4044 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1316,Z5108,Z1316,Z1316⟩,⟨Z2223,Z6034,Z2223,Z2223⟩,⟨(R u57 Z3011 57),(R Z7119 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4352 u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R Z1521 u32 32),Z5309,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u46 Z2455 46),Z6330,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3376,Z7398,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,(R Z7739 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),Z4718,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R u124 Z2706 124),Z6662,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z330,Z3854,Z330,Z330⟩,⟨Z1174,(R Z4855 u78 78),Z1174,Z1174⟩,⟨(R u102 Z2060 102),(R Z5819 u109 109),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2846 117),Z6926,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4172,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1351,(R Z5170 u109 109),Z1351,Z1351⟩,⟨(R (R Z2268 u42 42) u60 60),Z6114,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R Z7187 u64 64) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4404,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5371,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R Z2502 u110 110),(R (R Z6398 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3425,Z7480,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3719,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),(R Z4767 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5582,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2739 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1213 96),(R Z4883 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2100 57),Z5842,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2907 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z619,Z4236,Z619,Z619⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5215 u91 91),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u46 Z2304 46),Z6190,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),Z7254,(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z859,Z4548,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5402,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2577,Z6466,Z2577,Z2577⟩,⟨Z3491,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R (R Z7631 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z928,(R Z4641 u109 109),Z928,Z928⟩,⟨Z1805,(R Z5479 u91 91),Z1805,Z1805⟩,⟨Z2646,Z6548,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z207 65),Z3757,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1110,(R Z4794 u78 78),Z1110,Z1110⟩,⟨Z2010,Z5741,Z2010,Z2010⟩,⟨(R u117 Z2780 117),(R Z6797 u95 95),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z440,(R Z4024 u78 78),Z440,Z440⟩,⟨(R u121 Z1280 121),Z5079,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨(R u121 Z2939 121),Z7082,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u46 Z665 46),Z4312,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1499 u95 95),(R Z5291 u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2423 u15 15),Z6274,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3335,Z7340,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,Z7694,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4674,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5501 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2689,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R Z275 u78 78),Z3806,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,(R (R Z4818 u78 78) u109 109),Z1135,Z1135⟩,⟨Z2036,Z5800,Z2036,Z2036⟩,⟨(R u53 Z2818 53),(R (R Z6882 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z532 79),Z4124,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1325,Z5114,Z1325,Z1325⟩,⟨Z2233,Z6054,Z2233,Z2233⟩,⟨(R u57 Z3015 57),Z7134,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4363 u91 91),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1531,(R Z5325 u91 91),Z1531,Z1531⟩,⟨Z2461,(R (R Z6348 u64 64) u128 128),Z2461,Z2461⟩,⟨Z3384,(R (R Z7422 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3651,(R (R Z7753 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u68 Z1013 68),(R Z4751 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5562 u109 109),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2715,Z6678,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z340 4),Z3873,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1179 u95 95),(R Z4869 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u102 Z2067 102),(R Z5824 u109 109),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2859,Z6968,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z581 68),Z4188,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1367,Z5176,Z1367,Z1367⟩,⟨(R u124 Z2274 124),Z6142,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3105,(R (R Z7201 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4418,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1649 96),Z5388,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6410,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3441,Z7491,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,Z7797,(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R Z4773 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,Z5718,Z1982,Z1982⟩,⟨(R u117 Z2743 117),Z6736,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3967,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R Z4888 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5848,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2911 u128 128),Z7040,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z623 u15 15),Z4250,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1453,(R Z5227 u109 109),Z1453,Z1453⟩,⟨(R u46 Z2358 46),Z6210,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3231,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3231,Z3231⟩⟩,⟨⟨Z887,(R Z4592 u109 109),Z887,Z887⟩,⟨(R Z1736 u42 42),Z5411,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,Z6486,Z2585,Z2585⟩,⟨Z3500,Z7575,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,(R (R Z7587 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z899,Z4614,Z899,Z899⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5423 u91 91) u109 109),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2609,Z6494,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z172 68),Z3738,(R (R Z7822 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1070,(R Z4779 u78 78),Z1070,Z1070⟩,⟨Z1990,(R Z5725 u109 109),Z1990,Z1990⟩,⟨(R u117 Z2749 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3985 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1226 96),(R Z4896 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2171 106),Z5865,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2920 57),Z7053,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z654,Z4272,Z654,Z654⟩,⟨Z1470,Z5261,Z1470,Z1470⟩,⟨Z2401,(R (R Z6232 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3237,Z7297,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7657 u95 95),(R u65 Z26 65)⟩,⟨Z944,(R Z4648 u109 109),Z944,Z944⟩,⟨Z1816,(R (R Z5484 u91 91) u109 109),Z1816,Z1816⟩,⟨Z2660,Z6560,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z218 65),Z3776,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,(R (R Z4802 u78 78) u91 91),Z1118,Z1118⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6808,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4032 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1302,Z5086,Z1302,Z1302⟩,⟨Z2212,Z6006,Z2212,Z2212⟩,⟨(R u121 Z2944 121),(R Z7098 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4336 u91 91),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1508,Z5297,Z1508,Z1508⟩,⟨(R u79 Z2436 79),Z6294,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3353,Z7359,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,(R (R Z7711 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4690,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z5535,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6630,Z2698,Z2698⟩⟩,⟨⟨(R Z306 u15 15),Z3829,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1155,(R Z4824 u78 78),Z1155,Z1155⟩,⟨(R Z2052 u38 38),Z5809,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2833 117),Z6904,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4134,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1337 u122 122),Z5158,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2239,Z6090,Z2239,Z2239⟩,⟨(R u121 Z3037 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4386,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u96 Z1541 96),Z5336,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2472,Z6362,Z2472,Z2472⟩,⟨Z3413,Z7450,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3686,Z7766,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R Z4759 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1954 102),Z5570,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u53 Z2728 53),(R (R Z6706 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3879,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1195,(R Z4875 u78 78),Z1195,Z1195⟩,⟨Z2073,(R Z5831 u109 109),Z2073,Z2073⟩,⟨Z2882,(R Z6992 u95 95),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z590 68),Z4198,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5189,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 Z2281 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4524 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5393 u109 109),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6430,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,(R (R Z7511 u64 64) u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3539,(R Z7599 u95 95),(R u1 Z13 1)⟩,⟨Z911,(R Z4622 u109 109),Z911,Z911⟩,⟨Z1788,(R Z5430 u91 91),Z1788,Z1788⟩,⟨Z2623,Z6514,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z176 1),Z3743,(R (R Z7847 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1090,(R (R Z4784 u78 78) u91 91),Z1090,Z1090⟩,⟨Z2002,(R Z5730 u109 109),Z2002,Z2002⟩,⟨Z2753,Z6776,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3992 u78 78) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z4903 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5954,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2927 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z658,Z4292,Z658,Z658⟩,⟨Z1478,Z5278,Z1478,Z1478⟩,⟨Z2406,Z6246,Z2406,Z2406⟩,⟨(R Z3263 u95 95),(R (R Z7319 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7675,(R u65 Z31 65)⟩,⟨(R Z964 u91 91),Z4656,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5489 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R (R Z6568 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z249,Z3786,Z249,Z249⟩,⟨Z1124,(R (R Z4807 u78 78) u91 91),Z1124,Z1124⟩,⟨Z2024,(R Z5791 u109 109),Z2024,Z2024⟩,⟨(R u117 (R u102 Z2789 102) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4041 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1313,(R Z5100 u91 91),Z1313,Z1313⟩,⟨Z2220,(R (R Z6026 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2955 57),Z7112,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4344 u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1518,Z5305,Z1518,Z1518⟩,⟨(R u79 Z2447 79),Z6310,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3372,(R (R Z7391 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3639,(R Z7734 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),Z4706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),Z5552,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2703 124),(R (R Z6650 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u79 Z321 79),Z3837,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1162,(R Z4852 u78 78),Z1162,Z1162⟩,⟨(R u102 Z2057 102),Z5816,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2843 117),Z6919,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4164,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,(R Z5165 u109 109),Z1346,Z1346⟩,⟨Z2247,Z6102,Z2247,Z2247⟩,⟨(R u124 Z3088 124),(R (R Z7172 u64 64) u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4398,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1566,Z5366,Z1566,Z1566⟩,⟨Z2489,Z6382,Z2489,Z2489⟩,⟨Z3420,Z7474,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3694,(R Z7779 u95 95),(R u68 Z160 68)⟩,⟨(R u53 Z1039 53),(R Z4763 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5575,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2736 53),Z6721,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1208 u32 32),(R (R Z4879 u78 78) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2095 57),Z5838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2901,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z605,Z4230,Z605,Z605⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5203,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u124 Z2287 124),Z6178,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3180 u64 64),Z7242,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4534,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),Z5398,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6448 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3486,Z7528,Z3486,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,Z7620,(R u1 Z17 1)⟩,⟨Z916,(R Z4630 u109 109),Z916,Z916⟩,⟨Z1799,(R (R Z5473 u91 91) u109 109),Z1799,Z1799⟩,⟨Z2635,(R (R Z6532 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z193 1),Z3753,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1101,(R (R Z4791 u78 78) u109 109),Z1101,Z1101⟩,⟨Z2007,Z5734,Z2007,Z2007⟩,⟨(R u53 Z2758 53),Z6790,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4008 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5066,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2190,Z5970,Z2190,Z2190⟩,⟨(R u121 Z2936 121),Z7079,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u46 Z662 46),Z4306,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R Z1496 u95 95),(R Z5286 u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2413,(R Z6258 u95 95),Z2413,Z2413⟩,⟨Z3323,(R (R Z7331 u64 64) u128 128),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R Z7687 u64 64) u128 128),Z35⟩,⟨(R Z969 u91 91),Z4668,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5494 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R Z6590 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u102 Z258 102),Z3794,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1128,(R (R Z4812 u78 78) u91 91),Z1128,Z1128⟩,⟨Z2028,Z5796,Z2028,Z2028⟩,⟨(R u53 Z2809 53),(R Z6853 u95 95),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,(R Z4046 u78 78),Z517,Z517⟩,⟨Z1317,Z5109,Z1317,Z1317⟩,⟨Z2224,Z6038,Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z7122,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4354 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u96 Z1527 96),Z5312,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2456 46),Z6338,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3378,(R (R Z7410 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),Z4729,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),(R Z5559 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2707 124),Z6666,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨(R Z1176 u95 95),(R Z4857 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2062,(R Z5821 u109 109),Z2062,Z2062⟩,⟨(R u117 Z2847 117),Z6929,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4174,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,(R Z5171 u109 109),Z1358,Z1358⟩,⟨(R u106 Z2269 106),Z6118,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),Z7189,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4406,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),(R Z5382 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z6400 u64 64) u128 128),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3427,(R (R Z7482 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3721,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z4768 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5583,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2740 117),Z6732,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3930,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1216 96),(R Z4884 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2102 57),Z5843,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2908,(R (R Z7030 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z620 u15 15),Z4238,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5217 u91 91),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2321,Z6194,Z2321,Z2321⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7256 u64 64) u128 128),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z864,Z4550,Z864,Z864⟩,⟨Z1706,Z5406,Z1706,Z1706⟩,⟨Z2580,Z6470,Z2580,Z2580⟩,⟨Z3493,Z7554,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7640,(R u65 Z22 65)⟩,⟨Z935,(R Z4642 u109 109),Z935,Z935⟩,⟨Z1808,(R Z5480 u91 91),Z1808,Z1808⟩,⟨Z2648,Z6550,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z208 65),Z3758,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1113,(R Z4795 u78 78),Z1113,Z1113⟩,⟨Z2011,Z5743,Z2011,Z2011⟩,⟨(R u117 Z2781 117),Z6798,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z452,(R Z4026 u78 78),Z452,Z452⟩,⟨(R Z1282 u91 91),(R Z5080 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2200,Z5986,Z2200,Z2200⟩,⟨(R u121 Z2940 121),(R Z7086 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,(R Z4314 u91 91),Z666,Z666⟩,⟨Z1500,Z5292,Z1500,Z1500⟩,⟨Z2432,Z6282,Z2432,Z2432⟩,⟨Z3337,(R (R Z7342 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3603,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4676,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),(R Z5504 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2693,Z2693⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1137,(R Z4819 u78 78),Z1137,Z1137⟩,⟨Z2038,Z5801,Z2038,Z2038⟩,⟨(R u53 Z2819 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),Z4126,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1326,(R Z5140 u109 109),Z1326,Z1326⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7135,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4364 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1533,(R Z5326 u91 91),Z1533,Z1533⟩,⟨Z2463,Z6350,Z2463,Z2463⟩,⟨Z3385,(R (R Z7433 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3680,Z7756,(R u4 Z152 4)⟩,⟨(R u68 Z1015 68),(R Z4752 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5564 u109 109),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2721 53),Z6682,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3874,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1180 u95 95),(R Z4870 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u102 Z2068 102),(R Z5826 u109 109),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2871,(R (R Z6970 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z583 68),Z4190,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨(R u124 Z2276 124),Z6146,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7202,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4420,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5389,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2507,(R Z6414 u95 95),Z2507,Z2507⟩,⟨Z3443,(R Z7492 u95 95),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3732,Z7801,(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R Z4775 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z5719,Z1984,Z1984⟩,⟨(R u117 Z2744 117),Z6738,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3978 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,(R Z4890 u78 78),Z1221,Z1221⟩,⟨(R u121 Z2123 121),Z5849,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7042,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4252,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1455,Z5228,Z1455,Z1455⟩,⟨(R u46 Z2364 46),Z6214,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3232 u64 64),(R (R Z7282 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z888,Z4594,Z888,Z888⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5413,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2599,(R (R Z6489 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3501,(R (R Z7577 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36917 ok36917)
