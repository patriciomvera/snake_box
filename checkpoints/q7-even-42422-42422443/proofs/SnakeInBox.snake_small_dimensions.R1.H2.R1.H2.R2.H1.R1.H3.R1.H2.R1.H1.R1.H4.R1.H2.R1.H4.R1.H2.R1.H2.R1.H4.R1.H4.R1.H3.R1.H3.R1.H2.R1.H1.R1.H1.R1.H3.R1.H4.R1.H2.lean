import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s26725 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 7969822183543728963604) (lf 7047028805) (lf 7047028805)) (lf 7315497005)) (node (node (lf 1253509) (lf 12483354682) (lf 1253509) (lf 1253509)) (node (lf 130303739076749) (lf 846758100450377748) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 140747823382554) (lf 1728595) (lf 1728595)) (lf 8389599349)) (node (node (lf 936845489248256140) (lf 1080983766396960858) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12685090995) (lf 7674512144379207122956) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061472918) (lf 1153022670817132582) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304291885296)) (node (node (lf 1270064576834265098) (lf 981884780365332534) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723570860077) (lf 1153024868229808142) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906709701) (lf 1153049062854688862) (lf 15906709701) (lf 15906709701)) (lf 3277113))) (node (node (node (lf 1138823) (lf 3473779) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 116556286296142) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 7969930269934786052116) (lf 6107553867) (lf 6107553867)) (lf 8523735143)) (node (node (lf 9597722763) (lf 14630821978) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 137999715893284) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972369477) (lf 855780690384781344) (lf 48933972369477) (lf 48933972369477)) (lf 17114783927)) (node (node (lf 7748434236364146507923) (lf 11543363628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 7231916387398939181068) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 1153029268558086192) (lf 52233044189211) (lf 52233044189211)) (lf 3293453)) (node (node (lf 10335977612) (lf 126456320278586) (lf 10335977612) (lf 10335977612)) (node (lf 140200551866543) (lf 8560289127390813863950) (lf 140200551866543) (lf 140200551866543)) (lf 128108608413863) (lf 3293509))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 963886876543598676) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947084) (lf 972859988789952534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992432)) (node (node (lf 13758472331) (lf 16912539772) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 855787289937690684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118761551708308) (lf 140750239547424) (lf 118761551708308) (lf 118761551708308)) (lf 2089211)) (node (node (lf 84023517546404981246148614) (lf 112161863598126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 6051198666989325418510) (lf 135802505322647) (lf 135802505322647)) (node (lf 68725718605909) (lf 140749837140024) (lf 68725718605909) (lf 68725718605909)) (lf 3277079)) (node (node (lf 122058542629014) (lf 9372080998813587701818) (lf 122058542629014) (lf 122058542629014)) (node (lf 1613893) (lf 738671705165398036) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 3342673))) (node (node (node (lf 598023) (lf 1135001673158066220) (lf 598023) (lf 598023)) (node (lf 12550758539) (lf 1135024762164019286) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644899552838074382) (lf 8560117995003019984918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 974965)) (node (node (lf 1140973581) (lf 139646903238734) (lf 1140973581) (lf 1140973581)) (node (lf 8855234388183685070992) (lf 138003205554264) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881991) (lf 122052099670048) (lf 122610110881991) (lf 122610110881991)) (lf 14093884496544365527102)) (node (node (lf 3825410069) (lf 9298194936729743179822) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 828740400520101902) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 936857580318883910) (lf 17114587351) (lf 17114587351)) (lf 3309861)) (node (node (lf 1351717) (lf 16912449614) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 6494001592850987663380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958125) (lf 3490139)))) (node (node (node (node (lf 155655) (lf 3441003) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 1153024868632461332) (lf 13490512069) (lf 13490512069)) (lf 16175177901)) (node (node (lf 1384593) (lf 102262634921991) (lf 1384593) (lf 1384593)) (node (lf 8707655931444491223180) (lf 846759199962005526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586579) (lf 1153024869035114522) (lf 6107586579) (lf 6107586579)) (lf 8523817079)) (node (node (lf 1812127763) (lf 1144040758115811430) (lf 1812127763) (lf 1812127763)) (node (lf 12013838485) (lf 1153002877862707212) (lf 12013838485) (lf 12013838485)) (node (lf 66526426865737) (lf 7674737338654227218470) (lf 66526426865737) (lf 66526426865737)) (lf 3416479)) (node (node (lf 1794203) (lf 9371900852629469298742) (lf 1794203) (lf 1794203)) (node (lf 1548461) (lf 891790797719519246) (lf 1548461) (lf 1548461)) (lf 15839592612) (lf 3391803))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 117655797940302) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 8560262109091584475156) (lf 14698504387) (lf 14698504387)) (lf 8523735087)) (node (node (lf 10403045515) (lf 15436128358) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221927) (lf 137999850111014) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132995510293) (lf 96763197653024) (lf 51132995510293) (lf 51132995510293)) (lf 1144050110474928310)) (node (node (lf 1243039678052057092) (lf 131952938975276) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 93696104730989123407855654) (lf 8191147079233580695564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 8191291214212866113584) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260687)) (node (node (lf 10403111055) (lf 139650460008506) (lf 10403111055) (lf 10403111055)) (node (lf 17114325175) (lf 6051207677487115059220) (lf 17114325175) (lf 17114325175)) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 9298140914424935563348) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 140747554947094) (lf 130306155323533) (lf 130306155323533)) (lf 132507191877809)) (node (node (lf 7527046280383705464964) (lf 17046757502) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688749) (lf 972880880249536572) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 936857579513495584) (lf 1761367) (lf 1761367)) (lf 14020088513050675347548)) (node (node (lf 118209782161559) (lf 119858445107246) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 666610816350584846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567320846287667276) (lf 1153035866433257532) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3195163)) (node (node (lf 158331889188880) (lf 119860458373196) (lf 158331889188880) (lf 158331889188880)) (node (lf 117111747289283) (lf 936830091722489876) (lf 117111747289283) (lf 117111747289283)) (lf 1080992019110232232) (lf 3424599))) (node (node (node (lf 204817) (lf 11678048302) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1144034160576233562) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434513) (lf 7674737329858134196246) (lf 62127843434513) (lf 62127843434513)) (lf 974947)) (node (node (lf 2214731789) (lf 116557293224020) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 140754334580840) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 140752387293216) (lf 135804250415255) (lf 135804250415255)) (lf 141304358887647)) (node (node (lf 5973155865) (lf 112162400469046) (lf 5973155865) (lf 5973155865)) (node (lf 33539064487963) (lf 999877188910317582) (lf 33539064487963) (lf 33539064487963)) (node (lf 17114587351) (lf 8191327255104513048646) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 1315075283132653572) (lf 126458065109076) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 963880284776317062) (lf 1153012774004375572) (lf 963880284776317062) (lf 963880284776317062)) (lf 1958091) (lf 3162463)))) (node (node (node (node (lf 286731) (lf 3375473) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 16107110512) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 7674728321559367811092) (lf 14027399365) (lf 14027399365)) (lf 16980484301)) (node (node (lf 1646761) (lf 1105998) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 138002668584992) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 936838887815544864) (lf 14295916691) (lf 14295916691)) (lf 8523800679)) (node (node (lf 10134659219) (lf 139646433427463) (lf 10134659219) (lf 10134659219)) (node (lf 12684927125) (lf 828739301008474124) (lf 12684927125) (lf 12684927125)) (node (lf 12691900403601361141784) (lf 1153035864956862502) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3211529)) (node (node (lf 12550627475) (lf 9298122883533751631926) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 936826793993306126) (lf 34638576148527) (lf 34638576148527)) (lf 1892455) (lf 3522875))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 119854821228622) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 1153043560330412052) (lf 51132458688525) (lf 51132458688525)) (lf 16175194287)) (node (node (lf 13624369291) (lf 16107233392) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 96763667775536) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 936849882931986464) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 13872496543863466164312)) (node (node (lf 14295408787) (lf 9298077842039919706156) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 1153025967607234572) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825607806998102042) (lf 140749300269104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 14966546575) (lf 7896161328929044070458) (lf 14966546575) (lf 14966546575)) (node (lf 4765294659) (lf 7674521155976508391444) (lf 4765294659) (lf 4765294659)) (lf 66528037642343) (lf 3375437))) (node (node (node (lf 581639) (lf 116557292929029) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 1135023662652391508) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 8191102048734865047574) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132506789224625)) (node (node (lf 9961593089371192508422) (lf 1080976069681348684) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11215841098488869093392) (lf 140750105632828) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 140750776483872) (lf 48934106488855) (lf 48934106488855)) (lf 114852565098911132447113276)) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 6124994650483552600078) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 1153049060572987452) (lf 69825364451407) (lf 69825364451407)) (lf 3244321)) (node (node (lf 158331889188880) (lf 138552156323916) (lf 158331889188880) (lf 158331889188880)) (node (lf 14295834821) (lf 1044916484389994516) (lf 14295834821) (lf 14295834821)) (lf 892971) (lf 3227993))) (node (node (node (lf 598041) (lf 12214902838) (lf 598041) (lf 598041)) (node (lf 59927477723149) (lf 1144052852273938552) (lf 59927477723149) (lf 59927477723149)) (node (lf 12396716465226540187664) (lf 1153035863883120662) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 811059)) (node (node (lf 5436088337) (lf 981902375437156438) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 7674485122781442850828) (lf 1532083) (lf 1532083)) (node (lf 135804653068487) (lf 1153025969217847332) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099734106302)) (node (node (lf 12416393365) (lf 119858981978166) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 7305658328797149446158) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248755921) (lf 8191327260602071187536) (lf 17248755921) (lf 17248755921)) (lf 3522861)) (node (node (lf 11611218085) (lf 139652204838996) (lf 11611218085) (lf 11611218085)) (node (lf 1035945575395639430) (lf 7305703368091958116372) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1663147) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 17046683768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638077641) (lf 7969885233938512265236) (lf 15638077641) (lf 15638077641)) (lf 7584211047)) (node (node (lf 1812045835) (lf 14228185172) (lf 1812045835) (lf 1812045835)) (node (lf 25841409253391) (lf 17180680224) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569923) (lf 792724797103849504) (lf 14698569923) (lf 14698569923)) (lf 7986798647)) (node (node (lf 10403111059) (lf 9297942734051098345516) (lf 10403111059) (lf 10403111059)) (node (lf 103366039732372) (lf 999876089398689804) (lf 103366039732372) (lf 103366039732372)) (node (lf 14564368585) (lf 1153024870511509552) (lf 14564368585) (lf 14564368585)) (lf 3326217)) (node (node (lf 12684845205) (lf 12482887738) (lf 12684845205) (lf 12684845205)) (node (lf 1432179320012849198) (lf 8191327224318187470862) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 108203214782563297027211302) (lf 3178821))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 138546787582030) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 792716001010778134) (lf 59928820162573) (lf 59928820162573)) (lf 1974385)) (node (node (lf 81000834017446539126980612) (lf 1106040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 140749300523056) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311307530389) (lf 140749836845088) (lf 119311307530389) (lf 119311307530389)) (lf 1040507)) (node (node (lf 1745045) (lf 9298194935630231552044) (lf 1745045) (lf 1745045)) (node (lf 135802102669479) (lf 1153035863212032012) (lf 135802102669479) (lf 135802102669479)) (node (lf 1126021967331803290) (lf 1153024871048380472) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326229)) (node (node (lf 14966841495) (lf 9298122885732774887482) (lf 14966841495) (lf 14966841495)) (node (lf 13624729795) (lf 6493947549655459119124) (lf 13624729795) (lf 13624729795)) (lf 66528037642281) (lf 3490127))) (node (node (node (lf 1630343) (lf 11543085063) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 981902374564741206) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784527) (lf 8560081966206000955414) (lf 52232238784527) (lf 52232238784527)) (lf 8892402629997261095088)) (node (node (lf 11745239183) (lf 116557158711374) (lf 11745239183) (lf 11745239183)) (node (lf 132503030833321) (lf 140754334302278) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511405016791359471638) (lf 1044949469739221024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2089087)) (node (node (lf 2214797335) (lf 1144009971320078382) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289750265880) (lf 1153003977508569102) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1576329145188270158) (lf 8560181070686570725444) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3178789)) (node (node (lf 11208532131) (lf 14630469710) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 7674584206371291693076) (lf 56630151028807) (lf 56630151028807)) (lf 811083) (lf 3359067))) (node (node (node (lf 1253511) (lf 100063611633671) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 1130507969604599822) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432081) (lf 8560289131788860375062) (lf 14027432081) (lf 14027432081)) (lf 2056403)) (node (node (lf 14026940559) (lf 117656670634070) (lf 14026940559) (lf 14026940559)) (node (lf 12282388643) (lf 6051198665889813790732) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 1153018272770555942) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304359002353)) (node (node (lf 50031738707987) (lf 138550679928886) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 7674638246268285353998) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17181638864) (lf 1153043564356943952) (lf 17181638864) (lf 17181638864)) (lf 3424567)) (node (node (lf 1368103) (lf 14362280022) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 8191147083631627206676) (lf 5973286983) (lf 5973286983)) (lf 7584194637) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3342697) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 14630715482) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 828743701471100948) (lf 5973352521) (lf 5973352521)) (lf 1974509)) (node (node (lf 1384581) (lf 918836587491065914) (lf 1384581) (lf 1384581)) (node (lf 130304812884109) (lf 1130517865612050452) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 7674638252865355120666) (lf 5839167571) (lf 5839167571)) (lf 8121131093)) (node (node (lf 1204243) (lf 119855693889626) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 7969660049559096819724) (lf 12416606373) (lf 12416606373)) (node (lf 9076798001593970114710) (lf 7010609516003201613862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 1269907) (lf 1135007169977630774) (lf 1269907) (lf 1269907)) (node (lf 1548475) (lf 1153029266276384782) (lf 1548475) (lf 1548475)) (lf 15906709669) (lf 3309881))) (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1135023662652096590) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 8191291198819703324692) (lf 13758980291) (lf 13758980291)) (lf 7449927759)) (node (node (lf 10403029131) (lf 14630469639) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 140754334023716) (lf 97318524510351) (lf 97318524510351)) (node (lf 51133264076869) (lf 891809487940616224) (lf 51133264076869) (lf 51133264076869)) (lf 16577781975)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 7305703363693911605260) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398278171) (lf 7674737344151785357360) (lf 51133398278171) (lf 51133398278171)) (lf 3162383)) (node (node (lf 12617728148) (lf 131953878499386) (lf 12617728148) (lf 12617728148)) (node (lf 17114325179) (lf 1153043559927758862) (lf 17114325179) (lf 17114325179)) (lf 135805189808295) (lf 3342661))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 9298122900026426048596) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 82469546360854) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488510795824)) (node (node (lf 11611021453) (lf 17046683653) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959783715618958) (lf 882808887701962812) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 972894631594852500) (lf 936856480001851424) (lf 972894631594852500) (lf 972894631594852500)) (lf 2056411)) (node (node (lf 10256777044238889312262) (lf 11677581358) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 6493920524759159963662) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605901) (lf 1153025970828460092) (lf 68725718605901) (lf 68725718605901)) (lf 3293463)) (node (node (lf 122058542629006) (lf 13690847308) (lf 122058542629006) (lf 122058542629006)) (node (lf 97926090784102505085681668) (lf 792714901499150356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789404841) (lf 3375445))) (node (node (node (lf 139269) (lf 1144008872412823596) (lf 139269) (lf 139269)) (node (lf 6862972516324592599178) (lf 1144031961552978006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 7010609507207108591638) (lf 1712209) (lf 1712209)) (lf 958563)) (node (node (lf 2214731791) (lf 963886877416013908) (lf 2214731791) (lf 2214731791)) (node (lf 1080961229026328720) (lf 17180680284) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653084887) (lf 127550328897568) (lf 135804653084887) (lf 135804653084887)) (lf 115457101795695841518534718)) (node (node (lf 5972893717) (lf 1135002771931463726) (lf 5972893717) (lf 5972893717)) (node (lf 101717040758936) (lf 891790796242812942) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827031) (lf 8191291226307494019142) (lf 1827031) (lf 1827031)) (lf 3162407)) (node (node (lf 10773096719422698307588) (lf 17046683726) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821732469624815622) (lf 7305658332095684329492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056429) (lf 3539291)))) (node (node (node (node (lf 286727) (lf 3457387) (lf 286727) (lf 286727)) (node (lf 127005875314855) (lf 15436021862) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 7674701299961603538964) (lf 14027399367) (lf 14027399367)) (lf 2072813)) (node (node (lf 1646737) (lf 13691297868) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486540) (lf 846761398985261082) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430150867) (lf 1153035864151556122) (lf 14430150867) (lf 14430150867)) (lf 8121147495)) (node (node (lf 3422740499) (lf 1144046255673950320) (lf 3422740499) (lf 3422740499)) (node (lf 12685090981) (lf 675616912067182604) (lf 12685090981) (lf 12685090981)) (node (lf 66526426865689) (lf 8191246172719034187814) (lf 66526426865689) (lf 66526426865689)) (lf 3514795)) (node (node (lf 12550627475) (lf 8043744286519220420662) (lf 12550627475) (lf 12550627475)) (node (lf 2072765) (lf 8191246159524894654478) (lf 2072765) (lf 2072765)) (lf 129757942939812) (lf 3440955))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 1135024762163740750) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 1153040261795479572) (lf 14698504331) (lf 14698504331)) (lf 7449731119)) (node (node (lf 11476787339) (lf 15435874311) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155279) (lf 140754334040102) (lf 105015240155279) (lf 105015240155279)) (node (lf 102762974726248130400632900) (lf 999895880608120864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440295513)) (node (node (lf 1243039678253408260) (lf 11543707692) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93696104730989123407855638) (lf 1153018271025725452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 8560226095687728234544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 12819062935) (lf 954865381221711930) (lf 12819062935) (lf 12819062935)) (node (lf 17114325167) (lf 6493929535256949604372) (lf 17114325167) (lf 17114325167)) (lf 1108013067185733798) (lf 3260743))) (node (node (node (lf 122887) (lf 3506559) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 9371927890719907987540) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697860) (lf 8560027923010472411158) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507057660081)) (node (node (lf 1171471) (lf 112159112151116) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 103360737542204) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587207) (lf 972886377069330464) (lf 48934106587207) (lf 48934106587207)) (lf 14020088513050675347516)) (node (node (lf 12282159251) (lf 126455514972206) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 8559955861018387841038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1153040264479834172) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 158331889188880) (lf 126457528238156) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758931139) (lf 972858889278324756) (lf 13758931139) (lf 13758931139)) (lf 909421) (lf 3473751))) (node (node (node (lf 335889) (lf 963865986829303854) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 9372081016405773746266) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 8191246163922941165590) (lf 62127843418185) (lf 62127843418185)) (lf 974931)) (node (node (lf 3288473613) (lf 1135023663390621780) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 5460875833932270125068) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631495) (lf 140753058463776) (lf 122609976631495) (lf 122609976631495)) (lf 141304358887615)) (node (node (lf 10268893333) (lf 12214452278) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115739) (lf 1044913185855111182) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967054545) (lf 999907975236386886) (lf 14967054545) (lf 14967054545)) (lf 3309863)) (node (node (lf 11342749859) (lf 131955623329876) (lf 11342749859) (lf 11342749859)) (node (lf 1035937878814244998) (lf 6789194534027151147028) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1958059) (lf 3211615)))) (node (node (node (node (lf 548875) (lf 3408241) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 138554572243056) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 8560172037099036901396) (lf 14564270277) (lf 14564270277)) (lf 16980484269)) (node (node (lf 7379454317793767374980) (lf 14227767301) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 6644531232) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698602707) (lf 999889283538255904) (lf 14698602707) (lf 14698602707)) (lf 8523800663)) (node (node (lf 10403094675) (lf 1144052852743716988) (lf 10403094675) (lf 10403094675)) (node (lf 103366442500260) (lf 891789696731185164) (lf 103366442500260) (lf 103366442500260)) (node (lf 14564384981) (lf 140748629180454) (lf 14564384981) (lf 14564384981)) (lf 3227913)) (node (node (lf 14698111123) (lf 9298194941127789690934) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 8191291195521168441358) (lf 69823216705591) (lf 69823216705591)) (lf 57731273252903) (lf 3309887))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 1135026961187029070) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1153049057888632852) (lf 51132727140421) (lf 51132727140421)) (lf 17114718439)) (node (node (lf 1155085) (lf 983045) (lf 1155085) (lf 1155085)) (node (lf 105015105904783) (lf 138000521199664) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762974726246480931749908) (lf 972878680487821344) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13872496543863466164280)) (node (node (lf 1253525) (lf 1135001672419491884) (lf 1253525) (lf 1253525)) (node (lf 105015777091735) (lf 7674728317161321299980) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245066907) (lf 1153043562209460272) (lf 122610245066907) (lf 122610245066907)) (lf 3227925)) (node (node (lf 14966841499) (lf 9298113878533520130106) (lf 14966841499) (lf 14966841499)) (node (lf 13356277955) (lf 7969669061156398088212) (lf 13356277955) (lf 13356277955)) (lf 62129454243913) (lf 3457357))) (node (node (node (lf 1171591) (lf 131950455947269) (lf 1171591) (lf 1171591)) (node (lf 11611234467) (lf 1144030862041350228) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027648652) (lf 6789194535126662774806) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 141303419117745)) (node (node (lf 81605370723237347941498886) (lf 112159112495180) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 132503030849709) (lf 140750105829436) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 972891874627551264) (lf 52232641372183) (lf 52232641372183)) (lf 140754468946156)) (node (node (lf 7896026202252887867526) (lf 139649654702126) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136297) (lf 7305586271203111387150) (lf 66524279136297) (lf 66524279136297)) (node (lf 69825364418639) (lf 1153030369009254462) (lf 69825364418639) (lf 69825364418639)) (lf 3277089)) (node (node (lf 158331889188880) (lf 139651667968076) (lf 158331889188880) (lf 158331889188880)) (node (lf 14295867589) (lf 140747420729364) (lf 14295867589) (lf 14295867589)) (lf 909411) (lf 3277145))) (node (node (node (lf 598057) (lf 12214919222) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 138001326563388) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396716465226405969936) (lf 1153040261929697302) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 111830139851395718072385586)) (node (node (lf 5436219409) (lf 1035945570965700694) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1152999579327774732) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1153035864822644772) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099733975230)) (node (node (lf 14563877013) (lf 126456051843126) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 7674593210272011567118) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14899937488) (lf 999913472794525776) (lf 14899937488) (lf 14899937488)) (lf 3457327)) (node (node (lf 11611218085) (lf 119861129461846) (lf 11611218085) (lf 11611218085)) (node (lf 1646665) (lf 7674638249566820237332) (lf 1646665) (lf 1646665)) (lf 1126030764565676202) (lf 3359079)))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447494) (lf 139654889193596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638143177) (lf 8191246162823429537812) (lf 15638143177) (lf 15638143177)) (lf 8523751535)) (node (node (lf 2885787659) (lf 14362001413) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 17181925408) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 936839987327189024) (lf 14698569875) (lf 14698569875)) (lf 7986667575)) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 103366442385556) (lf 1044912086343483404) (lf 103366442385556) (lf 103366442385556)) (node (lf 14564368537) (lf 1153025970023153712) (lf 14564368537) (lf 14564368537)) (lf 3195149)) (node (node (lf 12684845197) (lf 116560715481146) (lf 12684845197) (lf 12684845197)) (node (lf 105015911309487) (lf 1153040261392826382) (lf 105015911309487) (lf 105015911309487)) (lf 131407277777095) (lf 3195205))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 139646433427534) (lf 15637749927) (lf 15637749927)) (node (lf 51132458639373) (lf 828744798566613014) (lf 51132458639373) (lf 51132458639373)) (lf 62129722695729)) (node (node (lf 9887797121270329483268) (lf 16912449541) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7010555477762724118670) (lf 140754334122032) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 117112149942421) (lf 140750105313312) (lf 117112149942421) (lf 117112149942421)) (lf 1007707)) (node (node (lf 1237015) (lf 1135001672419835948) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 140746884349964) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126020317460381850) (lf 7674701319752812838968) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391)) (node (node (lf 14966841487) (lf 981886981401952314) (lf 14966841487) (lf 14966841487)) (node (lf 14161600707) (lf 7674539170375017906196) (lf 14161600707) (lf 14161600707)) (lf 13282196222757367775272) (lf 3178833))) (node (node (node (lf 139271) (lf 11543830572) (lf 139271) (lf 139271)) (node (lf 12550791339) (lf 9298140915524447191126) (lf 12550791339) (lf 12550791339)) (node (lf 52232104501263) (lf 1153018271696814102) (lf 52232104501263) (lf 52232104501263)) (lf 9445818464107209818288)) (node (node (lf 11745222795) (lf 117656670355534) (lf 11745222795) (lf 11745222795)) (node (lf 132503030833297) (lf 114355853819984) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038389123694614) (lf 140751447654432) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14093884496544902529118)) (node (node (lf 3825410071) (lf 9371900848231422787630) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289750265880) (lf 1153006176531857422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14967070935) (lf 1153035866970128452) (lf 14967070935) (lf 14967070935)) (lf 3195173)) (node (node (lf 11476983971) (lf 15435874382) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 8191093040436098662420) (lf 56630151012419) (lf 56630151012419)) (lf 811051) (lf 3391835))) (node (node (node (lf 1384583) (lf 12482723845) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 137998239498254) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948553) (lf 792718200034033690) (lf 16174948553) (lf 16174948553)) (lf 2056371)) (node (node (lf 11879456909) (lf 1135024762768031830) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 6493920523659648335884) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 6936804525309719674918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249067261)) (node (node (lf 50031738707979) (lf 139650191573046) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 1153018271159943182) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 140751984623704) (lf 843875) (lf 843875)) (lf 3522871)) (node (node (lf 56628540153895) (lf 138552827412566) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 8560081965106489327636) (lf 7047028807) (lf 7047028807)) (lf 7584194605) (lf 3211625))))) (node (node (node (node (node (lf 548869) (lf 3359083) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 138553095848026) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 8560117993903508357140) (lf 7047094345) (lf 7047094345)) (lf 16980517101)) (node (node (lf 1646725) (lf 102263507501114) (lf 1646725) (lf 1646725)) (node (lf 6936768500368374268044) (lf 1130531059751780372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1153018271965249562) (lf 6107603027) (lf 6107603027)) (lf 8389566549)) (node (node (lf 1543675923) (lf 1144034161046044762) (lf 1543675923) (lf 1543675923)) (node (lf 12416606357) (lf 8191020978444014092300) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 1153024869840420902) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 1269899) (lf 7896161326730020814902) (lf 1269899) (lf 1269899)) (node (lf 12685107373) (lf 7674737325460087685134) (lf 12685107373) (lf 12685107373)) (lf 15637979301) (lf 3326265))) (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 1144030862041055310) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 8560226080294565445652) (lf 14698520779) (lf 14698520779)) (lf 7449927727)) (node (node (lf 11476770955) (lf 14630838362) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155303) (lf 846767996055027750) (lf 105015240155303) (lf 105015240155303)) (node (lf 51133264076821) (lf 936845484885409824) (lf 51133264076821) (lf 51133264076821)) (lf 16577781943)) (node (node (lf 1243006692703223812) (lf 117659287601196) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772698647) (lf 7674638245168773726220) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398212635) (lf 1153030368069730352) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 12617728140) (lf 12483231802) (lf 12617728140) (lf 12617728140)) (node (lf 12819292335) (lf 1153049057485979662) (lf 12819292335) (lf 12819292335)) (lf 1108016365787996358) (lf 3162439))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 9371909876321398472788) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 999881586956828694) (lf 114912724082829) (lf 114912724082829)) (lf 13577312604388730732592)) (node (node (lf 13758505101) (lf 17046741118) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 891816086956720188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112082825364) (lf 1044942872669356064) (lf 117112082825364) (lf 117112082825364)) (lf 2056379)) (node (node (lf 12282175639) (lf 116559910174766) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 6789068429939049660430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556749) (lf 1153029269363392572) (lf 68725718556749) (lf 68725718556749)) (lf 3326231)) (node (node (lf 122058542596238) (lf 116561923440716) (lf 122058542596238) (lf 122058542596238)) (node (lf 11953832472922519257092) (lf 828743699054985236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 16175145161) (lf 3424597))) (node (node (node (lf 335877) (lf 819750798753185838) (lf 335877) (lf 335877)) (node (lf 1417261) (lf 9372081014206750490710) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 1153024868766679062) (lf 62127843434573) (lf 62127843434573)) (lf 958547)) (node (node (lf 3288473615) (lf 981901275925528660) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026295952) (lf 17181925468) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110881943) (lf 17180622880) (lf 122610110881943) (lf 122610110881943)) (lf 141304358953183)) (node (node (lf 3825475609) (lf 102266795671606) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 936826793187606542) (lf 1531963) (lf 1531963)) (node (lf 2089183) (lf 8560226107782356140102) (lf 2089183) (lf 2089183)) (lf 3211559)) (node (node (lf 1315073083908046852) (lf 117661971955796) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217821735768159698950) (lf 7674593213570546450452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1941707) (lf 3195229)))) (node (node (node (node (lf 548871) (lf 3506539) (lf 548871) (lf 548871)) (node (lf 100617059360931) (lf 138553901154406) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270279) (lf 8560145015501272629268) (lf 14564270279) (lf 14564270279)) (lf 1941709)) (node (node (lf 1384601) (lf 13691314252) (lf 1384601) (lf 1384601)) (node (lf 8707709974640019669132) (lf 84669039869978) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 1153049058291286042) (lf 14698586323) (lf 14698586323)) (lf 8121147479)) (node (node (lf 5570224147) (lf 138547391594616) (lf 5570224147) (lf 5570224147)) (node (lf 12685090965) (lf 6493929530858903093260) (lf 12685090965) (lf 12685090965)) (node (lf 12691760790363645214744) (lf 1153030367398641702) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3383707)) (node (node (lf 14698111115) (lf 8486466144289054965814) (lf 14698111115) (lf 14698111115)) (node (lf 16980091053) (lf 8560181040999756775438) (lf 16980091053) (lf 16980091053)) (lf 15570862244) (lf 3473723))) (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1035947767908483150) (lf 7046766629) (lf 7046766629)) (node (lf 981896882577490058) (lf 1044916484390486036) (lf 981896882577490058) (lf 981896882577490058)) (lf 16175194343)) (node (node (lf 13624270987) (lf 15436144742) (lf 13624270987) (lf 13624270987)) (node (lf 131404458762415) (lf 846773493613166640) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762089264516544363790356) (lf 1044931877552914464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306077753)) (node (node (lf 1220755) (lf 138550008840236) (lf 1220755) (lf 1220755)) (node (lf 93696104730988573316399126) (lf 7969822179145682452492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 1153035865627951152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326223)) (node (node (lf 14966546583) (lf 981886979388588090) (lf 14966546583) (lf 14966546583)) (node (lf 1144019321196298414) (lf 6789077440436839301140) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1108016365720617126) (lf 3293511))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 9298194957620464107604) (lf 3959791659) (lf 3959791659)) (node (lf 936861435992506508) (lf 6936723451720333836310) (lf 936861435992506508) (lf 936861435992506508)) (lf 141303419314385)) (node (node (lf 43433863553039) (lf 963882479369502796) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672361) (lf 999902478013808700) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 999907975236206624) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050675216444)) (node (node (lf 14429642899) (lf 131953073193006) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1153002877996924942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 140750105575484) (lf 52232909938767) (lf 52232909938767)) (lf 3178785)) (node (node (lf 19327623192) (lf 131955086458956) (lf 19327623192) (lf 19327623192)) (node (lf 14295802051) (lf 81370034733076) (lf 14295802051) (lf 14295802051)) (lf 893027) (lf 3490135))) (node (node (node (lf 598033) (lf 981880385338818606) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 1135033558257041510) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418129) (lf 8191291199919214952470) (lf 62127843418129) (lf 62127843418129)) (lf 974899)) (node (node (lf 5435957261) (lf 1144030862511161428) (lf 5435957261) (lf 5435957261)) (node (lf 3691405347) (lf 639588115048153100) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631447) (lf 1153018272636338212) (lf 122609976631447) (lf 122609976631447)) (lf 141304358756543)) (node (node (lf 12416393367) (lf 116560447045686) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 140747018076174) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248805081) (lf 8560289158177139441734) (lf 17248805081) (lf 17248805081)) (lf 3326247)) (node (node (lf 11611185315) (lf 14228062292) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 7010555462912068419604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056395) (lf 3244383)))) (node (node (node (node (lf 286739) (lf 3441009) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 139654083887216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012101) (lf 1153029266679037972) (lf 15638012101) (lf 15638012101)) (lf 15906480301)) (node (node (lf 1138699) (lf 14228168788) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 16845078560) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134467) (lf 1044925280483049504) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 12013707411) (lf 1144052852877934716) (lf 12013707411) (lf 12013707411)) (node (lf 103366442500244) (lf 936825693675978764) (lf 103366442500244) (lf 103366442500244)) (node (lf 14564384969) (lf 8560118009296671146032) (lf 14564384969) (lf 14564384969)) (lf 3260681)) (node (node (lf 14698111115) (lf 9372080996614564446262) (lf 14698111115) (lf 14698111115)) (node (lf 69823216705583) (lf 8560226076996030562318) (lf 69823216705583) (lf 69823216705583)) (lf 108203214782563847118798918) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 1135033558256894030) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 738672804677025814) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 9887652990688889487364) (lf 1089656) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015105872015) (lf 999895880944042032) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400518164) (lf 101161244229664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 13872496543863466033208)) (node (node (lf 14295441557) (lf 9298122878036193493036) (lf 14295441557) (lf 14295441557)) (node (lf 135802505339063) (lf 8560172032700990390284) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331868874) (lf 1153049059767681072) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3277077)) (node (node (lf 12819030159) (lf 9371900854828492554298) (lf 12819030159) (lf 12819030159)) (node (lf 13624713411) (lf 8559964871516177481748) (lf 13624713411) (lf 13624713411)) (lf 66527500755017) (lf 3440975))) (node (node (node (lf 1237127) (lf 11543085061) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 9372081013107238862932) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 7231916392896497319958) (lf 52232238784583) (lf 52232238784583)) (lf 9445818464107210014928)) (node (node (lf 9961593105863934074886) (lf 1135019265209892940) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 132503030849705) (lf 140754334220348) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215151174) (lf 114355383959584) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606910140)) (node (node (lf 1253401) (lf 1035923578652573742) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 7674521152677973508110) (lf 66524279136281) (lf 66524279136281)) (node (lf 1576312102422495310) (lf 1153035866567475262) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3293473)) (node (node (lf 1335331) (lf 14227767374) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 6125057704176870785044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909387) (lf 3293529))) (node (node (node (lf 79791760605869320014184452) (lf 954863185486839862) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 846753702403866636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432137) (lf 999881586957320214) (lf 14027432137) (lf 14027432137)) (lf 2023635)) (node (node (lf 9731956877) (lf 1080981567239487574) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 5534689831825006821388) (lf 1466515) (lf 1466515)) (node (lf 135804653068439) (lf 6789194543922755797030) (lf 135804653068439) (lf 135804653068439)) (lf 9445881521099197104318)) (node (node (lf 14564139161) (lf 131953610063926) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 8191102044336818536462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181688024) (lf 140751447752784) (lf 17181688024) (lf 17181688024)) (lf 3211569)) (node (node (lf 1384613) (lf 126458199326806) (lf 1384613) (lf 1384613)) (node (lf 4899528773) (lf 7969786154746709934100) (lf 4899528773) (lf 4899528773)) (lf 1941613) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 954875279242330188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 8560181044298291658772) (lf 5302231115) (lf 5302231115)) (lf 7584211023)) (node (node (lf 5033271307) (lf 14362386518) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 846766896543399972) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8043744303020015894674) (lf 1044926379994693664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114783975)) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 140746883858444) (lf 1499191) (lf 1499191)) (node (lf 977398781112287384) (lf 7674728336952530599984) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244301)) (node (node (lf 12684796045) (lf 117660227125306) (lf 12684796045) (lf 12684796045)) (node (lf 12819325111) (lf 999877188910809102) (lf 12819325111) (lf 12819325111)) (lf 131407277777063) (lf 3227973))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 1144052852273938510) (lf 11879653541) (lf 11879653541)) (node (lf 59929625468941) (lf 891795194289324054) (lf 59929625468941) (lf 59929625468941)) (lf 62129454063665)) (node (node (lf 9731940491) (lf 16912523388) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959783715651750) (lf 846777891659677752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 936853181466918944) (lf 119311307415701) (lf 119311307415701)) (lf 1007675)) (node (node (lf 10256632912558071889926) (lf 100067235512366) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 100617327796375) (lf 1153043559793541132) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 1153025970560024632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543)) (node (node (lf 104463940632718) (lf 9298140900131284402234) (lf 104463940632718) (lf 104463940632718)) (node (lf 14161633475) (lf 8559982885914686996500) (lf 14161633475) (lf 14161633475)) (lf 16175145191) (lf 3211601))) (node (node (node (lf 204807) (lf 963864887317676076) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 9371981935014948159574) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 6936804516513626652694) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445818464106941382832)) (node (node (lf 783705509597364358) (lf 119855693643854) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 797232803100295312) (lf 138002668683344) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 1044953867785797664) (lf 122610110882003) (lf 122610110882003)) (lf 14093884496544902529086)) (node (node (lf 5972893719) (lf 9298122879135705120814) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058262794264) (lf 738668406630514702) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114587355) (lf 140750642446404) (lf 17114587355) (lf 17114587355)) (lf 3227941)) (node (node (lf 12013854883) (lf 16107044942) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 8560027921910960783380) (lf 56630687948871) (lf 56630687948871)) (lf 614443) (lf 3440987))) (node (node (node (lf 1646727) (lf 12483338298) (lf 1646727) (lf 1646727)) (node (lf 130304007577765) (lf 140754333843470) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948497) (lf 936833390257373210) (lf 16174948497) (lf 16174948497)) (lf 1728691)) (node (node (lf 14026940557) (lf 1135024762902249558) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 6789068428839538032652) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 7674674288259443916838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249067249)) (node (node (lf 1270064574753816586) (lf 918834387595395126) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227823600260169882) (lf 7674674275065304383502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811075) (lf 140752387293276) (lf 811075) (lf 811075)) (lf 3211577)) (node (node (lf 30239724199971) (lf 139652339056726) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416069) (lf 1153018271562596372) (lf 5436416069) (lf 5436416069)) (lf 8389501005) (lf 3228009))))) (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 88859811120685952352403462) (lf 139652607492186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159881) (lf 1153022669609173012) (lf 7047159881) (lf 7047159881)) (lf 16175177933)) (node (node (lf 1253521) (lf 1080966174076698682) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486564) (lf 140754333892628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 1153022670011826202) (lf 6107619411) (lf 6107619411)) (lf 2023543)) (node (node (lf 1812111379) (lf 126451891093511) (lf 1812111379) (lf 1812111379)) (node (lf 12685041829) (lf 8559955859918876213260) (lf 12685041829) (lf 12685041829)) (node (lf 66526426882133) (lf 7674701309857208188966) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 1532059) (lf 9298113876334496874550) (lf 1532059) (lf 1532059)) (node (lf 16980091067) (lf 7969885230639977381902) (lf 16980091067) (lf 16980091067)) (lf 15839592644) (lf 3359035))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 1080981565829988430) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1153035863748902932) (lf 13758980235) (lf 13758980235)) (lf 8523735119)) (node (node (lf 13624254603) (lf 15435874309) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 1130507971215212582) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 972874282441244704) (lf 48933972254741) (lf 48933972254741)) (lf 16577650871)) (node (node (lf 10182981044251920580612) (lf 119858310889516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 792710506405560332) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 936845485690978352) (lf 52232909905947) (lf 52232909905947)) (lf 3244303)) (node (node (lf 12617678988) (lf 138550948364346) (lf 12617678988) (lf 12617678988)) (node (lf 140200551833775) (lf 675621310113693716) (lf 140200551833775) (lf 140200551833775)) (lf 1108016365787996326) (lf 3211591))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 981901275053113428) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 1044917583901622294) (lf 114912724033677) (lf 114912724033677)) (lf 141303419363561)) (node (node (lf 13758734477) (lf 17046683655) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 936852083230507068) (lf 1450033) (lf 1450033)) (node (lf 118761551593620) (lf 140750642249760) (lf 118761551593620) (lf 118761551593620)) (lf 2072701)) (node (node (lf 14429659287) (lf 117659421818926) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925158) (lf 7674512145478718750734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567303803656110156) (lf 1153030368875036732) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3162395)) (node (node (lf 999903581216882830) (lf 117661435084876) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 11953868501719538221060) (lf 891794094777696276) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16175145129) (lf 3408215))) (node (node (node (lf 598021) (lf 11678031918) (lf 598021) (lf 598021)) (node (lf 26941055131661) (lf 9298194960918998990938) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 7674701301061115166742) (lf 62127843434569) (lf 62127843434569)) (lf 958515)) (node (node (lf 5435957263) (lf 1035944471588290644) (lf 5435957263) (lf 5435957263)) (node (lf 1080961228892078224) (lf 140754334498910) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 1044957166320730144) (lf 119311441649815) (lf 119311441649815)) (lf 141304358953151)) (node (node (lf 5972959257) (lf 7896044233139708969014) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 972855590743441422) (lf 34638710399003) (lf 34638710399003)) (node (lf 17114587355) (lf 1153035867104346182) (lf 17114587355) (lf 17114587355)) (lf 3227943)) (node (node (lf 1315075282931302404) (lf 119860995244116) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 127008023044291) (lf 8560036929110215540756) (lf 127008023044291) (lf 127008023044291)) (lf 1941675) (lf 3342685)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 139653412798566) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1153025968144105492) (lf 15638012103) (lf 15638012103)) (lf 1941677)) (node (node (lf 1646745) (lf 1089614) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488437388) (lf 103360737280032) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 891802890870751264) (lf 14295916739) (lf 14295916739)) (lf 8121147447)) (node (node (lf 5570256915) (lf 138547525812344) (lf 5570256915) (lf 5570256915)) (node (lf 12416491669) (lf 792710503452639244) (lf 12416491669) (lf 12416491669)) (node (lf 12691900403601495359512) (lf 8191291208715307974694) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3178761)) (node (node (lf 14698373275) (lf 963870383869182006) (lf 14698373275) (lf 14698373275)) (node (lf 1564735) (lf 1153030365788028942) (lf 1564735) (lf 1564735)) (lf 15839297700) (lf 3506491))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 1080983764853276750) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8560289130689348747284) (lf 1679437) (lf 1679437)) (lf 17114734831)) (node (node (lf 11476885643) (lf 16107217008) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221903) (lf 1130507971886301232) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632852) (lf 140749299908640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66527500640313)) (node (node (lf 14295408787) (lf 139649520484396) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 1153024868095590412) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584816600607743361050) (lf 1153040263674527792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178773)) (node (node (lf 12819062927) (lf 1135009369000886330) (lf 12819062927) (lf 12819062927)) (node (lf 1597507) (lf 7305586274501646270484) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3342663))) (node (node (node (lf 319495) (lf 100064484048903) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 9371981933915436531796) (lf 3959808043) (lf 3959808043)) (node (lf 1062963875027697804) (lf 7674593214670058078230) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141303419314353)) (node (node (lf 9961448974183116652550) (lf 981896877879017548) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695672337) (lf 1044938474623098940) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 1044943972181000224) (lf 52232775720983) (lf 52232775720983)) (lf 14020088513050138345532)) (node (node (lf 118209782145171) (lf 11677925422) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 675618011578810382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 1153043563014766652) (lf 69825364451415) (lf 69825364451415)) (lf 3211553)) (node (node (lf 19327623184) (lf 13691191372) (lf 19327623184) (lf 19327623184)) (node (lf 117111747322053) (lf 999880487445200916) (lf 117111747322053) (lf 117111747322053)) (lf 893003) (lf 3178841))) (node (node (node (lf 335897) (lf 1144009971924451374) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 9372081023002843512934) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396576851988690042896) (lf 8560226081394077073430) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 811091)) (node (node (lf 3288604689) (lf 1144030862645379156) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 6493893502061884063756) (lf 1499315) (lf 1499315)) (node (lf 118211661586583) (lf 1153024869706203172) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106334)) (node (node (lf 14563877015) (lf 117659958689846) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 1153011674090078222) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248805073) (lf 1153043563685855302) (lf 17248805073) (lf 17248805073)) (lf 3457325)) (node (node (lf 1351843) (lf 138552693194836) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789254) (lf 7231916391796985692180) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2056363) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 16912449656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 7674737328758622568468) (lf 14564335817) (lf 14564335817)) (lf 1957999)) (node (node (lf 1006739467) (lf 14227767303) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 122052435230752) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134419) (lf 140748494503968) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (node (lf 101167016476820) (lf 972854491231813644) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564384921) (lf 1153022671488221232) (lf 14564384921) (lf 14564384921)) (lf 3293449)) (node (node (lf 10403094669) (lf 112162668904506) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672815) (lf 1153035863346249742) (lf 69823216672815) (lf 69823216672815)) (lf 108203214782563847118798886) (lf 3547567))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 1144046255204073550) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 747680004065984534) (lf 51132727140365) (lf 51132727140365)) (lf 17114718383)) (node (node (lf 9887797105876965343236) (lf 983047) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 140749300326448) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 1044936275599491104) (lf 119311307530437) (lf 119311307530437)) (lf 1024123)) (node (node (lf 14295441557) (lf 981879284820557868) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 1153029266142167052) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967331868826) (lf 7010609525898806263864) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293461)) (node (node (lf 14966513807) (lf 8043744288718243676218) (lf 14966513807) (lf 14966513807)) (node (lf 14161584323) (lf 1153003977911222292) (lf 14161584323) (lf 14161584323)) (lf 66528037642313) (lf 3457359))) (node (node (node (lf 1368199) (lf 11543814188) (lf 1368199) (lf 1368199)) (node (lf 11611234443) (lf 8855419057754612645974) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 7674638250666331865110) (lf 44535523106831) (lf 44535523106831)) (lf 9445818464107210014896)) (node (node (lf 96216999387275) (lf 1144026464464650316) (lf 96216999387275) (lf 96216999387275)) (node (lf 132503030849681) (lf 138001997594694) (lf 132503030849681) (lf 132503030849681)) (node (lf 103367511432038939215151126) (lf 999913472794427424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139105000063164)) (node (node (lf 1677910037) (lf 1135002771931119662) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423445192728) (lf 8191029986742780477454) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1576329145188302926) (lf 999903577189875774) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3326241)) (node (node (lf 2617548835) (lf 14362001486) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (lf 909355) (lf 3342681))) (node (node (node (lf 1187975) (lf 1080963975053443126) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 846754801915494414) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 140747555438614) (lf 16174948557) (lf 16174948557)) (lf 2023603)) (node (node (lf 11879456911) (lf 117655797940229) (lf 11879456911) (lf 11879456911)) (node (lf 12550856883) (lf 666609712812425228) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 8560081975002093977638) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 1269787) (lf 12214796342) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 1153012773601722382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17181688016) (lf 8560289163674697580624) (lf 17181688016) (lf 17181688016)) (lf 3260721)) (node (node (lf 1417381) (lf 131955757547606) (lf 1417381) (lf 1417381)) (node (lf 5436416071) (lf 792714904452071444) (lf 5436416071) (lf 5436416071)) (lf 8389533805) (lf 3457383)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 981901273039798350) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 1153030366190682132) (lf 6107537483) (lf 6107537483)) (lf 7584210991)) (node (node (lf 1812062219) (lf 14362402902) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 1130507971080994852) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 140748628738080) (lf 1744981) (lf 1744981)) (lf 17114783959)) (node (node (lf 14161240211) (lf 112161729380396) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 1153011673955860492) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 882802290162434096) (lf 1794139) (lf 1794139)) (lf 3260685)) (node (node (lf 103364428988556) (lf 119859250413626) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819325103) (lf 140747018567694) (lf 12819325103) (lf 12819325103)) (lf 135805324288167) (lf 3260741))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 8043744303011894837332) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 936831191234117654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510992464)) (node (node (lf 11610988683) (lf 16912449543) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 101161714286648) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118761551708356) (lf 1044939574134423584) (lf 118761551708356) (lf 118761551708356)) (lf 2072827)) (node (node (lf 10256777027746147745798) (lf 102266258800686) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015642742935) (lf 666610812324053006) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398294605) (lf 1153035866164822072) (lf 51133398294605) (lf 51133398294605)) (lf 3227927)) (node (node (lf 122056126677134) (lf 1135009369001230394) (lf 122056126677134) (lf 122056126677134)) (node (lf 945866985711370435) (lf 1153006176934510612) (lf 945866985711370435) (lf 945866985711370435)) (lf 15638257865) (lf 3244369))) (node (node (node (lf 335879) (lf 981879285827190828) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 9372026971011221946454) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644900102929465358) (lf 7674674279463350894614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9445818463007429755056)) (node (node (lf 1187857) (lf 138547525812302) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328744) (lf 118753900331096) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441748119) (lf 140751984590880) (lf 119311441748119) (lf 119311441748119)) (lf 14093884496544902398014)) (node (node (lf 2214797333) (lf 981880384332185646) (lf 2214797333) (lf 2214797333)) (node (lf 12416639145) (lf 792711602964267022) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 7969930297422576746566) (lf 1827035) (lf 1827035)) (lf 3260709)) (node (node (lf 801734203301724323) (lf 983118) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 98530627489893313900199942) (lf 1153011674492731412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133264657432618) (lf 3473755))) (node (node (node (lf 1187973) (lf 12482723847) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 1130493676355878932) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080978823225868432) (lf 1044919782924877850) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 137455463973042)) (node (node (lf 14027202705) (lf 1144031962022789206) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 7305577262904345001996) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 8560118003799113007142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249050865)) (node (node (lf 1270064576834265106) (lf 954863182198456374) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1548349) (lf 1153022669206519822) (lf 1548349) (lf 1548349)) (node (lf 811043) (lf 140753058463836) (lf 811043) (lf 811043)) (lf 3227961)) (node (node (lf 56628540203047) (lf 126458467762266) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 7674674278363839266836) (lf 5973286981) (lf 5973286981)) (lf 8389500973) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p26725 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54a064c04101910f5602383d486eb1b141ba43778d8a0dda1bcc6c506f10dee362837a937b1adc4de4a6b8d6e29aa6c5c6c31b152c7e3048e8c84d309b41348b1e8e071c0c00c4eb181de03cc65840ad815a17ca757c075024a1cc43884ead94262544164892c9d570fb41dd867e9d53098412f867f1d4f125424b80349d4b00c4014842c9d470ef4216802909393a860d381a30146032274fc6210b2d3a761dc83ea853f0a8414f8346937b1aec35e89bc94d71aec35c8a6a9d37016427d4dab8ac636aa74cc40d08260efa74bca0d07ba27ea386c6b70e193a562bd86250d3207fc2cb48418d6e2102365c6b70d951dbe40c876e9d2710846c746cd8d6e1b326f2c62d0cad14ae243854f0a5521063658de510811ede40c87b68f0f153c36d470d8e1a1e1a748c6bd049e0e441b64e8f80860114178838306313a36020804505a609441444e8b8bd6196a73cc0751cf202ea378c62f0de13a2631685a69d0f15a47174e85891a13123fac7f510561ed2741c16f06953a0631085948f831f04238471390461c4c03a47c18f82072c3ca87569cc311c473080749cc701d473181e29cff05b404944e189c2139c0e247cf8f9e1cee417873a903b20dc40e86728e2b1c5403a4e7d839639a6734873e8e6320c43984e7b87fe144273cce590e2139de3a881d295532acc53d829515511c6e082813e8303060438d4e7588fa024a739ca1b072a2542738ce67143539be423877990561de240fc82b103e19ca3e8c8230fa139b63a68723905e1c8a735c1cb0fa239a641187509ccf269c1c989789ccb1fdc3c64df58d2e13546fa85949cb320c438d4a339466153c72c4a3394b6154c5194ae982a20d2a56ccae91556164c56c4e638eb61c4238ac715024e203c39a4de180ea37843e94e618e26208c3df4e5f82be072a3aec8230eb9397607c80929cb705d40494e598aa228aa72bc63105811b5e6c786850b9e1b2235fc6bf0dad395624983bb07d1392636185390a6e17a47244e5385fe0bf470746d38d7e1b4a719ce330de11f2641587c89ca3123429a47b98fe21ee2727c0ff01251e463cb87908fef20643fb4def8d7a0e4c6f7484190821e1c36ec6b90dba19b41b64e4d9b6220ca725c641058e0af2724c6750ded391e2f185e107523612722c09105cd16662bd85989c871a4431086da9c830f742ca4e3f879200d2708c4150125362e212848d0a7536263628d8906f6362c17e82ff1c2138f63a68747905e1d1a71dc7531c73378403a4d898d8a17c412f82611b1138de3a8877f90461dfa71ac7d50f071fbc3c14e338cee0dd2718c61b0db5202e40585de9c5f18bc37748358d3e1bba384c709106938b623286428e1b1c3441986ca9c57096c2f94e299c1e17ca713c3d308953896362825b074218dc1ba86770ded1f6642187d88dc31ae43704e238c4e1b82171c48f092200d216fc2e301120b7a280c6a702a20d3a27dc5010cea13ea710c6290d721a541cb86dc9c3f1ae434886210db938761d386f0900b201c36d47e18e1a20142ef470b8e161f8270dc51b012538662fe85431c2f154435c8e150d9220cc38687d91082368270ac5510842189c35c86610cca1b6c6d685289c2720dc3ed4e11885610a401a4e0f884e108c01a4dad9b5a1f6a706cdf9108d382e34985530db51ece40c87b29c131904409c835106e204a703cd8d1021380e20f86b91c053816242853f0a51380e42287090fb6210438688330a861b2433285289c03186c6ffc6b90db937f612d82c09bf737944204df990561fd26fbc24b05920a722ccc3dd0b3137d63fb88190f9537ce2ef87df1032202a6f8c0c7051937be175836c9bdb093c17583729bd7120c26a46db8d721b6a6f4c4630c7d1ec629484410fb2210c3d84de78fb2379642188328ee720643b94de380ae085431a8db69bc3203c38a4ddf85f619fc08e83489bbb0ecc1f542a980ae167415482169bb70cd41b14dd982be041c09281cd1baf1cc40c0c8310e9d05fe2498536822f0604007817e822b045c08a867e9bab0bc41ba4dd385de0d226c3c6a51b0d14ce205847e89c71374271867e823f047c25b8533093937466e88cdd080a334a6e8c407080633626e7c04302e2024a6e6c5a1081e13c26e5c0591b9533166e38cc507fa33626e5c3b907d137260ed82629b8f10142008cc29b8b088c1188c9c850301041408449019113c602b84f09b87015c11c80929b8308bc1ab44f1843200cc1f644eb89e213ac33f4dbf80b2103c0494dbd99d636ee31e8cda9b731b0434e867e8eb720c43ad4db7846a015c0ec82188f4b20bc3d2447588ea024a6dac5650ae91b5635f860b0da936ce20c8092832b065436888330e1a1e1c40d836d0bb619ca0cac5cd0ba219cc1b6881f10561e2a0c9c193032a00d26d8c8430f0d36be35c82eb0d2a0dcc6cc86dc9b5b1c2442241c782a2071a6d5c15109f936a617883189b4f1cfc41187269b4b1b0c212853a9b4704e40d14da18d72189c21086db0cd614a26cfc3cb006936760fb8d9b87a6163a6ccc8450f1320dc3c44d97882a17226cac6b90fb21f6c38687091066211436485cb0db5201e2ef8845106e201a6c9c6810bfa1b2a6c8c2eb06e1363e35d84850a8214a26c6c8431081362e29d867d06f5362629d8499093600d26c3c635042616b26c2c6a10ded360e043808d05cd) (q (ReplayFast.packedGroup 6 0x3e06197867e9eff0cf433f4f7d816a3cd40934f7b820e049a7bcc4f307d13dde39e8731024d3dd600780b69ee707947b8c2051edf1d8c3ac4f6d8ec21cda7b4c0971ed11c9672c87249e7b049479e813e9ed70bd401a4f6981a23da4392474b821205f409f873f0e953da672c80b68dbb1af47b388090f1a212436e4f678cd219c47b2cdff1ec736641b64e099c121b22708c0471c21005e71c80750e821ebc0a0801707bd29fe01d803d14fd398620180f11cc13d8605080c89ebf1f9c3594eef8a9e3bba7aec92b07022692524c487090629227adc5cb1bfd3d6638c88249eaf0bac0ca4f55821204f27a9c0e501c632927a8c09f01a13d3e07880e716bd3d360b883189e9712940934f498bfe1a1436548178d22387c70688169b4310246d04f478fce211a7a2c1d703c53d0e1eb84da9e8317fc367439b85ee0e6a79fc1251e7b1cc439e4f3b8c521b8a78dc25b1e353ce61168e389e6f1a043664f358e3e1cd21cdc39b04b60df2799c6890dbd20be1d0882e9e63084c1a74f2f8bfa1b3a796c84b107a1b8436f85cb0cc21b22795c5eb06f93ca62ee83729e4f1a1436648198d4218dc40c4f258d16207a791c2f9042d3c8670e89cc9e3f03a405d4f1d83ee0c6278dc3831ba93c661c183769e2f04e418a4f15884218ac2304f138d9237ec36f4f119d520dea787c60d0b0d3c362ec85289e1717fc3644f0983ee0c6a783c5fd1d713c160fb85889e0715ec34c881e86ef0bc41bb4dab8c5636aa780c5af0b4d3bfe38c88329dfb03c471dce3b039120be31b825b105d3bee09c84c09df304e40d34ef783ee202a762c2f106290e161c28ec49d9b120c7664ef58e621c3a779c1f70c1e163a6c4c18f1b113b962128ee4871b184c1c686be9de31c2c42586de9ddf1a243408d949ddb04e42634eeb890a3b7a774c4250a693b9e1db83d48ddf1a7431986ee9dcb1854063844e9b2b365429485cf0baa1b246fd86da9dbf1a142a086d71b2a14a44228ede9dc71e5c3df4ee19b1a14a476fc5d50db53b762d783d70b493b6e2d78ed98a0a1ac276bcdfb0d953b561d983e89c7f04e41798e3f09890dbe3658e4d06dd3b4e319869d081a106c2d24ed184760852767ce130a513b3628384d49d9720c43588ec98fe62092763c709104d3b1612a837a9d87091c2e44ec187060dea75fc4870a0e363c26a87c90fb93af60fb83129d77211470984dc9d73379c3684eb78466089441046d79c261c2436b4eb58e0a1c92759c1411d3f1cec3834e9d87a6122c28984be9c4f18347134e878c6e20d2740c5fd0d9139e630683d30b0d390630586d29c671a0470ec5fd0a86380c6f386c89c0b18443694e03890e150c6fbc41f0a5137d62428df1884214a26f6c55b092614d23dac7b51b5f1f2426a4dab849620226d0c3b307d9364628386b089bb107c26e4843807239e23d8c6bb0f61065635b8194906f15ec6fa46d78d6e1b5a418c6971c8120be3608e32905717dc70148298aa23682411c3931b5d20862bd8e9e90371a9c6d548198d82387238dc04d0e35205e2bd8e80901f1b04743452b8d7214aa406c61f1bed202e30a8df08fff0e446f644dd8d76381208fc4dd023d049601d81248b2b15ec2ca41e7807a079a0f2c03d03c9078e01e81e2878b00fc1e243c3807e0f0a1e3c03f078d02e601c80b8816b00e405a40b7807202da05dc039017505060268140827f013409f4143809a050a09ec04d0279033e02580ce81a7012c06940d18096034206ac04b01a9080e0278202840b013c1024201809e0802103c04f040d04ae01d812a83d300f40f44129807604a2093c03b024d1ff635e8d9087c301441f043e380a20f8a1efc05107bd0f9602883e48dbf1ae436f45978af6165a38cc8430e311fce42187f28033203c00c479f901e1e7a3b4c80f0ed11d7e407875e8e3f203c38f47f1901e1ffa3bbc80f0eed1ca640787288f57203c3d547a990461ff23cec8230f391d9e41187668e7f208c39f473390461cca3cbc8230f511dee3cb877a8ee31e5c3b847cd8fe21f32404c8191015200e40c88168fcf20ac41447c590561f123cac7950fcd1e8e3ca87a290031e5440147d78f2a1f5a3d7c7950f5d1fbe3f788008f271fbc3c9476b8fde1daa3b0c7ef0ec11c1641887048fcb20c43f2479b90621e6a3a4c8310e911c0e41787028fd320bc3f44763905e1d8a339c8210ce51c6640d86728bbf20342ef47179012177a03ac71900e91c4638b80748e1f1c4403a47078e1e01d200cc70700311c1638280188fb7211441b87db0a61388e35c8e2286db1af41b643738d7a0dca1b7c6bd06dd0dc635e83708d931adc36446d18d6e1b42367c6b70d9d364e35b8d928dc71ae4371452d8d7614b2298c6bb0a6114a635d85288a5f1aec2974e8d80b23a72378c6c10de1395602c8e549c5f1b0471748358d8220d2154c2370551378e11a8de29bbb01646ee4e0b8c4e382a0bfc6c302fd37563628dd49b9b08ec6e6428181fa0a0210ac0570429085e02b82168433015c10c421d80ae08721f6c05907d90fc602c83f087d701641f543e980b20fa21f7c05907dd1bce36086f28deb1b0437a46ef8d821bba37bc6c10ded36163608d848437015c10d45398d8614e229bc6c30a6d0df6362837c8a7b1b0c29e45358d8614d229dc6c30a7539463618e5081bb014c06e415380aa) (ReplayFast.packedGroup 6 0x424e2068092a123027c81c504782b2411a847c33706c542363d78074a1171d4c0e5508988021c4a842c0312109421e21783d4851f1e0c1ae4285850a179c147508589ce0fa2841cda7027916762ce82170c621722806d00d0a1942062d08218a0ff102c1f4507d82ea0d8a83dc17520f3106c28e5077881e0fa283ac3b308120f52839c437016d416e0af905aa0e30fdc1ef506f82b239f409f506d848e024a835c7830e85404e0ab8f77202541a622c8f68a0cf025c07080d0a0cb025c0708f90a0c70ff4829905ca0c31cc482e505f881a0fa282ec74f03a5416e082901ea0b310cc1e1505789a60f7a82ac39f1bc136fe1208dbea0a739643cd8f9ca0a31a84379504f891a14da7cec43b0786004c05b402380a23e7200ec01d0046024a00dc01b0042024a826c3030cfd412e1fb845508dd3f0e0b08dc11f8604aa824c43b016d411e0268e3aa08b1efc3de87331cb23dd40925043860a19fa820c051007e0fd471d503f82be3dea053c0a5014e17ca004c03b03a61d3c3a887310e2600240934e358a2238d41ae503d88b2034281dc29b019d40e622b80d0a06f022404880c9005a0f5238ac03b0e2940d61d483ab04290abe15182af0be540ce268813ea06303f422280a7019140be0838124817309ac05c5011844a4042816c4a51f6540ae388878306ad40a60ac81091cfa04f2807d00f024d409e11081d703c94096123823f0b1100163d58e39000a0f7a811c0ef1c75408605582a301b9407e0e58dd7024d40762048ed49b6703fc6d9501b807e0ffc71c5019813e033a80bc161024940560ab9013820a04f2808c32106ad3d3639a81269d0f0114020828c9cdf3d341b14e6383ae398a6f0c0a101b924463a0813e920f20243c683708f9f04fc3e7850c916f038471c48898302072a43cc159027d17762ee852e8b470b64123865689e706dc16244f185a6195a030c61b0d1237fa02dc04d00b62d6202fcde10a1901760b784e702a5016e0278b7700a22e3c09d8a7d00ba13cc27383f117360ba419e81dd05e2016c10c821d047608e47438ba516fe1abc43c88891222241c34a8393065a39bc70f405b80a22e3c02e84e700b62db202ec04f16ee01445c78a7d116e01740b6816f09e22dfc5cd85a10d5e2e9202ec05d00c2013c5bb8051171e29f42d18343067a19fc24783e880bb40440288b8f081e2e942068b9b0812023c030849f009e2ddc004805d00be2d3426181270916124439b81530f060c7419b8f9516fd404609c8060a01f1ce43eb850ca01b1e7c3e9406180a22e3c030900b82de139c735c40d0a39168e0a980310236168c1f6406180c22db21f8c4ef09ee19fa030cb9b009e2ddc0288b8f14fa0fc427784f70cfe0cf40ee805b043208ec11c8ba516fe1abc45b405b80a22e3c53e84f709de19fc2648b9b009e2ddc004805b00ba16845d280610d5e2dfc1828b4d0e5b07443a787310249018602d805d00c239ac28743f19736013c5bb8051171e016c02e805f07e216442d085a3174a1cb418e833716fe1abc1ad90098efe39da396ca7d00b60174030805f0e5a2dfc35781d10ea21ea42dd472d82da1cb21f8c04f16ee01445c78a7d1b420fc46db8dcd0b190fc61a1833d0cfe0eec1f844f1811e02341f684f107763dfe1a18f7ea00f08dc12285aa9da316b476885a4a00b163c12085868c9718341e5858e8c93192c32485f2a007109429c5001890e14c276fc4850aa23b7a7e7c6951bfd3c1e7e788249c07380c2a18f068cbf3b5c36d465d8cbe178432e4fff8c0e3ff623b8654906315ec4184ffb8d92379c6f84ec78d923b1c3584ff9805e08527fbc40b07dd3b2e30e857b0b623b2a7b5c83b100618fa3c3c6930f0d213612982571ed5156e3c8884d1bfd05fe2ad817e8eeb03ac16880b51cb21dd208ac2f5022a0c627fac0ff05b93fce6ff85d706d93fc635185a486eb0bdc1ba4fef8b7a18b432a4fed901219ca7f5c3dd1c16154c4248fe98f6e11727f3c6c10d423f96177867e9fc716bc16386409fc3076410a4d9d8c2a36727efc67706253f761e9860d0b1e0c442624fdb8622131a7ecc1f70c1e0a1a7ebcd8d1bfd3f5617a812d06293f4e2468efa9def095477b4fd18276374a7e7cd8d0db5381e70386da9f9b0f4c2624f058c1e3c123fcc6850d911dee74a81ff0ff21dec1964fcb8752054a7e4c29b04013f1e07181c88e5b054c08dc11d023619fa229c7af0e59113622985e508990bf617e825f06f53f161ab8fc38f061cda7e0c3f50762049c7cf83c29f7f164c1014fbd81e239da7ddc03901da1c1a7dcc59b07d53ede0748039009a041438a4fb58bce17c42274fb39cd614327d8c41b0b1e180c2e44faf881e16841f547458f5e1d127d6c6330ded3e267c487589f5704f47d4c01504013e9e24681890a6d39462128e509f4b19d42604fa38c6e0eac37a4fa18bc217a42274f9f8f461ce2704c5f71c113e761fd87129f371a8437d86f29f331a9431a82130b4d3e5e2f285f1050d0d3622284490be50d161a6867706893e5635783589f2712dc33f4f9182ae04140938f8701a1239646c855111c93e3e01380929f1b015402981c49f171fdc3394f898ec6080a7b0c0f51ec13e1e39987268e430414093407180e201b403981e30ec21cdc3908125001e02d27bec07100da004400a8f7c9f0b139c76a4f838676))) (q (q (ReplayFast.packedGroup 6 0x1a3c7ab5135890a44d28b6c41f088145ae0ff880ca2d3076410b45978c3216c434585969b130e0c6c44443807e00e4221516781a239b673681ca911302640748888a2cb3cfc09e472d820e057c39644b3807600fc25951638f7e1e741e251618b621a2c35947cd8d2e15ec210854d07ba1f342ef50f585f243d28afc25d04b200d28aec4652155456e1d28f30a2b3048c2575157818a04028aac68b0b29454e00c8740a2a306242af85368927124c33f514f8c461f82812c3891de63c140fb8f1d1d7a409420a82850186373a8a6c56302a207028a5c2fb006936463418d90a2931a942d5510f8d06443a8a2c68322891afe30e91488c23184435f4d918d1a36423c9c0f101d2349c2238b268e871e4c3a1514988ca18fa8a3c55f2007062480147e38fc644821dacef3076a095c12990751da10a763c6877310060a743208f0183f23c02724c1891c9145162bd868b220d450e2d78f04a1c70bcc87151418c661a742d3513f8a0e12ba3f1c6bd0fba1f8c40f87910bb60dca89ec41307a9448629f9120a2771c4c7de43b584ae0ed289cc55d21d944de05f81a4a24b0e240999124a26b108429750e384a6438a724c55d1c910ede1db9130876b183c77983b5226144ce12c820f03bd0e9e31b83a71b0944be2c7912f0b1144c67798f05225f10541ea512d873e3c6a895c08d010e0b72894c0fb0191449e0f6828ca24b031c0d34e2d8c3a38b2764c1ff1d91448e044808706c54486242841f0a5d0ed61da85f2a23f17a4225511d8c3e190288dc1ef062544660d380fb1d41367e30685871b3e162288bc1ef006944561da83d4a2270e7c6ea51118b12163420483b30c1a0f52887c68d0a0e1ad2886c05907ce00d2885c0910a391fce3f988109c8b360c722851c9e631a947984e4581163912534c4850a5d298e07f82e6877b0ef424e4a3b94d228ec2a68a6294bf153452f4ec98d1618642d885971d921aca884c44d089e011c70751078d76121440e510586c60c5a765c6831d95440e0c391028f9b1f3426d4d9f83de367a1cdc1870735440e17b839d06f9440612d839f06f93b3e3c384870a9e3b3c4224cf18c12196a598ccf104de2cc287fc2130d4a3e641a390fd8b5e0d4435950fb8c6a0af47f185a6a1f316bc3204dd584b6375287bc0c7034943d612c820d03bd43ce2eb8dfea1e3157c87650ef8c1211dc063880b089e07b470750eda1d2064c29b8539093610ac01a50eb8422077a874c499085214d2873c0450106010c0408363063539be7378312a1cb00d402c90d0a1c707b40ef50e1830e11e6178838488eb11e423a50df825a068a7cbc31b1f2e0a140cb853a920f1af44834e4b8c6a3e6410985af1c9543766c390771f311dc63b8883e9daf3b5c6ff4e7588f639d2004c15f001138d60b48e34a1b7104c28e4f118d8a3c42807c5f7201d00161fc80049f1f011c7c750b782be42da275c40909d5407e0af901e9cc3059c7304ebf8d1a3afa754c6c51d513aae02c8eaa8f63107c3d8455b8d2a156a12bc38904ad3e560b48f94a173101c85c506981d241a2837c10920dd35a63448d68a0a703a482950d982b2072a7dbc1591f6d3fae3138fea9f63091c7d8477b8d321dea7b3c5d31ecd376601d8dd8a1a318cc8684fcf8c363f3a7bec4071ef940be0b0902ea123039c84840b981d602e281cc0e7207140f6073903c8b3b08ec2ce503382ba40ca2d1c6090b45435e0af81269ed303847b44fbf844e3efa86ac22b03c53bde1c18ef68daf150436b50cb8d3a432a863c0fb218d43160b790c48d7f0e2c35f505581ea4152840c23b21013d161108f449f73103c7dc48318c4620c27f7c6031fdd3de62058f789ea7039c7a94f4f81e63d3a75bc6911d6d208634888208e37055c38d480f8d3e203a3ffc6bd0ffd047e1db811ea1a71bfc8534fe1846a3f8202dc04b00b5378607a8de09f5b1a747d64e8d88163a326f1c1d91bc537762048ddc8ab70e4c2ad8deea1a31a7476850ad85ea42b2807ced71f9d192e0b1900e84af07dc405864b04ae094c01a82f5025a0c62867d0750b4914b62a8852c9ecb36b437145d18b9617447b250cd8d4a16b2865c5691f59396e1218e5aa19318d42d450c7847a09ec17350c589d2054a861c40301e61c1a860c4170a3912ee25d867e802f1a8c2d5400580a2134400b800500061d040a050bf8122022c16e863105cd42f61138f44a04303dc06e90210159034e00980d2a177116406a4f8f88ee11f47c783d49e97041c0b18f4aa17308cc0b487129efb05a43578510801b00fc3ce8713001a0f0a038cf7d00e142de254901ea16b0a5480c50b38bc217ac14347558ec21d52858c7770ea542be07c80dca13b03f484e4db3848a36ca058c0b1015e17ca856c2f3006910fe2fe841f0a8610fa806c3fd094610cc80683c2a157107421f50a981c639da853c6050da5420e7a8810921050b0e391873b01a2003c09e42bb858617ac15d50a5873a3c62851c57b0c321f82850c60b0d7d3b2e34b85071d9535c630382450ca238442254d698d02197a411c24f10452e665cc8d7108ae35a2809c10520253b561fe83b108aa415a390c1570e4113ae2758ed48fa71f4c287509f8c06162284ec4470191426e21b9099812e42626cdc60d1b35426607080b6a0e31154838509783ae080284ac03f07fa38e2444c889016d) (ReplayFast.packedGroup 6 0x216c34088470fce12347e984c50a0a0f3435a8351063607bc0c98da290173aec2ed8681108a1c2442387e707261a3c175860f1e0a44bc2d786b306a2202c75e8f131bde226412b89c49017484c347880a9d7b183c89789e7114a47246ccc2571391202e0fb831b02663af433e8f051de61054307912f1f2e09146cc9131084a43cc4054d99804e10a40498d99018609241464ebb8bb6484c3478ebb06a204e47844ebb8d02211c3f391430d65176e88385db221e211c3f3884524260e4c34782eb117a23044fd89ef090e153c6c88ebb1e5216bc4e8817703460f2c0968d9ea20f176c887884524260e4c17589fb090e153c79481771b453ca63c48e131e51176e910910f05d61a3c1c988470ef20cb44228789117627bc34191070bb615f42bf856306e605ec0bc87030e9a01a454b855113c1443e502915f108e45dc3f39213117a23044fd89ef221e0d4487882f3223545de246915089e3182431884f0a2bf471c50251538c3618fa498c5f91261209e316915e8a7b209c41287091b1a14f2858d0b103913b6673c83d30b5e3b6425f50f3849236623e7c15d0f9d0cb6027804d0659386e26284c107a2386a7f1cf051fc63f62794cf290a613f5e2fe91769e2717f42a18f131d023f5c29388331b1a36c4879432b8702485a194c6bd0c52093c40441fd8d1e0ca419586b503fa05748a952298d7a09342fd8808a44f104c26252258c0e11dc911c41b0826447c7ff51b382ee06fa371c6e30aa246ca908c1890abe471c8279210a4270dfc1c59217243a0dfc90b838b242528d66ff8e1f0c4e28d2910c48b0a263bea90fc5d50a6148761c4892ca437122c28984fb09fa1a8c6ee84c2a433144c2ba52178d1e1a042e852158b6220c27c4c1d71f120792909c24d0ab6189c4f0520b8aa627ca371c6270aa21b8a76bc6270aa61b8a2ebc6292415174617583930ba21b2c2eb8ed6a423157c0c4827d0aea05cc0d1520f84fa05d42ba520d8d4618d42d3427d8aea43042bb427784ee09f42f9520b8c4e255a879d0f306e53e2e320863f21861ac22d4c62d0b513a562bd8f8b1d29482623b8576a40f07bc2c448238c52208a8f8d159034a118c8f842ed8afe0bb438c43cb818206140d2414d8c1a161c1e5858903de367c75390ad025a060c0a68120a40b1ac431f85052305109e0608427089d48063068e0f240200d2901c16b02a548061e5844aa3271a0c8c9425584aa0b728eec603222d3b5e2e88ed69bdf12148ee45d79066175c6d88dee9fe318d47f841cd8afa15fc0e68a92a3ff1d3403446578c12195a8e9c62d23a547762a08fd7a3ba17342e98fd70d91403e30d900ea3fb0bac8f051fba21a16b289fc683227d47e62fb86c8a3ef090c6e751f580aa014c0de51f3872e46e28bcc5070d0645e28f8c0b3088147be0bc817b039936661c982eb0a6a14ec2a581771b321b7a8f6c24d0ab53c3611d82ba839b00640e64a99907220cc40f87d91e19073e00c8a99039b1d4c034c1cd00d2073a8f4c57b23d147ae2a28e811bf6382a87dc25921f547a62d88f58a3cf16c4732c7ff1cca3a528e9c60323a547966db82bca3c709447ec45dd8bba0dca8f0c24d07023d24726836c9b3336641b951df83fe165a8eec6b7103a207c42288390a79476e31386daa3b31a2471851d79b5a1e1a7acc68309063d628c9c483232545e638c87c3104a45e28eac38f23153b7631686a51db9474e2de86569b4b18c436186071b4945d621091749b5f36bc42351d18c5235a28e7c6030b0d3d6e31385ff1ad114f67ad86c8831b0634215853ca39b1824145514f8af6453a8e5cfad0a963b76346850709061f243f384d51dba36427a4c3811e9147262a28e80a2970be48a551c7831205fa369c5f1085210ac74380348c0b181437c86d2a22f44bc88b51c5860e19fa8e1c04500860c6275dcebb0dbd47061be86770ded20f641e8e80a37f18b48674f118d463c420e3c3a5038d433e2de90cf0b0d46f62a88df4a377153c7754ef18a9e3bc429551b98c5237fa8dbc3a521fd3a263528e88a36b186c2fb8ed69faf3f5c4194dd3874a374a8d9cdad1be13d9e2ed8f66a36307140e080a901b946be3188e2aa35b352c6a284a7181142960c390a4892b13f427d849507d546ae6f081be8de31a841d486f0a2bf16f432c50038ace400a6d2c4251b4a126424d915f0be53f4624185070d1a443c1a88fd109ad46a61d48d848ddb06f437681bea2cb04140ab91649d3f3a7c09f4ed1a21a3b428d3c2ef02660d8418a51a58c6616927acc68d1eb236428a9d153027d467e34f86370ad2467a3f1c4850fc544be02380450b1d445e88b912ea3470e8c8c644f98d3e13e28d0c637233f0eac37b519d875205442b481c49dcb11dc772513f890644fa8cdc4770c0e4666212844ea32f15ec31184211011125e0a78497024146562de8f989e4b15ec79251938a0e45e66c8917909552ba63538ae8a3231a9c754518f9e0a193c812518d830e3c628c5cdb1230946261c490f6a30f0e2475e51858bb619c41b6518388c615ca8c0c08f08fd45fe09d81f9069d43ee10790faa2fb101471d4a698a8229a2760c2f11d8145ee2028712a2f316bc1e08586a2b315cc0d1850522b145de20e8808a2eb18ac404517388aa16528b8c7690ea545be02b80590b591d0610087690e811d563aa81e49eaf)) (q (ReplayFast.packedGroup 6 0x13561bf83811d7624ba259c69d23490826104920c895711dc7ff865d0c6244aa250c4770cb5120e30386551ae2196a0e6c56524110636250818d039a0bac24184b30a8a150424f86bd0956222c44689c9138e44e42ae8033005600bc37789cb23d247744e644aba006150435e89f3095618bc23b8fff0b5e3d642bd8fef13fd12ce0c684830a8a150425081cd093e0bac35e86fd0966222c44689c9138e273489c855d23d200cc4e591311f5a247c1c791e08967128437e818d0906073417590030957150435e88a1114a27cc50091e913fe18cc34e8257124e3d248f08839071e472a241c4831c8212840e6849f05d61af445e88c113f612ac502855d22721bbc874802b005e28342bd91e91eb2284c2d7862f1ffe4772255c1cd13f6063417586bd0a7e27442b286ef241228348f48a12890712840c681cd0d06127c34782eb0d7a12ac37e86fb117a230450991e9141a120c502855d227243a4015802f2006445c2f281890a71120e46088bd09060bac29f89d104ae24b41268a130aca3eb41c783ab12a23ab416f861f0ce62ad42a689e08943064c789818d1e12286c2a2914713a50cb67f09110831b0cb42418485039a27cc24084a1113e227424f855d1dd2063487690e90a6a00bc2f2911689571bec4fd446b8df61bf4509432d8d0611ac34786bd05d6073419688391d023c2c36484d50bea17348bc432d8d0611ac196868f0d7a0bac25081cd0f8a1f243f3881f1e0612cc25586b50d6210041aa83530b5e142c26c8ae315be15c456d8efd1525142e4fa8f050bba2492196c6830d1e0bac23584a1039a141c285832d0dfa2b8a196c68308d60bac34781cd0942141c28585cd0d9220ec40185d30af61b0424f831d13ee227444f89f50c661a742ee892507120cb22eec2eb23c20e3c2ecc5651f59142e35e881f10723a0478584d5913a227c4e38257124911b637e89f688d711b4250846b0c5e127c26a857b141a180c34e85bd219e1bf47fe44d5839a11b44fd846b0d1e0bac35e860322f111b6250860508d712842ec87dd0d7a0bac509850b23d2283445f88bb039a127c2ee89d109aa2b7c57185711da62b6c549851d08da11ac0aa81751c760d4c55f44d589421a7431986830d1e0bac35e881d0e323d643e387c30b5e12ac8d285a707820f5c2c684d503de07d42a590351f59177625085d90fba1af4175868f1426142c8f48a0d118222f40e6849f0c1a095c8bc8adf15c639142b68ab11f5a0eac75645d98a0e142e25081cd0fba27ea250c50b0326274c25084f99e12286a250c4a10c06064c0e689fd0d0613e48e4450b8a16064c25086110c0e10bc50d8f3d09f23d22285c193039a27f226cc051009a136227cc8390f8a1f9c8c944a183261af4175868f0d0607344fe84831e12286c38085dd15c63bfa1dac60b225d07368e381cc86e7393474841cd9e2607f47898373076a15140e682eb114a22844e484a112920e448f08257124d12868cf8f12876b3c4c0e68a050fba3c4a1b9c37309023c4c0e68a010d061a3c2b087dd140a177441d88390f661fdc3f383b513fe18642d885950d620f5c28284f8876b3c4c0e6868f05d617dc3418fad071e478449383b522861ac21dac8a1114a12844ec915d1b310dce78981cd14022284452869f0d821a0c24f868f05d61af418e85610fba28142fb85dd107620e4401881f1e06174c4ff86331f5a0e3c8f08f57124e0dfc196cfe304a20ed20e6c1cd03fb1bf440741cd8d061a3c24286bd05d60dcc2a085dd107220cc40f87d90bb229a40bd81790d061a3c35e82eb0bba20cc17688391e06207c3f387790f8a20ec401869f233e1e2c0e684af1bb22a4a0e6d19f0ba615f42e6868309661a3c17584c90a1607f4865838f065a07320fec68f05d6252c45583910e0607f41a986af1f151e2e360849f05d60c7445888af129a28241c8863323c20ed449445dd8d923a0478585f7116222bc494825713990dce2ee87dd142614fc4e888bf11761584242869f0d061a3c175831d233e25441c8824f0c3e1834339857b0b9a2a5c50683730c661e343c588030fce48142d785a71fc21622339c6bd103e19cc3c5837306da05dc292837f245243dc49647dd8df639022eec68f0d06121417586bd0bba22ec45f8a13233e25441c8824f0c3e1f744e8841f0bf21f8c4058fec8fbb1a0c24288c1117a095c4a8824f14261a3c17586bd125a0b7c75685fb156219cc8ba89e08bbb15843478683090a1a7c17586bd0df61bcc571838f103e1c646da878b0fba1f0c67285050bba37642574f1383263c2450381931e52121434181931e263e5c2e685d90d9220e441987c50fb212cc534817b02f2231c0e64f978d061a3c24286bd05d6064c40f88391d023c2c79ec8c51192274c12b892e839f15f44638701039d3a461758e90952f15fc2be817b02f2148438191ff152d3ca62a08a1a9e27064c50d4f098716428276dc189037d3af60828f3c9c5b093c1b645db8bf238b2195c17723e1064e2ed8ebd03260e4c3478dff0c4e278419589209d7b0e4c34781931bfe189c8f98061242627744a18ebb85a6478a405c17b02f207320c9c1930bb7484c8504193908a1c2490983930d1e0bac2ed86810656202c0c989231bde47244939147123d064e34088470fce04e40c989271e26247c1e98e791db6131a0c9c13910ae) (ReplayFast.packedGroup 6 0x414757517f84de3d12100c225064a08028bcc165216303bc85882d0a2e7014c02b82c4a2db038c73680cea2bf39b480c4a558e9a07224cac99514a945765228a1494a706cc1624989936a26240bc8a528c0b181450c51598476085a6f4c8031bd144e601e822b1c75292e0778e36948b254c164892e944b2914512854d14951f3624387cca257003c86b511b8ac21bca88bc0e91cbd429e6078bfd052e2d3272ec4171cb93d7e7af88389c2f17dc70b4f6b992e2c741358cae9ddf252416489269d03121c7774d738bfa1a042d88f6b1d0135ae853847e973b35cc5ce84571ad5359e5cb845b1acd39163408e449adf35e46b7845717452a5e3138a96a22318cc34e916e9b7f01146df5085881a421402e510f824e441e00a81e49d6b3ad4068427184e202d244ac8951132024a882c09722cd43ce21b90ef88b23da2875c3250409424e02c909281a701d438987af0e4e034c1f050d3870209341ca8f638c52198270fc34703560d2a410ce1f1c1a20822ccc6970b3138b610890cc8933126424d848d0bca38b279fc6bd0d9620ec419918b1e7d1c363868370832b19bc33186690ce20652420c5fd0a8645b2330c8410cc2199c7b146619bfe198442050cf87263f3a7f9c5f70d95169e34a8ff2877316b42d383b920ed40966c687d9090e153c90f87868b33188c2cc4d95890e153c3498d948a5b108429644938d86124a780c1871d811816302897a9cc7020c022804301024412716c42b084a445a4b9ce6312e50cb634e863309660cb42d34e099c9a38b2406c60f20491b2630f85f70d9220ec3b982c9101a3c04704506d831a2662828d05112e93fee7fd899ca0a306344d14ffb831a25ba4c8cffb13213ff64d3818d12f13fee0c689b892af013c4ab4fe393f6432c5064fdb8c0e112a7ecc42113a93eae2b291a09f470e044974f978c0e11dc212844a9d9b17c422549c18d1a3b324cac9c1031a26527cac133034d264e4c989a09f170e541cb8964935b26040c989ac9f1315444cc4f65905a48127acccd70ae233a24c1c9af0326260a4c9c19313253b863ec8ee09eaf36b436d4e7d82b239f40a14985832626123e0c16701e21f02796c50508c615e271bc16503a638dc1ab42cd859e0b3481545d1870217426c7c5411b1e1c2c7964f47a2fe136a2b3c56723413cfe1279174943b15042a18a1c9e7b3a4c2a08eb89e6b11dc2bc4e2f8dfa15947174f29818e11dc87b8fb5030643ba789c10502ae3cfa788c5511c453bfe34991ba9dfb186c3704ef7890a15047fd4ee981fe11fa76cd1730c7d3b5e34a85d09d8b448475dcde70ce51f1e30387c69cc706344d04e458d1617dc2d88ec68db7189c2a886da8a57153c7b2852a95b7108456d4e31874615943794df18aca2ad24acc61d0c3e25626ecc6390e01366679a872084db09b459d4d71826a131a1e7c3cf098d2b8e23b844c95bf10648364adb8c4e3b3a55fc6931c612ad61d490509563153470e4a978d121b6a40dc5130916206a4aecf470f0d255e1108e6292971cfc3b38faa9157025c067488b8782131a426c0fb05cd20f60c39100906b16bc2c5460582f226a43028a1b0ffb0e1c850460582f226a43028a07119223146c446058c0a274c4f1817913520e0c41a911305e20e0c2a1841d0bfa1a0435b8953070a24bc6d5857b0cde283c3fe88c9118a37c4297854d02ee3c444fe48358c0a274c2a1868110763a02413c6072202394c3e346058c0a20f450346058c0a05e44d4854113e2202e1c181871b45181641a892f0d0205e44d4868f1e1620e43f3860513e2209c40586b28c0b278c41a892f0d023c2c41c883d140e108441987d90f8a20ec3638179135212146fa8a690a9605dc1c182f122b211dc3808604907b232446281791b1226a241ac1791dee26a2413c351101d207609c8318870b061c1c2480f870604e4762460584ca28542fb86b70c0a10844a982df05922adc6d5460588421812405c5af1cf11ff6385883c8fc7121c2a68df08c0b29a40bb910089ab366c1e98fda89431f3c001805e86e7375c09542ed8c0e12820bcc19302f21f8c340895305da24bc2ff838106e61b2a176c193119223140c689f1051b0e2409c8ef3051a3c741e6884c839f041438a4179832606344f881cf0d0205e417586bd027218144fe84d505da24bc2ff824d0d9620ec41c88330ede36c43fe8177101e1204405480f9e4a283c2de86030b12078413a80b303410bb612882d307123f620e7c1790326434c50d417b883e20220bcc7e30d8e1c04340860503260bac0c6868f13e227f450a85f7101e24bc12683810d9620e441987e71b620db43fe881d064605dc0c988c313fa06344f886c70e021a0417586bd0d1e209c240848d103e0bb4503817902f6073a413c7e70d023bec76c850513a6202c3e4881f09ae2b8c2a585430a6e281a40ec6810d661ad42d785051cf23f4c4e98a071c66152c2ba480f832606344f888c9118a0944146480b890e454450347e3832613e23eec2211f111f1e36291ae8f1b039c85d478b84663e523bcc603104d1c663498ed68ce71a148e442f985f243aa308c41b1d85182e2b19218851b183c1c481391de607dc1468f1d079a02fc8564605a44206340c989f08bbb057c38a45d392ba25841ee89568b9b46c407b81c48a6b15947d1450b8ac220d226ccf030e2d)))) (q (q (q (ReplayFast.packedGroup 6 0xf44ab452b8d2614aa476c6851ded23963428f3c90cf0144433465f88ca197a471c5ff23e50ee62f483b8824b055c0924495881a1252470c221212d2376071901891b71a7c88d48d98c36256224bc2fb092d235e3428dee91ab1aec54c48d38c06463a468c0e91f39233e35b8fd68da7179436948cd8d7645d2465c603237d1e4e0778792800b057400248c588f63e3a45ec3b320fd073637e81cc916b39b481e48af845e408a092c105024922ae2d08eaa915303c491748a182ae0414269801312211f2e24384db1e2a1edc3e5489d895204140ab8fc0912b059c0b286b4911f31ac22b8c6c910f01640298cd716d2115c666488583ae3db2441c2930446252a43ec16703a521de00e8ddf1c5121d62e18de490e3007456f41e389a641ba05cc26b017200440f1486787f6183a3d5c4131f091ca6071923087bf038c8af40138e521eac068801307bd215e0829032909f05841ab483587620fd41e3470f87fa00fc07881650e1d1d0e25e817321b50e6609e874307311fd604580890b911e3e346861d07ba16c42ca87f508b90d261a28f2306911be63408685148d19961fe84051ab1198601d803915ed197e20e861d08b9190600e867b1ca638aa307c03d1e7117d617a8318896b057409f44ad896a1994256452f8f1e1e44385883f0a5e173c36745d1803a015473f44d781ce115c06a449589ce017401883ec808f0c8c80a40458d0a150475c8a68803b3a3c43e80471de60114023858f003a215a1dace4d1b25007624a83b5070200741da88b50c061a0445786cb0c3e0b2426b883a8a133464595826f19d90a7630f829c89af200c0228047225e16342fa90f8859b10dc68e41cf872a093c7b1408587021982041c6850aa23cf200ec01d10cd020675d84dc80ff116c7b44043890a1b8a020c6950ba100de30d8640803f01340e7401d80fe20e43f3883b100600741da80410bfe007c45a86810d12010c02280470df2163c2c686030c1a16bc35986b1006e221c441861b0c7e1194442403782d200dc0c98875109e21dc284861b059a190203fc3b5008217fc45a86810d960dfc26b401d803e020403f8083010a007432f88331b1a390c32f88331b1a183c8ca88a88cbf0ed402085ff116a1a04365837f2385183e041808100fe021400e801f116a4764457404190ae2c7c4578251003e0ed445a868100820114023861b0bee183c1448e87058e0dfc7f9883b100620d432046138c3617dc32f43b5876a22f2021d2370c2622841da801f008621c444e854f1c6622f2021c871003e010c023923711f20ed491d890d098a2844246861b1206107c2a18ece90e301144388d9b11a521c600f8045008e21c41da858d247623542d788d10d02186c3448043008e131c91b84c50a0a233424686b112ba233a438c0451b3520be0268eb28df30bc473143a18c06163a00fc01f118a0e847d546138086011c742458b8bee1b3a2b3c4352131135e8e190e68743010c02383798cea131200fc01f1189063e8b284d6803f063c00f8379116a21f440c818d10e1007e00f88b4870f0f746f5401f8dfa22bc0c78379003e21f40c68871074e158444e90dd111e3b2c454418f831e0de60428081010601fc44a418f831e0e1c45e88c50742096c0c3837d0cee159c462818704b618dc1d086132381063e46283a104b60de4712882f031e162c309c6850a9612544478ef71141162e2c586131179162e45e863700fe020c37c82e703620b0224ac045008e17d42c743eb812e038439288aa803b007488080930086152c1f5849502a2162c90d88e48b17124c24ac3eb003a4404049854b074e48e446e854b092a3e9c46c44958a96154c7d388e287d7007488080930a960e9c47683eb247245dc48243eba202024c2a583a7003a206c476401da202024c00e83a507d60bbc28043eb8a96125400f83a502a20fac022804704263ec42c643eb8d4e0d241a2867d04260fac28144958d4e054427e84950cfa456a00ec01d2202024c2c588db1199162e8808093003a007c46b855321ba48ec02280470b92162c30688ca91af152c1d388d711b71834897401da202024c00d801d085e127c00f854b074e437447088ff11b623cc47891dd11e923c61da88fb0a8a189c2328d7311f1238600f83e921ba0ed4217854b074e23c448988e1121215141ee923b08fe242c2328d60a477180c89748f18aa6223a46ec8f10aa6237291cd23b0a9e48e291dc8ff0aa2236a91cc54d11c1124e35382ef092548de02180470a26131a8e1c2ef2385184e12886131d0d17c602b80530be217a4162510180a601542a583a5038914ce07c853285ff03e423f419183220bfc88048b78072012c45b4f6da1aa3a567b6902e85a30a5416842099bba082480e46998d323a5229ec6890d0a14f435952358ec2409a3a0c741027948ce915903ea257417472c8731225602da89dc3f7227548c6083901ea45f0fdc71c522d87f638e2915c731243f1d3c0345061a0c204aa90bc2471c21484e268805ea40b06dc2b947cf82121f3a8ffc2471b9d3af60ab8ebc839f055c0e7472b8ed61caa3a5c52109a61d2a8f9c3810da147a611687148e4b1c9405a51e388ae3da28e5c73b23fd1da63b48780a39303bc0e451078e9e1d6c39881610456441c09251bb81c222aa8d7c0f10395469602782270e1d462e00880b49d5f) (ReplayFast.packedGroup 6 0x8767f083ad062e159433e82f505e606fc262821d01423d841e48adea20f0a4415a88dd16954026606837f0c7205dc0cd8b0720123f847568bdd216b17dc340826b06de2472804c291056a39d45a54307860e4462625c16520124042183c139244242d433e82f5060e3bec88e82ef0a3605840a98c471896441c8e4511d845e2ed45e880ef1c6e0c740b78152a16b42d409c915f062d42d6117849f225e05847e2812b0e5e1cc4391874f2392311c64e8321197e06ac63f81b5223a06d485a8b6aa25f08bc09c8be7176a2f4407781651c6e0c8460681ab177a03bc0da912f1695457e11783890272127c73c915f02c23f14095831d0e5e1cc47f087230e9e0a448e48c4722d231fc0d08f6122e72dac0729018a2d3066c58d81a922c746ec5b5515f845e2ed45e880ef02ca38dc0e9831d0e9a3f84391829122be06845de8f6107be2d2a8afc19b03522c1c8dd8b4aa23304e424f9119196e30148a5c0ef2253057c83051198272127c89491191497056c1178a4b1f8a1c841928731193a1d3c8e44a4b845e2f9c5e883251495446609c9119034544be14a915ea23344a488c8161093e04ac398874f1e2e0bbc33e8fd51df644bc0b79139a442054a897d1c9188d446e02c911aa2333c5c1778139176a2f9c16381ab035230341499118a2533c5c177867702720c6c02b8de31b6e446c2d2511d81ca2daa88dc139034e068c33e8139014613141d9895c9c1f04247075119871e0c8415d893ca21f1a8417783469f8b05847e2812aa21b2f4400f8c46935b26b45185101813e05f21a0c341218933fe184867e99ef09ec8944cf599ee33d4118822319fd33d667b8cf5044e345267bc225046608bc67b4d019a02088c68b50f9869a0322878cf9f106943b60b29138a1cf05bc6ef506b846645ea023c1570646011c693d06b06ad0bde17b8d26a1cb1a8c27f50d3879a00d2008c2950021228622d88a0a15b30d48138c369b3305640ab8bc29abb366405a4b37a15a357459d8433166d357621a84371ab942b66ad8b39087635d284bcb7b08ae349279dcd6f08b211545c748fb969a115c60f4509845608bc67642698a1209a447d4bbf980e2d345df8bb717d2056c79d47e1849e1f82849c3c90069420e1e6858c876b0ed41b85059934e1ffc4bc50578d4a3f92042c24d0109169e6d88d8d05d60e4c2d3455b8c36156a81bc5ff21a5156e12683810ab5143e0ae84d10a1d0076029801c83cf049439a871f0ebe07a40f3806b2315408e1fb9056a04319f425f4fe9876241627f1c16302ce05a45e24fd788ae424422983e0815f02a405782c09f8305848874fb382ce3eca237c3fd22c611ba328c0ff0ca23ec620c847e9f4f0a9c8104f9d81e210dc479874d0e9e1cec72c8f7510f13e6e082887889870fa480e848f09853a9e7f0823b1d4d3e3e2a784dc9f0b077410c4f6d96ca326c14a8ca49ed3056473a4f638d2a1a44349898c9e7b03dc0494f3b864a420a79ccf39160203c457b4f3981da03a45e44f2980aa015c1a24f2580ae08ec0494f238c3e187430c8954991b08cc0b2900906b9322e6428c8b0c7a32320cfc1a9033d3c562f385e122e53bde14b83ea9da318040bd43cf86a20d841af86b5012614141e74ebb8ac615d22cacfe90fbd132e3468df90fce3c942ca84cb0d611f8630f87e09d73090412383169d6716f48e744c1a44e1302754cea913ce150c4e24ea98a8215144e44ea78e820c4c17982149107220c73b4ea1820a405a747c44707a93a2601c80eb1c7123d619181d11cd223d2743c46512853a167c5893d072624fa4a5c9cd059225023a0c2ef06250046111894b0e4e033c00780110e8139fe08484cf027d39d60708e6d2375398e1ca8f3a9cbb08f41894e5b9cb615445074e5b8a96396c731854d1cba0ea47f14e5d87523e6a72dce5b0a960ea48d4862f1cba1a04731854d141227d440d815113d215048fc88330fb244d40bb81c09cc7396c4ed4e5d9416396e2a58e538c6646a2728c23522d11c9683380970e49393e09983169c9b029c06445c38416170c744459f8b3e36da71fc2c9223905ee35d817a9c6718843c34e2b81fa11fa714c41108fd389623e85789c1b1dc413a48319062383470548378c420f742a9883683ff0e5c0ff4e1b8aba3942707c15b064623d48358dc09bdf0a5c46e4deb864a45926f2cf450ebe1cd409247b58d2e0f74311854d0842121c3da845c803b007472e4ddf803a424a6e1c01d1e51209e00e8826851b00741464db3803a386a6d2c01d1da1367e00e91fa829b00740a64d89803a48026acc01d2295349e00e91909a3f00746d24d1d803a3622636c01d22192da600e8d9e964f007488c4475803a11d258fc01d21d92b7e00e90e4953300748784a47803a39d212bc01d04ad257600e90ac92b3007472d4957803a36ca489c01d1d4d244600e8e3e921b0074754490b803a3a82484c01d1c1d0b8e00e82e2920b00746e14035803a00d2049c01d01251c660ae9212859b1c641668d27086a347a166c43b05991c665938b2508662c820ffc1ff0e31240e111822f19f923fe13588f091f72cbc1358cee8e3316647068718842f18dc319821691f3007420b8e4e91eb056c09e41f3888e07cc81b47c188061f023e6c6230f9922a602888a891070c9c44140b9845202e2168c0e505a123ce07490d891e3)) (q (ReplayFast.packedGroup 6 0xb4609c800d0af215cc31c82d10e3321fc0d342d1801a2bd477d8491091e04e426385732442002424f8a4b0616368c051871f203a06b4168914b184a2ed46148be7183a100c11184d111361c6257ec1ef05c51c7e02b871e95eb03bc0798cd8949718e409c800d0ae615e477d867d063221fe1c5887e91ff0cdc0a9487f8aca1c0242ccc2517a22ed45f38c0d01e6220a0b1c12b024a058c639477784d602ea31dc04b16a516de07280eb15d9079e0b6878280bf04140a0400d8012003418584630272127c31c92211cf2292c02f8505082e15c42b588a308fe448c06f80f901fa079c8a585a5046223fa2d2cc95188e2c6c114807184d601c400f41e790fe0cc40e2405f949639e49108009001a0c2c09c849f0c72131c80e8e2901be03f402f914b0d5a04ac39a85a5192a311c58d826b03cd1696356803b0462002c66587771879017e2318859046216dc2d2805f0ade2edc6158c1f15fa2f7a02fc63b0b6e08c4588804d00be2c0c744908a80bf013457a80390e32017c2678c1a96232ea45d7886721152bd657c8aff15ea2bf601e8718949739e49108009001a0c0418582c70272127c31c8a4b082e15c42b588a308fe448c06f80f901fa0cdc19982bb15fa44a46608b1d1ed63bdc5b64afd858e2d348538c1f1862116c4a14a4b82da015409c8efb098e1244714815301fa162419b81a10bce06140ef82e291ff334462483fb003d21fe43f8bd2914740741f483bb098921fe0778c33183e2edc5ef83c917d20fec0ac88fe8cc3468406e45a58cc216945d38bc70e33013438c485997a22ed46148b07183a2f74077863b009a00e41fc84d10452017a42acc2f177a2ed40f18c1c8f0717441af81528eef101c00f471f92ba00d40ec83188d5b058c0ab8c408c7705640b38bb28b6f101c1fd8c1886e72d2c04b8b0685a3371466e8ccf07f24432167c8ad0b6222e2147c01b21390036004828f043a05d409c81a701fa105c0d180a3093e48841ae800d05a208c40ba80fd082e24148a58c9f18921c8439a875f06e6007c07282cf16da3d1400e823f192d0dce200863b198d0b4624f914b19d5003600481390346069c07e821d082e05d4910835d051e241424f8c3304622fa45e980ef176e05648e488830ea21d4c6078777001a242c13282d1035e2d32006c42f088e3054200800c86bb17441af887a851f15c410ec139034e068c0518efb098e19f478e909c816f057c1b99116801701449164009801204e410e863d00162ffc24f8cb11d6244a2004c00b0272127c31c835d016e002465c9129180d00260058639043a0d7405b8139051e0e2c24f85711fa6002205bc0ef01d62c42004c231001216dc05b815f02c632ca05bc03902561cd4398871f0e9e074c6598cb5080e38e400388bf016e228a2dbc0390462300c6008bc51fc6101c8e48e3b0e9e001c45f88a31cb202de2a180b680132bf45888b2d080e00221aec28f0272066c18f8cb9180e321c077872c863f04e442c428f82721ab40d3400b893e0c7c0b0812b0e721e543eb87350e3e1cbc3a3800b043a08c431e81390c7248847be835d19a636ec66a851b0ada3d642db838b0e6e1c040d08b1501d60a3c25b8dc719863a240039048851f03ac24f8161046218f47f3887b051d16de31e8139093e3c5c7ea81a30b6e0bbc0a98fc301ca30fc1918b65035e32f239bc389033631f408385210a8e10bc7b0910116c916de0b082310c7a127c78b8fd505de054c147c28f187d0d7624f831f02c204ac39c87d7043a3df4910800b046218f409c863910aa068443f8b1701d6058409587370f061cd41ae828f0b6e310445b81a916cd21fe24f82310a3615c458e80eb02c23f14147831d189221ee08c815290ab127c09587390f2a1cbc3a3823102721ab41c4819b10aa21646728cdf190215ac25b81071eb2331c29084010a8e10bc7b0805b16da039438a485981fa15c426384471c51215609c8efb098a15c42b5909d19d2339464080950a42041c0be46ad82723c5c0d1867d0146131431dcf0521390c7e005821d0c7a04e424f831f0b4b0c1c5e5431f8462101c3578e34860f2f242b88bd284cf446c664400b860e0874407838907160dfc0b280ef046218ec09c849f191a472435685b70e9e1d443a980090eb6099c0d080b3063e183c00581e4863f1694389887f117e0c7c42c45a590f622ec42a831f8d960934706426782ca47243a78e590ea603bc64685b70d5e08c471b837f0c7a05dc0cd83c91d120c7c003887f117e099c05b82eb07690f265848b010ae22c0a183c0ef043a08c409c8f1706360c1c02683c8851f04ac00f87370b6e0a3a1e4c2ef0cee0594646911b0b6216dc71d88a70b4a378c2d5430782ca03bc24f9061060d0c7e01c816501de08c464691c90b6e1d3c71d8e59000e02d2183c21d0c7a3f5478b867d05de04e49108efb0a36054c5db85711761087610e8cb701de127c09c912918090876183815b027608bc88c83890716203c09c849f14960f245e88fc50e420c74191831f0e5e1cdc65f87230f060d748048c7f0342087414882b522e5402618e837f0c7205dc0cd8b1b20123f8475690b51929402665f8291056a458a1e4c49f02720c1c525815b027608bc88c83890716203c07791c91c6e1d343a78751063a0c8c18f87230e621dfc095835d181a40245de81a1220e) (ReplayFast.packedGroup 6 0x75418b82f50a360bbc0a9867b098a4544133853500e20e2420d8505101e39042d7819b14960e3c7ee85811ec206fc2a58a83011239342e0861706fe18147b18efd108e1f9c41586b10d0248744bc91ed134d20ae50b8a031056273a541c6770cf617241e6863511fe029c4ae4a4ba3ea06f44fac0c11ec1240e43482c910b523fe31a916e80e3002409c80710635220e8888afc85a301ec16843b58cee45bc168c3cd12b9099e004863905a2091c47f838b0e02099c308907d0ada394a133c1390c72002416888ff07161c04185838307120dfc1238267098e3e946cb86331b363eac75681a102ee15948d48883076a2474175891a91070b24441893d05d624fa47fc2671df12166360863301622b7a168c267001204e431c82d107160ce420d87010d82068442c867d062e3ae42e4858303de444431980b105c5216616883890c720e2c00482670272068442c8ead02ee0dfc40781d5062e0ba47ee8883076b247448f89171256093c1da48838c720b244a5893f129e09341da485987161c0442c86751f5521661c587010272075418b86771f5521560af86ac815b097405682be84cf002431c8267048e21541c5830b06021c0436084eb083618440ba907d0ada444434e86331b7210246c28f93017a0cc42c782e30bce077a275c6c102720c041c482471df6131c6cb91110c6613542c08e4d014e03f489182e30ae613ac71648558012099c16386390b491cde03b80bd15f9192e0728b648beb02f44ae45a58272155c30885a503aa07dc0f786750ae2368c05182e300ee45bc48585e91c4d169609c83190bea366c33b867d05e613141e681a3014600d403b916f2166242a2abc1391df6131c33e85850631099e004863904ce0b2c1c583890672106c380851b0aae09040ea85c90812123c24881ef222202f401a455782720c5c33e82f505e613142ab8077017a434a2abc1390cfa131436080090c72102403d80c10b02393431b8557123e119449045578c720b24743894a81830bd433e80c1122110262e4911101250ce609c80091df6131c33e833884cf002409c863905a20e2c13383171d72075433c8339098e106c38085c90c6607bc2c19111014e0b8a19cc585062d099e31c800905a20ce40cd838b0272127c33b867d05ea0bbc1798efb09821c04910856d0a36054c13384090476468410a44099206452c6588c3f19360c947e24267979203bc133433982720ce433e83170b0a15c426343398ae23bea168c009059704e478b831b0cfa075609c80718b0a1312006c0590812024a004c00d001204e424f8dbd0c9618f48a58c26801304e403881a100e20b440068139093e00240ea82cb0c7a2f2461f87210e5e1ce43a3879502722f2424f856d1b463d6439b8cd485970754004807105a2003466c8c47093e04e45e887210e721e5439787e918fe18e42b68da319c6339c1c585210e02151c36c84650aad0756077800900e20b440068139093e488428c856d03aa18f48a5826797622eec61181e30671075624f912911462152004c07105a200240ba81390c72068c1c583890e0248842b681d502371b047e586e7023507560e18e791ec101c6168800d00120b1c09c849f03aa099c16581a70616169431e8231162a2f2461f8c9101d601c2165c2c70012003416881d504ce04e424f82cb034e0c2c8a582310c7a2c045d88bd904d623cc3a7875b03d1099e910851904cd0b2e07781d505a2003400482c70272127c0d3830b2442146413382cb229603bc6168bb5160e2f7421b8777030223ca165cc2520b631ba133c175023206a4080878283ab002400682d103aa0b2c31e80a3033648842b68f5910b230fc09c8bc91d7a4594269831d04ce1c6483e4859801a18f4548800905a205d409c805510f60bbc7c18afd06310b2e1658c47033615b4673813917a23af48b284d3063a333c83e911b0e3308fc18c42cb835a339c08c81ab19b20b1c91081a911362dac15d8c9d052a11644a141d585a20024006849f059618f40ea914b033604e45d88159009a04e4541823101de05d491085190ada4724611874d0ea21d4c391873b0e32302c42c823f060641f418e8ddb1f2604f460880032111216609c831917b2446c4338c168e330564077888317ca241407a8b47052e035422d83399146305a0eac0ef01460034004813910fe08c431e80690e9a1d8c28981ab18162a0c08c805502ea21ec0d4889b063a3e0c5a38be505c607547e442cb83360b44004800d093e1c648a58139176a05640068c2523921d3439180ef00120b440ba85190ada30bc19c822305962f9c85d890501ea2d2a19cc139176a15b4617851902b230948e4874d0e461d4c0268a8501de05d484a8c13096e23fc11f904d1bb62164482833901ea3f845a58291217523fe09c831917ba446c01e88a918391c6607780a302721c6443fc49f22511c660d6805501de30945428c2f00d21d343d287230e32132424584e909ce19fc60e895d075e41c238cc1ad185e04640d4889b16962f9c14a90ba8b4b2bd42d28bd08c9730cc8a58dbc85a3003409c849f0c7248847d285730af23bec263848f09220b4431e887f0c961c6243fc1390af215cc43f81a2913705b447f464b8336028c0d6871f203a16ac44d914b0c95226e5f28c211762305c268859313e9192e61f8cc91ba2334c08284d10c95))) (q (q (ReplayFast.packedGroup 6 0xe2c380808f053a06840028053036215cc07c84110125001609c8009008e131c31c828f07161c0404782bf053a001218dc6811349001609c81a11df6122c33e86791f4a131c24f8565030a15cc208831b038a0ea41b18317110636dc7558cf5000a0c7c18086ad0256329c5af8b0f195a1cd420388b6863f2fe45a1845b17e100160028b5f161e2f0c8328c38800b0014180c15f0256375c180400597c22fd45f58afb17562fc419280e900090c6e2b2848b092201540a982e31c8e481a14ec29d00e3104403842bf82723e947d582de857704ac4338734811f18e4023828f07161c0409c84c7011e021c0aa8d8305760afc0b6831b0aca38a42b9431b827218e43808efb09160024165c42f03423e9424f8fab0aca061426180dd00fe04ac39787310e761d3c165830183960be607480e315dd0b2e6538c3910ae328a03fcbf915f62d0c03f8bf0857f04e4023828f0576068403c8efb0922123c33e831703de061401a42bb8c720e2c380831f053b15942b9428f9df619f409c81a703460c640518afd042304e403b8e79121502be80e8d24814f02c40d881a0808f04e402383890aae0b2c0ba8247057e3c72023c0af008e0aec185863902720a7414780a705be002424f8211096e32bc5fe8ced02be04ac39a875f0f3e3484813883519f21684692421182720a7426a8210815f18e409c8047015e0a7612386111b2e131a057c2bb071618e43808047051e122c12381390c6602bc20d907d0ada361419888a3219902be15d838b0c721c043198383051e123433a8481008e029c2d78139001213ac0d0817709aa15942b98fad2352118c1c7837f05a202bc90e895120b217ec125829c815f17dc34080af0c890b464bb8a17139e2694501894f0ffe150c29742bb851e19f431c80a705be011c12381390012127c2ab8319034e106c0ba85a50e6e099c049428f8c72029c16f8047048e002477d861102ea3c241b18fe720ae1c0455d4047814e04e4004849f0c720b2c1c582df008e19e433e848f09223ae418b8585098e106c2e4858303de18e415d87011a2e2ff4690816102561cd43cf88351a4a01642cd828e85774444319828f8bc600d2056ce850c09011e14781390c7213142c2831705de0bd4056808d2442054c10f8089014e0b7c4078009008e0f4c5484047875a345c5fe8c5b008e346a147c139098a161418b82ef05ea02b4046922102a601ec1658581079a0f4c4ae8b01071618e4380867b033620ac7b086eb037902be40986ca815b04e4262863909820f342e48585062e0bcc17782f51df6029c165880f2442146c05680af11464342057c2ef0c720b7c0048139093e0eb405781a104ce257405480b084cf014c058cb7b195e2ff40719128815f0bbc17a922102a6066c52540ad8272131426083cd0b0217241c5870108122b7c42c80bd0341029e09c8639014e106c056867d091e122c75c85c9015e0c5c0ba90dd06c502be09c858303de2bd2056c639014e106c1488139098a161405682471d8605d4784859106c63f9c82b82130e022aac3ee8aa2815b18e409c84c50b0a0c5c18d838b05a2029c20d8009093e02c411d8245015e02b431b82b90e0206140f4cb7b195e2ff43948c84815b19ec09c84c50b0202b2058c58502720c5c33d82d1014e106c2e485810c6a2a0c05840a782723bec263867d082a161475c85c90b020aea038c0fd051d00260f48301096e18e400480711de605d420d86110cea091c09c826706160d8c053858f0126179c17c82e3017a2c02133c1e9060212dc31c800900e23bcc0ba841b0916184424686750cfa091c1338e410b5e04e418c81a70346160c0f7873702ee2bd44858409120a024c46c83b91c4e118c2fa859d102218fa2fac5f70bf621822cec59d059221ac436902510dd167642e8863204a217a19cc0bd02010c0609c84c7001218e4038855709aa091c6cb81e904ce084215dc67d22662bd2108c139098e15d42bc8e2900ee448c07e81a1035a19d433e818503660b8c108834e83d300240388247058e18e477d861102ea07a418083031b3604e426281a7079a0ce20f4c6390272002477d807102ea184415d824704ce390424f84c50b0a0f4c18c838906c63ab482b86c3150e2a6c5518ae502be08a409587350ebe07a4164894b0a86252219cc677067201dc2fa4339882a384400d916f2166032215fc2ef06c50aee77d8139098a18e400480710c2218d40ba8247058e0aec1b1921720ae084c2f780d9057d0aee02c80791b0e0d8a053c8ff120501c609c80710cfa0c5c00486391d720ce420d81ef0b06172478b838906fe19d433c880f04ce390424f8af512060b8c0c281a1014e02f42ce863301263a0c15d4af58cea19e431a88ff05c6178e05380b1816206820eac5e30bda113a038c07103aa04e457a84c4960306140d04af5893e04e41338e41101e0dfc1c486390012161418b82ef05760bcc19c841b2442228c8688d9b0fea2a4671485650aed2a16164894e857718e4756915d075a3a145428d3d181e1a04117900f1f8902be09c84c505e6160405781a11506028478640af815202bc2ce82ba950b181450b892b134a156c4bb42d18b0a0b4418b482b9c9a029c1dac07712b9075600481390c720754262831705a2061441581a085a30ed41688d96876b18d41da482ba44204e431c80090672) (ReplayFast.packedGroup 6 0x2fc46cc803901d2008c3a888f2816f057c095872f0e7602dc5868b291646134c7cd4121801232ba00fc04700fe04e404781a7014e068405480b1000a06a410f80910012127c08d8121003e2ff2090c11b244204e40d081a9093e15b4094411b823603a40788b2482372c3c0768ca4816301ec09c823d043a420c4ae40a78272023c0d0807f000a002424f80a70242046c2b880b08237046404681390235048609c808f0342029c0d681a7071601fc0468089012218e4910857710f60d7438082ef0d4210dc70f411b843a0bbc89c40a78272023c0028009093e029c2b880b100fe023c05381390342022403d80910c72087433e82f508fe061448840c185f22d7c0708b0e814f04e404781a700fe011c0048121014e0ee45fe40a7814e087c24f80c1003f0dcc00f40c1814e090c1e440a7814e046c0604121811e01fc10f8091000a011c0048139093e48842b681210486058c094c30104cd0486002856d0272023c02380090c72048479c848d060e0a4416f412180fe087c0238009093e04840b18300824304e404781a7071618e400287010ada0c7c16f411b81da039c57640c1962a03845b240a781d203c40718af0811f01fc046808900f6024409c80c10142029c090808f213a1314248848b05c61e0c0f58316811f048409c807f0182029c10e8f61011e066c00280470012127c31c811b19162ff408381290e6632bc696815f1f79046e09c821d011e066c6c5842f071602340448091093e48842b6870102363eb4260823906be079c24a8103092213141658bfb17ee2fcc5dc8bf917c22fc4290859308aa28b2165c42f02521ce43ca848f225203c43c98c83059634a2260c08d0236087418b8235221e054c08184c117e62f0c5f58be117da03c462544c182521ce439887950e9e01a4247cca918f632ac165c5210a8d048609c807f0182029c7b080a1011e066c03d812103d60c5c11c81df04b237820f4c7010dce1b940e0412185c613140909092818301fc047819b018204e4004849f0c7207a41c5808d24420b2a21bc235062d0c06894801e818301fc0468139043a0bd4177913900fe001409c821d060208dc31c82df047a19f4262808f03360a44121849f037e15ac910901d01822f4c1da8437168e0f7c5dd443781e223ec5df40c1818244a407880e316e62df46f58b54818303043938c8116da336c8488cd0860301fc046808f0272087417a82ef2272066c002856d037d0306399875d0e4242b2047c08900f604e404780c112150846695800b1a45007e6528cad1872101400f407f827201fc0d3838b034200140238009093e488428c851b0422014c0d4801d0126037c07b830117fa32bc1b9c15f02561cd40af8d2d1a6a2cac62d8405009a3edc307823319da0c2c68b43018a32146c029809301ee037c00e9221027206840d4856d04ce21fc6548b0f194a32ac61c84371b32411482588a31945099e5fb8bf315f62f0c5fc8bab1f3a134c4518bf08423146c28c849f04220dcc080809304ce15b41808b5f19522c3c65290f319550c06246849f060112365fb8bf315f62f0c5a18bf9086e41a21b9c51b093e18e416f82e701be0dcc2bb81ad07720f24185805b225231246758cdb192e055c082840523d10f2624f805b225231246758cdb1972055c0828233080a1c521dcc63905be0a445a68bd316123da45db4373852218e42b68701074e41f443d830722520dcc01d8b6116ca2d3c5b58161009a049411984051de90dce1b983b9024a1cbc39191bb21762c621dccb0b188643cc6224373962a30fc8dd8f8702490c1e2828373060e2bdc59f8bcd21e62f3a1b9c3b503961d343a787510e4639641dc800700020dcc1e48b4520d62d1a1e4c09701aa0f2422c8b048773033c5758b4720e62d221dac16502b22eb218fc3ab0389084624f86390ae2298c058cbfd060232ba03fc6390012011c002807f0422146c28c82bf109a04e424f80b08423146c28c82bf244208441c5819b059508462b6851b06c6146415f884d0272068c10880a30126031485087011fce0e9c1d4848f092212dc7d6871f038a04e491085191146068c2b881630ada06ac18f887f16be32946568ca11956328c64c84590536164c4aa431f97ee2fcc5f7831f0866270a03fc0050a32146c15f92210c72213402381390012127c03f838b033607a4165c28f0e010afe02980f5012501fe09c81a3014601fa14ec0e3172d058e7a98f4f16f1029e02989f480ff04e478b867d098a39e41e683b51215001609c8efb0cfa001410e808f098e002424f807f0aea029c0cd816280ff3bec33e8005011e0e2c04481391f4a18e4380829d034201fc0548fab01b901fe31c8009000a3bec33e808f07161c0414e813903423bec33e821d011a022403d80910916131c2b281850ae60b8c0f5831706ba407423f842f0596215403f429d8272131c14e8565014242742b9429d9df619f4047819b011a122c147c565037e046c0e1421d847a090c18b408f82721c6478b4005811e001409c84c70012127c31c85750af201c40d08a63036202c2047c005001204e424f8639011e360c6578bfd016e2caa047c139098e002424f8639011e066c6c181638af2427405081e8811f055477d867d001204e424f8639043a3c5c18c816d218e32bc5fe8d2d02c61ccc7de40058272131c0238639051e)) (q (ReplayFast.packedGroup 6 0xd040df430781e2038c5c942ff9c0e190a058cab5077d00260588565001205cc1ae827c85a3105c17f42cb85a2358210acf3b1ace35ba004c307016200242b286390dde08542bb84471e1d00461658010860f02c42b28009060e0dbc31c8310860f02c42b2800906de18e428c830686df03f42bb40098162159400481a1030a18e4377821503060d743758b6886bb159405880090c721bbc10a8e78862309f48c08576860f11fc2bb4009816215940028639010e00242bb4301874638c437a86771e55084622a90228183084406042f9883e0112173c15f02b22eda168c45b17210b3622d8f90859731c468883251a7d0af607180e915e50a3e14a8d12803f346c62d8cf9003e2ff210ac41b0cf610dc2e441e983d234d2108c0ef0b6d07a667c85931a4900466968d111a7e31c45cb80e502b600420f3cea913de274429f8a04822734c45fe84a91a41034e71e817c816f36f465740b1816215b405b81970e321b9c1e481bf02220d7205bc56d000a021c05881730cca1bac0498413083602dc08980d303d2480a069c0b102e6001405b86390ada1bec0438189030a066433286eb0126104c20d8ed307e639ac18082e70ae21ab48d4866101a606bc06e86f71fbe079c1d340d3860e046c2a3831f043633d406984c11c75034e22686390772034c16640b7800a021c33286eb016205cc049841308360694188858c81630c0400280870c72199417386eb0ae215b4058816f01263b4c20980b7036a08442468f611bc2198426186370e520af2108c0b1016e06a40d040b7800a19943758087016205bc04984130ae215b418080b7042221ec1b987dd1c8e447a108c16f051d02de00286650dd6021c058816f0126104c20d856d016e19840f4ce470b0d034e7548eac816f001433286eb010e02c40b78093082615b40d0818510f60dcc0d580b7067a192a058c301000a021c31c866505ce1bec2b8856d0a0a07a405880a901ba1ab40d78187031246a48d08fad0cc219dc069816383360c52069c729057a3ed43ff84ea816315b431c8005016219ec34e863320f607a418080870dd615c42828183030a0c7c24780d30fba066c6c4803320be3a9c2d640d3831206140c381830b5e069c1bf80d3089a36242c286e481a73eb41c781770df6163c16887951d521a0436888390fce1ac4336868f0d1a0dbc4b340b183d20c0400280870c72199417386fb0ae215b428281870312071418f848f071e198410a821b0162184417c8cf501a6058c0e5874f0ea61cc431c82110a5e3ab42fa8eef0d020b2c39b86b11c8a20b42a0877312da248c8b589448a5f2fec62c8ea11a29084629782110f2617d2108cbf300760842297c3b50a5e22ca3ffc7370f2a3aa472241e98df615b431c81a103d206fa38fc15b0e3d1f7605180c886bb06fc1ae81c28e5336dc7c283168c97192c18b41dd8b5a43440ee8db886031ca406383008f2b3ff44f747938b621cda3c1c95d06291cde4b989e88e33070c0e0848d077f0444901435d82de3f2a180c0050ada18e43328f0508361c6433d42cb8d1a1a3c345898c81a733d4058830106ba034c165803b077d02de05b81c48e6705bc0e24729800a1ca40b9851d08363c12394c389034d1c7e1928010877f0c041df804d1d5d1c667798fad0c661a7483a83d50b5a00cc81a4547809a151a38ac4132229199604886648dd701f403c851c8dcb0bcc18b46ad8c6e1bac8d840878116021c28e4307807e00e4183467b88361724332c08d0a3919860ba910b20f912ce0b7887a842b3b4c259914107d200cc10a464b83b2085a1dcc3b919a91916122807e8c770e8c0e24373a35221ea058c3730161184620683ee874f3eb431b83a723c9183e12689068b4b24ac48d8179123913ae1a285a509d625da2faca85125516964ef859d88ca273a2abcc5d1a6e0c9c67d434992860b244904347874e0ea41a441619d2e278205bcfad02de015443d86a11b0a0d1c6ac85e90cfa3a6405b40d38aae0c0466c8f6d196233245b2859b06ba326c01d816107f6164c069459b99ae2d9422d8cc88b1f17dc2fd89308aaf0144027804b16e114be1da85b1114d046e08d852e8a8f014431d40b181622e9c0ad8bc4898313040ac816518a618f46304307860e2c8208dc0ef023514be08d80f301d62c52166c2cd194a2c3c65590ef16bd0b464fc8a03090e0b42275c4eb1a76319c1928d0689d713ac62f8321189d13ae191832719f9135619190288987179c76644c182b2059462f43498d420d2224ac09f22cd123e1d481c4891b1a841e444378482366a1e4c0f5014219821dfcc390c7a311a1dccca90c7a338a0f4c0f5014203740f48faa85f3013417c43b581e245f21c5c0f103961d443a98713115219920b1c0ef02c50c061808bc886bb0d740b1437382be0ed21aec0f30c950c1e59a863d16650c065e1863d17a10be6027804b16a10bd602b823701250b2e2318cc5080a0fdc80e8cce853b315421a8c5684cf06b464241e78bce161a076c0ed01c22e5a094c09720790486078829c816f0fbc1df40b182c2057c0ab8c3a814f05d4047c23906c501fe0298f3c8037006c064404780ae024a00fc327202500160238f050009002620b847e800b011c0048139093e001403f8091043e023c0d080a7015206a4058801f036248842b88121114602dc5d58bfb15f6) (ReplayFast.packedGroup 6 0xffc1fc8d211a4a0ecc7bc48e381c62dec15c8de0911f180c7264715885e09141238d17048233b411d8cf90e2a348421d8b2b111e1d6c90f488f9ec209940eb90d48e2b10bc4478245048e345c046808900f61d7c39a85c71c82238c38a8bfd205e049464281a918b51c5604684bd0e2a436c6f681e691c70224471488f848a0904676823b19f2075c10f81e490872e7c5c18b9707fa3fa23e3c88f16ad03b607688428c3f187c2d887c723bd2ca6424884710061f9c31f8f2d0d61196e3188a470f26196a286c4a50a1914de72a8536964b0424193813c9647012c07480391c752c8614b916c963b2ddc1928b58963315842ba43d987b216d440b4985820a12a409348e39f6215e23b8c4590ad9188e35b898484e717fc587877104e5183e02a8e9a8a47188c2bd84210d7a17fc126860f145e3fb4419852311c52c5e0e181bf02a20eb258ac0e301e2117a588c6810d1246d2395c72b23752c3e2ff86ca961b45dc5004b098d261e1c2a784871b5d24f649e8944960f0574082871b094a3dda582c6811d8d2c0e4cf8381124d26062ff898096033e8c4d44afda0be351a57dc737141526c630185c70ca922de17588d68fe71fcc4d84811916e267a35fc5f912a228344f089a7049e16c485188110d7d252e4a5899e927b24fc49e818d129d13662bd84d895eb0e544a44329872a0ca43348e0095e3153447648ff932e23fc4e74aef815242ba576c3dd0f952636345898c95bf15446fa8dad1e2124c62a88930936f15447ab8df492ab25544db49b3936625aa555c9ef237a2782537c1ef074129861788a6091ab0ec41f147f191aa1b423c7c4210f1d0e5e4a4839712e11f4e3f887d292f3285c4bc8179134d264e4c98a6e928f251c492481390261afa47ac6891ebd166e2a5859a90bf153c42f487782b223d22c3c5710b0d1c96059887681c3038439247ff82a21ffa3e5c54d0f9522ae20788aa954708bc8bc4587882e161a374c3891b851ab637486ac810b17fc0424a9b84563f02336c66d0e0d2a4607f841712b12a1e07d801a950b158c1df4a83894639ea538c24106250a261858288936741b44ef48b5916a26ca43fc87f1a01298e3578d7e88e30fdc1f08ee308e10d2e353834a94c324341be4a59844e002a27fc4ff0c09155e223907486470c8c2ab8c63064a340a52bc5e71d150c8e2ab832306423132525c5a122b119f62e38e7889ff1a2434a8976850719f427f427984f20a0c2f94a418bea2842394c9d5138a27c44f38e1913dd128602684a0874701343a687510e760e8c38942cb8596115422c8b888b371ca42cd4a3f8112037251dc99913be05e44b54a3182a207040a883a5235524c649891bc870f1a5c1c345998cfa12041ee86970f9237e42cc4a2f849a1af48a74a2d9c86382c4ed498b9316286a35cc6b90c52092c4024a299dde280242fc48710bd289e243848513c927d64ec8465139126561648944932326442a8854f144d2646517855314ad263e4c785510a9e275a4c7d20b13b118962bd862502f50fb601983ec91b31a4c46c498d8c3a16c476c498b92a20e5c4bc49878d0247e24c2c5ff1b55260e23b8607089d26062fe891e92ff0b4c31882ec92e714c46d68e2291b31a5446c496793ca3fec4fc4955931628fc0c68a58929725c44f3818d1405251e164894692631c2c4258a96904f28c40c6898088530e944138428922329844c88a4292170bbc18b4907838a21ec0e148ff938a06344b448fb8d021ac246cc689131d10ae6c3842b1e6122de1c98970916b29440c989868f2b1e5450b48b3930628e2454c19312fd228e6fd8f3691431a248dc482783de43d23f9c985148116667a38598869f06b41a747c78fe618fa2f8c39f0f8e17c44134883884237cc3f1442b82763d0a214c42b085217c401a425584b6095234dc69b05d6207a38fc63105a633c22c5c791107e162a072c0e50e3d17962f285e90ca921fe112822f19f121de15e80e116d921be15682dc90bb21744f745c78b8e1714049486d88223b9a136cd4d04da34c2404c2ef06291f0611490b0813b115c3e0409b813a026c40441eb83d60c4a431c99514e121863448f070d65217e30d91d70a612176491838113351256071849490b303f47264857830e069242ac5e50bd2196a426c84d1421213e302899f12e2064c501484da0a227aa1a2c3a5068920ae07e90f88e1b17fc126870c901f106c20b865c8fff1a9c6e947cd886a478a2eacd8f0dae175442286e08f270b5416b80928eef0e4c4ba46cd8a82385436688330fb2363441447738bfe2392394c45908aa2d8a156c2a1055a17ca38ccda723751bde1fb8fd68deb0ec41fa83e28dcb39a47cd467b969e0a5461b429d853a2c32336c7a507c519863a6874f0e7639647ba813e8c97042443c463781e222d22b6c15f0ad9186635d87cc8603159418040eb81d61dda2e4c6bb232d143e1fc850e8b6f059c73f45ad8bf638fa1aec22b109d02ae055835c80bf055c02f458f88223a3a2c6cf2910ed12860ae84a08b0f38146b5456d81d244122a3c6191ae514be3518da489d71a8c6cf44c197b609ac582448f80a2012c5c444379dce41d428143c98d023fca1d3cd1b18b60c8c68b43a3800621e21b9cc6b18f2164c628436f87f622821aec2b11b910d0651d83410aa2153c51443419462154c52c43118386))))) (q (q (q (ReplayFast.packedGroup 6 0x15c02a8b59163a0804075805f169903ae100805700aa2c745bb822516b2056c075819716da2d6c693864a81d72bcc01c8059171e01e4013807b00fa04e439282b107f60fd41fb8ba517062e5c1ea8585085e2dbc46280ea8563015c02a8b1d16ee08945ac815b00b640aa100c05516b201645c784d3174613445cd856b04022e0c02a8b5900b22e3c2688b9b0992015c5bb822500b62e5c375849f10862db43cd870e840301545ac8059171e134c5d184d1173615ac02a8b5900b22e3c2688b9b0992015c5bb822500b62e5c1fb86eb093e12f45a68b6d020a04842ee40eb80ae2ddc0eb805516b201dc03d90270eb21d743b1871d040203ac14882e50015017e789805e84ff0894192882e84e312a45cf426790460352104c7450c9507a672c921e83c7041486b419982ce3f1a0bfc32502fb05647aa4113881e292c2d083ec81a7059c2038e3a803f0e5c503400b803e002c6978167195d002e00f800b18b62aec657816502be345c5fe80d3003e32bc0b28d170016316c0af8bfd0222055455d815311360cec7c184b920f609f4860900b0b5607a40db8d2d212e276a069c4e9005f137c821401f8016316c00f8d2f02de32bc0178c85035a34cc0d48b7b01c63f1c3a6874f0e461cc40d581891a36034c43d8ab50226045e4c78a070a9a27f2089c0d520ce034414d8b2b001e33e40cb833717fa405c68b40d38016316c0178c850356346c6578187003e34bc0d68d3303522dec7e3874d0fd21c8c07184c909c20544692845b01aa3e2c2ac402f995e007c69780d30ad634cc089849516f634c429081770016316c01784c90a2605fc0a88555143e1fac4138749022d044e698801f1a5e034c2b58d330a4205dc0058c5b00aa044c0da802f0a2613a40bf815114c2252a017c00b18b6007c69780d30ad634cc698852102de01540cc8153005e00a458f90af0a6a05f20ccc01f1a5e034c2b58ab51a62007c69780d30ad634cc29081770016316c0b7827d209e05f64c78a06822734c400f8d2f01a615ac699852102ee32bc0058c5b16f6070c04f8fc708b61d3469287470ec6139c308908502fa164418e833f0666005467c887f0409034e657801f1a5e34c40058c5b1a5a15dc8d784e50e9e1e6c06981b703c6425a069ccaf1a5a46bc3a6872301e215dc0058c5b1ea22cca057c5051d75007e657800b18b614142ba8b3503961d443bf801f17fa2a1418e857902d606b40dc81b7190a346c5bd80af07be2cac14d80fd19f20cdc68b878b1a6a023e20c8f24803f1414698800b18b612946578575166a407c0838266801734c4657800b011e15ac00f8d2f1a42158c80e82711a4a2ff42688b06811f023c2bc401f807e002c6578159009a34c42b58d2f09460ffc00f8b7b01c6416c0e58fb31c762ff43a7875109a2087c5a387d11a4a2cac73d8059081603f40cb8dcf190a345c1a99028803f002c2b58d2f195e04ec55d81b101f2321405787cf1656132426880a11bc234940dd8ff7081618d46e580d30346007c13c82b121f1034e68d82910212056409d819d1a32444c1b3839913360e9c1938135120a33e2005ccaf02b201346988d330aea15dc069811316f603e40058d21007e08245fe8173032e066400e8b2b043e03a4479843b1c761d3c20083f51cb234d46928f1f1b7e09a2104c15924562612005cb45001601a43728bfc8017044c5bd80a902b234c40b98197003a2cac10f803901d223cc3a982091a4a134c00586610e2a34d2104cddd215e1704104411382b234c40718fc70e9a1d3c3918e5902262cac04b909920ce4124217845b1a42349480e851320e9044e0ac8fc70e9a1cec071819717fa416c38d849f0226134c2ab8d24811f32bc0ac8d311a5a15dc8d7874f1cb21cc40478c8503622dec84d8b2b032e04945fe408f995e34c469680f12052023c078906f099205648d7874f0f361d3439190911a4a078e206901d07d234841d7843307fa0f12047cb7b063a15dc09d81bb1a360e9c1938175011e33e2069cc85021232bc698856b1a6614840f18b2b11e6026406941e38ad604ec55d81e3038206fc6f082b305720d320f1ccaf190a34c42b58d3309da03f40ac81e3019200b404a905f0e9634920f1cd31195e321420b856b1a6638ac29084ed01fa056409d84f504fe072c0f190290e9a34943a38ddf203a0fbc29b811702e6146c08986ef144a064c1a0427f84ca321465780e316862dec0b981751bc22ff40d18d1703820ad413f8cf9110a33b227ac56b190a32bc09d81c10ad634cc30488750c2234940f184d301c6238c4e38b7b0e2a195a276c4c92396192a138c4111a6209c45958447032e321480e8d2507f213443e789c7093e151429f8ee7222a14ec7208a5a84e334c40b38ab9156e02cc07480af039632143a6874f0ea206c40cc87230e7639643e88b7b1a32025c73a909920ce09c405a862b049610c4134901d0b0a349469a83f909a2143c81986ab1f661a0c085810d1fd902be698816701d2072c3a78b471a421cc43a6873b00723d2c04c8bfd09da316c084906f2066132405744ed95762a14596850909da13d47f245098222059c0e5874d0e461d440dc8d1b036e016c5bd8e3b207633e444d8d17217214242c28d34968f0ffc2519052968b132426988bd1a492d0e07880e31a5a00745bd4b3581c62cce0db8b7a965b) (q (ReplayFast.packedGroup 6 0x4402980550ade18ea00bc8c902b637c400b8024804f34141928d38804b444402980550aca14d40df802182ee220445688b110d221cc1678e64802f005c717867700f61bc403c8363230d005e31780110042009c23b8565072e10b4360815b004a14d413186030be5004600b8011009222c44648e41118203b44469147114a001444c85411c2e2242076c05900a603b445288910abe0852076ce19112100464488011002e05a402c8053042a15940768053003601640ae829b23ea061c43486311e2a19542d7888111920e4c44f887310620b94456416980a601642b1821482bb355422b8d528023005c00881418a9615da076c0530036016402b8d0d08ae3442008c01111920126448801700a6016402440cd87ba22b2024c5650429004600880171c81004644888c1002e3fbc45688b90c060e3c71188450e12211c3f388490fee005c029801b00ee01ec340801101da0334148804905ba16bc0058295104103b631388610b5e0122066c0171d6e0e3c1ec86910c06014c00d8055009216bc418881711f6208422b83db02d231c4192807d19e616146ad80cd0f3220d433983c4819b1cec3b18fa9028101f68138f6f11c1012603b805900ae01ec32e8ad90bca21ba008c38f1c46211c3f388492286005c38f83d90d021a442bd87f70c4e014c00d80550d6620c440b88fb10420d4475b816908ae141463883250022015c02a886b00fa0d2c432401184ca005c029801b00ae012402a80cd0532004447888cf19e603b413d8b3880fb016402a86770505005e00b815d11621bfc460401782ba005c03e88b9000a3c2447588df1d96158c47e415d84fe1b1c36c8dd9112201f400b854b04fe390c4228e13108e1f2442487b70c421a441658e1908420c04418848707ba3fac80084db16121184202810902ba039c23987bf0f761cfc391813d03fe4062180c01700fa09fc1658e190a96390c42286d71132227c74e888c8597157c452427f802e1594464407d912222b400b88b92222152c13f88c900fa016402b91490b5e361c54b884910060b2c1c688b110d216b442d42cba2221c0213fc07d22221c0443987fd02f2220203ec05900ae16f42d44017802e44444568573060213240298059002e224403c807700f61bf403e840905960c9c1a68d63080a2e2c07380571a16089c13f80490012333442981591c750c060298059002e224403c807700f61bf403e840905960c9c1a68d63080a2e2c07380571a16089c13f8ccd02b20e8c8d742cb80f201dc03d80170dfa01f4204805300b2224413f80570596116c22c8d090602089c183859b01c605647e383a30b6a16cc508430780b213242a684cf06e6357a165c07900ee01ec00b86fd00fa10240298059112209fc1658455060e13242a684cf170e0dce004839712010c1e02b805300b2005c448807900ee01ec37e807d08120b2c22a8b71171a089c202827f0b3603c40ac83a303950b2e02c805700a60c045b98593170909fe02c805700a601541b9827f08b611545aa427f80b2014c02a8c6908b22d4a00bcf0907320e9c448842100b2015c0298055076e227c30782f90a0a0b2c2a088ef10a223a42a886810d122a5c3e38887108e2114183815920de1f9c70986b50d6214c42d78489002e21dc47383d9069a09fc68543b787322244464854d0842014c02a83b6874f224448a855107d223ac24283a700a6016402a85510f8e1084264890f110e2a5c183906f0fb50fa644889150aa21084029805505f223f41dbce0b090e211470991b30a610e9e47e88eb00f20164029807d121e14742838b98873322941cbc05300aa3b6a1a6c05700a6164c5ba84571a1d0c9e02c80531ada2e8422b8d76860301640298d6508b62e5217cc5130c1d0b9602c80570c5a4332165c2cb17390af616f915d0015077634e81dc857303f406442b5876e3bca159c95d0cfd0ac612683810b160db2156ca4104e30b7c005426f800a266a100c61d083a119422f415b830e0c020a7c51b1ae104863ef8849105103ae70486ca80e31a9c72582131b0e18d487d825d07ce13ac6ac814f1e61017e2fe82f8805f04440a990c5005d006e00d8af301d62e0402f8b7f00aa2d645b6872502b207243a7830d0e6204945a6401b81d62e0402f8b7f00b22e3c02b8b7700aa2d6403c807700f601f402d819d06162d345b78b6d173e00ec0ab82210712006c217889d170601c45cb8121227503ae0758b6c824f43c409340eb80b22e3c02b8b7700aa2d6403c807700f601f40758b4d02b60af40778121001609bc5b78de504ca01c4100801a84df01645c7805516b201e4010807b04f633dc0388201885e2e0c44e8b9e82b701545ac80eb169a049439a879f0076056402c8b8f00ae2ddc52c8ba502b62dbc2c28b8304e220d20adc05516b203ac5a681250e6a1d7c02b902716ed03ae02a8b5902b2017c5bf8059171e015c5bb802700fa0c3c09c8b6f01d6056c579826f22fe23c43ae83f50e3a2e0c84380ba82b703ac02b8b7700be2dfc1878b6f044200f409c805516b2056402c8b8f004e016c89d8b970b1e2e0c1fa904681d7017c5bf830f16de01645c7805716ee01545ac807900ee01ec03e8a7d057a03bc090819700162d6c08480eb003609947a287590e76192c81984d3173615ac5d140eb80ee01ec063844508920b7415691f480bf) (ReplayFast.packedGroup 6 0x4745528207150209dc1108225861e2a72103c06915920ffc0e9833315820474552831d00de15fc2bd84a702561e843d1876b0e72081c14d8a7703520e2a0e9c11d154a01a4564831d0afe15ec55e8225040a1d943cd81d315020b8456183ff02550b8655e811d154a089418e857f0af608143b2875b05522a740348ac90eda200414f8482855315fc0f241d380d22b2455e831d0afe15ec08e8aa5044a08143b68801053e2b3c3b1874d02d609dc5618a8f00de47240e98aad01be091402b4277863a15fc2bd811d154a08143b2879b00d22b242be826387fe06661e384a3159504760348ac914e615f42bd8337067a0d0c55e811d093e098c25d8ac307fe0f1c3d087990f361fbc3d2874f053e2b3c33f848b11562b141f184cd159a06dc547819914ed098e08e8337157a0d0c19e806915920c7454082630efa1fec13b8ac3053e2b3c2c2835d15390a7e2bd86af0466101c2dd427780d2222c08e42639502127c55e8a730e621d6c54d8a9d03b219fc01a8a8115922b2c7a58a8b0146069a08ec337157a01a4564831d00de15ec08e8acf0d5e08cc20385bb10021e141ad412b8afa129c1e3411d82a20d0c19e8a73025604744558ac4825704ac563814981e22a3a095c0df028a023a08ec11d066e2af40958ac30b0a1d02095c06915920fe4028831d00de15f42bd803f203601d43c087af0f460f8c1e3850706b1047611d8337157a0d0c19f833d14e601ac23a822b045e047454e8aad03b216141548ac3029222ac1318ac5062a05ac2c1812b01161714170829f0b1a17cc1658ea2829301a4564806f0afa13240a48059158e4034565426384ee098c1de412b8afa0164322801b158e29dc07d845714ea10d4237406982de04ac0348489154a0cdc55e84750466137c83c8ace891301a40958a73044a122455e86a709be3e02244c225044e2af483d8ace80d30c742bf857b09122a9410287630e9a2a3c0348a7700de3f1a034c06909c306a40d144cf89ce2b14028806f06ae0fec84644b789522b2a24cc0f101de2b1c5568237846e0b92244c33700d22022095c06915020c74539849f025612dc7c18abd08ea3f12241c585159d04ae0958ac288eb29cc1128f7f154904ae24f806915020c74037857f0afa15ec4048337154a04ac39787350ec61e7c1028073078d0e2e7bd8a8a86af15f42bd84c909ce2b141fd83e280d30d5c0348a8e86af0e2c55e816f14e6087c1178225046608ac5568aa5159e2a74172833d0686161420d8cff158e2b0c00d807f09be03ec53b88ab14ea1f34562406987162af418e806f06ae1dfc3a88068871705bc037833702a22a943a1835f061e04e402780871586377c54e907b218200fc1108ac707162a3a037c57f0af601bc547815f02ca05645408abd1512120c18e8337154a3dc423a4483951e0564544815f1502059455e816715920554539802e88eb15fc187842d83ca2a72207c61b0c3a278a204c24f0ee90b162fc88130ce5099e31a82131b0e0e4c16283e701b6099a0c0c181235d0eee82b8f991b0e0e4c1dd907687db129439043e9830e17c200cc0191e990f6e31c82df00160f664ca8922879f001450843b78a32006a1d3c5410ff1094e129912681c3116c070433186621d021d1c35f03e21d021ccc6a71fc90e5e4b6899b02f227b2029c2f100a63c02139c381049a09ca1c9c15122b50ace0b782e4802300441594071802201c21c6c0110cb50dce00889b086c70044548434d802219f21a5c0110b8d0c9e00891f6863f00443c9430780224422180c0110f050bfe00883ce85f3004490b42f780221902172c01111f10b8e0088870859f00448ff42cb80221262161c0110dd10a36008828c853300446d942838022120a0a6c011029909fe0088d8884cf00446ac426380221b4a12bc01105ed08560088d1e83ff004446941bf802234720b4c01116d10576008847482b7004440640ed80222c7a066c0111531024e0088a4680f7004412b40798022257203bc01112b10166008895680af004470840558022244a029c011121901260088908806b004417140258022373a010c0110069006e0088092802f186c17f40118022227c2b1801a8023004400d856f002e22442a980211c16211470988990abe22947498e411181006e02a801b00a606fa010c0171e120084008889108ee22344608e1922ee2292010c0051161006e00d8177002e004401088c1004a015c44c82f9113e01644528543111a11dc02488b080b300941cb4057804a0084460801b0a820e62012c0110ad615bc2a580211182006c00b846300b2015c45c86890d020094458861b0bee47644248b29100616bc167864321923c144814025802e004423b8891111a38642a288a51fa62262010c011004215bc720402182ee005c008805900aa009401084fb0dfe227c4588397114a012642f84211121008600880250ae9006e00d854b02ee005c008846300b206240c3856311222294440889f0c4e14b4210852b0fbe0e4c1ca87b710e621a422e8d870199006e0c38881031205dc7c6838f114a008400b805300aa006c6728d7d18ee038c2a8815903961d3439182670585009603b85868043005c008805900aa15c427d889f0d263bc200bc8c9002e004402980550ade0c7c03b8017004a1bf400880550ade444402986ad235200843764025802e))) (q (q (ReplayFast.packedGroup 6 0x1a40358a8b00022a041df805d0992001c562400180d62a2c0d48a7700022b0c0188ac907fe2a3c037812b0f361d3c7e3406b80022b0c0188ac907fe2a3c0358a81094e04ac7cf903e80d70004561803115920ffc034857d0af60efc264805d158a23543d3879b0331017603483bf151e017407780f1155a2b1c205820680bb01a41df84ef09ee2a3c0378a730afe33fc1f88a9d060a2af4115875503a100c60b7806900ba0efc540815302060004561803100de12dc093405d80022b0c2bd84c909ca139c5668ac507ea23543cb87ed000e2a2c02e85550a422b2a02ecac508aa2b1c006c57115a1001e0008ac307ea15ec46a8797151e01bc0d490a914ed00060068aad00022b1c079806f000e06a40d581ad151e29dc5608acd052e39b43c64007801a2ab40008ac701e601bc5458007159a06dc0dc8a8f14ee2b047368dee8097132480e40078002001c2a58572800f00345568001158e03cc0348a7302de2a3c0258a8b000e2a0408883bf00ba431426f802f19fe2b1455e8a9d00a20fdc876404b80022b1c0068aad00d215f40d68119035612cc0d48acd00ba2b042648a77158a0a5c838845309ad001e01d8a8f082605bc0068aad00022b1c079806f0096001c04f809914ee29d415f821f1c760fdc3d58ac48097041c547803b00022b1c034806f0afe15f48d7874d0e060144018d08515890006547800d155a03bc0008ac902de01a40378a730afe00c45408111077e431426f802f157a33fc11781cb0eaa2a72018c04b158a01440068aad01de0004564816f00d201bc01d81cb0e9a1e943b1806b093e15ac566808d02a621ec09480311516163c04c8a74811b05bc2be857b09920d5c1f183e5159e01cc22d808d14ee2a9411d801c80d701bc0e5874f0e621d343d2816f00d215f42bd901f207e040c5458153035a06a42648acd14ee116c1f2404b80022b2427388bc80031044035804b0001033e2be857b07f219b2025c03b00722a0453a816b01fa006a000c001159e101c0068aad046201ac54780ef0822067c56283b320fe051c00d80f914ee012c0694001951e0034556806914e6033c0008aa5011e2b1408e819f045208120cfc05101de01a4037857d0af638e438387530f4a0f8c26483bf1cbe2a0208ec03d0409023e1d98fb90b02023a000c2230001033e0068aad151e03bc034806f14e601cc1fc8ac507663ee42c0808f154a013c046408fa10216840ed8e8d0be502362bf857b019d01ae0068aad151e03bc037857f0af60224046821f00d62b3c0478aa503a21d343b180cf84060a4c14a8ac1036a29da035c21f01de01bc2038001154a08e455e829f0f5239da000c0ef00de15fc2bd800114ee06d456082930406013e8b881d08003013c2bf857b052a080c3b187670e0e1c9c00080ce801b2a3c0068221157a01a403583bf1502047456482b30966087c11e8a8b033e2a7208ec00d00d201ac1df8a8100de2b2c252811d085e111c53a80e92255047600680ff15a2194c714406b801a088455e8411023a01ac564411d81fe05bc159805905ea08f45678aa5023a2a72110c243065d01ae0068411040e2a04264806b0442101c567814700b1088603781d38a1a2b2a035c505001a104410384c90faa1d843f7829f159e01ac039822080d7074c035822185520812103c4c901fe01bc0b5832700b2006c17a8abd159e08f45528a9d023a2b2400cc6af080e1f4c14f400d803200342648a8f158e2b2420180f100d2074c542857283a72b24547806f150240b4565400d83a629dc0258069077e2a0401d8a8f158e0064564840301e2003455e806f1cee01bc85c8713159e08ac102c5851539074e00c9204825315fc2be815302061c0c52a4019951e003455e8ac700d201bc2bf857d02de104c0e98acf048a191402b8a7701f6012c53a8039012e04a40a983bf02062a0400c849f0a3904a62be84c909ca139c5668ac50252114c83841d382de03c4034806f0afe15f4119840503a62a7411e801b00fe03ec53b8a75009600e47dd8097099e1c0c081815283a708cc034803d099e12cc1df8a8b1502067e74a82a8823b0d5c91a87ac801b05b4121811d05f217440068acf08262b1454782430ba20fcc034857f0afa15ec0cf8a81077e13241f1830f0f4e2a743ad822d03c9067e56380f100a2090c2e883f300de15f42bd803b033e29d49028a7708ae0f8423887a50c721c1c11690c71539067e0918ac70166074c0cf8a7683a7115c2b6411d958e01bc07b80fb151e29dc53a81d31592100c08e8b2283a7025c037857d0af618dc56681ad09ca2a2c37b8149a03a2b1208ec07301f629d407b8a77012e2a3c06f8ac7023a2a043b88acd035a1cb4545411d80d229cc2be857b077e132418283f1158a0f8c229903880d301bc08e8aa503a605b41998ac1040e2b0c034821f044e088c5678aad00ae03dc07d8a8f14ee29d414d8e7480d30884540803b040e2b0c0e9811d154a013c0348ac9063a01bc2bf857b040a1dac13b823f05c22ab41978ac708060524388432f882203fc2e842e183a609dc11f831d0afe15ec08e8aa5040a1d8c3a68221150200ec1038ac3009e01a4564806f21862b1c20885d1151e03f488b8a7481731d6c72c855720ea29d421780b884ef074c19783190443074c08e8aa5063a15fc2bd830f153a08847b9420783a6) (ReplayFast.packedGroup 6 0x34e40b28ad5007233bc0238d05001a072426a803d0e9a319400587230f82237413282691702028405582b7036e20ac2bb4047864240443b488e080732b5401c8d19007a03c407480e31a922cbc5c0827b218e0a8c8188648807b0a440b281c918961d346828723054e23745c040398522059456a80ef1c1e07243968c4b18ca1d343a88c091a0a05ac391877f061208d446e8dc117020c741df8db707e203647f885bf008d00c669c82330b0a354200cc3f907fe351c1d98d44801b038c0778b81054e3462003c00713ce151453340078a7e150c526400180022a240038a81020a0034564805d096a1cf40008a89000e2a04398800d15920fb45654007800e0036006804a800f2b24003801914e9001e01c805d0096001c56180011512155c0cb8ac5151e2a2c1fc820900d100660188a9d061e00c454e800715862af4241805d00de0062018c0071586012c2088031045208ac5568abd01fe0c9a018c05d00022a24037803d159e101c00c8abd00621d4c4798a8e806300c40038ac3009610440008a89009a01bc71c8e8901be0c9c556403d807a2af4547805d0062012c0038ac300022a24026806f14e603a40678e7d158a0c74192808f154900f601c805d0062001c561804b08220004544804d00de05c41678059151e037c55680cf03962b1405c874e807301740038ac300de15fc24f803914ea2a3c0748fb3039601cc203874f159e1d6c2c2842c8073127c02e80011512065c5458a8f20de01b43e740318096001c5618001151200ec01e803900ca019c0318a81153a29d40278ac900ea127c01884a080eb001c561804b00762a0401e8a9d007229d40278ac901fa111c2bd88a708220004544855703e621b42c28ac5004a439456784d1157a1abc47b404f81fa10440b984bd03e6006a025c007158600045448ac7009e2b242098a8f01e2012c01d8039150229d40b984bd032e2a2c035c08d20dd012e5638a8f01e2001c5618001151201bc2be8075159a01ac540810503961d343d2873b0422012c43c406b958e2a3c0358a75000e2b0c0278ac9082600045448173097a2b2c0468f9c80eb02540d8807480d72b1c5478075000e2b0c04a8197150200045448105015201bc8d7874d0e7621e40359014812b01d453b8095150200045448105151e29dc5638007158601bc8d7874d0f4a1cec43c84c902920fdc0794095951e2b1c037819714ea2b2c0c0909a80eb2b1c0008a891516042404a8a77013e01d204aca8f00022a245458ac701e2001c56180d3012a026453a906f205201ae2648149158e2a3c037831d01e2001c561804f1592104c0008a89009a44ec10f806b057e2ab46f0817505560a9c19140d380022a24084804d0afe15f4382874f151e00045448ac701e24362046c4c90a39013e0278a8e80eb039c0038ac300022a24026806f0afe15f438280750e7a115c09f804b80962b1203ac57f0afa3ad2027cac7080603c40278a8100de01d43eb805d03a501d60378757039501760038ac3000200c4544404f958e03c4201800715860004544804f01e2100c0038ac300022a2403781cb0e9a1e940348ac520ea10bc80e84c920de198402e8a8a80d315f42bd84d107c5013e24f8fb3006313242688148800f00c4564857d000e098a018ca8f00022a240188a81020a001c2be8acb095242dc03683c68063001c2be8031159e10041e2800d00d100c60b9803f0062013c5638059155a01d455e8a8f00022a24026806f115d01d60278ac70afa001c01883c502e60b8c07e8acb087629d2027c57d000e00c402783c480d32b1c027c433159500c6039806d07fa0fd45638ac5151e106c037803114ee03e40278068806305cc02c8aad083600045448031059e3c9455e80e5154900c62bf857b01fa29d40188aa5052a1cac101403181fa29d40008a8900de16847d78611006613248408a4b063a0a4438c8142800f1e843cc879b0ed61c8c3a78a8f000e0fcc039806d07fe0ff420083f515922b1c5678ac500622ab472f8a8100d203e407e8a7714ea46ec1488295154a3ebc0198a4a80d30004544857f0af605cc1678f25157a43ac5524031800e100456783fd158e0ffc56487a30e720004544806f00b205cc0468a80800f2a3c3cc873b00022a240188ac901a62a040b9800701de03c424c8069155a2b1c5528a8b06c605fc55e400781a62a0401f87a300022a24026806f00ea001c556822f0452089455e400780022a24026806f0f4600fc03a821f00622b240698a8102e62a3c3cc873b0f4a1e6c1728ac7000e29dc07b807f1bbe106c5628acf1daa46941168acd154a2a740d882a71fc22a2c18e817c800f00c456480d3150205cc3ce871d0f321e9401f80f3158a001c07d856714e903ce2be857b08ae0f82069c7a30e720004544806f011b2614565406b94e608bc111823104522af45528acf153a076483d859f060600d433f4031951e1e8c39c8001151200c45408105094e435a034c0e900bb065c53a4031807e1e643d18a8f00622a2c547879b0e9e0004544819711e629d2018c73b00022a24026806f0afe15f432581090b6e1324268813d0e062b34562831d012a027c04c8a7714ea03d406e81bb15822c9455282a71b9a2ab456780ef046201d2003c7a30f420004544804d00de10346ef821f00ea03cc55682f5047a2a9491a8a9c8003)) (q (ReplayFast.packedGroup 6 0x1da001c00d18ca000c6048157197600740e5874f0e620492001c00f093e000c0068c651976056400e8d4d000e2cbc00984bd0ad635148318d488027353465d801d0a96003463281591a9615e423180130362322483788890992134421d8d47203a3512009c00d18ca32ec0ac8ad300022e047b4809703961d343a787231cb2034484c80b5083a18ac21e824b0bbe1ee422e83f909a23eca003ccbb003a003c24f800d18ca05646a680071a9215e425e85131a8a10cc00983af07622bf2009c3fd07861e6c82e4007997600740068c65002641bc0034013800615ac6a580fd001a319426484d11a8e40742058d45007e0ffc0038cbb003a003c24f800d18ca0564026887d1c7640a43a8821f0fa2009428883531a71003e0068c6519760564026800f1a96004c644801d20de40a40e584c909a21d3c3a887531a8e39643cd87d11a9a15e480e840b1a8a0ffc2518a8311a2406c1a98b2f043e34e407e8024802732ec00e800f1a96000c0068c6502b22b4c0008d4d0af206c45c081cb0e9a1d3c3a887a50e461cec72c87d1032e2cbc84c8f69012e419c217843b087a10c431580b51a8a092c208907507aa1c5c6a383af0032134428790331f6639f41f18683021a042c781400f802635142098cbb003a05cc0068c65001e01ac6444013997600740068c65002613248378c89001f065c0074013800615ac6a48d4d08660ff465d801d001a31940ac81cb0e9e1e6c00a8d4707620f12007c0030ad635246a68cbb003a2cbc0d2800d18ca05640e5874f1cb2426c0d88b80800f065c6444003997600740068c651a9e05640e5874d0e9e1cec72c80030992134c6a38007205204f4644800f032e35342bb8b2f209222f46a240078aea000c2648d4f001a31942698d47002632ec0ac801d03961d3c0b9804d000e38ec10f8ddf002a127c25e8d451a9a15dc82980fd165d00560b98e6a802700fc6a288bd0aed001e09c80071aa210042028d45117a3522003c31d001a319483d8dcd004d000e0068c651976056400e81cb0e9e39643a6873b0aea05cc8378e7d10f23224001800f002a065c6a68577165e412420b86611a8a10bc25e913d10da43a428e842f20ea351c36a913d00661d3c3ad8751001a140c35180070026008c0f28d510b0a33ba009c31d043e07ec10c8d04801b00e40178013197600341df84b3181248cc644400d9976004c00e800d0062353c01e81cb008e302405892110097263c4f140478e9e1cc43a68723005e003465d901f207e003c64480d103522e0201ec01302de00f428e8cbb02be04e4604403d82de004c65d803107e6104c2068417083635146a38d491aa200fc02880f1007a38ec0af8c09027209f2017c031005e15da01ec233044e00f2017c02f1a9605bc24f8013218100f669c83371a090076078801d1a9100be01885050ae9004e00980310aed004e0188575197600746a6816f09ce351c2648151002605bc65d8ad502ca057c69c802f1811004e0068cbb0062353c0e5874d0ea61c8c3f485550a4232240d581a91a862e0400980d507f60a5c6a880591a3100360188d4f001a00f401c84e71a8e116c2708b80807b32ec0068c0902be00c46a7803d035606a46a18b8101c6116422d8d491a8e407420583ef1f8e35143a687230aea12cc6a690b7001e069c81d80fd1a0a082c873403d8346003600680390062353c28980b122ee045a01cc0310ae9007656a80ef01d2038c68c8b2f170200e46f0844508920aba006c0310aea05ac0188d4f15aa402c6a3845508b635245c081b5035200740d28de1001a0d7c01740318ac632ec56a804f1a8e00c40d681b91912350c01e81b71702011c0af8c09077e0cec7f284b92015011e1ef829b1a0a0cdc842403d9976158c01881ad191206e46a1804b1a96059c0e5874d0e4606dc5c0809f07be37bc81d82911a32341412183371ff2226a018c1b7009e351c0238d4b007a32ec69c81650ac6012c02d8b81006206e41df81ad1a860c7464481cb07be1d44148829b0efe34143c581131aa1011e65d8d3902ca013c6a38563009606b40238c8903961d343a88723036e016c5c0809f0c2206e46a1903b0ad634146a485a120d63542027c04f035a322402e8c091976012c396405d835a32240b78563022206e41df81b71a860c745c0805d11363414187829b00fa33ba02ec09f197634e40b2849522da2c8422b829b1a32352411b8d04809f158c65d804b1a96059c027816b03720efc0d681b71a860c7464481cb17021d343a883df0e461dfc14b829b212234646828d49066e016469c878b1aa1013e6a58cbb02ce012c60481ad1912072c3a787311e963532018cc09007632ec6a58167009e46b471d8d39045600c2027d129197500c60188cee8097038c0db8b80808f10340b7803b007e30246a284bd0a3900f620180191ef2352201cc0a101ea037401e8f610c1214cc6a38039001602841408cef045203d471482d10096351201ecf6104a20a4401c800b01ea0a1c01e8d45008e354427882310a660b446a3804b9a9632ec07781672081011e01c800b1ec2099420c8241057e32ec0aa80ef1546072c69c874f02ea05c40b68731181246b40f18c64807b38a42c284f080733d8413280a119ee33bc6f0865105220b4c1538d510a6634146a381d7217a3dbc7df400d9a8632ec6448dd50522) (ReplayFast.packedGroup 6 0x153401186630ce21fc2048c5051609018e7848e7080733c2442e4035827200d426240199e122c0450d4007a412158c78480390c0e11dc2258f97000e00641f485351222255430288d901ea1fca01cc63105da0b5423b86070af2018c28d838c803307347848f970c0e11dc22580070c620bb416a92090a96108c2f68fff0b5e2b8c261842712fe0fa42bc850500c641f41c6851b02e605bc04880ff03460dfc03c860500322044733803f0b4a1dcc1cb40199e12181418b8eb30d5247142408039116620dc00c4039820a26b42ea8038820b20dc57d41039e1225e207fc1b114a5024616a907d084617b416b86310c0e02440cd8300800f17b431882ed05aa0b5c7ff847712fe181c2bc8063000e0e340a28345041a02440c1804881f33c244fd40f785de013472740f59dd6152c9044055874a14041068055030a036c0e3402d85be00b2079c6330022142a078c57b0c4205ea077caf5133d03b648e82c9127d03ae0b990c0810f021c2bc409185ba0a947d381bc81130244044847e81cf0b7c514800a802f1a4c2a9801681cb48347f8820f18d9038e2a88920813f154404f40d3848e41f2067c0110e01028620f832b1d89022e125824f1239008601a8299026a04bc0108035079a12fc80283b6807f26cc4ea403981422882016c0390015004601691a30dfa1bec3608011011600fc3ca884d12da266c35b86810bee0bac4ea80d313d21764319869d071e0eac49e80eb06fe217406781f721a20454071852f203a3bca071c185226d034e2b2896d13360bac44988970b62034c264919f127a0e44764861f23ce1a643bd835306aa11a4233810f1d3d034e2d8861d12da266c175868f12ce132c90a88150fee3d92067c2f321c607b418982391cdd00fe01f800508d500fe37e8005161a1bf4002803f139a022c4ee8681156248844fb403f800a1bf470d8a010116033c8d189a305d6277434786811b3a3a74494846d0702148c5878487141220e441985d923aa00fa068c5130011033e37e802d000a25d2045c6fd00220f3c4f64011805a468c4d9802d23461bec37e8011011502ae1d5893c8117127c3ca884d0bee23b44a5803d8aba00c68a88189016900468d1802d0df6127c3ca86fd109a17dc342854b136600444a58541090a153421091f912ce20ec41c88330d3e467c3d987f710061f143ec8db1127a44d40bb803d219618cc1c786c9015600c448e849f23120e2404540318d3e1504319868521960e3c36491f910661f6489a8177233e17dc24f8f3f031a0dfc48d90f7056a44c41f380308157127c3ca868512ee26944958e9106fe43dc045d1f111fd00f601589a5141615ec01e402b931a1cda008ce49234600b437d849f0f2a26cc37e884d075600444d2900311fe151423282c50a8e16bc19689a08023127c8d1802d0df61e544d983ab127a1b9c1c7854b01da00ac87486fd109a1b0400884810116400c47f408b8bee1a142a28673083a20ec41c8833007a06243d987c51b6246141bf91f080670e241d191250c2a031c0ae8253060d00b62b291a90c2e17a41d486fd0bb23924016817700662844500846b141227743408421011627dc1ee80ab0a9a2ac475f8463139a389c4f5408b82ee1a847d585652352467440d808b13d63b144e64033805a1bec37e91a3006502ae21083dd0a9a16548004033830a0ea472486a11f5617642b280d10066032c0e2919d027600242b98463015617dc0718a0313be27e44a789a5049e1862055c0cf142d00ce4de86a11f5615948d483a90bb200cc50b89e1140a1a2c21086bf13a2022c0e2919d0276034a045c48d15de3e82019c565235217a43508fab1c8e0ea42ec831d006613248ce81511036123457780dd0b9a15cc227811b011602243fa8505086e079c1a383b91c8a02ac73e89cf0bea0a72019c6a11f560ea42b280090ae6118c57780e3038a04ec01940d1800a0342071c6810bee15948d48617075216c431f88151bf21f9c2cb916103f20d4488740d393f625444f08e970f962812068ca0d13fe276c4f485f71cb623b2016c3a91c9215948d486a11f56070c0e0914d091a052c0d2802d0341033e50289e113f615343c740339416280c4ef89f9129e1a5c576402d9fce04e4186849d221e00b40198a3f042d02e61ec89ea816b0b2c29c40b19faa05a2055c5eb0bc20a2414540a987120b7203ec29500f9028645489aa813f17244248e4281330bcc0f54095a3a63942047c9531286189c6ff8689129d00760fa801d0035023618982471cdd01d600d82cf14e100ee0ab803a80cb01b403a8a5705e2019203ac2f100d6061c1bd825501f60692039c24714e101be11c8235062501b617886c508ee3c040c38385034a179c2f5885880d7090c72e404d86be0d8400d403b809a00ec757402f805e0e4c6c3825904ba0bec63640698272181c1e98e791f9a29bc32684270069019e2a2854313cd01960c3837a80c7181c911405d916a218a02dc2951ed1016634984871dc220cc36785cb0b9e3b3a028ca9713b1013e4d187771429011e33d8c38807f1af434d403d8d7a1f8201cc94713ed00c631981dc805f0e94133402785de0eea012c6750b31008e35d8882803b0f441a591ce8033264c53640159a82298c6bd401387a6389c306900502b9003e3448395114646e2006c97112d615444bd40078836)))) (q (q (q (ReplayFast.packedGroup 6 0x21401584f9017209342fd80850d7a0e3c30d8017020a049c21085511e221b740e38849108a0dfc4018e130bb600dc29881590b5e18340bb83cb0b12068c18780b0802f17ec8e3914702b203e40938465002d02e60ae808580560e3c06680d70c36021400280e50172246a072c005074a0f6406b85f7071e03940678061162221141bf870924221fe42a080e681af0e3c52283a5000a24bc4f891fd12f5033601580d7125e00ac06b8005071e033c005828905420a941d280cd05620bac4bd40cd93e21a148f0854104e60ba450381e103be033206bc61b071e0214002814f12360e940fc80d6829f186c04280b992463f3c422870905d61a5430d808506ca1a1446b8673201e247c8a38b0280570eac1d4803d01ca033c0db85f7234600141ed81f900160d2407380b90a8223b4079898710761fdc401802a81af18e406b402d829e00b2010c021005902e631c80b885233f6c01641b9837200b2032c065005906de31c81b6800f001c01640898c720222073c63901cd01b6036802c80d301a40164095812a00b200ec01d00590a2e8cd802c851318e415e42879dca00b2141c88f00590a0676e802c84fb0dcc016427b8e3e00b213bc983005909c652b802c84d3473401642678bca00b2132c34b0059098e42a802c84bb395c0164259874200b212bc31f00590956407802c84a718e477442518c7238aa123c63905a10916712802c8487170c0164241a39e00b211fcf97005908ee161802c84730bb401642379e6a00b211ace2f005908ce3bc802c845f12ac016422d850600b20fec1fd005907360e6802c845748940164227a41200b210ac21500590896465802c83ff07fc0164223a3a600b2110d195005908667ff802c8127024c01642178b4600b2108cfef005905ae31c816a841f171401640cf8c72033a106c2d70059082e327802c8413193401642078c8e00b2102c6310059080e317802c8403181c01641fb8c0600b20fcc63905bd07be16d802c83d311dc01641b588fa00b20d6c2d90059062e23d802c82db195401641318cba00b2004c009026d046e8c6838f2346052c4a7808f0d02211438490e1037e202c48b8949128a150478540fd802227f2074c01113c502ee1c1818a809f004427c4049848e06b2016c9dd009e27ac016856500922852016c0cf0c1604c408d802d01d235f42a189cc805b00b406789290c1602ec074c1310a9a27da05dc0c7085e33a459e80e903d202ea024c1310236386402789cd002627aa016c049005a004450a402d809200b44a685351429012601681310aa2189c508811b0bfe09946b4837f02da253488989a2805b03f40da89f7036a07bc098851f005a012408d85ff08421a4c35c81310236198c0098f2083df2854016c29104ca04c400885650dde00b46da85770a0a118c3da8a08836b013c4f58513036904de0088db4826328048bb80fd93d6013e07e8a15009e046c4ee813113ee471c8528a0113461b3470c816d00f62732098ca15023604c477f8a008263277450a811b0d0a451c098404f809e471c8a3811b0d0a28544ee89f7026347ac4e6404f940228544ba8695009e2774242811b0a821b8c1c7918c809f25d450a86951402046c4d1804f116d03f68d180111be2127c42640499322297c51b40139b3607bc73c824107a618340098fcd098e124420d80491c4e114407e851b0035004e6cd81ef026204dc024801283ef158c02ac3a500a907ce0088df0838b1a2434989f881b33d7407f405585de1ffc0a886a70a02015411c8361038a140c27e80d91bbd07b612b8374830b0614094416d870224a206bc0cf001500d60b68239211d008609c86030c6207bc0fa802108fa0b5c32c858501ae00d2010c299004219e42f140d781ae0ce20f5c551152d079e1c0870c83cb119420e883b10661ecc3db88031b1a42ac22082010cbe176c7118e43052e46ec22986f483c70da41b388d683bb41d435384fb082610da05ac55f016a45420edc3830005053e1e98ae3029e03141a641d98022158490c418b8316437a050c54b0bfa1a1424280a083af22541da40598a9e01620e9c5411e4d071e337866b1009064613280e58c72071a06dc63503220e7c6fe80db01c9074607a801111b615943798df10aea15dc0e88733120d074657790af038200a486240b981ce00b40db8349000a17dc57880b88393004458c41c7819e0ab2032c38300c900b6067802c83770e1c4d041b9921643f484f41b782d609c20dac0cf1d7506b620d817500350176784805c83533c24459419f9e1228d20cccf09155506367848728830b3c2473941819e12262a0bfcf090f290586784816082fb3c240f3417b9e12174a0b9cf090bad05c6784921c82df3c24524416b9e123ab20b4cf091379059e7848a6a82cb3c2451940cf9e12033a0afcf0911750576784892c82b33c244e841559e1222fa0a9cf0912c1052e784895082933c244d741479e1228aa0a2cf091275050e7848a38827f3c244df413d9e1226e209acf09141904be7848a6c82573c244b141299e12269a093cf0913c104967848a64823b3c2451e411b9e12284a08ccf0912310456784893482273c2449941119e1224e2087cf0914a1043678489ee82173c2452641099e12290a083cf09144504167848a0481ff3c2450b40f5802214d204cc35f01320332011c4870c56) (ReplayFast.packedGroup 6 0x20cc3ec801f224205dc20f80810016363441d8803016a012c207914d0c860e3c1d2808f002e38641948998802f278c0448a44801b00bc01b85f70a8a1fe441987d9003e44840bb883b0f66002c420808108863634401849f016a103c006863f0c8608c400b80b1219e231c4f180550115005e01b802f003e17dc2a287f910661f6489081771e3211e400b401f806e17dc01785450ff220cc6c680b5140e007c4f9804b157d007e01b85f7005e15143fc883b001602d450388331b1a018400f89ff0a8e280a00fc803006e17dc05a8a0722a6186c3218231058e16bc3d9802f13b21074220807f1c0201c440880db003d01c61c7861b006e17dc03890a501dd01fe05a8a0713b2186c01780370cd21a54467808b001a0924881899e80c3132405a802f006e17dc0f289d8801702d44fa802f08ca278c01780370bee15143fc88330fb244840bb80810a9611942318d8d10721f9c342849f1b2a15cc28280cf13ae145428b89df0d12391403088fb13b60e3c31e86a303860704005900b200e01fa045c41d0c3a17dc35b9229119e026c2044089806e450c1624077906e04d2023c551024d00de01b86d9008d00de00280368063152c2a78031020900de07f84f90d1200dc8ec854b0062041436d8126806f00dc07c88451c26211c3f3810d238e041407f868309f21a240678127033205f4306808900ee16bc05786b080ef471c082848509f215444228e13084214c40bb80ff0d06033c03b85631b010226067807b036d01de07f85b1026a16e427c91c7020a154421088470fce21243db86890c36033c0af81551fe23e6431a920d07ae040c22e825b05ee118c0eb837d054a02da01bc10d09f2022401b802f00ee21147098f8f016a0412044c10d01fe36444128d8d00ef382c093403781fe033c2d881350c1a00dc87081b70c6a0bdc41e4037819e040c03d803680ab15fc2be8a8d23de2a4a023c4f9001302d409b80d1001100be01789d3234604dc0f9801d01a223fa017c055108a384c017804710162712023c0b5093e011a02ac02f00aa0e741c7912d02362284710897c80b7035c8c64055a31a00ba023c9c502fa27248de89c2805f011c02a89c7103605442b181dd005e265c0ac8941206e3bcc48f405580b6271405a805480b700bc4cb8159128240dc146891e80ab056477f89c8805f00bc2a5803100aa271c2a789c880ab011c017854b00a900be01780b5139100be4e18047074a016c0178d87138e407424386931b0e0f5c31381591dfe382c58489c5108e14143e490210855016e2108047074a05640fb89c70d263bfc2438e0b138a211c42281390f92384c80081771b4606841c48f61037a04ec26d83dd1395011e4b489970326273a004c009003900fe3058031001100f60e291da807726d45178a4e805342fc0984023843a3ae409840098012467c0798f230ad2008c8d1801103e60724282817f0bee2bec2d8868b11f620b46f485768047280c07f80230012277c2fb842100521a141d38541090a20e441987c50fb229a40e881c902ee005c28284af0246031c0d040298392144c4f640238012008c07a8f23032207cc2b2801101fe468c0ec81c9143a14544ef842100761674014403b8112094412982471676086c0058b9f051e0faa014c5f702d235e450580b9127a27b44bb89a50a4e093c34282eb09b1008e0798008803b07f400881370aca15dc00e813901d500762b2801103fa07442bb818b036a08d434e81370c220ea401481a1034e06ac0d7801d241e41f406980a700ee0c2c24f821f0182008c01d8c93191e30d45e08b5d06de325201dc0c1007a00ec023803f012e32ac61c82cd1945011e5b58b63169e055c15d403b96162c4c58d83fb007500fe135809707d63574023403d979e2bdc59f8bc7178609ac0704023a252008c17381cb0ea600fc01e8bfb10ce2fc201ec1cb0e9e1d6c7a2803d04d62baa01fcbe710ce2f8a01ec1cb0e9e1d6c3a68723052a3d1473a80d50982116c57f402395f22f545eb8ba900b62d0200ec011046a04dc2b28577036a19dc18b80230a360072011c029234607f40e881a7071208d41d4837f0d0e073401e817d015605fc01f8967129623fc04585fd004500a62b2801103a215dc0da8235026e19dc0e680f5075200f410186c11bc203b401481630622068c752827880531f740648029062103b62bb81b520fa085c14140e583d209f2025c11700950336896811a8173273c4f68ec51405027e3fc88390f8a12b201bc1b707360574094824d05de17ec0db881909f2005c0938037020a027c2a88135004e456c31a82130bde13cc5734037824e001408681b70d86124c01380f9026a3b2c07f402b8056266c4f889230ab625b2015c02b03ee00dc4f38039133627c449189e50c36153c34987870c2621243318fd9245100de2af9151031214e424d8428805709bc2fb8005128a00e40e789f0802f00ac00b80370172035c06780cc81af033c1ce811b03f217dc1c7828900160b2448d8fcf108a1c2407291c71dde0e9c06b40e583f2002c1448947000a06fc1ed8eff1ddd035e00283da819b07e4076800a817302e405ac189016902e600b839f005600dc00283a5016325944d4899f1332266c34a8ede810b267c2a0899a806f005c01b839f025100de06781b6802f02141b2802b002e05ac1d28102802f)) (q (ReplayFast.packedGroup 6 0x2bc49180819dbe2482020c00500a200b42ff804100da429478080cd030e0ddc17e8261071e02ec05791b9108a1c241d389ed0d023c2c034c27f02f90106028802d01120104340868900d2289c0408381206e0004587883910661f9c40f8d8d05d21b6c07380b681030214740899c80d301440208069010a266c498899880d301043448681070240dc58788331b1a1b6c07980b6808326944f690371dfe1a144a789f9008207dc4bb4051805a04e46d181a702ee061c059828d00a201a40408381049a00dc333868106e21e4441f8090810348840e281390136249449588091d0240943408543104a00bc06282fe80d300b46d18177030e04e40d380b3051a01440348081123901a600292211b46061c146899d01b23a042a18068810317fc0168da302ee061c09c81a701660a340289221010220cc18d86ca810340944ce405180c2011400c868100b600de587883b0ede17fc12681e704ea0ba40f0881c805b00b405380370077023c07e81f7005500de05380610d1a0e24022837f0706014401685ff0d022c3c41d88390fce20cc02d824d0f6600dc47d85af011e00ac7cc80810b9203a201bc0610d1a17fc34085050a0e038c05c803705de46dc07484210075038e00280610d023bb41e080691c3a10fc2a59182814f00140288389014e24ac34480e312423bac70c892300d301a401740a780a20e0c1bf80a70d022c3c4198d8d03d62664053805106fe1a0458788331b1a07ac045896b06fe01440538681161e20cc6c681eb10721f9c01682ef01ce03ce0fb894281cf3634344894313ae263c8db8a2c814f00b4028838306fe253c4d28091106636342d3897703ee277c053803c812300140e98f4113da150c073402d87060e240168061134a40dc495402d86fe1a041c48051005a0114587883b049617fc048866901390246002837f00a21a041c4802d008a2c3c41c87e70f8a20ec12585ff01e600fc2a080f5040207a4213919301fa05342b185af012215ca07ac005011e00bc31280810d4a0892079c37f00a21a04016922100aa004c017804b1c0502764668032805b00141c1838906fe027448e81cf001e26042a0802d124502761c1837f0bfe40dc7c491d080a30e2449380d307060dfc5018681161e20cc6c68051131e488403fc0d31296267c4c7903700fb07dc4a4405180a2034a01ac9bb126e40dc4af401f800a0d44177820b041216bc07a802f006a04e440e837f07120e0c119807f013a007c03e8111022a20c4089401f828a27e400f8936813b02744fc80ff01e3007c501409d800a082c10482330b5e01f407c8135020a20c43008e33109203c4126814880ff001402780610d02364c41c87e703721a34345807e803f121c2a7801e80fb1a0447a8d92806b00141b0826501ea083c12c8ee7041608241198da105de07fc83d82070b5e15cc0798f61006a0c340cd81031fca29fc0be8005091e2b5c5598a7b152a2b845508add08ae08a47304035800a00bc1778319032e040c7f2803500ce2b5c53d8a9515c2027456e4035a14a0c7402781c5006a0e3c1d28331033e05cc42487f700fa04ac0a9817b22a901f60be8aa8806b17bc0de82c1006a03545538a79155e01f454f4103866a0cec0de40f3800a082c10480f3020103d6002836104160824077907b04ca03148ab857301e706c40d2830d034103be002806881db1d040ce890a81d7001403240e7805a00ba070c005048608841118ff50421036e00281e9040205b411780c71f41035e28f816f090a0422050c67310661f6441c87c510761ecc2a280a109b901ee05a828d00f605f200ec0ab0a860302004c01d001100ee00e803a8097007402540b1803a02c206ac01d0309034e00e8a068033007400c4063803a018a02ec01d00b9034600e8396819f007458b40c1803a040a05cc01d131102de00e8a3a815f007427f40ad803a0602055c01d109d029e00e8340813700742d24097803a02b2047c01d0c09022e00e8178811300740b34081803a283a03fc01d14b901c600e83ac80c3007450c405b803a26a202ac01d13f9013e00e84f8808b0074497403f803a27c201bc01d12b500ce00e89e28057254c00ec0050039007e2a18f2f1bce37da00bc24d049e0462008c04f020e2b6c084400d800a05d483d851d08260902005cb03020900260b2811d024a15345034005805602d40678009001a281c501884f001600dc002883b10920f248ec8b030066263c0968183092d0016006800513ce002442782ef140e280c34480370d02186c00885f70fee200c00f89271606039c7a48d6910721f9c8db89ff131a2762008c00d016a267a006c00d005601144d48017006e0034015899b008a26a44cc80110bee2bc4476899d0a9600fa022c037001a00ac022899d1dfe09ba022c00d0056158c02280370016147c0678e9d010a35f2022c00d1f1200ae01b90e1225a468c02d400d8012003200fc07b00150036005807b006e007c4f18365003224bc46388c3081e003421085f70a820e9c022883b02ee0154914401f806e17dc00f8381124200142a888ed1245007e01b85f7003e00ac3428eff01063b5c4b581f713ad00ae01b8365000a00aa00fc0370bee073c4a18083000a251200bc0d1026d002e004800a801b00144f8400b801602d4002818c80170034852800d005e00dc2fb85450ff2) (ReplayFast.packedGroup 6 0x3942bb808709c60912004c00500060dfc8d382ef03d2000406280090042006c03a806b02610026002822b046d001e002800306fe469c0f480010516109411f828701320314116801b00ae00a2001c001000a000c0278009040207a42138127001e001c8cc8277089a0754082842304ce15dc03c85af00ca08dc0608505023e138c00b905701f2035c03b400f8012001c002820103d2109c13b844d03aa108c2bb8079046e06842718742800f001400180b5001207a406280eb0182005c2bb8563046e08ac00686650a3a03b406d91a70b0a001c14880a904c5000e0008003000a0004007800903d208041c480230336089c8cc854b01a6280c4938f5b13b1008e1c48383004602d4069899f124e40dc4a44023800a0e0c1028007042a086411c80ab082a161410680f704ad000605a800080430134404400f8012147c0078013002e147c000800900420024007851f0002000c1c48023007e01142ff88e50065008e002801305de147c00081e90aee08dc2a58563001a08ac0e2851d1dd6036c727899b1246161481b80071289004e002851f000207a404780af002603440a08eea804300140f48140802f0014177800103d204e400b80230a36146400d80c507a61132007c51f0002076a004c0b50002076c010800f005e002405a802b01a6364c4198d8d006900ae00480210d02003c26480368043003c0178009016a03c4030400f805e00242fe80b5001e01844fc8a03244227b404189de801f002405a802f001e267c02d8e191331003e0048021005e02d4016922100ce00ac069800f00f900ae0048681005e17f405a922100ce1b4441d8021007600fc02f817703ee4534015838f049e065404e403b80121a0401785fd016a488403386d1106636343ec8021001e20a4079402d805e002405a805513e638644eb4021816a00040758021005a00c64b7899d011627e2016c0b5000203ac055802f003a023c02c8008804302d400080eb0156023c01780090bfa48840688083016d0046910810d020a013c0fb802d0086049a004c0112442043405a817d00120412008c02f016a04140278001011203e4018800307060e240b880c102520044300824d004100462bd8010806f00bc70180b5009500d670589d8804b121c294401f800a06d42bb4017800a08da008c0e10269002607f804f1262049a000c0010012004400f880b002e0302010c1270c4e1084403803c803f007c1c78034803f007c1bf922101f2121c6d181770081007e027922101f2052c3148787108a384c424876f00620a340ae802101aa007a010c24b070604e46d481e11b46069c0bb80b32002173c13a401f809e488407c86290f0e2124146815d049604a47b380ef1da200ba00bc0050012488409c81fb0042162400f890a80230004082400980020414000803b018200240008011006e0102008c01700020044004817d004a07dc00885210002013c00481c500a21b7a012c52102ee013c0b986e1108e011c00281e90732158c51881d4802f001401d8001002200240be820103d2109c217807b009e120402081770a4a14840128173024e1b844248847108a1edc3e287890252005c0298563004e28c42b980cb01ba06840d2844d0a0a117c23080df02460dfc1e083f708e60db43de86670fca12c42a44053809e05cc3708051908e011e00287c901fe03e4086828102c22702013c563019d009600880010012120402085210cea011c0fb804f1e22211c2908679074a009c07c87e70f9219d4012810b1fa204ba023c04f0286041c79988470f921f9c0fb83a51fa2051a020c04f024e15442108972807700440be8005040207a42138f010176097c13f4037890a0432004c00100120e3c000802d1e3607dc031402d871e0354056838303d900261c78009005a00d68c680d4805b035c1c7804f1e36018c1778127084200f44228e130a620434027803d108e1f9c4228063038a00b41b580ff228a1a0c8db8134805b013c01e88470fce1f240e2813f027a1a0c28391b703750046000804f005a44b401a806303ee071400889b7024d00d6016912d0002013c01a831d03ee035c0e28011001200dc36f8ee1028e050c42387c30a0e1f240c7913e806b013c02e8adf035100b601a8001231a03540168563009e011c6ab4037809e2b7c3718689021d00d61c7802d0ac61324000804f02e600dc0388035063a05442a884210242338463a87b7162a39f201bc0050ac60e0c0c380bb00da215c82a8053062215ca01ac001024d00b6000804f01ae0714371812680030014000803b05de00b40ff8926805b00040698a030d1200ec852899f005a1be44f382ef206e3d244a48839106607dc1d287e71b1a27cc03f90ff145900b601d90a5000200b409c8da3034e0a340bb80b31606249c01a8037133d00d6002803b214a0a34177802d103a00040698681004200d201dc0010076202c055403b800a0004069802d13ce02ac4b890e100da3c04066818705fa02ec710892704c221142ff870900d21fe2000c051008200ec0008541007d00ee0028041011e0bbc85281ff00310006020802d011e00140308f3710661f6407487e3084220ec00082ef0076188c0ff804480830014042804100a200b4040823b005e024405080d081230014028804101020bbc0ff40819256248c3448080810b010402890e1214a))) (q (q (ReplayFast.packedGroup 4 0x1d0428a800c801f0014001837f0012469c17780070002003c07d806b150e024c85f827c801f0014001837f0012469c000800f017a0044132813080230014001837f001e028c6d18007016a05f40528ec1017a00248d382ef0002062c049804d00e601bc57480d90cca0052007c0050002001c15c80c90af209c40988f6100120bbc001837f001e097400988090632161404a8501001a007c6d18379069d003e00280b50002001c15c80c90af204c42d7800900060dfc1d2801310120044007922102f9004e0028001000e0ae42bc806502623d84001837f0012469c09c81970026009c00687408027001409c82ef012a0c3c5749078802300141c780b500060004032801906fe202406c83510d12003c91080110a7a00e2007c00100060dfc006801f0366368a004c0b3000e00bc000808f015e03ac06080b501560074004800f244202c400080eb016a02ac059808f015e0304003802f003a0024007922101a2000c0f18ec4801f0004075803080130014003802f083e17f40008003090e3a042a780250f6203644d2870b08c6212c13d8e63129d001e0008003000e03ac0608009018e004c05a8b0280130014003820103d2109c000800306fe09dc226842304ce01e42c2808c800f001400081e900060dfc17791a7000e005c0048fa103aa) (ReplayFast.packedGroup 3 0x3c09980930af2001400581ad03de003c099801b01260024003802f000200462098b36801f000c1bf8009034d002e002800900060dfc007800b050a07c47ca8092801702d4002800306fe003c0368019000e00bc00580110182386405b4011800a000c1bf800f031606d417791a7009a006c0fa8312801f0014001837f001200041388269001e0bc41778007005e026c05a801d04d9003e00280010262000c1bf8009001a095400781010aee06c40d2400b8016000a007c073003601240998314801b00042bc400980120bbc007815b000a000c1bf8009234e003c06183a30036024c05f82ef000e000467b8579103a)) (q (ReplayFast.packedGroup 2 0x2c00480070002000c1bf800d031601b459381330126095c035823d05de026c04b80711661003600085790a0a000c1bf80070016003c0068b27026604e40918009005e000428e80b5166e05f41e08ee715ca35d459d8399087203ac060809f01a100360048007005e0004008800c801f00140058001035a) (ReplayFast.packedGroup 0 0x5001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26725 : (runProg 6 (evenMask 217) (s26725,get4 s26725 0) p26725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u90 Z2981 90) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s26725 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R (R Z5628 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1834 4),Z7123,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z165 68),(R (R Z4372 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1121,Z6129,Z1121,Z1121⟩,⟨Z2083,(R (R Z7306 u64 64) u80 80),Z2083,Z2083⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z384 u80 80),Z4636,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u90 Z1315 90),Z6742,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2240,(R Z7587 u64 64),Z2240,Z2240⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5456 u103 103),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1509,(R Z7000 u64 64),Z1509,Z1509⟩,⟨(R u114 Z2598 114),(R Z7852 u64 64),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3839,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5714 u103 103) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),Z7158,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z202 65),(R (R Z4438 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,(R Z6388 u110 110),Z1157,Z1157⟩,⟨Z2138,(R Z7425 u80 80),Z2138,Z2138⟩,(R u121 Z3038 121)⟩,⟨⟨Z436,(R (R (R Z5116 u32 32) u96 96) u103 103),Z436,Z436⟩,⟨Z1346,Z6821,Z1346,Z1346⟩,⟨Z2299,(R Z7666 u64 64),Z2299,Z2299⟩,Z3378⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5516 u32 32) u96 96),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1594,Z7034,Z1594,Z1594⟩,Z2649,Z3639⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5758 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1948,(R Z7197 u80 80),Z1948,Z1948⟩,(R Z2881 u64 64)⟩,⟨⟨(R u78 Z263 78),(R (R Z4464 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1179,Z6533,Z1179,Z1179⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7460 u64 64) u80 80),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z517,(R (R Z5235 u32 32) u96 96),Z517,Z517⟩,⟨Z1386,Z6887,Z1386,Z1386⟩,⟨Z2354,(R (R Z7729 u64 64) u110 110),Z2354,Z2354⟩,Z3427⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5586,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1712,(R Z7068 u80 80),Z1712,Z1712⟩,(R u114 Z2696 114),Z3696⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4184,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1069 117),(R Z5814 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2003,Z7246,Z2003,Z2003⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z335 4),(R Z4550 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1231,(R Z6676 u110 110),Z1231,Z1231⟩,⟨Z2220,(R (R Z7483 u80 80) u110 110),Z2220,Z2220⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z560 4),Z5305,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1423 90),(R Z6935 u80 80),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 Z2433 112),(R Z7819 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3495⟩,⟨⟨Z864,(R (R (R Z5606 u32 32) u96 96) u103 103),Z864,Z864⟩,⟨Z1788,Z7095,Z1788,Z1788⟩,(R u117 Z2737 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3805,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z950,(R (R Z5643 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1848 68),(R Z7136 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u68 Z169 68),(R Z4411 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1125,Z6193,Z1125,Z1125⟩,⟨(R u57 Z2102 57),(R Z7361 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z398 1),Z4706,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1322 90),(R Z6747 u64 64),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2256,Z7612,Z2256,Z2256⟩,Z3331⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5472,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u90 (R u78 Z1543 78) 90),(R Z7018 u110 110),(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,(R (R u114 (R Z2608 u113 113) 114) u122 122),Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R (R Z5722 u103 103) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z7165,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z212 65),(R (R Z4450 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1162,(R Z6436 u110 110),Z1162,Z1162⟩,⟨Z2154,(R (R Z7430 u80 80) u110 110),Z2154,Z2154⟩,(R Z3050 u124 124)⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R (R Z5123 u32 32) u96 96),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1363,Z6826,Z1363,Z1363⟩,⟨Z2316,Z7675,Z2316,Z2316⟩,Z3386⟩,⟨⟨(R u79 Z742 79),(R (R Z5520 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u79 Z1598 79),Z7039,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R Z2662 u113 113),Z3645⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z1023,Z5766,Z1023,Z1023⟩,⟨Z1966,(R (R Z7201 u64 64) u80 80),Z1966,Z1966⟩,Z2895⟩,⟨⟨Z277,(R (R Z4468 u32 32) u96 96),Z277,Z277⟩,⟨Z1186,Z6549,Z1186,Z1186⟩,⟨Z2189,(R Z7468 u80 80),Z2189,Z2189⟩,(R Z3179 u64 64)⟩,⟨⟨Z529,(R (R Z5239 u32 32) u96 96),Z529,Z529⟩,⟨Z1390,(R Z6897 u110 110),Z1390,Z1390⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7758 u64 64),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3443⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5590 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1743,(R Z7076 u80 80),Z1743,Z1743⟩,(R Z2717 u124 124),Z3719⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4204 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z5836 u124 124),Z1087,Z1087⟩,⟨Z2040,Z7272,Z2040,Z2040⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z345 4),(R Z4580 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z6712 u64 64),Z1235,Z1235⟩,⟨Z2225,(R (R Z7487 u64 64) u80 80),Z2225,Z2225⟩,Z3245⟩,⟨⟨(R u4 Z566 4),(R (R Z5431 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1453,(R Z6943 u80 80),Z1453,Z1453⟩,⟨(R u79 Z2446 79),Z7824,(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3503⟩,⟨⟨(R (R Z890 u26 26) u50 50),(R (R Z5612 u32 32) u96 96),(R (R Z890 u26 26) u50 50),(R (R Z890 u26 26) u50 50)⟩,⟨(R Z1813 u103 103),(R Z7106 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2744 117),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R (R Z5647 u32 32) u96 96) u124 124),Z958,Z958⟩,⟨(R u68 Z1857 68),Z7146,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u68 Z173 68),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,(R Z6328 u80 80),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z7405 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z415 65),(R Z4727 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1331 90),(R Z6782 u80 80),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2268 u48 48),(R Z7622 u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3352⟩,⟨⟨(R u79 Z637 79),Z5479,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1564,(R Z7023 u110 110),Z1564,Z1564⟩,Z2613,Z3596⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R (R Z5729 u103 103) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,(R Z7171 u64 64),Z1933,Z1933⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z4456 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1167,(R Z6477 u110 110),Z1167,Z1167⟩,⟨Z2160,(R Z7438 u80 80),Z2160,Z2160⟩,(R Z3073 u64 64)⟩,⟨⟨(R u90 Z476 90),Z5136,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1372,(R Z6855 u64 64),Z1372,Z1372⟩,⟨Z2321,(R (R Z7684 u64 64) u110 110),Z2321,Z2321⟩,Z3413⟩,⟨⟨(R u79 Z746 79),Z5542,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u1 Z1663 1),Z7047,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2671,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3934,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5786 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1975 u110 110),Z7224,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2904⟩,⟨⟨(R Z303 u15 15),Z4498,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1203 u32 32),(R Z6565 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,(R (R Z7473 u64 64) u80 80),Z2198,Z2198⟩,Z3183⟩,⟨⟨(R u79 Z538 79),(R (R Z5245 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1394,Z6904,Z1394,Z1394⟩,⟨Z2415,(R Z7768 u64 64),Z2415,Z2415⟩,Z3471⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z5596 u32 32) u96 96),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u114 Z1752 114),(R Z7080 u80 80),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u53 Z2725 53),Z3727⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4318 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1096,(R Z5872 u124 124),Z1096,Z1096⟩,⟨(R Z2055 u48 48),(R Z7282 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z352 4),Z4590,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6725,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2232,(R Z7538 u64 64),Z2232,Z2232⟩,Z3259⟩,⟨⟨(R u68 Z586 68),(R (R Z5435 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,Z6964,Z1472,Z1472⟩,⟨(R u112 Z2497 112),Z7834,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3534⟩,⟨⟨(R u90 Z901 90),(R (R Z5616 u32 32) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1817 u103 103),Z7111,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u117 Z2751 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R (R (R Z5651 u32 32) u96 96) u124 124),Z967,Z967⟩,⟨(R u68 Z1863 68),Z7153,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u1 Z180 1),(R (R Z4432 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1141,(R (R Z6345 u64 64) u80 80),Z1141,Z1141⟩,⟨(R u121 Z2126 121),(R Z7411 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z424 65),Z5071,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R Z6790 u80 80),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u112 Z2279 112),(R Z7651 u64 64),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3359⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1574 u15 15) u32 32),Z7028,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2639,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5750 u103 103) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1940,(R Z7190 u80 80),Z1940,Z1940⟩,Z2859⟩,⟨⟨Z251,(R (R (R Z4460 u32 32) u96 96) u124 124),Z251,Z251⟩,⟨Z1175,(R Z6491 u64 64),Z1175,Z1175⟩,⟨Z2166,(R (R Z7443 u64 64) u80 80),Z2166,Z2166⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u90 (R u78 Z485 78) 90),Z5185,(R u90 (R u78 Z485 78) 90),(R u90 (R u78 Z485 78) 90)⟩,⟨Z1376,(R Z6873 u64 64),Z1376,Z1376⟩,⟨(R Z2345 u110 110),(R Z7696 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3420⟩,⟨⟨(R u79 Z750 79),Z5557,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1698 65),Z7056,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2684,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4139 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5793 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1986,Z7236,Z1986,Z1986⟩,Z2908⟩,⟨⟨(R u79 Z315 79),(R Z4514 u103 103),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1221,(R Z6652 u64 64),Z1221,Z1221⟩,⟨Z2213,(R Z7477 u80 80),Z2213,Z2213⟩,Z3211⟩,⟨⟨(R u4 Z551 4),(R Z5267 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1418 u26 26),(R Z6916 u64 64),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7801,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3488⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z7089,Z1771,Z1771⟩,(R u53 Z2731 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4359 u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,Z6068,Z1110,Z1110⟩,⟨(R u112 Z2071 112),Z7290,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z367 68),(R Z4610 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),Z6734,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,(R Z7577 u64 64),Z2236,Z2236⟩,Z3292⟩,⟨⟨Z618,(R (R Z5441 u32 32) u96 96),Z618,Z618⟩,⟨Z1497,Z6976,Z1497,Z1497⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z7841 u64 64),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3575⟩,⟨⟨Z917,(R (R (R Z5622 u32 32) u96 96) u124 124),Z917,Z917⟩,⟨(R u4 Z1827 4),Z7115,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2756 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3800,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R (R Z5629 u32 32) u96 96) u124 124),Z940,Z940⟩,⟨(R u4 Z1836 4),(R Z7124 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 (R u114 Z2780 114) 117)⟩,⟨⟨(R u68 Z166 68),Z4374,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1122,Z6148,Z1122,Z1122⟩,⟨(R u57 Z2086 57),Z7337,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2949 57)⟩,⟨⟨Z387,(R Z4638 u124 124),Z387,Z387⟩,⟨(R u90 Z1316 90),Z6743,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2241,Z7588,Z2241,Z2241⟩,Z3317⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5462 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u90 (R u78 Z1532 78) 90),(R Z7015 u64 64),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,(R u114 Z2599 114),Z3586⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5715 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z7160,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z206 65),(R (R Z4439 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R Z6400 u64 64),Z1158,Z1158⟩,⟨Z2147,(R Z7427 u80 80),Z2147,Z2147⟩,(R u121 Z3039 121)⟩,⟨⟨Z440,(R (R Z5117 u32 32) u96 96),Z440,Z440⟩,⟨Z1347,Z6822,Z1347,Z1347⟩,⟨Z2302,Z7667,Z2302,Z2302⟩,Z3382⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5517 u32 32) u96 96),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u79 Z1595 79),(R Z7035 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2659,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),Z5759,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,(R (R Z7198 u80 80) u110 110),Z1950,Z1950⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z268 78),(R (R Z4465 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1180,Z6537,Z1180,Z1180⟩,⟨(R Z2186 u122 122),(R Z7462 u80 80),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5236 u32 32) u96 96) u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1387,Z6889,Z1387,Z1387⟩,⟨Z2356,(R Z7740 u64 64),Z2356,Z2356⟩,Z3428⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R (R Z5587 u32 32) u96 96) u103 103),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1734,(R Z7070 u80 80),Z1734,Z1734⟩,Z2699,Z3707⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4188,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1070,(R Z5815 u124 124),Z1070,Z1070⟩,⟨Z2030,Z7248,Z2030,Z2030⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z339 4),Z4554,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1232 u96 96),(R (R Z6697 u64 64) u110 110),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2221,(R (R Z7484 u80 80) u110 110),Z2221,Z2221⟩,Z3237⟩,⟨⟨(R u4 Z561 4),(R Z5310 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6939 u80 80),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z7820,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,Z3498⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5607 u32 32) u96 96) u103 103),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1789,Z7100,Z1789,Z1789⟩,(R u117 Z2739 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z952,(R (R (R Z5644 u32 32) u96 96) u124 124),Z952,Z952⟩,⟨(R u68 Z1851 68),Z7139,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u114 Z2784 114) 117)⟩,⟨⟨(R u68 Z170 68),(R (R Z4422 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1126,Z6253,Z1126,Z1126⟩,⟨(R u121 Z2112 121),(R Z7387 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z401 1),Z4718,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1325 90),(R Z6749 u80 80),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2258,Z7615,Z2258,Z2258⟩,Z3337⟩,⟨⟨(R u78 Z631 78),Z5473,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z7019,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,(R u114 (R Z2609 u113 113) 114),Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5723 u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),(R Z7166 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z213 65),(R (R Z4451 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1163,(R Z6448 u64 64),Z1163,Z1163⟩,⟨Z2157,(R Z7431 u80 80),Z2157,Z2157⟩,Z3060⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R (R Z5124 u32 32) u96 96) u124 124),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1364,(R Z6828 u64 64),Z1364,Z1364⟩,⟨Z2318,Z7676,Z2318,Z2318⟩,Z3388⟩,⟨⟨(R u79 Z743 79),(R Z5532 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u79 Z1599 79),Z7041,(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R Z2663 u113 113),Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5767,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1971 u110 110),Z7213,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2901⟩,⟨⟨Z281,(R Z4470 u103 103),Z281,Z281⟩,⟨Z1189,(R Z6553 u110 110),Z1189,Z1189⟩,⟨Z2191,(R Z7469 u80 80),Z2191,Z2191⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 Z531 79),(R (R Z5242 u32 32) u96 96),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1391,Z6899,Z1391,Z1391⟩,⟨Z2401,(R Z7762 u64 64),Z2401,Z2401⟩,Z3445⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5593 u32 32) u96 96),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u114 Z1744 114),(R Z7077 u80 80),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2721 53),Z3721⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4220,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z5837,Z1088,Z1088⟩,⟨Z2042,Z7275,Z2042,Z2042⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z346 4),Z4584,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z6713,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2226,(R (R Z7488 u64 64) u80 80),Z2226,Z2226⟩,Z3246⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1459,(R Z6944 u80 80),Z1459,Z1459⟩,⟨(R u112 Z2485 112),(R Z7827 u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3505⟩,⟨⟨(R u90 Z892 90),(R (R Z5613 u32 32) u96 96),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R Z1814 u103 103),Z7107,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2745 117),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,(R (R Z5648 u32 32) u96 96),Z961,Z961⟩,⟨(R u68 Z1859 68),Z7150,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u68 Z174 68),(R (R Z4429 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R (R Z6333 u80 80) u110 110),Z1134,Z1134⟩,⟨(R u121 Z2121 121),(R Z7408 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z6786 u80 80),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u112 Z2269 112),(R (R Z7629 u64 64) u110 110),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3353⟩,⟨⟨(R u79 Z638 79),Z5501,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1566,Z7024,Z1566,Z1566⟩,Z2623,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5730 u103 103),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,(R Z7172 u64 64),Z1935,Z1935⟩,(R u117 Z2843 117)⟩,⟨⟨Z228,(R (R (R Z4457 u32 32) u96 96) u124 124),Z228,Z228⟩,⟨Z1169,(R Z6480 u110 110),Z1169,Z1169⟩,⟨Z2161,(R Z7439 u80 80),Z2161,Z2161⟩,(R Z3074 u64 64)⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R Z5146 u103 103),(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1373,Z6857,Z1373,Z1373⟩,⟨Z2334,(R Z7686 u64 64),Z2334,Z2334⟩,Z3415⟩,⟨⟨(R u79 Z747 79),Z5549,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1689 65),Z7048,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2672,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3958,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5787 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u110 110),Z7227,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2905⟩,⟨⟨Z304,(R Z4502 u124 124),Z304,Z304⟩,⟨Z1212,(R Z6567 u64 64),Z1212,Z1212⟩,⟨Z2207,(R Z7474 u80 80),Z2207,Z2207⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z543,(R (R Z5246 u32 32) u96 96),Z543,Z543⟩,⟨Z1403,Z6910,Z1403,Z1403⟩,⟨Z2418,(R Z7781 u64 64),Z2418,Z2418⟩,Z3472⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5597 u32 32) u96 96),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u114 Z1755 114),(R (R Z7081 u64 64) u80 80),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u53 Z2726 53),Z3729⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4320 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,Z5914,Z1098,Z1098⟩,⟨(R Z2056 u48 48),(R Z7286 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z353 4),Z4602,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6730 u64 64),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2233,(R Z7556 u64 64),Z2233,Z2233⟩,Z3260⟩,⟨⟨(R u68 Z587 68),(R (R Z5438 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,Z6965,Z1473,Z1473⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z7837 u110 110),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3540⟩,⟨⟨(R u114 Z903 114),(R (R Z5617 u32 32) u96 96),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1818,Z7112,Z1818,Z1818⟩,(R u117 (R Z2752 u113 113) 117),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,(R (R Z5652 u32 32) u96 96),Z968,Z968⟩,⟨(R u68 Z1864 68),Z7155,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u1 Z181 1),(R (R Z4433 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1146,(R (R Z6348 u64 64) u80 80),Z1146,Z1146⟩,⟨(R u121 Z2128 121),(R Z7417 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z5089 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z6791 u80 80),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u112 Z2281 112),(R Z7659 u64 64),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3373⟩,⟨⟨(R u78 Z686 78),(R (R Z5511 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1590,(R Z7030 u64 64),Z1590,Z1590⟩,Z2645,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5751 u103 103) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1942,(R Z7191 u80 80),Z1942,Z1942⟩,Z2872⟩,⟨⟨(R Z254 u14 14),(R (R Z4461 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1176,(R Z6492 u64 64),Z1176,Z1176⟩,⟨Z2171,(R (R Z7452 u64 64) u80 80),Z2171,Z2171⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z493,(R Z5190 u124 124),Z493,Z493⟩,⟨Z1377,(R (R Z6880 u64 64) u110 110),Z1377,Z1377⟩,⟨(R Z2346 u110 110),Z7699,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3422⟩,⟨⟨(R u79 Z751 79),(R Z5563 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1700 65),Z7062,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2690 u50 50),Z3689⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4140 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z5794,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1995,(R Z7237 u64 64),Z1995,Z1995⟩,Z2909⟩,⟨⟨(R u79 Z321 79),(R Z4518 u103 103),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1224,(R Z6657 u110 110),Z1224,Z1224⟩,⟨Z2215,(R (R Z7478 u64 64) u80 80),Z2215,Z2215⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z554 4),Z5276,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1419 u32 32),(R Z6931 u64 64),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2428 112),(R Z7807 u64 64),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,Z7092,Z1777,Z1777⟩,(R u53 Z2732 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4369 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,(R Z6088 u110 110),Z1114,Z1114⟩,⟨(R u112 Z2073 112),(R Z7295 u80 80),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z372 68),Z4614,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),Z6736,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z7578,Z2237,Z2237⟩,(R u112 Z3293 112)⟩,⟨⟨Z619,(R (R Z5442 u32 32) u96 96),Z619,Z619⟩,⟨Z1498,(R Z6981 u64 64),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7845 u64 64) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3579⟩,⟨⟨Z926,(R (R Z5623 u32 32) u96 96),Z926,Z926⟩,⟨(R u4 Z1828 4),Z7116,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2757 53),Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3801,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z941,(R (R Z5630 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1837 4),Z7126,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2781 117)⟩,⟨⟨(R u68 Z167 68),(R Z4378 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1123,Z6164,Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R Z7342 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z389 1),Z4646,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1317 90),Z6745,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,(R Z7596 u64 64),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5464,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u78 Z1534 78),Z7016,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u114 Z2602 114),Z3587⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z5716 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z7161,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z207 65),(R (R Z4440 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1160,Z6409,Z1160,Z1160⟩,⟨Z2149,(R Z7428 u80 80),Z2149,Z2149⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z5118 u32 32) u96 96),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1349,Z6823,Z1349,Z1349⟩,⟨Z2304,(R Z7672 u64 64),Z2304,Z2304⟩,Z3384⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R Z5518 u32 32) u96 96) u124 124),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u79 Z1596 79),(R Z7036 u64 64),(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R Z2660 u113 113),Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),Z5760,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R Z7199 u80 80),Z1954,Z1954⟩,(R Z2885 u64 64)⟩,⟨⟨(R u78 Z269 78),(R (R Z4466 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1181,Z6541,Z1181,Z1181⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7466 u80 80),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z525 79),(R (R Z5237 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1388,Z6890,Z1388,Z1388⟩,⟨Z2365,(R Z7747 u64 64),Z2365,Z2365⟩,Z3430⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z5588 u32 32) u96 96),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R Z1735 u50 50),(R Z7071 u80 80),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u114 Z2704 114),Z3710⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4196,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1076,Z5816,Z1076,Z1076⟩,⟨Z2033,(R Z7256 u64 64),Z2033,Z2033⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z340 4),Z4558,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1233 u96 96),(R (R Z6700 u64 64) u110 110),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2222,(R (R (R Z7485 u64 64) u80 80) u110 110),Z2222,Z2222⟩,Z3243⟩,⟨⟨(R u4 Z563 4),(R (R Z5418 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,(R Z6940 u80 80),Z1447,Z1447⟩,⟨(R u112 (R u79 Z2437 79) 112),Z7821,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,Z3500⟩,⟨⟨(R (R Z888 u26 26) u50 50),(R (R Z5608 u32 32) u96 96),(R (R Z888 u26 26) u50 50),(R (R Z888 u26 26) u50 50)⟩,⟨Z1791,Z7101,Z1791,Z1791⟩,(R u117 Z2740 117),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3808,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z954,(R (R Z5645 u32 32) u96 96),Z954,Z954⟩,⟨(R u68 Z1853 68),Z7143,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u114 Z2785 114) 117)⟩,⟨⟨(R u68 Z171 68),(R (R Z4424 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1127,(R Z6277 u110 110),Z1127,Z1127⟩,⟨(R u121 Z2115 121),(R Z7397 u64 64),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z402 1),(R Z4722 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1326 90),Z6752,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2264 u48 48),(R Z7617 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3341⟩,⟨⟨(R u78 Z634 78),Z5476,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1546 78),Z7020,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R (R u114 (R Z2610 u113 113) 114) u122 122),Z3594⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5727 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u103 103),(R Z7168 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u65 Z214 65),(R (R Z4452 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1164,Z6453,Z1164,Z1164⟩,⟨Z2158,(R Z7432 u80 80),Z2158,Z2158⟩,Z3067⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R Z5125 u32 32) u96 96),(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1367,Z6834,Z1367,Z1367⟩,⟨Z2319,(R Z7677 u64 64),Z2319,Z2319⟩,Z3390⟩,⟨⟨(R u79 Z744 79),(R Z5534 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1601 u96 96),Z7042,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2665 u113 113),Z3649⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z5781,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1972 u110 110),Z7217,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2902⟩,⟨⟨Z291,Z4478,Z291,Z291⟩,⟨Z1195,Z6557,Z1195,Z1195⟩,⟨Z2194,(R Z7471 u80 80),Z2194,Z2194⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 Z532 79),(R (R Z5243 u32 32) u96 96),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1392,(R Z6900 u64 64),Z1392,Z1392⟩,⟨Z2412,(R (R Z7765 u64 64) u110 110),Z2412,Z2412⟩,Z3469⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z5594 u32 32) u96 96),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u114 Z1746 114),(R (R Z7078 u80 80) u110 110),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u53 Z2722 53),Z3722⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4224,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z5866 u124 124),Z1090,Z1090⟩,⟨Z2046,Z7280,Z2046,Z2046⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z347 4),Z4586,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),(R Z6716 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2228,(R Z7511 u64 64),Z2228,Z2228⟩,Z3247⟩,⟨⟨(R u68 Z580 68),(R (R Z5433 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,(R (R Z6945 u64 64) u80 80),Z1469,Z1469⟩,⟨(R u112 Z2486 112),Z7830,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3506⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5614 u32 32) u96 96) u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1815,Z7109,Z1815,Z1815⟩,(R u117 Z2749 117),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R (R Z5649 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1860 68),(R Z7151 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2789 117)⟩,⟨⟨Z175,(R (R Z4430 u32 32) u96 96),Z175,Z175⟩,⟨Z1135,(R (R Z6336 u80 80) u110 110),Z1135,Z1135⟩,⟨(R u121 Z2123 121),(R Z7409 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z421 65),Z4732,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z6787 u80 80),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u112 Z2273 112),Z7641,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3355⟩,⟨⟨(R u79 Z640 79),Z5508,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1568,Z7025,Z1568,Z1568⟩,Z2634,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z5745 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z7188 u80 80),Z1937,Z1937⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1172,Z6481,Z1172,Z1172⟩,⟨Z2162,(R (R Z7440 u80 80) u110 110),Z2162,Z2162⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z479 78),Z5163,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1374,Z6861,Z1374,Z1374⟩,⟨(R Z2342 u110 110),(R Z7687 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3417⟩,⟨⟨(R u79 Z748 79),Z5550,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1692 65),Z7051,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2674,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4137 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z5788,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,Z7230,Z1982,Z1982⟩,Z2906⟩,⟨⟨(R Z306 u15 15),Z4506,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1215,(R Z6568 u64 64),Z1215,Z1215⟩,⟨Z2210,(R (R Z7475 u80 80) u110 110),Z2210,Z2210⟩,(R Z3206 u122 122)⟩,⟨⟨Z546,(R Z5263 u103 103),Z546,Z546⟩,⟨Z1404,Z6911,Z1404,Z1404⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7786 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3473⟩,⟨⟨Z811,(R (R (R Z5598 u32 32) u96 96) u103 103),Z811,Z811⟩,⟨Z1760,Z7082,Z1760,Z1760⟩,(R u53 Z2728 53),Z3730⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4330,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,Z5989,Z1101,Z1101⟩,⟨(R u112 Z2067 112),(R Z7287 u110 110),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z361 68),Z4606,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6731,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2234,Z7567,Z2234,Z2234⟩,Z3261⟩,⟨⟨(R u68 Z592 68),(R (R Z5439 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,Z6968,Z1495,Z1495⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R (R Z7839 u64 64) u110 110),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3546⟩,⟨⟨(R u114 (R u90 Z905 90) 114),(R (R Z5620 u32 32) u96 96),(R u114 (R u90 Z905 90) 114),(R u114 (R u90 Z905 90) 114)⟩,⟨(R u4 Z1822 4),Z7113,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2753,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5669 u124 124),Z969,Z969⟩,⟨(R u53 Z1874 53),Z7156,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u1 Z182 1),(R (R Z4434 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1151,Z6361,Z1151,Z1151⟩,⟨Z2131,(R Z7421 u80 80),Z2131,Z2131⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5102 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,(R (R Z6792 u64 64) u80 80),Z1341,Z1341⟩,⟨(R Z2292 u124 124),Z7661,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3375⟩,⟨⟨(R u78 Z695 78),(R (R Z5512 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u79 Z1591 79),(R Z7031 u110 110),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2646,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5752 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1944,(R Z7195 u80 80),Z1944,Z1944⟩,Z2878⟩,⟨⟨(R u78 Z256 78),(R (R Z4462 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1177,Z6493,Z1177,Z1177⟩,⟨Z2177,(R Z7455 u80 80),Z2177,Z2177⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z514 u15 15),(R (R Z5209 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1381,(R Z6882 u64 64),Z1381,Z1381⟩,⟨Z2347,(R Z7704 u64 64),Z2347,Z2347⟩,Z3424⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z5564,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u65 Z1703 65),Z7066,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u114 Z2693 114),Z3690⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4156,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z5810,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1998,Z7238,Z1998,Z1998⟩,Z2910⟩,⟨⟨(R Z330 u103 103),(R Z4522 u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1229 u96 96),(R Z6660 u110 110),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2216,(R Z7481 u80 80),Z2216,Z2216⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z555 4),Z5283,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z6932 u80 80),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u112 Z2430 112),(R (R Z7814 u64 64) u110 110),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3491⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z7093,Z1782,Z1782⟩,(R u53 Z2735 53),Z3737⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4370 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1115,(R Z6100 u64 64),Z1115,Z1115⟩,⟨(R u112 Z2076 112),(R Z7301 u80 80),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z373 68),Z4616,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z6737,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z7582,Z2238,Z2238⟩,(R u112 Z3298 112)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5451 u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1499,Z6986,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7850 u64 64) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3582⟩,⟨⟨Z928,(R (R Z5624 u32 32) u96 96),Z928,Z928⟩,⟨(R u4 Z1831 4),(R Z7117 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2761 53),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z943,(R (R Z5631 u32 32) u96 96),Z943,Z943⟩,⟨(R u4 Z1838 4),(R Z7127 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2782 117)⟩,⟨⟨(R u68 Z168 68),Z4406,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1124,(R Z6168 u64 64),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z7352 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2999⟩,⟨⟨(R u1 Z392 1),(R Z4699 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1319 90),Z6746,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2245,Z7599,Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5471,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u78 Z1536 78),Z7017,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R (R u114 (R Z2607 u113 113) 114) u122 122),Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5721 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R Z7162 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z208 65),(R (R Z4449 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1161,Z6416,Z1161,Z1161⟩,⟨Z2151,(R Z7429 u80 80),Z2151,Z2151⟩,(R u121 Z3041 121)⟩,⟨⟨(R Z462 u14 14),(R (R Z5119 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R Z6825 u110 110),Z1358,Z1358⟩,⟨Z2308,(R Z7674 u110 110),Z2308,Z2308⟩,Z3385⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5519 u32 32) u96 96),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1597,(R Z7038 u80 80),Z1597,Z1597⟩,(R Z2661 u113 113),Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5765 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R Z7200 u80 80),Z1963,Z1963⟩,Z2890⟩,⟨⟨(R u78 Z274 78),(R (R Z4467 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1182,Z6545,Z1182,Z1182⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z7467 u64 64) u80 80),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3158⟩,⟨⟨(R u79 Z526 79),(R (R Z5238 u32 32) u96 96),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1389,Z6895,Z1389,Z1389⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7753 u64 64),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3441⟩,⟨⟨(R u79 Z757 79),(R (R Z5589 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u50 50),(R Z7075 u80 80),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u114 Z2705 114),Z3718⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4202 u32 32) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1079,Z5830,Z1079,Z1079⟩,⟨Z2036,Z7259,Z2036,Z2036⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z341 4),Z4572,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1234 u96 96),(R Z6708 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2224,(R Z7486 u80 80),Z2224,Z2224⟩,Z3244⟩,⟨⟨(R u4 Z564 4),Z5422,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,(R Z6941 u80 80),Z1450,Z1450⟩,⟨(R u79 Z2443 79),(R Z7822 u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3501⟩,⟨⟨(R (R Z889 u26 26) u50 50),(R (R Z5609 u32 32) u96 96),(R (R Z889 u26 26) u50 50),(R (R Z889 u26 26) u50 50)⟩,⟨Z1805,Z7105,Z1805,Z1805⟩,(R u117 Z2741 117),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R Z5646 u32 32) u96 96),Z956,Z956⟩,⟨(R u68 Z1854 68),(R Z7144 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 (R u114 Z2786 114) 117)⟩,⟨⟨(R u68 Z172 68),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1128,(R Z6309 u80 80),Z1128,Z1128⟩,⟨(R u121 Z2117 121),(R Z7404 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z405 1),(R Z4724 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1328 90),(R Z6781 u80 80),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2267 u48 48),Z7620,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3351⟩,⟨⟨(R u78 Z635 78),(R Z5478 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1553,(R Z7021 u64 64),Z1553,Z1553⟩,(R (R u114 (R Z2611 u113 113) 114) u122 122),Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5728 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z7170,Z1924,Z1924⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4454 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1165,Z6460,Z1165,Z1165⟩,⟨Z2159,(R (R Z7433 u64 64) u80 80),Z2159,Z2159⟩,Z3072⟩,⟨⟨(R u78 Z473 78),(R (R Z5126 u32 32) u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1370,(R Z6847 u64 64),Z1370,Z1370⟩,⟨Z2320,(R Z7681 u64 64),Z2320,Z2320⟩,Z3412⟩,⟨⟨(R u79 Z745 79),(R Z5540 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,Z7046,Z1659,Z1659⟩,Z2666,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3915,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z5782,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1974 u110 110),Z7221,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2903⟩,⟨⟨(R Z302 u15 15),Z4482,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1198,Z6561,Z1198,Z1198⟩,⟨Z2196,(R Z7472 u80 80),Z2196,Z2196⟩,(R Z3182 u64 64)⟩,⟨⟨Z535,(R (R (R Z5244 u32 32) u96 96) u124 124),Z535,Z535⟩,⟨Z1393,(R Z6902 u80 80),Z1393,Z1393⟩,⟨Z2413,(R Z7767 u64 64),Z2413,Z2413⟩,Z3470⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1749,(R Z7079 u80 80),Z1749,Z1749⟩,(R u53 Z2724 53),Z3725⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4252,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,Z5868,Z1093,Z1093⟩,⟨(R Z2052 u48 48),Z7281,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z351 4),Z4588,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6719,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2230,(R Z7530 u64 64),Z2230,Z2230⟩,Z3258⟩,⟨⟨(R u68 Z581 68),(R (R Z5434 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R Z6958 u64 64),Z1470,Z1470⟩,⟨(R u112 Z2488 112),(R Z7831 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3531⟩,⟨⟨(R u114 (R u90 Z899 90) 114),(R (R Z5615 u32 32) u96 96),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨(R Z1816 u103 103),Z7110,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u117 Z2750 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R (R (R Z5650 u32 32) u96 96) u124 124),Z966,Z966⟩,⟨(R u68 Z1862 68),Z7152,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2806⟩,⟨⟨(R u1 Z176 1),(R (R Z4431 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z6337 u80 80),Z1137,Z1137⟩,⟨(R u121 Z2125 121),(R (R Z7410 u64 64) u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5060 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z6788 u80 80),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u112 Z2275 112),(R Z7642 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3357⟩,⟨⟨(R u78 Z683 78),(R (R Z5509 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1571,(R Z7026 u64 64),Z1571,Z1571⟩,Z2635,Z3620⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u68 Z1002 68),(R Z5749 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,(R Z7189 u80 80),Z1939,Z1939⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1174,(R Z6489 u64 64),Z1174,Z1174⟩,⟨Z2164,(R Z7442 u80 80),Z2164,Z2164⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u90 Z482 90),(R Z5169 u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1375,(R Z6862 u64 64),Z1375,Z1375⟩,⟨(R Z2344 u110 110),Z7688,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3418⟩,⟨⟨(R u79 Z749 79),Z5551,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1694 65),(R Z7052 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2683,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4138 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z5792,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z7232,Z1984,Z1984⟩,Z2907⟩,⟨⟨Z310,Z4510,Z310,Z310⟩,⟨Z1218,(R Z6640 u110 110),Z1218,Z1218⟩,⟨Z2212,(R Z7476 u80 80),Z2212,Z2212⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u4 Z548 4),(R Z5266 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1415 u26 26) u32 32),Z6914,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7791 u110 110),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3475⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z7083,Z1765,Z1765⟩,(R u53 Z2729 53),Z3732⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4354,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1103,Z6061,Z1103,Z1103⟩,⟨(R u112 Z2070 112),(R (R Z7289 u64 64) u110 110),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z366 68),(R Z4609 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),(R Z6733 u80 80),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,Z7576,Z2235,Z2235⟩,Z3263⟩,⟨⟨Z599,(R (R (R Z5440 u32 32) u96 96) u124 124),Z599,Z599⟩,⟨Z1496,(R Z6970 u64 64),Z1496,Z1496⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),Z7840,(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,Z3548⟩,⟨⟨(R u114 (R u90 Z908 90) 114),(R (R Z5621 u32 32) u96 96),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨(R u4 Z1825 4),(R Z7114 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2755 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z5709 u103 103),Z970,Z970⟩,⟨(R u53 Z1879 53),(R Z7157 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u1 Z186 1),(R (R Z4436 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,Z6368,Z1156,Z1156⟩,⟨Z2136,(R (R Z7422 u64 64) u80 80),Z2136,Z2136⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5115 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1344,(R Z6805 u64 64),Z1344,Z1344⟩,⟨Z2295,(R Z7663 u110 110),Z2295,Z2295⟩,Z3376⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5513 u32 32) u96 96),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u79 Z1593 79),(R (R Z7033 u64 64) u110 110),(R u79 Z1593 79),(R u79 Z1593 79)⟩,Z2648,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5753,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,(R Z7196 u80 80),Z1945,Z1945⟩,(R Z2880 u64 64)⟩,⟨⟨(R u78 Z262 78),(R (R Z4463 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1178,(R Z6517 u110 110),Z1178,Z1178⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7459 u80 80),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z515 u15 15),(R (R Z5222 u32 32) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1384,(R Z6886 u80 80),Z1384,Z1384⟩,⟨Z2353,(R Z7722 u64 64),Z2353,Z2353⟩,Z3425⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z5584 u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R Z1706 u113 113),(R Z7067 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u114 Z2695 114),Z3691⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4160,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),Z5813,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2001,Z7242,Z2001,Z2001⟩,Z2911⟩,⟨⟨Z334,(R Z4548 u103 103),Z334,Z334⟩,⟨(R Z1230 u96 96),(R Z6673 u110 110),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2219,(R (R Z7482 u64 64) u80 80),Z2219,Z2219⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z5289 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u90 Z1422 90),(R Z6934 u80 80),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u112 (R u79 Z2431 79) 112),Z7818,(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,Z3493⟩,⟨⟨(R Z859 u113 113),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1787,(R Z7094 u64 64),Z1787,Z1787⟩,(R u53 Z2736 53),Z3738⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4371 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,Z6116,Z1119,Z1119⟩,⟨(R Z2079 u103 103),(R Z7305 u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u68 Z379 68),Z4618,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),Z6741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z7586,Z2239,Z2239⟩,(R u112 Z3304 112)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5454 u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1500,(R Z6991 u64 64),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7851 u64 64) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3583⟩,⟨⟨Z935,(R (R Z5627 u32 32) u96 96),Z935,Z935⟩,⟨(R u4 Z1833 4),Z7122,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2762 53),Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26725 ok26725)
