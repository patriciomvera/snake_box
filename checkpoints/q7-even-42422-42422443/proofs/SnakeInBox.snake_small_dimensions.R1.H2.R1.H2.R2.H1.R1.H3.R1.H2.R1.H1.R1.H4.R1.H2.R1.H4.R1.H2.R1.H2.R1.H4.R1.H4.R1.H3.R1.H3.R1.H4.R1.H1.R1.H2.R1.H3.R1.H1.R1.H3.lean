import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s16792 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102261292892218) (lf 155655) (lf 155655)) (node (lf 9002857885867424759972) (lf 8117504248913009967172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 57731273252903) (lf 126452763508780)) (node (node (lf 927828394254614662) (lf 16643981396) (lf 927828394254614662) (lf 927828394254614662)) (lf 139650863194270) (lf 16712114357) (lf 136348368306260)) (node (node (lf 14564139161) (lf 891817189354029070) (lf 14564139161) (lf 14564139161)) (lf 6107553867) (lf 3195157) (lf 5100650540)) (node (node (lf 126455112851590) (lf 855780696961450016) (lf 126455112851590) (lf 126455112851590)) (lf 9076770979996205891734) (lf 3473755) (lf 819246))) (node (node (node (lf 7158066364012550996100) (lf 981886981670387770) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 35737953558553) (lf 16712016073) (lf 9060712494)) (node (node (lf 11879587985) (lf 1144034160576266330) (lf 11879587985) (lf 11879587985)) (lf 106115691323553) (lf 16577781975) (lf 17046683655)) (node (node (lf 1548437) (lf 8117288049742616723476) (lf 1548437) (lf 1548437)) (lf 122609573945543) (lf 3408175) (lf 864793387331960876)) (node (node (lf 12416589993) (lf 855787294299750436) (lf 12416589993) (lf 12416589993)) (lf 1794139) (lf 3359083) (lf 9371783757939645825076))) (node (node (node (lf 1368199) (lf 12885721152) (lf 1368199) (lf 1368199)) (lf 1414197357230645298) (lf 7449731119) (lf 8926494774)) (node (node (lf 1220629) (lf 107764891213892) (lf 1220629) (lf 1220629)) (lf 109964384813188) (lf 1024123) (lf 810734797835304990)) (node (node (lf 10671546511) (lf 6789122477532624715798) (lf 10671546511) (lf 10671546511)) (lf 5839167571) (lf 3326265) (lf 14630469676)) (node (node (lf 1450033) (lf 8117540261217354580006) (lf 1450033) (lf 1450033)) (lf 1826911) (lf 3375485) (lf 12080611380))) (node (node (node (lf 1384601) (lf 17046683724) (lf 1384601) (lf 1384601)) (lf 68723839311917) (lf 2007251) (lf 105562042564672)) (node (node (lf 2214797335) (lf 855765302590472206) (lf 2214797335) (lf 2214797335)) (lf 7047028805) (lf 8523817025) (lf 105563719991326)) (node (node (lf 2617548835) (lf 855787293360226326) (lf 2617548835) (lf 2617548835)) (lf 102762974726248130400632852) (lf 3293521) (lf 102261292744750)) (node (node (lf 1482805) (lf 936853188714823740) (lf 1482805) (lf 1482805)) (lf 140202699612319) (lf 10604306462) (lf 981902372551442486)))) (node (node (node (node (lf 1138821) (lf 113262180548666) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424645268) (lf 8191345269503022563398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135255501365446) (lf 139646903238700)) (node (node (lf 5435957263) (lf 119861129461846) (lf 5435957263) (lf 5435957263)) (lf 4362575929) (lf 8121147447) (lf 117656804884566)) (node (node (lf 1532051) (lf 999903580411117582) (lf 1532051) (lf 1532051)) (lf 44535388872717) (lf 3408159) (lf 376876)) (node (node (lf 7046766631) (lf 855787294031314976) (lf 7046766631) (lf 7046766631)) (lf 66526426882133) (lf 3514795) (lf 126452159529006))) (node (node (node (lf 303109) (lf 12483264570) (lf 303109) (lf 303109)) (lf 94300641436780481776779288) (lf 1007727) (lf 12080685108)) (node (node (lf 1543675923) (lf 17046683748) (lf 1543675923) (lf 1543675923)) (lf 869299194305118384) (lf 8120901689) (lf 8926494820)) (node (node (lf 990895282853150860) (lf 8117315071340380995604) (lf 990895282853150860) (lf 990895282853150860)) (lf 122059751022790) (lf 3522863) (lf 981886979388424236)) (node (node (lf 3959808043) (lf 8117450188125295378468) (lf 3959808043) (lf 3959808043)) (lf 12765696388745191374922) (lf 3539307) (lf 1144013269854945332))) (node (node (node (lf 79791760605869320014184452) (lf 139650862661696) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 12819341499) (lf 15638077617) (lf 102263507550266)) (node (node (lf 12147925139) (lf 7674485122781442850828) (lf 12147925139) (lf 12147925139)) (lf 56630687948871) (lf 8389369917) (lf 981871586225537054)) (node (node (lf 14966579343) (lf 6936714444521079078934) (lf 14966579343) (lf 14966579343)) (lf 14430134467) (lf 3473723) (lf 16643981356)) (node (node (lf 12953460905) (lf 7674692308155511570480) (lf 12953460905) (lf 12953460905)) (lf 69825364451407) (lf 3506557) (lf 102259682132022))) (node (node (node (lf 1006739467) (lf 117661569302606) (lf 1006739467) (lf 1006739467)) (lf 12953559227) (lf 1728691) (lf 1089612)) (node (node (lf 3825410069) (lf 6936696425724523053070) (lf 3825410069) (lf 3825410069)) (lf 13490512069) (lf 3449251) (lf 10603888670)) (node (node (lf 1351717) (lf 972881983183716374) (lf 1351717) (lf 1351717)) (lf 103367511432038939215151126) (lf 3359063) (lf 113254932774958)) (node (node (lf 33538661720085) (lf 1044939579771912252) (lf 33538661720085) (lf 33538661720085)) (lf 140202699514015) (lf 98964972404780) (lf 119855089664054)))) (node (node (node (node (lf 1204359) (lf 102262903570490) (lf 1204359) (lf 1204359)) (lf 11437512781245968695334) (lf 66527500755045) (lf 8926167086)) (node (node (lf 5436088337) (lf 14362312790) (lf 5436088337) (lf 5436088337)) (lf 4362543153) (lf 7986798679) (lf 1106020)) (node (node (lf 1794235) (lf 8117540248023215046670) (lf 1794235) (lf 1794235)) (lf 1695823) (lf 3211553) (lf 864790088797028396)) (node (node (lf 7046897705) (lf 990896382364319776) (lf 7046897705) (lf 7046897705)) (lf 12691900403601361141784) (lf 3539301) (lf 98964368441396))) (node (node (node (lf 1351813) (lf 1116994970491748410) (lf 1351813) (lf 1351813)) (lf 136901614280857) (lf 811051) (lf 8926101558)) (node (node (lf 1220755) (lf 16644014200) (lf 1220755) (lf 1220755)) (lf 869298094524989600) (lf 136905641238745) (lf 126452897906790)) (node (node (lf 52229017165839) (lf 855787293226008596) (lf 52229017165839) (lf 52229017165839)) (lf 1712209) (lf 3473717) (lf 1144016568389681196)) (node (node (lf 33538393350157) (lf 7231970444888118886438) (lf 33538393350157) (lf 33538393350157)) (lf 14967070931) (lf 3391859) (lf 981883680853753908))) (node (node (node (lf 1646727) (lf 14362001484) (lf 1646727) (lf 1646727)) (lf 35738222026805) (lf 958515) (lf 1116994971095728186)) (node (node (lf 47832447049751) (lf 6936714439023520940044) (lf 47832447049751) (lf 47832447049751)) (lf 127008023109831) (lf 140204310257855) (lf 98966650126366)) (node (node (lf 10625612834976808763408) (lf 8117315072439892623382) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 981902380672499858) (lf 3350935) (lf 136347764326444)) (node (node (lf 3691421747) (lf 8117459201921619902512) (lf 3691421747) (lf 3691421747)) (lf 52232641437727) (lf 3408255) (lf 12885426230))) (node (node (node (lf 9887797105876965343236) (lf 136353267253326) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 106115691405471) (lf 8121131093) (lf 139646903238732)) (node (node (lf 10268893333) (lf 6789149494732342476814) (lf 10268893333) (lf 10268893333)) (lf 14027399365) (lf 3383707) (lf 119857371365406)) (node (node (lf 88255274414891845003001860) (lf 8117459187627968741398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 122610110881991) (lf 3490135) (lf 8322121774)) (node (node (lf 103916265447603) (lf 8117540273311982485564) (lf 103916265447603) (lf 103916265447603)) (lf 1144036915530023070) (lf 8926101548) (lf 1015862)))) (node (node (node (node (lf 1335435) (lf 963872583160873018) (lf 1335435) (lf 1335435)) (lf 1515577) (lf 16712016103) (lf 1105966)) (node (node (lf 11879456911) (lf 136354072559706) (lf 11879456911) (lf 11879456911)) (lf 106115691421873) (lf 16712130791) (lf 1089660)) (node (node (lf 1319053) (lf 855766402504769556) (lf 1319053) (lf 1319053)) (lf 52232238784527) (lf 3375405) (lf 12080021548)) (node (node (lf 15637749927) (lf 6936723459416915230756) (lf 15637749927) (lf 15637749927)) (lf 119311374549144) (lf 3457383) (lf 837768492375031860))) (node (node (node (lf 319495) (lf 12885590080) (lf 319495) (lf 319495)) (lf 1116994424494424216) (lf 7449927759) (lf 1105974)) (node (node (lf 12013723795) (lf 846773493613166640) (lf 12013723795) (lf 12013723795)) (lf 115462010077379) (lf 1121531563521933496) (lf 1144050653720461432)) (node (node (lf 1288081172555022350) (lf 972881983049498644) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 14027448521) (lf 3522871) (lf 13825065004)) (node (node (lf 26941189316623) (lf 972881984257458214) (lf 26941189316623) (lf 26941189316623)) (lf 68725718605909) (lf 3252619) (lf 9371927873127721943092))) (node (node (node (lf 1646725) (lf 819276) (lf 1646725) (lf 1646725)) (lf 68723570860085) (lf 811091) (lf 105562042433600)) (node (node (lf 963853893275631750) (lf 990896381022142476) (lf 963853893275631750) (lf 963853893275631750)) (lf 1646665) (lf 17114579134) (lf 102265185058846)) (node (node (lf 12953329823) (lf 6936804516513626652694) (lf 12953329823) (lf 12953329823)) (lf 51133264076821) (lf 3457359) (lf 442414)) (node (node (lf 12148170915) (lf 882809992917844024) (lf 12148170915) (lf 12148170915)) (lf 140202699612375) (lf 3539327) (lf 8322121782))) (node (node (node (lf 81605370651179753903570950) (lf 14630469716) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 105565935583390) (lf 8389566517) (lf 1089620)) (node (node (lf 12416393365) (lf 6936804512115580141582) (lf 12416393365) (lf 12416393365)) (lf 15638077641) (lf 3293449) (lf 139648580960286)) (node (node (lf 1368103) (lf 8117306070738196004896) (lf 1368103) (lf 1368103)) (lf 122609976631495) (lf 3342681) (lf 8322187310)) (node (node (lf 103916265447573) (lf 990910678028746840) (lf 103916265447573) (lf 103916265447573)) (lf 57731139018789) (lf 119855693643820) (lf 927843783054819386))))) (node (node (node (node (node (lf 155659) (lf 1116994970222952506) (lf 155659) (lf 155659)) (node (lf 9002857885867424759956) (lf 8191345268403510935620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 108203214782563847118798918) (lf 126452897726508)) (node (node (lf 1187857) (lf 1015892) (lf 1187857) (lf 1187857)) (lf 139650796044446) (lf 2023543) (lf 8926494804)) (node (node (lf 7969822190145161576596) (lf 936853185627815950) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 51132458688581) (lf 3227925) (lf 113254932529196)) (node (node (lf 126455045701766) (lf 8117360113933724549152) (lf 126455045701766) (lf 126455045701766)) (lf 9076798002144061472918) (lf 3490139) (lf 16643981358))) (node (node (node (lf 1089541) (lf 12483067962) (lf 1089541) (lf 1089541)) (lf 66524816023607) (lf 16712016041) (lf 139646903238702)) (node (node (lf 14027071633) (lf 15435874404) (lf 14027071633) (lf 14027071633)) (lf 106115557171377) (lf 2039929) (lf 17046757502)) (node (node (lf 1810581) (lf 6936714443421567451156) (lf 1810581) (lf 1810581)) (lf 114912858267791) (lf 3440943) (lf 102259682132012)) (node (node (lf 15637815465) (lf 7231970443788607258660) (lf 15637815465) (lf 15637815465)) (lf 104576584825608357357961290) (lf 3391851) (lf 105565196386356))) (node (node (node (lf 1630343) (lf 126456722931776) (lf 1630343) (lf 1630343)) (lf 1414197357230645290) (lf 1908945) (lf 9060712502)) (node (node (lf 10182836929063844724740) (lf 118760007295064) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 13222035588) (lf 1040507) (lf 837756396002181150)) (node (node (lf 12819095703) (lf 6936696430122569564182) (lf 12819095703) (lf 12819095703)) (lf 6107603027) (lf 3359035) (lf 1144034160575987756)) (node (node (lf 35737416622125) (lf 8191345251910836518950) (lf 35737416622125) (lf 35737416622125)) (lf 52232909938767) (lf 3416479) (lf 139650057355316))) (node (node (node (lf 1646745) (lf 126452159529036) (lf 1646745) (lf 1646745)) (lf 68723570810925) (lf 2007219) (lf 105562042761280)) (node (node (lf 3825410071) (lf 6936651389728249266190) (lf 3825410071) (lf 3825410071)) (lf 5973352521) (lf 8389599297) (lf 927828389892030494)) (node (node (lf 11208532131) (lf 7969840199041750106134) (lf 11208532131) (lf 11208532131)) (lf 1761367) (lf 3375445) (lf 1116994970222805038)) (node (node (lf 33538930286629) (lf 972881985733853244) (lf 33538930286629) (lf 33538930286629)) (lf 140202699579599) (lf 86870344892446) (lf 14362001462)))) (node (node (node (node (lf 1204357) (lf 9150512904345811009594) (lf 1204357) (lf 1204357)) (node (lf 31339772698647) (lf 8117540284307098763344) (lf 31339772698647) (lf 31339772698647)) (lf 135255501365414) (lf 8925921326)) (node (node (lf 2214731789) (lf 14362116182) (lf 2214731789) (lf 2214731789)) (lf 35738221944865) (lf 8523800679) (lf 14630838362)) (node (node (lf 1794195) (lf 8117450176030667472910) (lf 1794195) (lf 1794195)) (lf 51132458639373) (lf 3490079) (lf 8321876012)) (node (node (lf 3825541157) (lf 8117414157129253093408) (lf 3825541157) (lf 3825541157)) (lf 12691760790363645214744) (lf 3375461) (lf 837768490630168628))) (node (node (node (lf 565253) (lf 139650460008506) (lf 565253) (lf 565253)) (lf 94300641436780481642561560) (lf 909387) (lf 12080701492)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 869299194305118368) (lf 136905775456473) (lf 139646903238756)) (node (node (lf 1302559) (lf 6936768486617095995412) (lf 1302559) (lf 1302559)) (lf 114363102445710) (lf 3309873) (lf 12482723884)) (node (node (lf 24741897609229) (lf 6936768496512700645414) (lf 24741897609229) (lf 24741897609229)) (lf 12765696389844703002698) (lf 3285391) (lf 113261777895476))) (node (node (node (lf 1187975) (lf 13825065036) (lf 1187975) (lf 1187975)) (lf 12819325107) (lf 15570960560) (lf 12483338298)) (node (node (lf 12147957909) (lf 8117234002149041668108) (lf 12147957909) (lf 12147957909)) (lf 127008023060679) (lf 14020088513050675216444) (lf 10603577374)) (node (node (lf 14966841503) (lf 8117306065240637866006) (lf 14966841503) (lf 14966841503)) (lf 14430134419) (lf 3506491) (lf 1015852)) (node (node (lf 12953460881) (lf 8117414165925346115632) (lf 12953460881) (lf 12953460881)) (lf 52232909873183) (lf 3539325) (lf 12482723894))) (node (node (node (lf 9597722763) (lf 119860592590926) (lf 9597722763) (lf 9597722763)) (lf 12685107381) (lf 135256306499762) (lf 1105996)) (node (node (lf 5972893717) (lf 7674566188674247294990) (lf 5972893717) (lf 5972893717)) (lf 14027399367) (lf 3482023) (lf 86868130168862)) (node (node (lf 55528357437477) (lf 990896381693231126) (lf 55528357437477) (lf 55528357437477)) (lf 122610110882003) (lf 3408215) (lf 119852807847982)) (node (node (lf 93091568025198314593337380) (lf 8117450201319434911804) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1144036915530088654) (lf 8925921324) (lf 819254)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 11437512781245968695318) (lf 66527500738633) (lf 117656670355502)) (node (node (lf 5436219409) (lf 139652339056726) (lf 5436219409) (lf 5436219409)) (lf 4362543137) (lf 7986798647) (lf 15436128358)) (node (node (lf 14698373279) (lf 8191345238716696985614) (lf 14698373279) (lf 14698373279)) (lf 44535523139655) (lf 3244321) (lf 98961147199532)) (node (node (lf 11342766245) (lf 8117450185926272122912) (lf 11342766245) (lf 11342766245)) (lf 136903762043081) (lf 3359079) (lf 7084387492795500675124))) (node (node (node (lf 1613957) (lf 927847081589702720) (lf 1613957) (lf 1613957)) (lf 136902151184553) (lf 614443) (lf 8926167094)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 13356277955) (lf 136905641238713) (lf 1144040758115811430)) (node (node (lf 52228882882575) (lf 8117414150532183326740) (lf 52228882882575) (lf 52228882882575)) (lf 1513254010252525640) (lf 3408183) (lf 12885426220)) (node (node (lf 33538124849165) (lf 8117414160427787976742) (lf 33538124849165) (lf 33538124849165)) (lf 122060556427474) (lf 3424627) (lf 12080283700))) (node (node (node (lf 1187973) (lf 14630469708) (lf 1187973) (lf 1187973)) (lf 35738222026797) (lf 974947) (lf 102263507877946)) (node (node (lf 84023517438318590189256710) (lf 6936723446222775697420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7896134315035445444742) (lf 17114775774) (lf 810734802667208734)) (node (node (lf 1297071879269629976) (lf 8191102048734865047574) (lf 1297071879269629976) (lf 1297071879269629976)) (lf 51133264076883) (lf 3547567) (lf 12080021550)) (node (node (lf 3959857203) (lf 8117540266714912718896) (lf 3959857203) (lf 3959857203)) (lf 69825364418591) (lf 3441023) (lf 113254932774966))) (node (node (node (lf 9887797121270329483268) (lf 13825441870) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 140200686117051) (lf 8121131061) (lf 13825531982)) (node (node (lf 10805780631) (lf 6936723447322287325198) (lf 10805780631) (lf 10805780631)) (lf 14564270277) (lf 3211529) (lf 126454441230366)) (node (node (lf 92370051022980) (lf 8117504223624242528278) (lf 92370051022980) (lf 92370051022980)) (lf 135804653084887) (lf 3211609) (lf 13825065006)) (node (node (lf 101716973740181) (lf 8191327249606954909756) (lf 101716973740181) (lf 101716973740181)) (lf 1144036915261587614) (lf 113258623778860) (lf 17046683702)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 35737953558581) (lf 15638257865) (lf 8926298158)) (node (node (lf 14026940559) (lf 14630748250) (lf 14026940559) (lf 14026940559)) (lf 106115691421857) (lf 16712130775) (lf 1106044)) (node (node (lf 1548449) (lf 8117243013746342936596) (lf 1548449) (lf 1548449)) (lf 43435743043599) (lf 3440941) (lf 102258474139692)) (node (node (lf 11879653541) (lf 7231871364596804927524) (lf 11879653541) (lf 11879653541)) (lf 136354006220952) (lf 3539303) (lf 8043618184630142189620))) (node (node (node (lf 581639) (lf 1035933474257272896) (lf 581639) (lf 581639)) (lf 1116998273120665752) (lf 7449927727) (lf 8926298166)) (node (node (lf 14161207443) (lf 104466221916220) (lf 14161207443) (lf 14161207443)) (lf 55531042054213) (lf 1121531563521802424) (lf 139646903238780)) (node (node (lf 10805829783) (lf 990896381559013396) (lf 10805829783) (lf 10805829783)) (lf 14027448465) (lf 3211577) (lf 113258019799084)) (node (node (lf 11142328842871013457958) (lf 990896382766972966) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 68725718605901) (lf 3449251) (lf 12080414772))) (node (node (node (lf 1253521) (lf 15435874380) (lf 1253521) (lf 1253521)) (lf 68723570860077) (lf 679987) (lf 105562176651328)) (node (node (lf 963857191877664902) (lf 8117450174931155845132) (lf 963857191877664902) (lf 963857191877664902)) (lf 5436416071) (lf 140204243140798) (lf 837756398820868126)) (node (node (lf 12953329817) (lf 855785094336938006) (lf 12953329817) (lf 12953329817)) (lf 48933972254741) (lf 3490127) (lf 8321941550)) (node (node (lf 12148170899) (lf 990896383974932536) (lf 12148170899) (lf 12148170899)) (lf 122610245099679) (lf 3211649) (lf 13825065014))) (node (node (node (lf 711647915559436422) (lf 119855089664084) (lf 711647915559436422) (lf 711647915559436422)) (lf 139650863194298) (lf 7852564565) (lf 1106004)) (node (node (lf 14563877013) (lf 855787292823355406) (lf 14563877013) (lf 14563877013)) (lf 15638143177) (lf 3195149) (lf 86869740912670)) (node (node (lf 56628540203047) (lf 6789149504627947126816) (lf 56628540203047) (lf 56628540203047)) (lf 135804653068487) (lf 3359067) (lf 14362001454)) (node (node (lf 101716973625493) (lf 999917877283504216) (lf 101716973625493) (lf 101716973625493)) (lf 13134604255219359170628) (lf 1089580) (lf 102260219150394))))) (node (node (node (node (node (lf 286739) (lf 102262903504954) (lf 286739) (lf 286739)) (node (lf 9002839869819446395028) (lf 8117504250012521594950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 108203214782563847118798886) (lf 136348368306220)) (node (node (lf 1140973581) (lf 17046683732) (lf 1140973581) (lf 1140973581)) (lf 1581121) (lf 8121147495) (lf 139646903238740)) (node (node (lf 1532063) (lf 972881982646845454) (lf 1532063) (lf 1532063)) (lf 42336231399437) (lf 3293461) (lf 5637521452)) (node (node (lf 2751782949) (lf 6936804522011184791584) (lf 2751782949) (lf 2751782949)) (lf 9076798001593970114710) (lf 3539291) (lf 1015854))) (node (node (node (lf 106501) (lf 126456320278586) (lf 106501) (lf 106501)) (lf 94298575369917379513745432) (lf 1117020816129196200) (lf 98964972601396)) (node (node (lf 14027202705) (lf 16643981412) (lf 14027202705) (lf 14027202705)) (lf 106115557105825) (lf 8121032793) (lf 126452763508836)) (node (node (lf 1548429) (lf 855774099086278676) (lf 1548429) (lf 1548429)) (lf 122609573945487) (lf 3457327) (lf 102260219002924)) (node (node (lf 3154485291) (lf 882809991575666724) (lf 3154485291) (lf 3154485291)) (lf 12765696389844770185298) (lf 3441003) (lf 864790091213045812))) (node (node (node (lf 204817) (lf 136352327729216) (lf 204817) (lf 204817)) (lf 11585104750433446281258) (lf 1908913) (lf 139646903238710)) (node (node (lf 10182981044251920580612) (lf 120959030550620) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 13423386756) (lf 1007707) (lf 10603560990)) (node (node (lf 14966579351) (lf 8117288050842128351254) (lf 14966579351) (lf 14966579351)) (lf 6107619411) (lf 3391803) (lf 819244)) (node (node (lf 35737416605737) (lf 6936804530807277813808) (lf 35737416605737) (lf 35737416605737)) (lf 69825364451415) (lf 3441021) (lf 98964368818228))) (node (node (node (lf 1646761) (lf 13825114190) (lf 1646761) (lf 1646761)) (lf 11658900736126696767540) (lf 2023635) (lf 1144019867529101376)) (node (node (lf 5972893719) (lf 8117243010447808053262) (lf 5972893719) (lf 5972893719)) (lf 7047094345) (lf 211114689232960) (lf 10603823134)) (node (node (lf 12013838499) (lf 8117414151631694954518) (lf 12013838499) (lf 12013838499)) (lf 48934106488855) (lf 3424597) (lf 102262903357486)) (node (node (lf 33538930286613) (lf 990896384243367996) (lf 33538930286613) (lf 33538930286613)) (lf 122609976598687) (lf 8925855788) (lf 117656066375734)))) (node (node (node (node (lf 1335429) (lf 12482936890) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 8191345275000580702288) (lf 30239992635415) (lf 30239992635415)) (lf 135255433986214) (lf 102263507337262)) (node (node (lf 3288473613) (lf 126458199326806) (lf 3288473613) (lf 3288473613)) (lf 4362575921) (lf 8523800663) (lf 119855693725786)) (node (node (lf 1532043) (lf 8117459183229922230286) (lf 1532043) (lf 1532043)) (lf 12249052440094493458500) (lf 3522847) (lf 98959670804524)) (node (node (lf 7046766629) (lf 8191201133424225517600) (lf 7046766629) (lf 7046766629)) (lf 103972048106303450790821912) (lf 3424613) (lf 981883680853508148))) (node (node (node (lf 1155205) (lf 102262903701562) (lf 1155205) (lf 1155205)) (lf 136902151184565) (lf 909355) (lf 1116991672560844852)) (node (node (lf 5570207763) (lf 15436054630) (lf 5570207763) (lf 5570207763)) (lf 869299194305052832) (lf 136905775456441) (lf 139647037456484)) (node (node (lf 18144022421519) (lf 8117360107336654782484) (lf 18144022421519) (lf 18144022421519)) (lf 122059751022734) (lf 3375413) (lf 1116994970222805036)) (node (node (lf 33538393350181) (lf 855785095410679846) (lf 33538393350181) (lf 33538393350181)) (lf 14967087323) (lf 3482023) (lf 927840487606960180))) (node (node (node (lf 1253511) (lf 1035941170838618188) (lf 1253511) (lf 1253511)) (lf 104466222637234) (lf 974965) (lf 12483354682)) (node (node (lf 810731505810817156) (lf 8117243009348296425484) (lf 810731505810817156) (lf 810731505810817156)) (lf 118211393151171) (lf 2089087) (lf 6862999530218191224862)) (node (node (lf 8191210140627843072142) (lf 6789149499130388987926) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 14698569923) (lf 3522875) (lf 17046683692)) (node (node (lf 105564995911824) (lf 8191201142220318539824) (lf 105564995911824) (lf 105564995911824)) (lf 69825364451359) (lf 3359103) (lf 102261292744758))) (node (node (node (lf 1155211) (lf 13825245262) (lf 1155211) (lf 1155211)) (lf 12953559221) (lf 2007157) (lf 8926298188)) (node (node (lf 3825475609) (lf 8117288046444081840142) (lf 3825475609) (lf 3825475609)) (lf 14564270279) (lf 3514795) (lf 86869740781598)) (node (node (lf 55528894341157) (lf 1044939577221775382) (lf 55528894341157) (lf 55528894341157)) (lf 119311441748167) (lf 3424599) (lf 622638)) (node (node (lf 93091568025198314593337364) (lf 8117504244514963456060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1004422578034032798) (lf 102263507337260) (lf 15435874358)))) (node (node (node (node (lf 1597575) (lf 963872581550260282) (lf 1597575) (lf 1597575)) (lf 11437512781245968597014) (lf 13282196222757367775272) (lf 119855693643822)) (node (node (lf 9731956877) (lf 14630551642) (lf 9731956877) (lf 9731956877)) (lf 4362477601) (lf 7986667575) (lf 15436144742)) (node (node (lf 981886983952547978) (lf 5903633724897170210836) (lf 981886983952547978) (lf 981886983952547978)) (lf 52232238784583) (lf 3326241) (lf 927840484519739436)) (node (node (lf 11879653543) (lf 8117540257918819696672) (lf 11879653543) (lf 11879653543)) (lf 136903762043033) (lf 3408231) (lf 837768491838160948))) (node (node (node (lf 122887) (lf 12885524544) (lf 122887) (lf 122887)) (lf 136902151184537) (lf 13355992208999971373098) (lf 1089590)) (node (node (lf 14161191059) (lf 17046683772) (lf 14161191059) (lf 14161191059)) (lf 14161584323) (lf 136904835801273) (lf 136348368339064)) (node (node (lf 1288081172622204950) (lf 882809990501924884) (lf 1288081172622204950) (lf 1288081172622204950)) (lf 1513254010252525584) (lf 3424567) (lf 622636)) (node (node (lf 11068316686594672508964) (lf 891817190964641830) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1810525) (lf 3473779) (lf 117659824472116))) (node (node (node (lf 1253509) (lf 1035947767908483148) (lf 1253509) (lf 1253509)) (lf 68723839311931) (lf 974899) (lf 1144016568860000314)) (node (node (lf 711652314142883974) (lf 6936768482219049484300) (lf 711652314142883974) (lf 711652314142883974)) (lf 8486466154191170060422) (lf 17114775742) (lf 10603642910)) (node (node (lf 1297071879269629968) (lf 6936768487716607623190) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 51132995625029) (lf 3342661) (lf 5100716078)) (node (node (lf 3959873587) (lf 8191345257408394657840) (lf 3959873587) (lf 3959873587)) (lf 69825364353055) (lf 3473791) (lf 119852807847990))) (node (node (node (lf 79174300680324) (lf 139651802185806) (lf 79174300680324) (lf 79174300680324)) (lf 140200686117023) (lf 8389566565) (lf 113258623959118)) (node (node (lf 12416393367) (lf 855775198195269646) (lf 12416393367) (lf 12416393367)) (lf 15638012101) (lf 3227913) (lf 136350046027806)) (node (node (lf 810740302977712260) (lf 8191345243114743496726) (lf 810740302977712260) (lf 810740302977712260)) (lf 122610110881943) (lf 3227993) (lf 119852807913518)) (node (node (lf 103915996995749) (lf 8191345264005464424508) (lf 103915996995749) (lf 103915996995749)) (lf 827491) (lf 8926167084) (lf 864793388674187322)))) (node (node (node (node (lf 1597587) (lf 981886980059775034) (lf 1597587) (lf 1597587)) (lf 31339772813353) (lf 136904835915977) (lf 136348368306222)) (node (node (lf 10805715085) (lf 139652607492186) (lf 10805715085) (lf 10805715085)) (lf 106115691389105) (lf 17114783975) (lf 17046683653)) (node (node (lf 1810593) (lf 6789122476433113088020) (lf 1810593) (lf 1810593)) (lf 52232104501263) (lf 3457325) (lf 442412)) (node (node (lf 12416524453) (lf 6936804524210208047140) (lf 12416524453) (lf 12416524453)) (lf 1117012018962432152) (lf 3260777) (lf 102266661453876))) (node (node (node (lf 1171591) (lf 117660629778496) (lf 1171591) (lf 1171591)) (lf 1531963) (lf 8523735119) (lf 126452763508790)) (node (node (lf 1466515) (lf 990895278759051324) (lf 1466515) (lf 1466515)) (lf 55531042086981) (lf 1121531562716496056) (lf 139647037456508)) (node (node (lf 12819112095) (lf 999903580813770772) (lf 12819112095) (lf 12819112095)) (lf 114912791167120) (lf 3227961) (lf 688172)) (node (node (lf 11142328842871013457934) (lf 1044939578295517222) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 68725718556749) (lf 3187075) (lf 126455917625396))) (node (node (node (lf 1384593) (lf 16643981388) (lf 1384593) (lf 1384593)) (lf 35738221977645) (lf 111830139851395718072385586) (lf 12885991488)) (node (node (lf 963857191810515078) (lf 8117540246923703418892) (lf 963857191810515078) (lf 963857191810515078)) (lf 5973286983) (lf 8523849849) (lf 837756400431480862)) (node (node (lf 12953329809) (lf 8117396137233185439766) (lf 12953329809) (lf 12953329809)) (lf 51132995510293) (lf 3211601) (lf 102260219002926)) (node (node (lf 12550824099) (lf 8191345261806441168952) (lf 12550824099) (lf 12550824099)) (lf 140202699612367) (lf 3342721) (lf 688182))) (node (node (node (lf 927820697673220230) (lf 819284) (lf 927820697673220230) (lf 927820697673220230)) (lf 1144019871287689374) (lf 7852564533) (lf 8926298196)) (node (node (lf 12416458905) (lf 8117414147233648443406) (lf 12416458905) (lf 12416458905)) (lf 5302231115) (lf 3326221) (lf 98959536537644)) (node (node (lf 92370185240710) (lf 6789194540624220913696) (lf 92370185240710) (lf 92370185240710)) (lf 9076798002144061571270) (lf 3391835) (lf 14630469678)) (node (node (lf 134702591025301) (lf 999920076306759772) (lf 134702591025301) (lf 134702591025301)) (lf 13134604255219359170596) (lf 1105964) (lf 981886979388571706))))) (node (node (node (node (node (lf 548883) (lf 1144016568389828666) (lf 548883) (lf 548883)) (node (lf 9002857884217955877012) (lf 8117540278809540624454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 108203214782563297027211302) (lf 8926494764)) (node (node (lf 2214731791) (lf 126452159529044) (lf 2214731791) (lf 2214731791)) (lf 35738222010417) (lf 8121147479) (lf 14362402902)) (node (node (lf 1794207) (lf 990896381156360206) (lf 1794207) (lf 1794207)) (lf 51132458688525) (lf 3211543) (lf 119852807602220)) (node (node (lf 3288670247) (lf 8117396142730743578656) (lf 3288670247) (lf 3288670247)) (lf 1777753) (lf 3318163) (lf 17046683694))) (node (node (node (lf 172037) (lf 136351925076026) (lf 172037) (lf 172037)) (lf 94300641436780481776877592) (lf 909411) (lf 98964972666932)) (node (node (lf 7674638256168252850316) (lf 1015908) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106115288670369) (lf 8121032761) (lf 136348368306276)) (node (node (lf 1810621) (lf 855775198597922836) (lf 1810621) (lf 1810621)) (lf 122609439662223) (lf 3506479) (lf 963872580610506796)) (node (node (lf 3959791659) (lf 990896382632755236) (lf 3959791659) (lf 3959791659)) (lf 12765696389844770185290) (lf 3457387) (lf 12080218164))) (node (node (node (lf 598033) (lf 12885917760) (lf 598033) (lf 598033)) (lf 1414197357163462698) (lf 1712305) (lf 102263507484730)) (node (node (lf 10182981059645284720644) (lf 5903597691702104670220) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1630279) (lf 1007675) (lf 86869740453918)) (node (node (lf 12819095695) (lf 6125057705276382412822) (lf 12819095695) (lf 12819095695)) (lf 14698602707) (lf 3440955) (lf 15435874348)) (node (node (lf 11215908654132547092496) (lf 855787295105056816) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 52232909938719) (lf 3473789) (lf 1144013269855141940))) (node (node (node (lf 7379454317793767374980) (lf 113258019848270) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 106115557187765) (lf 2023603) (lf 8926167116)) (node (node (lf 2214797333) (lf 6125039686479826386958) (lf 2214797333) (lf 2214797333)) (lf 7047159881) (lf 3416479) (lf 113260301500446)) (node (node (lf 97867676287139) (lf 8191201127926667378710) (lf 97867676287139) (lf 97867676287139)) (lf 103367511432038939215151174) (lf 3473749) (lf 12885426222)) (node (node (lf 31339638464533) (lf 999903583498125372) (lf 31339638464533) (lf 31339638464533)) (lf 140202699579551) (lf 9060073516) (lf 14630469686)))) (node (node (node (node (lf 1138823) (lf 102261292957754) (lf 1138823) (lf 1138823)) (node (lf 65424633159703) (lf 8191345279398627213400) (lf 65424633159703) (lf 65424633159703)) (lf 1908841) (lf 8926101550)) (node (node (lf 5435957261) (lf 136353804124246) (lf 5435957261) (lf 5435957261)) (lf 4362575905) (lf 8523800631) (lf 1089636)) (node (node (lf 1794187) (lf 8117504219226196017166) (lf 1794187) (lf 1794187)) (lf 12249052438445024641036) (lf 3178785) (lf 837768490630152236)) (node (node (lf 3825606697) (lf 882809991307231264) (lf 3825606697) (lf 3825606697)) (lf 12691900403601495359512) (lf 3457381) (lf 12080037940))) (node (node (node (lf 1220741) (lf 1144016568390025274) (lf 1220741) (lf 1220741)) (lf 136901614280873) (lf 811083) (lf 105562042269750)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 869299194036617376) (lf 136905775325369) (lf 126452763689062)) (node (node (lf 52229017165847) (lf 855785094202720276) (lf 52229017165847) (lf 52229017165847)) (lf 122059683840142) (lf 3424565) (lf 102262903357484)) (node (node (lf 26941055082509) (lf 855787294433968166) (lf 26941055082509) (lf 26941055082509)) (lf 14832853203) (lf 3359091) (lf 9371873829932193398836))) (node (node (node (lf 1384583) (lf 688204) (lf 1384583) (lf 1384583)) (lf 1548349) (lf 958547) (lf 102263507681338)) (node (node (lf 47830836387863) (lf 7674566187574735667212) (lf 47830836387863) (lf 47830836387863)) (lf 127008023044291) (lf 14093884496544902529118) (lf 8043591150937750011934)) (node (node (lf 1318945) (lf 6936723451720333836310) (lf 1318945) (lf 1318945)) (lf 14698569875) (lf 3309885) (lf 126452159529004)) (node (node (lf 1466419) (lf 8117450194722365145136) (lf 1466419) (lf 1466419)) (lf 69825364418639) (lf 3383707) (lf 102262903357494))) (node (node (node (lf 1171595) (lf 126457662455886) (lf 1171595) (lf 1171595)) (lf 105565801365684) (lf 8389599349) (lf 8926494796)) (node (node (lf 5972959257) (lf 6936714440123032567822) (lf 5972959257) (lf 5972959257)) (lf 15638012103) (lf 3547567) (lf 117658348077086)) (node (node (lf 88253503491431971867082756) (lf 8117450180428713984022) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119311441748119) (lf 3473751) (lf 6711509038)) (node (node (lf 93091568025196665124454420) (lf 8191291220809935880252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1144036915530088606) (lf 105562042269740) (lf 16643981366)))) (node (node (node (node (lf 1204363) (lf 9150548933142830039098) (lf 1204363) (lf 1204363)) (lf 11437512780695877238806) (lf 13282196222757233557544) (lf 1089582)) (node (node (lf 10805715087) (lf 126458467762266) (lf 10805715087) (lf 10805715087)) (lf 106115691421881) (lf 17114800375) (lf 16644087928)) (node (node (lf 1319061) (lf 6789077440436839301140) (lf 1319061) (lf 1319061)) (lf 44535523106831) (lf 3195173) (lf 963869282075574316)) (node (node (lf 12416524455) (lf 8191345248612301635616) (lf 12416524455) (lf 12416524455)) (lf 136354006221000) (lf 3424615) (lf 7600896326860307644468))) (node (node (node (lf 188423) (lf 113262583201856) (lf 188423) (lf 188423)) (lf 864792845361676440) (lf 8523735143) (lf 442375)) (node (node (lf 1237139) (lf 972859989528608790) (lf 1237139) (lf 1237139)) (lf 14161600707) (lf 1121531563521933528) (lf 136348502556792)) (node (node (lf 1288081172622204942) (lf 891817189756682260) (lf 1288081172622204942) (lf 1288081172622204942)) (lf 1513254010252492816) (lf 3473719) (lf 139646433067052)) (node (node (lf 11068316684945203691532) (lf 936853187238428710) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 51133398294605) (lf 3506547) (lf 119858847760436))) (node (node (node (lf 1384581) (lf 119855089664076) (lf 1384581) (lf 1384581)) (lf 33539064504365) (lf 1007667) (lf 105562042368064)) (node (node (lf 7895918115861830975622) (lf 882809989965053964) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8486466157489772093574) (lf 140204243140798) (lf 8043618172535514284062)) (node (node (lf 1297071879269580816) (lf 8117360108436166410262) (lf 1297071879269580816) (lf 1297071879269580816)) (lf 51132995624981) (lf 3457357) (lf 119852807667758)) (node (node (lf 12550840499) (lf 855787295641927736) (lf 12550840499) (lf 12550840499)) (lf 122610245099727) (lf 3506559) (lf 622646))) (node (node (node (lf 43433863667727) (lf 14362001492) (lf 43433863667727) (lf 43433863667727)) (lf 140200551866527) (lf 8389566549) (lf 113258758373454)) (node (node (lf 14563877015) (lf 6936768483318561112078) (lf 14563877015) (lf 14563877015)) (lf 14564335817) (lf 3260681) (lf 10604216350)) (node (node (lf 98967322140804) (lf 6936714450018637217824) (lf 98967322140804) (lf 98967322140804)) (lf 135804250415303) (lf 3277145) (lf 688174)) (node (node (lf 103915996995733) (lf 1044942878441013316) (lf 103915996995733) (lf 103915996995733)) (lf 843875) (lf 117656670355500) (lf 105565599039546)))) (node (node (node (node (lf 1597603) (lf 9150566947541339553850) (lf 1597603) (lf 1597603)) (lf 66524279136309) (lf 136904835915945) (lf 8926494766)) (node (node (lf 11879456909) (lf 1035947769384976474) (lf 11879456909) (lf 11879456909)) (lf 106115691389089) (lf 17114783959) (lf 17046741118)) (node (node (lf 1220749) (lf 855771900062990356) (lf 1220749) (lf 1220749)) (lf 100949364644899552838074382) (lf 3522861) (lf 8321941548)) (node (node (lf 15637749925) (lf 855785095276462116) (lf 15637749925) (lf 15637749925)) (lf 136354006106264) (lf 3309929) (lf 9150422829054728552500))) (node (node (node (lf 1237127) (lf 119859653066816) (lf 1237127) (lf 1237127)) (lf 11585104750433446281258) (lf 8523735087) (lf 136348368306230)) (node (node (lf 1728659) (lf 107764891017284) (lf 1728659) (lf 1728659)) (lf 97926090784102505085681668) (lf 1121530463204868280) (lf 86864505962526)) (node (node (lf 122608365609119) (lf 1044939577087557652) (lf 122608365609119) (lf 122608365609119)) (lf 1728595) (lf 3277113) (lf 14362001452)) (node (node (lf 11142328842320922066958) (lf 8117450189224807006246) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1810650) (lf 3219847) (lf 136351522422836))) (node (node (node (lf 1646737) (lf 1015884) (lf 1646737) (lf 1646737)) (lf 68723839311925) (lf 2023669) (lf 12886007872)) (node (node (lf 1677910037) (lf 8191345237617185357836) (lf 1677910037) (lf 1677910037)) (lf 5973286981) (lf 8523849793) (lf 864777995511398430)) (node (node (lf 864779649745617040) (lf 8191183113528157863958) (lf 864779649745617040) (lf 864779649745617040)) (lf 102762974726248130400632900) (lf 3244369) (lf 12482723886)) (node (node (lf 837768498751226002) (lf 882809993186279484) (lf 837768498751226002) (lf 837768498751226002)) (lf 122610245034143) (lf 136348368306183) (lf 8322187318))) (node (node (node (lf 927828394321764486) (lf 15435874388) (lf 927828394321764486) (lf 927828394321764486)) (lf 1144019871287689374) (lf 7852433461) (lf 126452763508820)) (node (node (lf 14563942553) (lf 8191201123528620867598) (lf 14563942553) (lf 14563942553)) (lf 6107537483) (lf 3162383) (lf 102258474074156)) (node (node (lf 1035920284480454790) (lf 6936768493214165762080) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8191327264458147414166) (lf 3440987) (lf 119855089664046)) (node (node (lf 6936804533563976614036) (lf 8117459212916736180292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 13134604253569890156580) (lf 8926298156) (lf 12482871354))))))
set_option maxRecDepth 524288 in
private def p16792 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfdc202457d8b9e15f22c4c5cf0b2515a62e785688aa716ac2ce45038b72140a29cc5530a71147e2a9851e8a1b154c28645718b1215c2285c5890a1516362d685a68a5f16ec29745658b7615922aac5bb0b1915462a885548af315442bc459f8aa217722c3c5870b3d153e2c3854e8a57161c295445d8b6e11722d2c5b508b915f62d7845c886b16a421a44f98b4a10d2024c4f9009113ce27980488a9b15342a985d9099d11561e6824108b6130c121843308aa10b426785d10b8615f41d54247898e091a120c4c70481091626382448997130426544cf8986133a1d3c4c5074d0eae26283aa874713141d143a5898a0e921d4c4c507510ff61fa83fc87ff0fd41ff4a87807e2a1a0c9c19302f90e6e01f839a82ff01040bf41838082060a16ac04305a90b4e02182d285af010c16b4181808206020b9c03102e501f601e807c810300f404040d7807e035a06cc03f01b1037601f80dc81b700fc06d407f807a01fa03dc03d00f501d60168074819b00bc06640d5807e03520bbc03102ed05d60188174858700cc16142c180660b02162c03305892b3e2608ace9143130445042b380660aca56cc25b15af28e45094ad5955206fa1a5c2d5056e11aa1a4c349069600824d5c9ab138a082c4aa4ad395a62614148897e95a70a4c14a89c495a304a40368074959f1314263882089ef10fc1ea8077146213dc0df4acd82da06d2565c89b079a1bda450c4c50986228252fc49b0832297a3c4c43f086e1e2225fc8730792226a25ec4bd08be12fa564c2ed05e60ae2563c4b70972040411b4ac5845a07fa2a1c3f70876124c2a1456f8c0217ac2f285ed07ee10ec249817b035215ba2a1c17b080908a6074822889e313c42a1436f88c20dbc25d452d87ea162c29683fd03d6103c10c84b8958711d41fa84c10b1614b42e083ff03de0d742654ac1892e13524cec99d1292082c4cc45318a6214762d6851c957f0c041744a198352286255ec419157712642054ab7956e1a6255cc1c103752ade26f865c956b2ad44f445598b5a156255ac3f913bd2ace1b6846a847f131c0d4823e955700bc0188aaa956300bc01881d704d6081a557c1eb0b1f163c2d68530955b069c1298a48955708b413681fe8adf10142b7823e9543070c5504aa98a4a1522553c93503ce2762516ca2d08b92a960b6899895470f9c2694aa1834a06ea3c9c5ad0b1d13d62dc84f500911ab619b86ad00911c862c685bb0b8916c62e185b108b91c462df872104b21c422dfc25b04c61e4a280c5bf0a012a7e26f8838953b227454dc3bb10c12a6612c872a952f144c0ab4a9590f20ef44294a9387760ee44274a91952221d41e1889295230f141e48868951f227443583cf11112a36424883f078a20f2545c83f077220e2544c89b10be0edc4414a8781ee0352542c8b511360f144484a838032006c08a4a8183a607543c84a7f8ba614d62dd853494fb11f42d9c5bb0b6611722bac5b90ae916f628784ff8b7a13fa2b7c5990a91100e24883670ade100a27dc5bf09f529ee07f80a100cd17a612d82590bd129e626f86a294ef286c29943918722082602482090aed1ab627a85b90abd1aae35586ad00cd29d6080806694e7072c0e4806694e3069c12d824294d7090c53583aa94df046c093899094db13140ea8247074a29ae2a685530b0929a624e84d494b7125452d4a678142057a52aca5509a915b62dd856c8ab716242ad4a65814a019a531c5530a9916662d68598949710d4525854894c3110403b81c30379297e168840894bb28a42e04a49898e292251ac4c7142609042198a34949f0fdc5274a5b81a2085a52cc2090091295e289853d8b7214f228cc34506d113c6278851894ab119c12645a78b4e10d2529c35913f515ee2e7857a949b10fc518439b816e03721cbc39700c60e6a1c1c27709b50dfe1c1846506fd101e1fb84069423127c26945a189e2168421a45a3886a06ec2d185c30a41160e2c18a11146113b62768582944f170c2be4557944e15f22a2c5970ba514a62e384eb8b5a155a273c343076e0e8a18dc3f70a8a152427384eb0a4216542d381bf080e0c6c21a44ef89de14a2274c4c3099e174c27485350ba2139c2a281a903aa293411f8287850e08422cbc5bb0b2d29460d481ba942b285421a4a4f8592101a2b7c5990b5a15ba526c4cf09ee06ea525c5ad0b4d29260ea823e948f06a40ea8246948b15ec2e785c08a4b16b429244f78a4a16b42ea417d808205f2114c229009214fc104c5ab09ed07fe0ff84630411290e020819502f902d60458150816702d4059846a86f7075c126437386d60dcc235437986f60de423542ef80860bbc03345178b7e145a520c041032a060251fc247027228f62a285c30a1128ee2608a39074e09042bd845109e217042654a398982150c2a584f109da17042c183a5089e132a51bc077026d28d622d83a8946708cc11a80669463130c24784ce85f30be40334a2f8996170427885430b5e08fc218845c945b16cc2dd85469457016c1cc4a298b9e150a513c4e70ba1285e1fa847d142d28960eb8206944715ec1a182bd09e2158c1af4a21845a080a09ac0d10269287e1a383d7076528762e88a1b8b86151250cc1d3047d285e0b683fe942b170c2d142e9898a0d0c1dc83a285670acc17482c09427131412145cd8b9e1732508c4ed0bad) (ReplayFast.packedGroup 6 0xfd415e83b70419083e53880d50196080a106c2ff12de26fc1d4820f041a2b6a4c5c129013e2b4247ec8fd131604b44b24bb182522ebe07d80cc859f010c1678020975b0d0c1d44bab807e00f40a64ba9898a0d0c2d84ba7835207540bd8ba5842206ec5d1c5250a6d2d7622f8b5c974302bc06b40f581ea036c0788202973f11040e181a516392e6600f82b717312e760d48b9b8ba2286c1234b1d86022c745824b8984ba070c0d28acc826f10fc1ea8077026e133a1d3c2ff07760e9a5afc1d304ae2d7a1fec47d0a92151c3c9852f07fa129c0f54b1f88822c7a203c3f7080d2d460758b5083e703e40f94b13892a2c4a1a5c043069513a621f84e895d311dc5744b7387a62e225a2cb73103504d61e981348b0712545a2452b879a160a22ac3cd08a9141e23d852a89c307545af40c781d2031a0c2c4e10a0d05860c28160962f0f5458b4aa3893e2a8a523c4c7148d2e6624e8adc8327076c0c94a7594ea20e25cbc4e3107129d62718880814f045c08f80a68643068453a4175833605d216bc2eb06420b5a5cac06500be05cc00c80749727026456c40c783ce031a192c89d09ba226a03fc32500fd2e4624d838485f3068c17c419383b200820b1c163032529de17f83bb0619085e0ea821714ee09125c7c49f09a92ba61de8ae886ff0bf4186437d88c2119425d436f86fe126c1b7837c971b1b641f4880897132e2409a4b8b83ae099c5104b898a1a17645184a53883212f209bca53026d2e1e1a383d90765294e28585d6927b294c49e44038592104420140c581be03125a9ca590aee0e3a05fc0bf16a52e16176806696a30e345a885729707127c1f184da969f1be437b84dd0de9157e17d82f70895157603480850069034e24081d706e501c6005801100cd001e004800f00cd000e00380030616034c038450385ee028c19e44078b62165420341fd8abe157428184fb169e030a0f9c0cd03e607f423544f3804e13ca54ac14715b1164e128859285870f8c50842b5856a0b0a544cb83152a2a225c1ca9315112a1e05b8a869457017c51542f9814a0be2113c0ed044d01ce184808f00e52e060f280e90185025617b839e80d70254035807a96ff03ec1cf4b7d88660ea25bdc3cf0dcd2de61ea886896ef1614531824096eb043c085802096e70f14409420984120e2a0eec1dd04992b762068add08112dc624b8b6a96df0d141d54b6d94320eec5174b6b84e613525b4c1d1092a15f207ac0f501b52d9e02d80d496cb0b44250837c952f13d454b4b6383360732252c4a506bd2d862c685a488a31e4c2c0444f833e05da17ac2f5058911360e8857c86d31144226844f08da14d42b6821306d208641c384ba96bf069c1224b5d88ce08025adc22d09792d66051815e96af076c06482028aa312c4255846a817702ec05c846a89e72d4427944fd851e055a069c0d30aa213f2388c0950e2101b603680748647026c191807c818b02a40624b55816203325a9c0bd08d52d4628080c4969f000c038450789ba211a03cc0c30a0e01e25a6c05b067921ee0ce81728fcb074410d81ea8e2301ac03a470f868a0d0443d45878e5609844144561878a2252243ca2d0b250cd624484870fc90cce0ea85a8808f0ccc023833481fb03f40af41bd8b0e15820b7c1a9037905860b0816e8b3b1c442ce825504be1c3a51ec1a9146e28f41214b4b82f613da5a4c0f301b5141e2808506968f10fc26741ed843e07b25a2c34116252d0e23b84ca9683034424a8b3f84362cf60e88212967706945824b398352284a59bc27909a92cd60b6847d07f92cce24d84b6966310cc1234b2f84b2164a596c4850b652cae0b681ea96530d0c1d24b27857a0ffa592c26b06f52c8e1808441063d2c860bd8a5a963f01dc17e81bf163b13bc21a4b1b885e0e8a586c47916192c6624d8b10962f10f45184b15892e2c42589c0d107120da2588c481045a12ea536c0f101a9160e53683a5085a160a587c17b03752c3613184ca96170fdc24985b28b5f11042d74b0981a225a2583c1a704b62922582c077088206f2581c1d514b52c060328061073d2bfe57083688a33034428c4a218902288257ec0d1092a146257dc1d504812be607b80da95ef0d140d48a6c832f065c0c04af588be1352579c17b135d2bc60eb820295df03cc06a4aed80b60e7a575c1d304892ba61a0835e95cf075c2354ae584ce0dea571c49d09a52b7e23f85b282cb05940ba441d893a107456f84b695c315c422e4adf893a0bb417d840895bb06640be4adb89da1172295c2bd0a552b66037807a94e303d406a454d8ada15fa1d3ca2f074d11562a68454810301bc0404a6b882216ea295c3b70a560fea522c5d1147f289c1fd4a2f948a132a03fc09b00fd28661a283bb0bbb0bfc1d145cf833605da2e1c3430b7f0c041d1452b86be15942bf41c785fe0e9a024c0490a56071a2ddc2bd057d16e60d482468b6f125c26945b5813201fa2d7c1a50b190fee17f83fa8a5b11f4296431b88820c6a2d6c4c714d516ae2638a3e8b53130451745a7834e2b62201c3f70805167613085be86df11941b74593898e2862273c4c714e10fee26284e68487131c12142bf87ea0fea061c027018505c6014817082df00a40b740d380560afa038c02500e101ce012807280f300dc0694035806a01e2063c027018d031601380c4880b)) (q (ReplayFast.packedGroup 6 0x121460683f5114d0d4e19a81ed116a1fc422e8353024e0cd40f688b5086e1fc42448b0b0ae22fbc15582ad043207045d387848ae307b422e8335116a217c21b83f7034e21cc60684858a92091a1a9c1a7143e041c43986f717362c5a0f6c33508ba121426e874d03da0fd445441ed8912131c58584710946069c12d82450a8e298c29785b30b962d0c1a9835506ae15c413681ed0f8515c64f189df12620bcc5bf448594160cd622e84c708e229a426b8897090a1fc44488335068216c42b84485898e121424484d714d213641e083e1159e128c1cb8897098e11c40d3825b048a151c53185b30b962d0c1a9835713c6048449c448589ae29a444b84710fda1f8c2428341071216c42b584d907820f741b382c90fb529ae2388a6a85a30d1c1eb810705a12c4e0bd8b1e959f128c1cb84c70e7e3024362445d83aa1fc422e84d7141713743f9445d961607540e9878f04da128c1cb8c1287872f7c5678bf908ba20a440d83c31187137441543c3868620a42388a69104a282c596856b0afe0d0c5c784d910260f0458983c3171911765fc848917be2b3c238845d11361d2c54488c3077e2312461c1a70686302a2b8c56b14d222b424484a3171e1364448839707820e2460483670dee0b241f4887288bb122423884dd08ba22741a183b90b52096c3a6445d8ae212245348b8f08ba225e251839707ee230c1c4888c88bb13641e0834308e211742768bd88ae329a424484710946225c5c784d907ee0e5c44483c106820e24604845d0de215c41f48367059221aa5fccbdf08e2128c3f887e70f960d0c26e87f3171e135426c83970fc6120c1e0838917f12f7e60884a317be075441483b909ba20ac5c7839710260e241df89f897bf073c58584a30fe21f2c0e9878f04da13743f984d509b22e3c22f8bdf18271f8c1c489e304b61c725becb7d048d304640d81d50fcd303626381a716cb0bf42c64a6b86820e2446185b2870b11c453542d189420b445b28a87070910be0ea84c70686301c1d58433085e302e516824696172ab44238b0b09ba2122585cc0d1615113622685c096172ab4585883f171e20f41c48341108e1f442448c0b0ad60d9c58986e109aa127442182c91821302e5138bd896172ab46018c0d155a302c41f87d103aa2e3c41e834109460e5c42384c108e2302437084d5093a210c585857f0786304641b8c0f87d21362605caad171e20f42518397108e13046058c0d87821362605caad0fa20e2460486e107c227ea604c1d507120d0424484711626230c5704c0783aa10c22c7c58f03dd30165d983cd09da175c5a34c0382221fda600c5b30afe0e8a5ffc16d07f9129615e84a50b752ff626183f7086e2d825fdca290b152f0e26385b90862151c5e183aa97f3131c46184310b660eac2a38b3097ef279c4c4813111f52fd60b68ac294bb096c52e8b4294270ee45098bf394c6172c2654bd586022f525f7c11d143d2fb61e286ee97cf28e459c4be584b61d022d7c3f50b5e16025bcc43b174d2ab65568be894bb29742734aad97ce2fb42388bef17ca131c5bc84e315c61fc444888ad03aa2ab41a08b0b0a8d2f365f987d696f32de41e083e109c61fc444886f7155a0d045e68b1297e70ef43f841f583ea11aa5f8c12707652fbe51b8b78961f06940e18b0e97db138c3a54be782222de25d0c0f117412de65f484e317ce2de444d84e30fe21d2c3c282ff098a070c0d285a3115a29a4571827707821bdc1fd85810afe14942b68b050b0621cc1f188909677070c59d45a387ee10ec0bd85a297cf138c42f4b7b87a622225bcc47109c61fc442f889b105212240ea8bc08b0f2f9c2c346e7944e2c6a2abc55707a62dea2abcb790ddd05362ab85be80fb1b9c03e83d5079a21aa03ec89d079621d2037c14d00de01f25f5cbeb0f8209743a54beb84be098438c46e78df21bc41e486e697d30a140c284e311692ea61fb830117512f9e12a82530e952f96271882889af127c1ec84d697730f742694bb787822b8a584c3e709ad0a2e1a181a9051528de1ec8a108a1b206c5e8880885e30e24584428b976e0f2c1788bb90b0a0a2c2868a3685e30c041e585ac858b0bc416242cf859e2b725f1c0ff02bd1136244844c97c30bcc1624bdf86e60e5a5e0c3431781141e1a1850697bb171c15e84eb06192cb61fb8b2c97b704141404bd383aa11dc5e942e785ce2d4a5dfc47709820d045df4bd386822f4a1e1c3c3157d2f661dc8b28975b0ee45d6437f857a0dfa5ebc49908112f56220858c97a712542d44a35945215ec12a83b914691036020804308190cce244833297a30ee42e1c3cb0b852efe1fb8bbe979f131c0ea8aad092a28b25e6c5710a952f2e0d48242932b0d6c4ca4bc987ee10e42c64bc782c607fa5e2c34708d52ea621c85a0941711c45d4430994160c2446e43a98a8e0ea45e1c42f0b652f062188bb2977f12442d944f98aaa13e25d4c3f7090a2ea2205c49d08152ef65548b048863131c2bf85850b66298c218824697670edc5d9496f876e25ba5ddc06100b607325dccb05176e289c290498d8342073247fc8e9128604cc4c648ed91da2514099899691c723fc4b3813111c523fe097812d11fd2ede1a183cb06020eaa5dac05d00b608ea4b7c47b057a25bc5d9c34317652b6e0e88ada97670bfc1d4496f88a20ffa106c34308f6) (ReplayFast.packedGroup 6 0x13ac51e816b037a0bfc44c85c114521fbc5248382837b13ac2c6830d061e10dc172808f082a06f419b41ab89d60bf40d58582947b10cc0d5458584b60e0a174cb130902117c17485851612095444c8b4b0dea134c5dc83c110e21e0c03b8441179628f42a4829515d12c26240884516622c242c2848108be22dc2698a3707821fbc37a888f0f0616ae0ea80d1035201dc2d54b3185d2120444c4b0985d2120444c848108be2ee4438458585d2120444c83838222209a174c481110216141748b0909022c4c236845f104e0e0c55f82610e910e0e1e083cb07061bd22c2c2e9161212045898b65114a13041fa846d04aa132c2e38b230f050ba62408881108a2c242408b1308be135426983c106020ba42c28a6316612c8e0d48bd496132c8c24086f516fa117c5844b7d890221c2591cb2309020b0c4384b23964612043a44b2389022d845898b650b4e2c8a5b2c3b911012c8e2408b61164622025b0c3c7111d2c8e240882708be2dac589846d1646098426585c10af62f6255fcabf077228ba218c43107552d2e1f084d2880712542014ab5956a2682516c4c303aa28b45244b3d891e0532598c273165b209c3c18a470fdd2c9e5dc8898964712044224b1f81a2223a57fc4c703aa034424a8afe963703442d54b13890222c2585c3bd0b761c842654b0987d2134a452c481114a07b443e45598b0215645914af584ea1352576c27315e92ba6292816e959f20b42838804835706ac1874aaf87f611444ef4aad87ba0eca53fc3e10b6d29ae1f485b694ab28ac44b4a4b84ea2b02522c1d108fe16c251fc559063d02ee06d80d5093602ea505cbe91162137c45941eb961a098c0b681eb0b8927ee2e084c517510f3e24683ce93bf11ec59345bb88f616ea49ec2110ace2212484cb3502da2aba1efc1d507be16ba461c1a9149616ba45ec3bd17a522de13a83e109b1225e17b833c82a70d0c1dc8153099514361a1850c911b0c040d38b608fdb06a45de85ae8f132ee419e455b80be2bb2293c55b0a4d1c1e24f8275161116be0ea823e80f302a403c45719436289c2b84599886e16322c1c43d16c915c659883aa8ad70fd4263843f035216322b4c1eb0a8d159e26e82111105129652284ce829b12941e4814c8a9b298c2ec854b09da0d141e284cf08560eaa28cc4dd1105129621e83c9099d12160d48706879f10f41e784ce883724f44fe440994860ac21c4c0b1175d0b2e20d84a1059610221c2c283055503c607880d886a701dc1ea890883db08440f68aad0fa20d4c13987cb0fe22f3452e871c86a708441a94333843e2cf2108caad0422211c19981ed0712212413b86e10ece20d4242883f05fe129441e8385078e28fc2b544a589820b0c41b8bd1108216bc399448582220cca1c4c21103090cce1c48aad0422211c3fb8471020e20fc1a183b9066610be12d87328713084413c81ec864b06a42b14211864a07b41088273071222d41dc834310c22ecc2c0857f0f261594454847109490e260f68211064a09c424484dd0f0a1bdc602885e870b12241c483c70a310c9610881ed04e6044419242f180220bc2108c48908e208441a18385090a14340ea8343098a122423887850b7210bc2a383c1165a2b8c456450d87720ea60ea84c5180e0ea45be448583aa122423884851782217a242c1d5091211c426e8bc110c10e1624481ed1052137441582750ebe1b643ff838510260e241e38a190a9a14621c2c4c507420b0c404850d088216043958823034a0fd45b24211891207b423884a3070a131c24282750422226c3c286f7146e15a2108c47104220cd654484d70e8102e605c80dc842307b413a8a370ae2128c1cb81d5098e1224238856707ba2b8c3848a470a92151c2cc8535066a223410886f28acf0754263874503da09d41fa85668ae30754238825b034e09142b185490a8e0ef42cc85350ada1db43728851066a160c5db885a8ad30e5c448821186820e2406882108acf122423886c50e7e1ce41a0838901a20f4457f4485890a0c922b1cbf30489135e12d8bf3160d1216083828303d9113635184dd0d350e160f6881b105213744158275146e1b6440987ff10460e2415e8ae90ace158c3c98569070a160c5db882488070f1c217421183aa0e6c52388b7145907ae29781ea83db08443f881ed1616100c1348a548807282c108c1ed161609a410842f1809a0332167c3f7162508460f68a550806084445a83b9068613141d081ed161611c413484850f860efc3a68263161a22f4226421188060e8424284dd0f8207440f68b0b04d2077434c810d020a042456582f1059e0842242c1ed15ca2c2a22ec07711f50bc637b84a3072e0e6c17888908423122426e87c10f0a1e24456821f02f608442674403864a04440f6421194fe0842167c4a1059d0f7e0bd85470a6a08420aac343068222220a9c5c50b8216cc2bd8b1a808b054c02281548787230c414435394161fc219ac48902f6150c253821083db0f0c0f68829066a204c1a0838909ba20ac26c8a6907820f7441288090872100c411433583da20a41e184d711850b460d28b4a83db0f0c25184c708ba0cd40f687f1116a12241688397112229ac2e9835307a6041c37b435387121fc424484c71812133c4fd86f7087a0f7c43942d183da1d2c0f6833508ba0d4c45682d110be22d4439843d034e))) (q (q (ReplayFast.packedGroup 6 0x15c006817d157a0c14018816d13320024311817b0d6500260188057001a05f40b68999007200b44688033134600bc491847903a20a1402a80530046002c004849715822bd403d80d511de26744a4808504320a7c06f890912ee0b840c48a96847300c418280550016003402b85830d7218b430286b504c605f411c863f0d4e05b44ce80d90e0e03522c8c16d1339163631a8693035706a40d5455588fa2caa28fc279158113d633e868117fe17d221ac1a9034e1792185c6a70ca2196c3024305860a1a62183c16b14490c1627a805500a6015c02c84dd09be0c1441386808607098c1fa8302860b19a427a84c30c22189c21f867d07ea17d40d28263060705b41838a1706062c342e3851d060a1632181c3030616199421a430784c6162c2c885550b42147c2e281b7060e2c32182c305036d13d630b84f5155617ea317c47707922afa30bc61709be18ba2f7c8450bdd185e55b86170d1e192c0ea84f50c4b06a423b85e9047e158c51483bd0be218945fa866c8bd300bc018824f158a17a2347c8710bf71a3c33483bd057a18a439085fa90e300bc018816b04ce2892312caab0c491a9655e86a48f5b07443d6485d877211dc51783fa908b0af41de8720906705ac11684b88e432c343908a16904f2aac28547ef82f22af2300cabd0c011efe2478a2c8f5b0fd453e4797868a2b8457e43a596ee0e92201c40301a20da23c1c993132a248233cc5950cf11c5635c893d0c8914b60d38acc8483074c23f83bd04b22fcc12044f5808e137434c4471946a1704265438f879a1a2a1c5c0ff05770bdc1cc4225891e07541d54171894e011a03cc0df00f104ee07980b702760352063c25b099502b63cb87ad04b61c52055c4a9008d00161c581ed071d0006289853d0a22145c28080e9004e062c0f380c7018608ac1128001000a02b4055848908e213d40b8857d0b160aea0d9c099152905860d981608a1f069c2b144ff945214b20a8c4ff0a1e05423a4c49316f11bd623d8b0a8ccb147c0db465b966a2fec5af4659953a22d20bfc19902fd073602b80530399082653c866481d703ac10441b5836a011a2d1ca0b109106160c280468a3307b428c459b85fe0c04419459583da011a2c9c4df11051616245814c8b0707b433c45718842108c0334569941a244c18b8a08881b1274206455988322f5a2a6c4e3008d14e65ce8b468a17196432d806689e302bc53644ef80862e12143c44103aa12540bd81390b2a166c50d84ef0a7216bc1438a5089b7296c5d181be88bf050c543445d8b2613c45c441ab887606aa216c48d0a990eae1e283450a9a15c412385d1085a133a1c1c1d308f2158a110c48d07a6133a0ddc0d1042d04e62488382808f22c409c8881076a011c4138a5d0e9104e63c1845d0dea1fbc023882703520eac44c81bb0a16291c2a48a630a4a176411088b308be21c403b8441037e05ec4558ae307820f6458f813884430eac44c843f162e0884518449f8916133a240c4650762134a22fcaad08ca2c9a22ec3ab020e22621efc49307bd10561a18ade87570eac45843cb868a2f3a1d5c749008e209c0d3825b0fde07541228a630b962d945a18880866f11641d542e594ae055a110c3d310e2287c44741fd88ea0eec26541bb8a96011c59641ab8b5e05ec55481ba833f074c597825908f215a208cc19f02e5011e02381aa81af020422e404781ae22c413587bf08f2093c19b88b3008e041437a8119074e217208cc2e5093e2d8206bc749008e0cdc45983cb108a117c45d81050dea0424262878303862e7c4e3887117762e4c5c18a6701ae23ec4c4812d12c1011e3a483cb108a0cdc459878303861fbc12481050dea042422f88b1082a047408c8117008e03f40af80f3177626ac4e28bc704361efa023c1c3098a020c5da80a1014622e44e289cb11aa24ac4e48b9f043608841dd81fd008d10563a488450f06070c37a841509022b645c98bb515a512062408a7101aa2eec5694481852611b45da898d12aa04b447b446d91f204b44ac44158e9221143c181c30fde1bd44bf8bbb1726035420a445f8e920984458441591d223fc4a1807701a221c41f1888e8797217419b88b304e622c41dd82690e920e844f28263164a1efa1d0c3a1077d0cde1e583cd066d104e0d281c30b450f2e45887ef0f06123c5a385d1144e2f6444043838872293a19bc1050de90c3e29787e485cb0f0426d40c982d62d5c064887b14490afe263838282d705ac0f682e485770aec20982be85cb0f2c452888309820c3c172816b07ea11b422f84d307821f74244880d0eee075419b8bc310ca0d14161887687970f2c43c88650eee0b94187880d110605ac22f81a909c620e457a86e909a628dc3ee8077078221dc0ea8b1a87970b9422f8bb910f10e0e1e5833786022c8c2a485810756116c2dc430f910605ac5cb8aed05c90c3603b85c307961562172c2e502d606d60f68884811b06dc04681b485cb05ac0f682e485d305e452842e5910613740b5c2e9090205ac45941bd87962afa0b5cb130902220442e83bd08da1d240b584cb04b6209c08287830dea1fbc2478c050357044444c416b89021d2444088a510ba0af458983bd09820fd42e3879309d6277c2dd8a3d02d606ac0de82ff1132161424088a507ea2c4c26085c7110221741de82bd0e921e4c4ef81ab0b76) (ReplayFast.packedGroup 6 0xb2421944f5845a0aaa1d1c3b908ee28bc1e68343077211dc1d1842b099617042e682ef0442166c41e8843099a297c01941f582d607d2219c0770882296c26d8537086628fa16ac0ff073100761a5801d05a9127e24f874089e71dec1e2877c884f074c27943c7884e1be444983c711391156245845489e707443e5444f89160e0a119c177089e08cc25e44ef88f6288c5d9400983a6095c00444e982960fba24fc3c50e7d114601e8043065d10d63db83c50f69109e2138b7b0de1109e1e68bec85cb064407682e504550fe65488a8e83bf24fc1fc8934803b007400f81de80c301940308398882b1f340bd876088231f240e8879487ff0bfc2b543fd9342275c0f38930879f07640b9438d82f610ec0d481d515aa091a1bcc05d02f90d9e0e884c5068a03442d88533167d0d6e1368a2086930f1444d42dd840207640be400581ca0b741b28004861310ac2138c00860f066c10042f98932156420c82c7096e0e1c1b342ef886e127a16fc15d02b6000a13ec58f142d06e613b8c0e8007000c2b84193800613ba09ec003032504e60018b748237000c17c40fd80060d22075c00315a103160018a7a8177000c539409d80060bba010c0030041019e001806680b7000c5194025822e04e409e8025092e0a02012c11b027204f4140813d027203f404e80a10146025c041805b00be05ac05f80bb023a00941838278804b112c2db84a302d6058c08c801f03b209e4160820308d6044425a8a8906a20d8c161837904fa06e4015830905be0094075803701ca0e342b985770a0229640628187125103ae4b88951123600ec0c380ea804b0c241ad8025123506e646d8a0113d626fc48589ff03620c5c0dc8702804b0c2416f8024861327c446e891113820c240d881b90e01009601b80e506b624a449988cb030e0a34012427d93a2274c4968957139e0b74054835b16a103f609c816b027a046c1e7827d092e03f425c427d827a04e408d827d01fa097a1e7c00302d60f3c2b8823101fe080c1fdc46709750f3e09e8139053701340af413982d60a6c14f8117144207fc23381d9023212e2024c17b0271009601281b10091066623a84ca827304e42a283ce832f06040cb819909790f2e1fa847d03a216c21d5c00305ee29920a9c4c102a50e0e262841486071304181400b83a6002a1c0c25907050c9624683aa837b11dc0de40c980360322190c4c5164507ae23c81ea861711dc55f430588ee14320cfc0df033d0a1e1ee832e84bf05ac578423982d62b9a100c16b0401081e0b58206840705ac101420d898a083210ec4c51639083e0b5820e8423122c5fe420588ee284a0e6c4c5173d03d60b580f4836f13145ea41af891e13a20d1c00305f6068c53d419f8152030a0c4c043007e0d1c24d8380830b010c01f8347172103561fd84510b75029605b8b6715b101660b5820480af1654374405581d2022c00080b480a7069c1298244806706142d140318006019c19081a3097100be00180a505f20c8425c402d88ee0ee45178bac801b000c4c582ac800719e4006865d1556000a006c00d0c360034029861d0d3211d41fa860b005e18340188285158216dc13c83e707c2179430983cb0c290036019802d00620a14017800d00ae014c3028ac10b6e05f42f5827907ce0fa430085f7050e17ca029c4e30d3100b6019869903860984006805702fa00b455e858c806700bc3254031860a188c30481c30d3200bc182865504aa188c006805702fa1c5432281ab157a1aca017c00302d62ac2005c47904b20c92001c62900061974005802d8d32138c34b400b8006002c30f86a90cc611f43038b8902da097428d852f0fca1902005c003060a002c3428671060a015c02a805300b21aac4228608801711e424b85b70782002c01686610c3619f42ff825f077a21740d284cb0d1a171c5dc83e10a4a19d453085e2805b002c0e6802f005a184442285e4805f0154029805700b217bc285402d8b6e0f0424b847900a6016412f802d0bea2c2c42e840f0bf21e24225402d84be11e45c4816d108a146c29787e50c65002e23c86570be2183c336825f171205b428d852f0fca18c2004cb5f02da13fa001c0030c52002412782690016181c2f285eb0bea00b42f6400b80ae00340be8abd005e1a0c32486110cfe19f433384c1086a002a017c057001a05f455e8033006200bc30f86410d521abc337816d02f60af44cd402f805e10d41c183bd03a61894307402f8c9e2114323402d83a21892001c00904d2000c31a86a7042219f2001c635000618741088610800718a40e8847d0012093c01685df0d6a19440d485af070618142a4854714520c2c0b687930a3a14bc56183ff03de067c0db808d05c203a410e800309e500b6182869f043e015c006817d03a211f4016816d1212103c20883fd081616bc412402d83a217b42d7821109e9002611c8629060a002401686bb0c0e2dc412b8652805b0c142f482630bda2dc43044009801a015c0be8abd0012190430585eb0c7618c431e802389820694005c43b0605002602b800d02fa2af401880090c3e181c35486af02f62a92004c1d100ae00340be8abd006600c418284c1001218242f286010bfe2dc40bd856f13320fe44d8400980ae00340be830500aa014c016803100b2002435586a50c362dc40bd864f11a626640d781aa8013)) (q (ReplayFast.packedGroup 6 0xf6e24d84d307b614a634d85278d46130e26f865e87b7126c2698009072a0e4c127826f00f205ac018805d063e0bf426f889b06860db6456858510e50c7e0b5849b0ab210641b6857285fb20ac44e88b5115e21d43a681a713f62d0a163c2a505322eac05d4023847e09140d386be800f072c0e480068013126c0118009037f092426a400980462a8c004849b166d008e0118009029b0f6c4424023829a008c29483c9058e137c42f86f710e60f5421e82fd09861d2c3c28077034a2cec0df8521115a0fdc50a42c7829a0f242948023049e22d437c887508ee13bc26585c70a4a1d3459d8786837f2af42ac8179058e06fc293831e8a5305340118009049e212442386e108ee039c1e48837099617042e68b170fa10dfe1778842829b00241bf83db00120dfc275800900460dfc1278471090a0f340a684df10e613e652f88ad10be0c3621b848b09490536127800900460dfc23884851512137c1a1814d091622b42ac8785058e0c321bfc37f1109115636f87f5107610dc22a44eb913612c626f883e890b137c37b4471908e0e8c370444f88ee0ee423843db8b2620e21dbc4790f65050628e8b888047041401181410b2622120a0c10700460e1c1bf83b709be217c0a088a6876f137c44d438d85de22b21bfc24f070e0d7e45a889d08ee0ee41a18861099617142b2835f057a22a21a9c1990642171a102c22f00cd008e00481071072211c41f87f708ee0ee439984d70fa1002624d838700120b0c38384d316d628dc1e083710ab22a24127826d06a60814011837f0f62002c3ba437f8b4e2f9c38240238ff61e64392880f104a008c3ae420588ee0dfc102838d076e158c2878484876f07540e9878c871b1ff4394881d108a1e6a102c85d071a169c10281a90e010e360de87f886ff0dfc36b86cf00161b221bfc85d06161b8a1a9c3530ef2219c37688110fbe221c03b838c86a72a241db8a81074a226a198ca1d168d08461ed8184801309a4136849b0422112c20784b100120cc43d9873d101a196c43e433184d209b412784f906a60cc439a4353834e15c41de86f507021eea004c7c100121d2a198c6f50e890846134826d049e0cc41a9821106fe297c1e48a89089e1ecc39e884f101a21f443f81a7086e0c0a227c4f9089e1c643a287470e82074c1fa819909160e0c2e2444f8986069c5a185c70b8a13ac2278529112a228c17f83f70b3114a642282bd14ee1eda227c7a710b2214c42d81d307ea113a1bfc33104d209b41bf87b30e7a213c432880d10fa069c21e830286ff09a4136824f09f216f439c87350e8a0ef41bf8529033116f62b883bd1686171c2e084eb145216f43d5837f0f7516f64228b2f0f0115c63d3885903a605b45618a29165e1db227cc7ff0f3a1cac422882284230d4c134826d09f2225c52f83c90e961f0444d885f110620a445681d308fe0bfc1a181a7042113e61a9833b0e96130c134826d10e61f0442f88831052229c21e82fd057a069c1fa84f9142d0ede567882086a70cc41db83c9110a22d427783530e9913be1de886086a709b4442824f1686171c27583530f521ebc1bf87c686a709b41348885049e2d0c2e08a2906a6201c3d08731108a20ba1e4c127143d0ede1988269049e2a2445a882b110a0edc39b87430e8a0bfc5ee8198876f09b44428a89049e069c5a185c70b8213ac5148aeb0f521ee43e382bd14ed0d4e0d3824f15d500ee4a2892112f200ec4c34347807a15c2157c34717e100be24d8395005d04be476812f12ea04b4489421d90e61bdc45a83530f0907ce47188fe82830edc27740c984d60322052c141014900be17b802e83cf110410e413184920aba097c12f0262239203cc1f3109220dc1e4883e8077079c03c4037807600da28cc67b0d360ee434541b5808e14640da449f893e1d322b0c88b0ac222a22ddc86110a60f1442840ed81da03844af45b181da03844ae4229820a04441f74027804e08a204dc09b15b10c7618e8a04885f08b41584289885e0a221d2c343074916b638e870903561d1a268c1010731051e0a38080805b0bfc016428985122b4a18ec31d121d092e268824a8b471e143be83bb0ed9049609282aa8b432e641a8459d90b2196c3ff459b8dd21bdc1de86e483e307c4137458f853e12e22c6c7db00ee1d622c1c6d30d82096c36640018002055a0f9c847106e20fc185883882a711dc0a940099052002445340b3897202cc0f945778e66098c3d14289851e0a244be457388d612e40f88ac68ae3026401843cf868a0e920ffc3ad077d00de01b897083b327344bf812f12a903c610183cf03fd02be05780f081ef2834097897281cf20d442383bd107101660ec8058811303dc05b407181ce0222003c071000e04522b7c59d17d6211a2b5c6c304b21b1a044c089122a038c48e455d87ce0f6408a424b849611aa286c6e50de20eec37b40e781ce143205ac0b50b7a15722a2ca8b108d0ea6020819500cd0d6e1a283a8811f0d6c2338b10811303a407380df128102162a28085011e02244634085919e021447545458116024404388c88a1b03b4070891681b30364470450b94d62cda217c28d15a50546217884680eb0ac407f815d00cd005e00b8074806b054401a40d9825a246205bc0b701b1050e0a1839a886b10d43e141e983ca07a44cf44ff85fe16b2219c17b07a2) (ReplayFast.packedGroup 6 0x334023424582960932121c9d712c2082c4d7406586de027425e405d80ca017419e422f889a011a015c02b005226a2114c2e305b6281a113c3771565081618e8315063224320fac7d1109220fc59e883683d30e541c9806683c707a449281e3125d07c605d82a8836312543d6419f88762c3a0bfc17b136905261fa814882af05ac10284ba8293131c0e9847f090d050e1fa835281f3165441c40f784ea1362073c5d30ba21b9c1c1408f87be0a440d5408b892a07542d94087897208bc2b9407382d6080c23384b880d7118423284b880d3012c14d400d801a160a00ec41902fd00362b5825704c61b72004c01d0012044413d4009803a07d40048087001a283c4cb80ef020a0a140f081d7011e047c5d088df12ea06d404584a3045a055c10089dd0a26058c29e89c30416089a006ca0f132e03bc0868105050a003408f8ba111be25d404581570a22144c27d8575000a28245d088df132e27d4034836b17260c8c4ea82b301ee06c40398a02801b04a44fa810500d601a40068143025d023e0eb8a210369021e00e8111151101a637b80458d8a098c368403584b61b1200ec01d03ea06d4116808f097a0ac40658421017500761af801d001200d40f88435093e074c0d3824514c6172c0228b0d1509011600e8009006a127c2dd865909e607c40d38435064a10fc1818560806b0d7c54489f4803b041c0fa80f900120d7c01a801d0506279a01ac1f500120ecc1a781b504860cb41b88711025100762ab88930df20f4443a4009803a0fac18883ef025600240fa8285045213a41b6814913ca27e44c8896b120e0d7c0778045010e078428880350a0201a40cf88d9023e24ea066c78709ba1e1200ec10707e6042c0fa811100120e6c0da80f901ce090c1af88fd003a27940d98129019a0ac21b8c46506fa2c44066c23501990026544822903ea041c07c800885cb022c17240f985060dc2004c107001204a411481f50162033407c8384864b20a43e088b503a60c921b8c4f5036900260048a88864b226c19288908013002400e435f86e20d7c1318a9886e31f043ce825b0e310d7e3a582571051007608383f3045207d408f837100d60cac075805f003a023c0da401d836a112c1588419095a12cc00e400983ea0d7c1f58243008e19642b380090fce0dd61dd87d686bf041c11481f5088e0d7a1b8c09f00d90db60a283ee86d704ac5d0812e86bf0a0c156434788ee0eda17ecb1108ce2882121c3390676016c25e84490561087612c825b0e2507d60fa811105fa090c1af8243068e09fc10e424385fa0d1c01d834704860cc624286f884870d1c12184df09de2212121c36b112222d43a583d3034e224441488b50f0a1234198824286d7161c1a3435f84fe27921a3c1f502a20d1c0838849107a1b841e9827f13cd0d1e0a883c10e661fdc42481a7068e29243e84347907a123453185d9168e1d9a18fc4dd008d0bf608381f4840b08c410241ad930606b44bc42f9800612da163c423045e12f2157c06316990876147899083eb2a240fa821d045227d413dc105078d087654481f5043a00cc13d828f0452265a13dc21d107a20fc4248847106a1ccc50c8345091a098c2bf84ed0f4615b42eb816b05f20dfa10eca8d093e098454241f5855e07d413d89e483eb087415781f5107a21243fb883f0fa210b457d403b807620aa0fac4df153607d2157c2af02a20a3c13d899082a305443fb42af899208764488829113622d40fbc2250fe107d626f889c83e32d1441541cf927a1f420dfc4dd0013002445a414d89422b72018c03114dd039e37b86d10db21b140d38380806325ac09689068013159c3f84007800e00c4088800880a71ccc3d18835108a2102018c3d90b6d00261c98395001200c40a6824f0726126c1ca8009006209bc0b58007178a073c02980e709be11dc415874d09de143a073c4770fee1ccc073850e80a7126c0038393072a0024018826f02d62f140e78829108e1d2c45a82af00a60f041b88a630ab217641c640318382093c0e580bb0752193431c8619157a00be0d58694800f001c00481c1005e09a401888790dd220e439e8593110a0b0c43e877710ca0fd403cc1a503cd00c6003849b037e001c1348387006213ac1c3802f0062001c134824f08e2137c1278007005e09a41c3803108e21d2c56584f90dee2a24439843d06860db42e18abd0b0205e43c28525154100c6127835e805f0414003c0310012126c00384d5053209e2003c031043a0dc42ac8009072a0e4c1278007005e21e4442888309be1152017c21d0782093c017869b0d162174335402f87260e54004821d0062001c1f8837104de05ac1ca849b072600bc1a3832a8077137c4144031843a0f9c1f28009072a0e4c1278031110a19ec44180bb09be01e2018c21d07ce0f9412780310d361a8c345862f0ce500c61ca8393001202ec137816b049e08741f383e500f204ac1ba836b09360d8c018812708d607d40508a8903ee07c401d827b0526276a10ec49b09a600241ca8393058e001c17e821d02990bf600780110229087654482c707260e5400480070ac6093c24d84d307260e54004800700f209bc0b58031068e017418f827f05fa137c10e42c78936134c004839507260b1c0a68393072a0024163849b09a62a241ed85290ac70e5424d839304de05ac1a3802f0659)))) (q (q (q (ReplayFast.packedGroup 6 0x1df444d8019018e08e412e8149070e16dc0438889078211dc0aa8aff07ea22520a4c019018e08e412e8b15010e22243db889502aa125412c814884bb0b0c0e0886b17ca1fb2128c1a903aa16e42a48525160a21ca0f9c35f03e505be12c825b02de02b42d58716843f12541ad416f84b2096c37e40c7843e05bc3f880190fce011c38e846f09ce298c2e58375018d087e0b787f1003200bc14e82990396072404c80c904271e3c3f387590772002a0b7c16f0b6e00640e3c595010d05be13a83dd0fe200640e086d50eb21c743ed858d088205bc2908a1b09cd006613980190f95026624b809880f30ed45c340198032125c017829d0532072c0e48079013305ac58a80f1097203ec0014079805e00642e78273054209d414c829d00f2209452081c90396026406ec445097902660f48af901321e7406e81c704c61d94416881902f605b40688946838f074424983f70dfe1cbc3938725164213041a08a450a6503764ce80dd02da1bfc1b7872681bb105440a80d1129d026636186db0d9a00342c840798b6e07240e5841915761564529840905da07a400f82d307ba2a0a00cc29d053209d413982a1042601e441281c700321114205401995c605e420482150032006c2ae801b15c60f0424e809901ba09441ee821f0e5a205c3cf881f100611e41ce425184a2087e3ce835f043e0a6a128c7630e5a205c405879f034a110403b81d109b5071e13982750db101e61fb829d053209d413982a103821b640e382c3146e1d7c395880900f2206a0e3c493008e1d7c39581c71025091e09784c903e508560ca82dc838f06940bd843b01a2071c29185350b2e085425384048473011c0f6c1ed0191084e1398828813316d404c807b064e006456e412d92f623c4096894c805f09cc326829d05320a84017863903aa103410986b10c4205ec21d81a90471084e12d85e704b607540d4821302f610ec11cc1c70a42286c2dc4213881a180a017c40d038218e4017861883cf0b7c2c741c795720ac20cfc7bd0f1e06ac3a9418384ba2e24298855481931cf44418183107209840e388850eee021c40682470426125c56085b704ee1f7443e86e901921ecc5c4816d061e146a064c87d07ea1f7441c82610eee070c0d281c7110a021c406823901920ec443c81e710ca0b0c1e885a10b8e21fc292819e84270b6c0c1c8830426060c3d94213810e20340e3888504e62c920c1c087101a071c442827304d207743bb826314d221fc0c18af30fb9071e0da86e9010e041440641b782220efa0dac087101a044443c83cd036a1744513884f1512071a0dac777087e28c43ee40879106084c41c8255036a22141238087142228dc1e08879074e213a043c7dd10ee084c41c82510dd2220c12a8087036e1ecc11e80d1017209e44b042519106084c41c8255036a22141d987dd14ea21e4535887d10ca1ddc1fa830108820e52109c883036a221412384c70fba075410982750e0e03dc45b8af507d229a443b88790906219443f834505921ddc0bd843b080d084e0da88850fba075444182470dd2084c1618a11146e1ddc43283c110f20afc180845908a610c2109c6e9010e220c0db87b30172084c12d873c84271f7443b80d1092a07540438777035216bc0dd82170a8e21fc0bc8535157a084c02383970952258a043c1b70f6609b40438883049e29d420c887f0fba20e40478776848f11d443e4087810e0b6c0db826d0f65021e0da8885110606dc3d9816b092e12dc25c887d0fba001c11683f508ea21dc41c8087067e2f3c39e41b591062a7c0da81b70f6619ec116826d048e10bc0ae82df075212f40308392848f06d43ee888303821ddc39e843f04b62c1c5548246836b13340da41b791061ddc0db8885087e06a443e873d0606213a123c1ab14a21fbc43f41b7836e091c43f83f706421c1c1618a370eee1ba41288864864321dc19283210dd10c9643b81b70fba091c43f849307ee074c26380f7116e292c1f48879008e21941a2873d08e610e44464321848e21fc3ee873d04ae06ec3bb4247836e1f7424e8af50eee1ba41238879146e21dc192853314362cbc4414247836e12743bb81a915ea1ba457183c10fba074c12385490a8e152c29a84ed064a21dc161886506420c0419b432581a22c0c1998179157a011a128c2bf10f106de441883909be221416d887d07ea2b042db823d04a215243bb832504f206a443283e1036e21e2128c83904a2074c11f877687a32a4c26543b387c20ecc1dbc5b7008d0ece1f084e301ee20e2184c0b912c9084610885e081cf0c240734395898e230a1c9c55f00e90c361e6830c837706a4248817b037507c61c98007072a07c216ec16305b90ea60b5849b045a2c4425c839500050e8e15581b305610e761318b6c86470fd423e8322871b123c21f84a4870b0984185438184d6097a199c489066503f624d80fd04710dfe12a8bd286fb0a74151824c826304c415843778936055a1b8c4df0745039e0738a3086df03440bd894e86db099c12f436b88ea0e9a1b3c47908ea1e921a9c46307f503d637581990dd902e605c80f4869f12543cb4325892e142a191c49506cd0c262148308863b096c287431986be08b40a8431587da09dc1f5417d8abe0e7202cc16300b205f216dc047172e220a14dc46d13090a46212844a84f722b426e88ae819b) (ReplayFast.packedGroup 6 0x43c007406380ce018c02840d596520322063c1cb0005003e007810a818b003c0f340bb801e07c203ac00f075101be00780fc80d3003c1bb4067801e055a02dc00f03d1014600782f88013003c004404f801e0b7a025c00f0755010e00781a28007003c0014041801e04e201fc00f023500f600780c48043003c05d4015801e0082009c00f00cd004602d800f802208e4021800f002a1334020803f0d0e1a5434583c50c72004c326810500320fbc068895302f61862009c639001e1a1c00a8011044a1a2a008c639002a003c343810700320f4c08880110c99003e34d800f002a13340098185045d004e007801501921a2c28c8343002600641c7803d0ba2289c2df84510ce500f600a84cd045e010c34a8437146218e2009c015099a08bc02186950916032423b868b020a193431c81d5178219aa008c0750c31003e0088387007a003c0ac814f002a1334117801900861a540da848b00260f5c33981370c31004e1e0868b0cd6141c3484011807a003c0ac83c1002a1334117801909362c440c4868b0a3206d431580350c71003e009804b00a20cf400783e500220f5c08a803d04d2005426681ff01d60bc40b581d706e62c64117404380861562022ca2716dd00f632f801509be1a6a017c255011d005611c80130096010c01e8051005e005419e86a3050e16dc1e0869b0086156434a868b0cd61a4406a80c8802b005402882c0805f1a8c1d08043007a00bc143868a805f004c02580510679004e0c18045009e190c31080690086004c017817b029a1ac2034c043008200f409f402f80d21af41888043005e15642b386b680d318840218041081a2e3c35886890c860b240bf404f808a013c06380690a4e0c44025803f045e00641088159020a01bc2fe80c90d1619341e0825b061501a606380690412130c034c0c70622012c01f8019020e05641f5806e809f0114063822f018e010c2ac86950c3201dc2608043007a1a8c2fe83d505de069448089030baa0c4c5e44045809e014434d8199081a0114148800d02dd01361dd8a3a808b06642db840d0d36060c0268041007a00fc027819f00d21a5432f86190356193413b80450c7201dc0bd88e705260a3c09688f304d608da0d5c255011e18e20cfc40d098209cc13a86950c32193431c80190cd606a416741998d3613040c18043045e15643518695091618642fe81a50332193431c817b06362c1a0ccc105008a0b4431c40d5857a010c02083b901aa27fc20089be8307010c01e832b0ce505be02384e30cbd05261de80c8827f23d44da8317136d04f61b28a0481f308142b440f7871204a203cc13d01ee138c09f80f901ee01e41f48ae30446052445681ab0f09052612a82530e161d243a7407980f204f427180f680f306e407b88050e5e04fc1f485b7037220c4111848915c620943b2843b00f2115c083841305fe208207cc0f701f20fa42db854c81f303dc07c81c30f0903e607c80f703720fa42db813f0e5e1c2c3a8822307be2b8c3a740f9851a03de1f485b701ee03e209fc3e90b6e136413b81c70f9504f61f483b6826311dc1a185a8821705ac09e846a81eb10fc11040e794562f8a060c70d04b61e4203ac1d5091e14e201ac47f0686123c0e880e68033011401a80190a3e08e200cc0750de600d436580450db2006406086d08033011436c803501ea1b540ea800d0472125c37b80c908ee05ac1368b15045a10bc25c82fb05aa006418e86c481eb00d4063cac10471030606486f703a62cbc005854700322efc37740758d961bdc02286d90b36002c3688035047201142f0851f04da05ac20e849709aa08b458a800d0972107c03a4035808a1b6436586f7019200d43688259165e298c2e580570dc900d611c80450db20cc4370826d045a1b5414182a90382085455e8034813f09b421740658436060a022c0c9008a1bdc11c85b7078203d43708477018e042c27685c90996098436240458dee044437880c9008a00b437240458dca0114064809f0afe159411c86f902221bc41dc84850dc211dc1a18b8b045a1b540608117019604c4365838d06c2072c0e483c1078e0e1c032410b82222ca437840f596e208e2063c1110a19027e0888bb30de102660ed820280d304fc03440878ab6001c5154061800e018203cc17b038606945d24057877a2d0a024c09f16c500be34486210d7a19dc35880490c85008e22284b6803301e4286400d810e09d402b8087018e0064017829d053209d413981d50382072c0e48099001a008c2a48a630a3a172c2cd80f502921bec085874482930664363852d0da5042e23b831c806b042c01a86f682171b2c0d586f2810f05240438239092e2ee40638019038209443c240878472052404383ad0b6d021e1508275053208e40a481b3048e0f045c38273005e125c5dc80c700320a74043810b08be23f40b78a2b00c20262085c24707822e1c24b8bb9162a0e6c47e82590ea61eac2d587b4810f0064264810b010e0ef411c829d097a103c58a801904e6070452985ad0b3a067a085c2a105320a7411c8149005e2e1c0308a2b021602645d780ea848f2e1c1cd8246829308e400c80c703aa07040a4825d035216e42a485470a9614942768b050536021c5ec83c10b6d0a6e24b808710e60b0c2db88910782100a12ec7850032031c0ea80870b4611dc18e87088293)) (q (ReplayFast.packedGroup 6 0x6040bb805105ee00f425b405180a200f6231803c80a312e426884b6809b0d3415c4041801628dc24b84d307ba000420c8bd7157a112c17582d3067a007c1bc40158e8a005400884c7001628dc00681a70fd6222c3c082cf01a204fc3f788a2802b0044000824f085e1d1412d82570f8900465b88823002a2dc40008285002200c61278319056100565b887fe80232dc44148011081e1bd4064401196e220a4525800b146e125c26983dd001a2b04000844b00fe0abc06d8a55097a0a5c06483bd075a23f2005c00b00222dc440d401180222dc40058829092e134c1e0801506d6010200ac00100620ac45b8800b002a09b4208401596e2002c000803105621c8c414880108ea0fd43e4875f001a125c26983c1009a1e5402884bd070e001c00a4051881e106459a88250b1616242a1404d962a04dc1c38015802a2142018c01116e2002c4148219045a206c3ff849709a60f041dd804103fa00c42e0845b0af61772020c49709a60f0442e880e8063125c26983c110ba0eec3cc81eb0e49002e0058011849e00041588b71050a0c62005ca890016226c005849709a60f040088b390a9613b406a4011892e134c1e0875b03aa0e943bc400b892e134c1e0800b008228e45e58afb0ea9002e064847709961704514877d0022000400585af0f1a1f8409b842e8023003424b84d3078200040088031008203245e987570016027c3c6404185fe0132018c49709a60f04018870f09fe0f3c0d481d50eb500c63bf87e901a2125c26983c1035216bc0dd813f0a8e05e41b48abd043e227a008c0110fb21dc457b8856802300443aa8be70fa90046008876f0ed611d410f401181a206a40dd8ad7027e1fbc42a400d94960062000c001001a2b02000c00100220efc0838031024e005a01ec167008100c60888282805305ac0314021898e022a00dc00514cd005e154800505550056262834e800300140e580150002006c07b80eb0396005c5d7401b8022001400082ab0396072400a8029050a05ac07880af01f60084063801b032601ac0598b5d172a0e8c195803d05060fcc08883c71512244c46f8997025e16c4018403d8256041c0a583f91512265c076891311be00c607c80b480030004008800505320492000c015024200440028029011209b414c81cb050a00040188019020e22842e789db1322269c46288d900aa24ea018c12b15b200c2000c01502420044014808904da0a640e58a89020e043c03d859b17c2001406c807109460a142e78001089203241ae89a5131e2a9c4ec88d705ca27da000c08501920d7445f88c1134a263c00089d8802b00140e58011097a1124001802900120a64090810301920e6c0a280a5020e106c19683f88023072c0088235053a0a8c01e81dd049a118c2338469017a0144564810d002900f60e5805b00da00f202dc235045a2d5201ec2a3000a04a40e58235045a0a8c0148005077e00e408780b7020e01ec01e404382460022014c447005100e60ff81288053126c0e581c900b6010c11a805108c600441658a4108420a74151807504660d8c0028285049a128c18c89e11312278c4d089af13d203bc0488029031a00e417340438392072c02d80dc807b07cc00c4005854e08e401e82a100e60014152815b009e008425e82f3049a00fc2e78ab50fd500fe01f804280e708e408b8072807f00fc13182590e35012e38e82630f1d010e38f87cf04ae1e4201fc0c10f15001608b8004803700fc02584bc800b056415282a100360774521801b054a0a84153800506da027404c8043029a066c0b2404385420a9409d82a70486010c4ad80a901be08f4142811d018604e428284c90a9e0992021c047094e12a4066820b12d2010c4b6409d854e00f404cc2a1054a093400dc2a5054e0a8404c89d700361354233820306bd006e15382a101320a944eb801b013a29044d6817b023601cc1af409d854e0a8404c80a1039202745a780ab1692256c02380d1037e224a055c1c901420b2c0ad8012813b294c2ac80ff0325026600d82a5054e0a840e08099013a02ac0ea823f0a92149407480e302f2058c528814d087e1f0a074ca691482038a055c0a10f3a05340cd8163048626bc0798b4902f6004c165882481330d7c00282a5054e0a841428215013201cc074817112da010c055896881d3079407480a9041603340ab89bd032208ac29d85011701055e02180ab1371033625384a9137a010c4dc401b800a055c00d80cd03ca1d4a00dc2a5054e0a8404e8753029a058c1218aef003605d20abc75f054e0a8415289d7019a1d4c12c8784819b0a9415382a10406119c03984d5019901ce15282a700e6010c17e40e38276090a04ec2a5054e0a8404c8161048500f61a9846308ce010c25c400582760a9c1508157032a0a9405082a705420a14497891901c6058c0a68925031605bc11580470a7e15042a98579007a24e425e800502b6027449b403d807a010c17982d9127e077c20b416f894e12a449f80431271058615282a70429055e4978927041624620a6c1e307f90266278809915dd04fe24a8216827326ec4b5820b13b504de0038b18825b07840fc81fb12ca05844a5411b84f6011a08ac39909360e7a06cc0d9123d02ee24d816b045a02ec25d410b83a6096456140fd90c203243a687c302da25ba01ac3cd0069019e1e68018801f) (ReplayFast.packedGroup 6 0x2c00e8aa3003200f42db83c11582032403a808900a600c401c803f03a2015c0de8895107e1d04032877c80af074439c883710da01943b940538472002c00e8aa30a3d00f62db83e30039007e00f8546801f0ebc00740258202022c0808399007a017c4c6401d958216dc0a5801d04f201d40128008803b16dc0148089078200742628053108e20f442087a306ce12541a28a1907ea2b6a029c5b700ea00a400c83c100de00ac42e80c8803b022400c8075111220fc3db8895168214dc3be81410e81003602e85b7023a0a0400e4009801a016c2db83c7077e2a24004824913f90036064815500320f041f78089001a00a4029803900de015c42e84c10b8a225444481b10f6d016e082805b15820fbc1e381b7151227f202dc10500b628ac036405b80d200341df810904922ec2027c05b105500a642f804f050a00a403a804f0056032454483bf08ee214c11c85b70782216418584cb07ea212c2e285c100f20b0c29a801900fa21445a0806101a20c243d34061819211dc03a8a89009e00ac2608bd300c21ffc13587a6809f01ec027886080f701ec41a404f899a00a40468019009e0244088885f0fae1cd43d38853091e098c0e883cd02a60322048c049009d0236082804f809e1ffc42f87a70fae096442c873509c205b4514810b0191013e42f804f000a0c7a027c4cd0051001601e826d085e0134027800516b5022e2af8398811301f43e840858b0e0542041cacb116901fe1ac890480fb1fc42a6807d00ea00643f8802b0fb61f9c0de80c880fb1fc43f585b707c60f0403a802b08ea1f5c3f18b6d0fcd01d603d8239022201d203dc00b047101d653f851e809b02ec0268b1880e70cbc04d832880e3137c3c3406f91361fc444887c10646229a035c12b139a25540ec813302be025c47b4069800a039a009c26b0025014e029884680c709b401e842e80c30d045b4405b8056113a00bc26d002d01560b68010808b0f4c09a8b730a1210ac022404181f6064a013c04110e500060ac827100020ab2002c00502ba03fc013404b80961fc2028c05100aa0a3c4e34055852a01464c0828d131101260248ae5022e0a7c1c0404d84da05ac000855f085e03fc08a80c48087018458040419052226c1458784806f0104021802b006e032426983c110ba1cd2021c741009a0444021404d820e1d02015c54d00560984020c4df0e9900ae0208ac1049e00ac5f5404189be010412a882a80830104021c2850a3e1532020c4e3008e2b040a585b6803f0fd400f403f8f561f0418587b680732fac2bb8846801b09ac0064037892e08e2018c26b005700940064023804620a2014c83510c2137c42f4027871601040be4017845a005a011c74b04a6211a010c16d08fa09f200fc34108f6008200ec3f100fa27f200ac65b02da11f40d3825703a615242a387930a3a14bc50b8acd011a15540f782e1031e009a006c2390006008c0eb844b02d6003400a84ab096a154405f820105120cfc08c8111003e15141a880d3044e16dc19481f4802b000c011844b0832108400681d706f60414088810d0212083c00e806900de005454483bf003203240158a110586065c1e0814702ce23f405381690f060a3c014402b86f6041402a4029908220d4557883e803b044400e8497007d007601480830006008c0b581d708d60ad4225841908420d2c25d8109020a083c088842309462a241df83510012007c06484cd0b6e00740b9805d040e00ac188811f006200dc3a2871d0e6a08343a04037808606b2018c03713da26cc4b289f1139608a40c380308047008c082804905020dea011c1050072012411c8023022202c4001816b0b6e2b045c9824b06a20adc195805c80870a3c27285db0b3e145c28a84fd01c2233409689508047075c0b5849b008628441b980228093003411c403983ae080c1be81d70406013401c8bbb047500e602181d70b6e081c024803880872f6c1bd403f877e0022001c2390006004e11880cb04bd000e02882c700a205ac00184431665000e00985b700a2000c116810516b200fa001c0130b6e014412f80030146010a001c051000612f2009c1d702d6016c009833900ba0ec4235849702260fca02dc1d702d60cec02e83b100b501761f583151581016e2358497048a0fca028c1d702d60bdc08280510406081c080819d00260cec02d8a21095e11ac1bd82810b6e12041b9831480b7075c028820302020252028c0fb00a2025202ac00d05010146082837b01f6045c00682bb01a616dc140404d83420c1a020c003089500fe0db8008807b000411c403181ca1ab409e8b52802b0bd4162844a80230fd423c81d3098e0d042be810a801b0004133842e8017002c027800b15820a7c000844b097a157c28182c305a9002e00a876d00622dc40058a37002a21440208011001a000401e824f085e00fc10e81d50866218a01ec00d0022002c51b801510a201043eb81bb10b500c60058a37002a21440208011092e134c1ee800d0ed21f4c01881bb109900560208011001628dc24b84d307ba003400a803110d21dcc43781bb0fb500c6008849709a6002c1ee8b710002093c21780ad04b2095c39d401596e200041428031002a0104008800b146e003401e840f01921bd444887f10f0a06ec456403d8082002c51b849709a60f74000844b058a017441982d7009a))) (q (q (ReplayFast.packedGroup 5 0x1d9c006c17902f62af442140098016001c42387670f4600243fb81d30ade006c13f84790032000c399826f063a0ed450f80d7106d001e00181070016004c006800709be22ba003c00b000e126401940078016000c006801d09be04444158037115211743e1816b04fe00ac11c8559157a106425b82b302c62ad40038087008600940208058803b002c038800c8027002c00680710006041c0018111003a002c13f8003001a00ac00c80230102004c03b88fb0016006400680030056008c13f8081002601dc013802d024208e4064800700fe2382009c00b002500b6005890700ee004a013c127075a04745fb4023801600640888bef07ae0f2413f8bf71726014200ec003020e000c088800b0032003401584df112620ac0dd87f28037041c001401389be21d2006c00b006622d43c2843f0e96070c0048829010a1fc42d7808f0a9222b429282e9157900260888003801600cc00180090fa2002c0ea8849091e20fc423800d01921514098400d847a0212004c003047a00240068785002622b43f88023011d004e00588b5157a297c0bc84bf035e1fc2006c00b09be2274064800b001a21d43c3802b0772050c454400d80161e1c52f88af005e1fca001c00b001a00ec251810500050036251801b000500262518003001a128c0018009003a004c26f889106921e142468b470352174450d8a490fe1004e00e802b11220d243c287f1035e05e4009401d908e20f441f8767091a0f1421f84cf0ba2289c50c8028801b003400dc1050fed004e55e817b1159003600484df020a20a2004c00b0012002c06488b5109222741dc889306fe1fca004c1051055000e0058047003a0f1c1f7802700b6002400686a1116a227434e8849112600dc01580030f8611e45b68028800700ac00c804704d6004c00180b913de259c4f9801b00d6024c17180cf038a1ab41c28390801b0074023802d0962011c00e802d0032003401c837101910036005802d004e00241f7826b0026000c0af8097065a137c2a2800c805b009c004889b1122053c00c80450fe1009e064800b004e22d444e804f1091009e01384b109be20f43fb82250fa1009e44d889103ee20a200ec019008e032400e80311136211c016803d115a297c013403d861a00a2016c00b0062020c44d8019005a1d2c42387c1007a22b452f8873114e0fd4029403d8e96211c17785d50a3a1e145c488a680630064018803906e212c2018c019005a12c41a183b909be1fdc29587d0805b09ac018837a803b002c06488b5113a2124015802d0051002e01f80750472226c005801d114e00f44238aa307ea21cc00c874b00a707343c2403f8472) (ReplayFast.packedGroup 4 0x322003c00d002a006c0b68013001e03240088891000e2c1a008c00b0192003400a801b02da003c0d3823d03c20d7c23e83f5092a0d0400887bf1169006e007823d002a07841af80130e961c7439f8029117a032200ac239000600140648013001e00343c787b50f821c6400f8b068027041c00781ed001a000c142801b002618dc3c7871d002a2d7a009c00f0192004c00d801d001600343e1874d02da001c5af401d801e075411e801b06be004c00680c908f600641fa801d034e2c1c26b87bf14c60ed41ab83550bb2287c0108b170f55007600780c90e320904014401b8472013400140138472000c3f8804d0e960324007823d001a0d7c3e084e102da15243c989df0051003e005800f008e04441e1400f8222003c0148829001a0324422872a801f000c002879c801b08e400688a7068e1eec3f5800f0e8a002c00988951152229c00184d7161a208c2e08269000217343c080671499004e453874509ae0444411400f914e0524014400d800a000a004c00b010614e2003ca290215000e0058033000e1f440038767001a002c00d80070ece212400c8009107a03d42e9853500062c0c60140098016006c00c80070ece2124001800902221fdc0e787d10352011c24d801309ee20dc50f83d7001e0b3403940138016001c0e780470fa2)) (q (ReplayFast.packedGroup 3 0x8e400280fd00120fd43ce87cb084e123c1c185c5161a1caa007c00b0052001c44e800910361df421f800d11361d040d283030f6e01240014009800e00340078009113611d419a40098192002c00781d5000e228400683f508f60d0c004848f0b4a00443c283ff00510046005800f0012123c11e800711420d0c0ea800d08f60fd42d985c50b2a000c1dc84cb000a0d7a004c00b000600240ac800d0b2a018c07e400980161654007823d000e003400182830012005c07e400980320d0c0ea848f0a560c1400485a2801f000c0648595000a1fc40648213000f002c006800f0026005400d80070fe21fcc3f1848d00aa) (q (ReplayFast.packedGroup 2 0x1c450800d000608e40648005068603f400888290fe21f041348001091e0f2c3c280670ba22932008c00b001a003c0018239000a03f4064801104d20004033801310ba00a2009c00b00060044134823900020064064800f0772003400280fd009600a42478035180a1d4a008c00b0192003c1dc800d0006) (ReplayFast.packedGroup 0 0x5800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16792 : (runProg 6 (evenMask 217) (s16792,get4 s16792 0) p16792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6571 := (m.poolC false [30, 33] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h31 h48 h64 h77 h78 h87 h91 h106 h112 h118 h120
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u120 (R u118 (R u117 Z2780 117) 118) 120)
  have u126 := (R u120 (R u118 (R u117 Z2781 117) 118) 120)
  have u102 := (R u120 (R u118 (R u117 Z2782 117) 118) 120)
  have u86 := (R u120 (R u118 (R u117 Z2783 117) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16792 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5526 u102 102) u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1336,Z7804,Z1336,Z1336⟩,Z2623,(R Z4170 u86 86)⟩,⟨⟨(R Z333 u87 87),(R (R (R Z5771 u48 48) u106 106) u112 112),(R Z333 u87 87),(R Z333 u87 87)⟩,(R (R Z1604 u87 87) u91 91),(R u121 Z2976 121),(R Z4578 u106 106)⟩,⟨⟨(R u68 Z592 68),(R Z7002 u31 31),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u53 Z1885 53),Z3413,(R (R (R Z5061 u86 86) u87 87) u102 102)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z7425 u31 31),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,Z2239,Z3738,(R (R (R (R Z5292 u48 48) u87 87) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5564 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1400,(R u120 Z2709 120),(R (R Z4248 u87 87) u126 126)⟩,⟨⟨(R u68 Z377 68),(R Z5837 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1640,(R u121 Z3039 121),(R (R Z4671 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z7078,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,Z2008,Z3538,(R Z5102 u86 86)⟩,⟨⟨(R u68 Z1013 68),(R Z7522 u31 31),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2295,Z3801,Z5339⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5632 u48 48) u112 112) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1470 u13 13) u31 31),(R u53 Z2822 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨Z440,(R Z6571 u31 31),Z440,Z440⟩,(R (R Z1762 u106 106) u114 114),(R u57 (R u53 Z3110 53) 57),(R Z4905 u86 86)⟩,⟨⟨(R u77 Z742 77),Z7191,(R u77 Z742 77),(R u77 Z742 77)⟩,(R u57 Z2086 57),Z3587,(R (R (R Z5165 u48 48) u86 86) u112 112)⟩,⟨⟨Z1182,Z7623,Z1182,Z1182⟩,Z2401,Z3873,(R (R (R Z5401 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5692 u48 48) u102 102) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1515,(R u121 Z2933 121),(R Z4446 u114 114)⟩,⟨⟨(R u4 Z551 4),(R Z6892 u31 31),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u4 Z1834 4),(R u64 Z3271 64),(R (R Z4984 u48 48) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z7248 u31 31),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2159,Z3694,(R (R Z5229 u87 87) u114 114)⟩,⟨⟨Z1288,(R Z7735 u31 31),Z1288,Z1288⟩,Z2443,(R (R Z4096 u48 48) u112 112),(R Z5473 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5535 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1340,Z7827,Z1340,Z1340⟩,(R (R Z2660 u113 113) u119 119),(R Z4186 u86 86)⟩,⟨⟨(R u4 Z341 4),(R (R Z5789 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u64 Z1619 64),(R u57 Z3003 57),(R Z4616 u126 126)⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z7006 u31 31),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,Z1937,Z3462,(R (R (R (R Z5066 u48 48) u86 86) u87 87) u112 112)⟩,⟨⟨(R u4 Z980 4),(R Z7444 u31 31),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2245,Z3763,(R (R Z5305 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1419,(R u53 Z2727 53),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1654 u128 128),(R u64 Z3071 64),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R u78 Z704 78),Z7103,(R u78 Z704 78),(R u78 Z704 78)⟩,(R (R Z2024 u101 101) u119 119),Z3543,(R Z5107 u86 86)⟩,⟨⟨(R u53 Z1038 53),Z7542,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2320 u13 13),Z3809,(R Z5362 u102 102)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5637 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u77 Z1476 77),(R u120 Z2904 120),(R Z4382 u106 106)⟩,⟨⟨(R u78 Z472 78),Z6725,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1782,(R u64 Z3174 64),(R Z4929 u87 87)⟩,⟨⟨(R u77 Z746 77),Z7205,(R u77 Z746 77),(R u77 Z746 77)⟩,(R u121 Z2123 121),Z3594,(R (R (R Z5175 u48 48) u86 86) u112 112)⟩,⟨⟨(R u120 Z1226 120),Z7646,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z2415,Z3878,(R (R Z5419 u91 91) u102 102)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5718 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u78 Z1529 78),(R u121 Z2944 121),(R (R (R Z4486 u48 48) u102 102) u112 112)⟩,⟨⟨(R u4 Z560 4),Z6936,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1848 68),Z3333,(R (R (R Z5014 u48 48) u106 106) u112 112)⟩,⟨⟨Z864,(R Z7260 u31 31),Z864,Z864⟩,Z2212,Z3716,(R (R Z5247 u87 87) u102 102)⟩,⟨⟨Z1305,(R Z7739 u31 31),Z1305,Z1305⟩,Z2447,(R Z4126 u86 86),(R (R Z5486 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5549 u106 106) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1363 u31 31),Z2668,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u64 Z1624 64),(R u57 Z3013 57),(R (R (R Z4652 u48 48) u112 112) u114 114)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z7027,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,Z1977,Z3470,(R Z5075 u86 86)⟩,⟨⟨(R u4 Z990 4),(R Z7457 u31 31),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2268 u48 48),Z3783,(R (R Z5325 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5584 u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1436,(R u53 Z2732 53),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z5850 u48 48) u112 112) u126 126),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,(R Z1658 u128 128),Z3092,(R Z4704 u126 126)⟩,⟨⟨Z714,(R Z7128 u31 31),Z714,Z714⟩,Z2030,Z3568,(R Z5114 u86 86)⟩,⟨⟨Z1090,Z7589,Z1090,Z1090⟩,(R u77 Z2334 77),Z3835,(R Z5374 u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1501,(R u57 Z2918 57),Z4410⟩,⟨⟨Z512,Z6796,Z512,Z512⟩,Z1808,Z3256,(R (R Z4945 u48 48) u112 112)⟩,⟨⟨(R Z779 u14 14),Z7223,(R Z779 u14 14),(R Z779 u14 14)⟩,(R Z2131 u106 106),Z3613,(R (R Z5190 u86 86) u126 126)⟩,⟨⟨(R u57 Z1239 57),Z7669,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2419,Z3882,(R (R (R Z5436 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5735 u48 48) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1582,(R u57 Z2949 57),(R Z4510 u102 102)⟩,⟨⟨(R u68 Z574 68),Z6960,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u68 Z1857 68),Z3341,(R (R Z5029 u48 48) u112 112)⟩,⟨⟨Z888,Z7274,Z888,Z888⟩,Z2220,Z3722,(R (R (R Z5256 u87 87) u102 102) u126 126)⟩,⟨⟨Z1315,Z7759,Z1315,Z1315⟩,(R Z2451 u112 112),(R (R Z4142 u86 86) u102 102),(R (R (R (R Z5492 u48 48) u91 91) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5557 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1394,(R u120 Z2697 120),(R (R (R Z4228 u48 48) u87 87) u112 112)⟩,⟨⟨(R u68 Z366 68),(R (R Z5820 u48 48) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1634,(R u121 Z3027 121),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z7044 u31 31),(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,Z1986,Z3527,(R (R (R Z5081 u48 48) u86 86) u112 112)⟩,⟨⟨(R u68 Z1006 68),Z7491,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R Z2290 u106 106) u112 112),Z3789,(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5610 u48 48) u106 106) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1444 u91 91),(R u53 Z2818 53),(R (R (R Z4344 u48 48) u91 91) u112 112)⟩,⟨⟨(R u65 Z427 65),Z6453,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1706 u101 101) u113 113),(R Z3100 u128 128),Z4726⟩,⟨⟨(R (R Z731 u13 13) u31 31),(R Z7140 u31 31),(R (R Z731 u13 13) u31 31),(R (R Z731 u13 13) u31 31)⟩,(R u120 Z2062 120),Z3579,(R (R (R Z5141 u48 48) u86 86) u112 112)⟩,⟨⟨Z1135,(R Z7600 u31 31),Z1135,Z1135⟩,Z2354,Z3854,Z5396⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z5687 u48 48) u102 102) u112 112) u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1507,(R u57 Z2926 57),(R Z4430 u106 106)⟩,⟨⟨(R Z543 u91 91),(R Z6852 u31 31),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1818,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨(R u78 Z787 78),Z7238,(R u78 Z787 78),(R u78 Z787 78)⟩,Z2149,Z3684,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112)⟩,⟨⟨(R u121 Z1270 121),(R Z7697 u31 31),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2439,Z3886,(R (R (R Z5452 u91 91) u102 102) u126 126)⟩⟩,⟨⟨⟨Z303,(R (R (R Z5761 u48 48) u106 106) u112 112),Z303,Z303⟩,(R (R Z1600 u87 87) u91 91),(R u57 Z2953 57),(R (R (R Z4562 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z586 68),Z6982,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1863 68),Z3357,(R (R Z5041 u48 48) u112 112)⟩,⟨⟨Z917,Z7407,Z917,Z917⟩,Z2226,Z3732,(R (R (R Z5275 u87 87) u106 106) u126 126)⟩,⟨⟨Z1326,(R Z7787 u31 31),Z1326,Z1326⟩,Z2576,(R Z4158 u86 86),(R Z5521 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5529 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1337,Z7812,Z1337,Z1337⟩,Z2634,(R Z4172 u86 86)⟩,⟨⟨Z334,(R (R (R (R Z5772 u48 48) u106 106) u112 112) u126 126),Z334,Z334⟩,(R (R Z1605 u87 87) u91 91),Z2999,(R (R Z4582 u106 106) u126 126)⟩,⟨⟨Z595,(R Z7003 u31 31),Z595,Z595⟩,Z1929,Z3415,(R (R Z5062 u86 86) u87 87)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z7430,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,Z2240,Z3739,(R (R (R Z5295 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5566 u48 48) u112 112) u114 114),Z35,Z35⟩,Z1401,(R u120 Z2710 120),(R Z4250 u87 87)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1643,Z3052,(R (R Z4672 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z7085,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,Z2010,Z3539,(R (R Z5103 u86 86) u102 102)⟩,⟨⟨(R u68 Z1015 68),Z7523,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2316,Z3803,(R (R Z5345 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5633 u48 48) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1471 u13 13) u31 31),(R u120 (R u118 Z2897 118) 120),(R (R Z4364 u91 91) u126 126)⟩,⟨⟨(R Z461 u14 14),(R Z6581 u31 31),(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R (R Z1763 u102 102) u106 106) u114 114),(R u57 (R u53 Z3116 53) 57),(R Z4907 u86 86)⟩,⟨⟨(R u77 Z743 77),Z7192,(R u77 Z743 77),(R u77 Z743 77)⟩,(R u57 Z2089 57),Z3589,(R Z5171 u86 86)⟩,⟨⟨Z1184,Z7627,Z1184,Z1184⟩,Z2412,Z3875,(R (R Z5402 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5700 u102 102) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1518,(R u121 Z2934 121),(R Z4462 u126 126)⟩,⟨⟨(R u4 Z554 4),Z6907,(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1836 4),(R u64 Z3277 64),(R Z4991 u102 102)⟩,⟨⟨(R u65 Z840 65),Z7252,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2189,Z3707,(R Z5232 u87 87)⟩,⟨⟨Z1299,(R Z7736 u31 31),Z1299,Z1299⟩,Z2444,(R Z4098 u114 114),(R (R (R Z5474 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,Z7833,Z1349,Z1349⟩,(R (R Z2661 u113 113) u119 119),(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5796 u48 48) u112 112) u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,Z1620,(R u57 Z3010 57),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z7012,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,Z1942,Z3465,(R (R (R Z5071 u86 86) u87 87) u126 126)⟩,⟨⟨(R u4 Z984 4),Z7449,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2264 u48 48),Z3775,(R Z5313 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5571 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1420,(R u53 Z2728 53),(R (R Z4288 u48 48) u112 112)⟩,⟨⟨(R u1 Z395 1),(R (R Z5844 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1655 u128 128),Z3086,(R Z4690 u114 114)⟩,⟨⟨Z705,Z7108,Z705,Z705⟩,(R (R Z2026 u101 101) u119 119),Z3550,(R (R (R Z5108 u48 48) u86 86) u112 112)⟩,⟨⟨Z1082,Z7568,Z1082,Z1082⟩,(R Z2321 u13 13),Z3823,(R (R Z5366 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u77 Z1485 77),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨(R u78 Z478 78),Z6744,(R u78 Z478 78),(R u78 Z478 78)⟩,Z1799,(R Z3183 u54 54),(R (R (R Z4930 u48 48) u87 87) u112 112)⟩,⟨⟨(R u77 Z747 77),Z7211,(R u77 Z747 77),(R u77 Z747 77)⟩,(R u121 Z2125 121),Z3595,(R (R (R (R Z5176 u48 48) u86 86) u112 112) u126 126)⟩,⟨⟨(R u120 Z1228 120),Z7648,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2416,Z3879,(R (R (R Z5424 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5725 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u78 Z1532 78),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z4488 u48 48) u102 102) u112 112)⟩,⟨⟨(R u4 Z561 4),Z6940,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1851 68),Z3335,(R (R Z5015 u106 106) u114 114)⟩,⟨⟨Z877,(R Z7261 u31 31),Z877,Z877⟩,Z2216,Z3718,(R (R Z5250 u87 87) u102 102)⟩,⟨⟨Z1310,Z7744,Z1310,Z1310⟩,(R Z2448 u112 112),(R (R Z4130 u86 86) u91 91),(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5552 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1364 u31 31),Z2680,(R Z4218 u87 87)⟩,⟨⟨(R u4 Z353 4),(R (R Z5801 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u64 Z1625 64),(R u57 Z3014 57),(R (R Z4654 u48 48) u112 112)⟩,⟨⟨(R u77 Z641 77),Z7031,(R u77 Z641 77),(R u77 Z641 77)⟩,Z1978,Z3471,(R (R Z5076 u86 86) u102 102)⟩,⟨⟨(R u68 Z999 68),Z7464,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2276,Z3784,Z5327⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5587 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1438,(R u53 Z2735 53),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u65 Z421 65),(R (R Z5851 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1689 65),Z3093,Z4706⟩,⟨⟨Z723,Z7133,Z723,Z723⟩,(R (R Z2051 u48 48) u56 56),Z3574,(R (R (R Z5120 u48 48) u86 86) u112 112)⟩,⟨⟨Z1093,Z7593,Z1093,Z1093⟩,(R (R Z2342 u101 101) u125 125),Z3837,(R (R (R Z5375 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5680 u48 48) u102 102) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1502,(R u57 Z2920 57),(R Z4414 u126 126)⟩,⟨⟨Z515,Z6808,Z515,Z515⟩,Z1813,(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z4950 u126 126)⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z7224,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,Z2137,Z3620,(R (R (R Z5201 u48 48) u87 87) u112 112)⟩,⟨⟨(R u57 Z1242 57),Z7678,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2420,Z3883,(R (R Z5443 u91 91) u102 102)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R (R Z5736 u48 48) u112 112) u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,Z1583,(R u57 Z2950 57),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨(R u68 Z577 68),Z6961,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1859 68),Z3352,(R (R Z5037 u48 48) u112 112)⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z7279,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,Z2221,Z3726,(R (R (R Z5261 u48 48) u87 87) u112 112)⟩,⟨⟨Z1317,Z7760,Z1317,Z1317⟩,(R Z2452 u112 112),(R Z4146 u86 86),(R (R (R Z5493 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5559 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1395,(R u120 Z2698 120),(R (R Z4230 u87 87) u114 114)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5821 u48 48) u112 112) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1635,(R u121 Z3028 121),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z7049,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,Z1990,Z3530,(R (R Z5088 u86 86) u91 91)⟩,⟨⟨(R u68 Z1008 68),Z7493,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2291 u106 106) u112 112),Z3792,Z5332⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5612 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1445 u91 91),(R u53 Z2819 53),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u65 Z428 65),(R Z6533 u31 31),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1726,(R Z3101 u128 128),(R Z4730 u126 126)⟩,⟨⟨(R u77 Z732 77),(R Z7141 u31 31),(R u77 Z732 77),(R u77 Z732 77)⟩,(R u120 Z2066 120),Z3582,(R (R Z5146 u86 86) u126 126)⟩,⟨⟨(R Z1151 u31 31),(R Z7601 u31 31),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2356,Z3861,(R (R (R Z5397 u48 48) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5688 u48 48) u102 102) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1509,(R u57 Z2928 57),(R Z4432 u106 106)⟩,⟨⟨(R Z544 u91 91),Z6859,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u4 Z1825 4),(R (R Z3263 u119 119) u125 125),(R Z4973 u114 114)⟩,⟨⟨(R u78 Z796 78),(R Z7239 u31 31),(R u78 Z796 78),(R u78 Z796 78)⟩,Z2151,Z3686,(R (R (R Z5220 u87 87) u91 91) u126 126)⟩,⟨⟨(R u121 Z1271 121),(R Z7701 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2440,Z3888,(R (R (R Z5457 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z328 u87 87),(R (R Z5766 u106 106) u126 126),(R Z328 u87 87),(R Z328 u87 87)⟩,(R (R Z1601 u87 87) u91 91),(R u57 Z2954 57),(R (R (R Z4564 u48 48) u106 106) u112 112)⟩,⟨⟨(R u68 Z587 68),(R Z6992 u31 31),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1864 68),Z3373,(R (R Z5045 u114 114) u126 126)⟩,⟨⟨Z935,Z7412,Z935,Z935⟩,Z2232,Z3733,(R (R (R Z5278 u48 48) u87 87) u112 112)⟩,⟨⟨Z1328,(R Z7788 u31 31),Z1328,Z1328⟩,(R Z2581 u54 54),(R (R (R Z4162 u48 48) u86 86) u112 112),(R (R Z5522 u102 102) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5530 u102 102) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1338,Z7819,Z1338,Z1338⟩,Z2635,(R Z4178 u86 86)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5773 u48 48) u106 106) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1606,(R u57 Z3001 57),(R Z4586 u106 106)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R Z7004 u31 31),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,Z1931,Z3418,(R (R (R Z5063 u86 86) u87 87) u106 106)⟩,⟨⟨(R u4 Z973 4),Z7434,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2241,Z3741,(R (R (R (R Z5296 u48 48) u87 87) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5567 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1415,(R Z2716 u114 114),(R Z4266 u102 102)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5840 u48 48) u112 112) u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1646,(R u64 Z3069 64),(R Z4674 u114 114)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z7086 u31 31),(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,Z2012,Z3540,(R (R Z5105 u86 86) u106 106)⟩,⟨⟨(R u53 Z1027 53),(R Z7531 u31 31),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2318 u13 13),Z3805,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5635 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,(R Z1472 u13 13),(R u120 (R u118 Z2898 118) 120),(R Z4366 u91 91)⟩,⟨⟨(R Z462 u14 14),(R Z6585 u31 31),(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R (R Z1764 u102 102) u106 106) u114 114),(R u57 (R u53 Z3122 53) 57),(R (R (R Z4914 u48 48) u86 86) u112 112)⟩,⟨⟨(R u77 Z744 77),Z7198,(R u77 Z744 77),(R u77 Z744 77)⟩,(R u57 Z2095 57),Z3591,(R (R (R (R Z5172 u48 48) u86 86) u112 112) u114 114)⟩,⟨⟨Z1193,Z7633,Z1193,Z1193⟩,Z2413,Z3876,(R (R Z5406 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5710 u48 48) u106 106) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,(R Z1523 u14 14),(R u121 Z2937 121),Z4468⟩,⟨⟨(R u4 Z555 4),Z6913,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1837 4),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R (R (R Z4995 u48 48) u102 102) u112 112)⟩,⟨⟨(R u65 Z845 65),Z7253,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2198,Z3710,(R (R Z5233 u87 87) u126 126)⟩,⟨⟨Z1300,(R Z7737 u31 31),Z1300,Z1300⟩,Z2445,(R (R Z4122 u86 86) u87 87),(R (R Z5479 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5544 u48 48) u106 106) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1355,Z7837,Z1355,Z1355⟩,(R (R Z2665 u113 113) u119 119),(R Z4198 u87 87)⟩,⟨⟨(R u4 Z346 4),(R (R Z5797 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u64 Z1621 64),(R u57 Z3011 57),(R Z4626 u114 114)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z7018,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,(R Z1945 u54 54),Z3467,(R (R Z5073 u86 86) u91 91)⟩,⟨⟨(R u4 Z986 4),Z7450,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2266,Z3778,(R Z5319 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5575 u114 114) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1433,(R u53 Z2729 53),Z4302⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1656 u128 128),Z3087,(R Z4692 u114 114)⟩,⟨⟨Z710,Z7114,Z710,Z710⟩,(R (R Z2027 u101 101) u119 119),Z3563,(R Z5112 u86 86)⟩,⟨⟨Z1087,(R Z7579 u31 31),Z1087,Z1087⟩,(R u77 Z2325 77),Z3830,(R Z5371 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5658 u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1495 u85 85) u125 125),(R u57 Z2914 57),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R Z490 u106 106),Z6760,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1802,Z3211,Z4938⟩,⟨⟨Z756,Z7216,Z756,Z756⟩,(R u121 Z2126 121),Z3596,(R (R (R Z5177 u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z1229 u86 86) u87 87),Z7649,(R (R Z1229 u86 86) u87 87),(R (R Z1229 u86 86) u87 87)⟩,Z2417,Z3880,(R (R Z5425 u91 91) u114 114)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z5732 u48 48) u112 112) u114 114),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,(R u78 Z1538 78),Z2946,(R (R Z4490 u102 102) u114 114)⟩,⟨⟨(R u4 Z563 4),Z6942,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1853 68),Z3337,(R (R Z5019 u106 106) u126 126)⟩,⟨⟨Z882,(R Z7263 u31 31),Z882,Z882⟩,Z2217,Z3719,(R (R (R (R Z5251 u48 48) u87 87) u102 102) u112 112)⟩,⟨⟨Z1311,Z7755,Z1311,Z1311⟩,(R Z2449 u112 112),(R Z4134 u86 86),(R (R (R Z5489 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5553 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1366 u31 31),(R Z2691 u56 56),(R Z4222 u87 87)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5817 u48 48) u112 112) u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u64 Z1626 64),(R u57 Z3015 57),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R u77 Z651 77),Z7038,(R u77 Z651 77),(R u77 Z651 77)⟩,Z1982,Z3475,(R Z5077 u86 86)⟩,⟨⟨(R u68 Z1002 68),Z7479,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2278,Z3786,(R Z5328 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5591 u48 48) u102 102) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1439,(R (R u53 Z2736 53) u54 54),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5852 u48 48) u112 112) u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1694 65),Z3098,(R Z4722 u126 126)⟩,⟨⟨(R (R Z728 u13 13) u31 31),(R Z7137 u31 31),(R (R Z728 u13 13) u31 31),(R (R Z728 u13 13) u31 31)⟩,(R (R Z2054 u48 48) u56 56),Z3575,(R (R (R (R Z5131 u48 48) u86 86) u102 102) u112 112)⟩,⟨⟨(R Z1098 u54 54),(R Z7598 u31 31),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2348,Z3839,(R (R Z5383 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5682 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1504,(R u57 Z2922 57),Z4418⟩,⟨⟨(R Z540 u91 91),Z6819,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1815,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z4959 u48 48) u91 91) u112 112)⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z7228,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,Z2141,Z3641,(R (R (R Z5210 u87 87) u91 91) u102 102)⟩,⟨⟨(R u57 Z1248 57),Z7682,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2421,Z3884,(R (R Z5446 u91 91) u102 102)⟩⟩,⟨⟨⟨(R (R Z277 u86 86) u102 102),(R (R Z5737 u48 48) u112 112),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,Z1589,(R u57 Z2951 57),(R Z4530 u114 114)⟩,⟨⟨(R u68 Z580 68),(R Z6962 u31 31),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1860 68),Z3353,(R (R Z5039 u48 48) u112 112)⟩,⟨⟨(R Z914 u114 114),Z7287,(R Z914 u114 114),(R Z914 u114 114)⟩,Z2222,Z3727,(R (R Z5269 u87 87) u106 106)⟩,⟨⟨Z1319,Z7763,Z1319,Z1319⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4150 u86 86) u106 106),(R Z5511 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5560 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1396,Z2700,(R Z4242 u87 87)⟩,⟨⟨(R u68 Z371 68),(R (R Z5822 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1637,(R u121 Z3036 121),(R (R Z4669 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z7071,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,Z1995,Z3531,(R (R (R (R Z5095 u48 48) u86 86) u91 91) u112 112)⟩,⟨⟨(R u68 Z1010 68),Z7512,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2293 u112 112),Z3797,(R (R Z5333 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5618 u48 48) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1447,(R u53 Z2820 53),(R Z4350 u91 91)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z6553,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,Z1729,(R Z3103 u128 128),(R Z4732 u126 126)⟩,⟨⟨(R u77 Z734 77),(R Z7142 u31 31),(R u77 Z734 77),(R u77 Z734 77)⟩,(R (R Z2078 u102 102) u112 112),Z3583,(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112)⟩,⟨⟨(R Z1153 u31 31),(R Z7603 u31 31),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2365,Z3866,(R (R Z5398 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5690 u48 48) u102 102) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1511,(R u57 Z2929 57),(R (R Z4442 u48 48) u112 112)⟩,⟨⟨(R Z545 u91 91),Z6874,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u4 Z1827 4),(R u64 Z3265 64),(R Z4977 u126 126)⟩,⟨⟨(R u78 Z798 78),Z7244,(R u78 Z798 78),(R u78 Z798 78)⟩,Z2154,Z3690,(R (R Z5225 u87 87) u106 106)⟩,⟨⟨(R u121 Z1279 121),Z7727,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2441,Z3892,(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z330 u87 87),(R (R (R (R Z5768 u48 48) u106 106) u112 112) u114 114),(R Z330 u87 87),(R Z330 u87 87)⟩,(R Z1602 u91 91),(R u57 Z2955 57),(R (R Z4566 u106 106) u114 114)⟩,⟨⟨(R u68 Z589 68),Z6997,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u53 Z1874 53),Z3380,(R (R Z5057 u86 86) u87 87)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z7423,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2236,Z3735,(R (R (R Z5285 u48 48) u87 87) u112 112)⟩,⟨⟨Z1330,(R Z7791 u31 31),Z1330,Z1330⟩,(R Z2582 u54 54),(R (R (R Z4164 u48 48) u86 86) u112 112),(R Z5524 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5531 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1339,Z7823,Z1339,Z1339⟩,Z2639,(R (R Z4182 u86 86) u126 126)⟩,⟨⟨(R u4 Z339 4),(R (R Z5781 u106 106) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,Z1617,(R u57 Z3002 57),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),(R Z7005 u31 31),(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,Z1933,Z3424,(R (R Z5065 u86 86) u87 87)⟩,⟨⟨(R u4 Z976 4),Z7440,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2242,Z3756,(R (R (R Z5297 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5569 u48 48) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1417,(R u53 Z2726 53),(R Z4274 u106 106)⟩,⟨⟨Z384,(R (R (R (R Z5841 u48 48) u112 112) u114 114) u126 126),Z384,Z384⟩,Z1649,(R u64 Z3070 64),(R Z4682 u114 114)⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R Z7098 u31 31),(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,Z2021,Z3542,(R Z5106 u86 86)⟩,⟨⟨(R u53 Z1032 53),(R Z7535 u31 31),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2319 u13 13),Z3806,(R (R (R Z5356 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5636 u48 48) u112 112) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R Z1473 u13 13) u31 31),(R u120 (R u118 Z2901 118) 120),(R Z4374 u102 102)⟩,⟨⟨(R Z466 u14 14),Z6716,(R Z466 u14 14),(R Z466 u14 14)⟩,Z1765,(R u57 (R u53 Z3123 53) 57),(R (R Z4919 u86 86) u126 126)⟩,⟨⟨(R u77 Z745 77),Z7202,(R u77 Z745 77),(R u77 Z745 77)⟩,(R u121 Z2121 121),Z3593,(R (R (R Z5173 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z1208 u56 56),(R Z7643 u31 31),(R Z1208 u56 56),(R Z1208 u56 56)⟩,Z2414,Z3877,(R Z5407 u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5715 u106 106) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1527,(R u121 Z2938 121),(R (R Z4474 u102 102) u106 106)⟩,⟨⟨(R u4 Z557 4),Z6933,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1838 4),Z3331,(R (R Z5005 u48 48) u112 112)⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z7254,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,Z2210,Z3712,(R (R (R Z5240 u48 48) u87 87) u112 112)⟩,⟨⟨Z1302,(R Z7738 u31 31),Z1302,Z1302⟩,Z2446,(R (R Z4124 u86 86) u87 87),(R (R (R Z5481 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5545 u106 106) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1361,Z7843,Z1361,Z1361⟩,Z2666,(R (R Z4206 u87 87) u102 102)⟩,⟨⟨(R u4 Z347 4),(R (R Z5799 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u64 Z1622 64),(R u57 Z3012 57),(R (R (R Z4650 u48 48) u112 112) u114 114)⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z7023,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,(R Z1949 u54 54),Z3469,(R Z5074 u86 86)⟩,⟨⟨(R u4 Z987 4),(R Z7453 u31 31),(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2267 u48 48),Z3780,(R (R (R Z5320 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5576 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1435,(R u53 Z2731 53),(R Z4318 u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z5846 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1657 u128 128),Z3088,(R Z4702 u126 126)⟩,⟨⟨Z712,(R Z7119 u31 31),Z712,Z712⟩,(R (R Z2029 u101 101) u119 119),Z3566,(R (R Z5113 u86 86) u126 126)⟩,⟨⟨Z1088,(R Z7588 u31 31),Z1088,Z1088⟩,(R u77 Z2328 77),Z3833,Z5372⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5665 u48 48) u102 102) u106 106) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1500,(R u57 Z2917 57),(R Z4398 u114 114)⟩,⟨⟨Z500,Z6787,Z500,Z500⟩,Z1805,(R Z3237 u31 31),Z4944⟩,⟨⟨Z758,Z7217,Z758,Z758⟩,(R u121 Z2128 121),Z3603,(R (R Z5185 u86 86) u126 126)⟩,⟨⟨Z1235,Z7663,Z1235,Z1235⟩,Z2418,Z3881,(R (R Z5429 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z5733 u48 48) u112 112),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,(R (R Z1548 u86 86) u126 126),(R u57 Z2947 57),(R (R Z4506 u102 102) u126 126)⟩,⟨⟨(R u4 Z564 4),Z6949,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u68 Z1854 68),Z3339,(R (R Z5022 u48 48) u112 112)⟩,⟨⟨Z885,Z7268,Z885,Z885⟩,Z2219,Z3721,(R (R (R Z5252 u87 87) u102 102) u114 114)⟩,⟨⟨Z1313,Z7756,Z1313,Z1313⟩,(R Z2450 u112 112),(R Z4138 u86 86),(R (R (R Z5491 u48 48) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5556,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1367 u31 31),(R Z2692 u56 56),(R (R (R Z4226 u48 48) u87 87) u112 112)⟩,⟨⟨(R u68 Z365 68),(R (R Z5818 u48 48) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1633,(R u121 Z3026 121),(R (R Z4662 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z7042,(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,Z1984,Z3489,(R Z5079 u86 86)⟩,⟨⟨(R u68 Z1004 68),Z7483,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R Z2289 u106 106) u112 112),Z3787,Z5329⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5601 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R Z1441 u91 91),(R u53 Z2817 53),(R (R (R Z4343 u48 48) u91 91) u112 112)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z6213,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,(R u65 Z1700 65),(R Z3099 u128 128),(R Z4724 u126 126)⟩,⟨⟨(R (R Z729 u13 13) u31 31),(R Z7138 u31 31),(R (R Z729 u13 13) u31 31),(R (R Z729 u13 13) u31 31)⟩,(R (R Z2055 u48 48) u56 56),Z3577,(R (R Z5137 u86 86) u102 102)⟩,⟨⟨(R Z1101 u54 54),(R Z7599 u31 31),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2353,Z3840,(R (R Z5390 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5685 u102 102) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1505,(R u57 Z2925 57),(R Z4422 u102 102)⟩,⟨⟨Z541,(R Z6848 u31 31),Z541,Z541⟩,Z1816,(R (R Z3260 u125 125) u128 128),Z4971⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z7234,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,Z2143,Z3675,(R (R Z5214 u87 87) u91 91)⟩,⟨⟨(R u121 Z1268 121),(R Z7688 u31 31),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2438,Z3885,(R (R (R (R Z5447 u48 48) u91 91) u102 102) u112 112)⟩⟩,⟨⟨⟨Z301,(R (R (R Z5754 u48 48) u106 106) u112 112),Z301,Z301⟩,Z1595,(R u57 Z2952 57),(R Z4548 u126 126)⟩,⟨⟨(R u68 Z581 68),Z6972,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1862 68),Z3355,(R (R (R Z5040 u48 48) u112 112) u126 126)⟩,⟨⟨(R (R Z916 u86 86) u114 114),Z7401,(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,Z2223,Z3729,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112)⟩,⟨⟨Z1320,(R Z7774 u31 31),Z1320,Z1320⟩,(R u57 (R u53 Z2518 53) 57),(R Z4154 u86 86),(R (R Z5514 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5563,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1398,Z2701,(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R u68 Z372 68),(R Z5830 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1638,(R u121 Z3037 121),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z7073 u31 31),(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,Z2003,Z3534,(R (R (R Z5100 u86 86) u91 91) u126 126)⟩,⟨⟨(R u68 Z1012 68),(R Z7513 u31 31),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2294 u106 106) u112 112),Z3799,Z5337⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5625 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1469 u31 31),(R u53 Z2821 53),(R Z4358 u91 91)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z6569 u31 31),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,Z1734,(R Z3104 u128 128),(R (R Z4904 u86 86) u87 87)⟩,⟨⟨Z741,(R Z7143 u31 31),Z741,Z741⟩,Z2083,Z3585,(R (R (R Z5158 u48 48) u86 86) u112 112)⟩,⟨⟨(R Z1155 u31 31),Z7608,(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R (R (R (R Z2395 u102 102) u106 106) u112 112) u126 126),Z3868,(R (R Z5400 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z5691 u48 48) u102 102) u112 112) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1513,(R u121 Z2930 121),(R (R Z4444 u48 48) u112 112)⟩,⟨⟨(R u4 Z548 4),Z6878,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1833 4),(R u64 Z3268 64),(R Z4981 u106 106)⟩,⟨⟨(R Z809 u112 112),Z7245,(R Z809 u112 112),(R Z809 u112 112)⟩,Z2157,Z3691,(R (R (R Z5228 u48 48) u87 87) u112 112)⟩,⟨⟨(R Z1282 u91 91),(R Z7733 u31 31),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2442,Z3963,(R (R (R Z5471 u91 91) u106 106) u126 126)⟩⟩,⟨⟨⟨(R Z332 u87 87),(R (R (R Z5769 u48 48) u106 106) u112 112),(R Z332 u87 87),(R Z332 u87 87)⟩,(R Z1603 u87 87),(R u57 Z2956 57),(R Z4570 u106 106)⟩,⟨⟨(R u68 Z590 68),Z6998,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u53 Z1879 53),Z3382,(R (R Z5059 u86 86) u87 87)⟩,⟨⟨(R Z967 u91 91),Z7424,(R Z967 u91 91),(R Z967 u91 91)⟩,Z2237,Z3737,(R (R Z5290 u87 87) u126 126)⟩,⟨⟨Z1335,Z7799,Z1335,Z1335⟩,(R Z2585 u54 54),(R (R Z4166 u86 86) u114 114),(R (R (R Z5525 u48 48) u102 102) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16792 ok16792)
