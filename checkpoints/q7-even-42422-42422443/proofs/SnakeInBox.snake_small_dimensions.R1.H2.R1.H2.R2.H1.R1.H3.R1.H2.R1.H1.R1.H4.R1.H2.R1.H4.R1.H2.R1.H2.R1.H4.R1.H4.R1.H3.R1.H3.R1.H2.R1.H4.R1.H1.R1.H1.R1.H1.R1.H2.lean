import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s39910 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9187586568371679461560) (lf 1044959920468590648) (lf 90117)) (node (lf 8412490009117514285188) (lf 837764097616855084) (lf 127555160834096) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 136354475212896) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 8412724206189379584058) (lf 1843297) (lf 1843297))) (node (node (lf 1253521) (lf 3293463) (lf 6789140486433576091660) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 138550948438074) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 8855419034664868462636) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500755045) (lf 1117018059967332436) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027202705) (lf 3260741) (lf 91269397528596) (lf 14027202705)) (node (lf 16174686353) (lf 1144037459580928096) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353681) (lf 1144052855495180334) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 127558583541864) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738707987) (lf 3539307) (lf 118757993938976) (lf 50031738707987)) (node (lf 94300641405253634983526424) (lf 126455917625396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 102260219002934) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 1044959918455324698) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597573) (lf 14093884496544902529086) (lf 1022431477373730878) (lf 1597573)) (node (lf 1035920284480454790) (lf 95666437783598) (lf 1044939574134423612) (lf 1035920284480454790)) (node (lf 13490512067) (lf 139654620758136) (lf 13490512067) (lf 13490512067)) (node (lf 15101206689) (lf 138552155996236) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476770955) (lf 3260709) (lf 8191183108030599725068) (lf 11476770955)) (node (lf 26941189349391) (lf 117656804573268) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 9372062976718496792620) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608659657) (lf 9371927891819419615318) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161207443) (lf 3162451) (lf 127553281785876) (lf 14161207443)) (node (lf 837768498751226002) (lf 1117019160351539302) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972369477) (lf 8855274923874838855732) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 1044959917515800588) (lf 1957999) (lf 1957999))) (node (node (lf 1319067) (lf 3424633) (lf 882795691481989156) (lf 1319067)) (node (lf 105015911276715) (lf 17046683702) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043033) (lf 139646433132598) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 10738229280) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1155205) (lf 3326211) (lf 16845946950) (lf 1155205)) (node (lf 12416524455) (lf 1008905281503756340) (lf 7674737355146901635140) (lf 12416524455)) (node (lf 7047028805) (lf 9371756731943835041836) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 9371954907919625748556) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835723) (lf 3260721) (lf 127552744914956) (lf 112711552835723)) (node (lf 105015105904783) (lf 16912121861) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845511) (lf 7527109347266800336942) (lf 16040845511) (lf 16040845511)) (node (lf 9150634525732254580904) (lf 8486529214475047567450) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 47832447000599) (lf 3342681) (lf 108861718052886) (lf 47832447000599)) (node (lf 99517816152213) (lf 11543167020) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 138550545383476) (lf 48934106488855) (lf 48934106488855)) (node (lf 1958063) (lf 1022399588717477908) (lf 1958063) (lf 1958063))) (node (node (lf 1319065) (lf 11678048302) (lf 8560118003799113007142) (lf 1319065)) (node (lf 69823216672815) (lf 125358016593996) (lf 69823216672815) (lf 69823216672815)) (node (lf 12765696388194831515674) (lf 1117019159478976566) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8523800679) (lf 16845668388) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598023) (lf 3326221) (lf 78074720927756) (lf 598023)) (node (lf 12550774955) (lf 125353251864630) (lf 12550774955) (lf 12550774955)) (node (lf 5167996995) (lf 9371864818334892130348) (lf 5167996995) (lf 5167996995)) (node (lf 65427989127207) (lf 1035945568885194836) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 5435957263) (lf 3359035) (lf 108861181181966) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1144031962022789206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12396716465226405969936) (lf 1144009971320127534) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1941731) (lf 9371981940512506298464) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 3391845) (lf 127553684439066) (lf 5972893717)) (node (lf 31339772698647) (lf 11677630510) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 8855446060660679245876) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367919587536) (lf 1022418280549646358) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1351717) (lf 15301910628) (lf 127554489745446) (lf 1351717)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 2072781) (lf 981886979388637242) (lf 2072781) (lf 2072781)) (node (lf 66527500640313) (lf 1022425978875985968) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 155655) (lf 1040507) (lf 124807723647036) (lf 155655)) (node (lf 1368103) (lf 1008900883457245228) (lf 104465953177656) (lf 1368103)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 9371954898024021098554) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1646745) (lf 3244315) (lf 90169349013516) (lf 1646745)) (node (lf 95119232770189) (lf 963882479503720524) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124496039062568972) (lf 8486511174787770613804) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 66528037642341) (lf 1117019159478976596) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 3227975) (lf 8191183112428646236180) (lf 1812111379)) (node (lf 3959857203) (lf 1080989263820882020) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1008905279020384308) (lf 6107603027) (lf 6107603027)) (node (lf 7315497005) (lf 1022401787203895308) (lf 7315497005) (lf 7315497005))) (node (node (lf 1270064576834265106) (lf 3441009) (lf 91270471270436) (lf 1270064576834265106)) (node (lf 12416622745) (lf 139650057355316) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769429) (lf 138550947823670) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023651) (lf 1022408385615937568) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597575) (lf 140204310257855) (lf 15235268670) (lf 1597575)) (node (lf 2751782949) (lf 1026916381478387758) (lf 13288128572) (lf 2751782949)) (node (lf 14430036163) (lf 8264925065921484406828) (lf 14430036163) (lf 14430036163)) (node (lf 827491) (lf 1135024767532449868) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3260711) (lf 972854491232043020) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 123151745449989) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707800064226900869260) (lf 810743596075876398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915977) (lf 1135032464785047638) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220629) (lf 3473749) (lf 7969714098252183502870) (lf 1220629)) (node (lf 29140480991253) (lf 1144040758115811430) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610133) (lf 8265060178308352278580) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523735143) (lf 1022399588314824718) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805747853) (lf 3187075) (lf 11006345252) (lf 10805747853)) (node (lf 1126004372998078618) (lf 119859250413626) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008925627905540248) (lf 1144031961552699446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 1022413883442593828) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1105927) (lf 3383707) (lf 15235416144) (lf 1105927)) (node (lf 15637749925) (lf 1116991672560844852) (lf 118760409858116) (lf 15637749925)) (node (lf 13490512069) (lf 1008900880973873196) (lf 13490512069) (lf 13490512069)) (node (lf 134705812644037) (lf 1135032464113958988) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7527046280383705464964) (lf 3473717) (lf 6125039686479826386958) (lf 7527046280383705464964)) (node (lf 8781442908838841073806) (lf 139646903238740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 8043699246124900122670) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 893027) (lf 9371972930014716657754) (lf 893027) (lf 893027))) (node (node (lf 118207768879251) (lf 3473755) (lf 122055857782806) (lf 118207768879251)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 65427317907479) (lf 8855401024664405458996) (lf 65427317907479) (lf 65427317907479)) (node (lf 62129454063665) (lf 1022413882368851988) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1843361) (lf 12483338298) (lf 11140562982) (lf 1843361)) (node (lf 140200551866543) (lf 16913104972) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967070875) (lf 1144046255204073526) (lf 14967070875) (lf 14967070875)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 335897) (lf 3260687) (lf 666609714691473420) (lf 335897)) (node (lf 12550758563) (lf 131950321729590) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 1026915279752036396) (lf 6107521035) (lf 6107521035)) (node (lf 108203214782563297027211302) (lf 1008926169741606996) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288604689) (lf 3506491) (lf 127552879132686) (lf 3288604689)) (node (lf 132503030849709) (lf 1117012563415990362) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206733) (lf 1135026964542472238) (lf 15101206733) (lf 15101206733)) (node (lf 1958115) (lf 9371981942711529554020) (lf 1958115) (lf 1958115))) (node (node (lf 10268893333) (lf 3359079) (lf 91270202834976) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 8855464075059188760628) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 1022435872735952918) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 88253503491431971867082756) (lf 16107233392) (lf 101166881374256) (lf 88253503491431971867082756)) (node (lf 5570650179) (lf 16913186902) (lf 5570650179) (lf 5570650179)) (node (lf 69825498701915) (lf 1116994970223018042) (lf 69825498701915) (lf 69825498701915)) (node (lf 113643491687329514818043960) (lf 11811971120) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548875) (lf 2089211) (lf 124809065988156) (lf 548875)) (node (lf 30239724199971) (lf 138550008184837) (lf 114361557975096) (lf 30239724199971)) (node (lf 1026932878448541828) (lf 131956831289446) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1585320401054597152) (lf 9372026955618059157562) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1006739467) (lf 3244321) (lf 6789194529629104635916) (lf 1006739467)) (node (lf 130303739076749) (lf 1080976069681348684) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1135032461966475308) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500738601) (lf 138554572144724) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570224147) (lf 3375437) (lf 9932603412) (lf 5570224147)) (node (lf 3691405347) (lf 1117018059967332359) (lf 3691405347) (lf 3691405347)) (node (lf 6107586579) (lf 138550545137716) (lf 6107586579) (lf 6107586579)) (node (lf 16175177901) (lf 1022413881831981068) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550627467) (lf 3391859) (lf 8560081973902582349860) (lf 12550627467)) (node (lf 16711622809) (lf 14362001462) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 1035940071326974006) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056403) (lf 124805307662368) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335443) (lf 1148555360443547838) (lf 1044959921273897028) (lf 1335443)) (node (lf 3288670245) (lf 138550143131694) (lf 15570108476) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 6862999537914772619308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876195) (lf 8486484170782192386124) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3457325) (lf 104463000387596) (lf 1155085)) (node (lf 105015240155307) (lf 125353251864660) (lf 105015240155307) (lf 105015240155307)) (node (lf 14966988999) (lf 9371756733043346669614) (lf 14966988999) (lf 14966988999)) (node (lf 132506789388457) (lf 1135039061854912598) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182981044251920580612) (lf 3424599) (lf 7305658333195195957270) (lf 10182981044251920580612)) (node (lf 33538661720085) (lf 138555109187704) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974708232082422267924) (lf 9371864822732938641460) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114734831) (lf 1022413881966198798) (lf 17114734831) (lf 17114734831))) (node (node (lf 87971266199692) (lf 3383707) (lf 107763145932836) (lf 87971266199692)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454455960) (lf 1144034160575987766) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16980549861) (lf 1022421580024102948) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 581639) (lf 3260681) (lf 15235481688) (lf 581639)) (node (lf 1400875) (lf 1144013270325116980) (lf 114362497499206) (lf 1400875)) (node (lf 14027399365) (lf 1144008871808253996) (lf 14027399365) (lf 14027399365)) (node (lf 134705543946405) (lf 1135033563625603148) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1215997189231337478) (lf 3424567) (lf 90169483231246) (lf 1215997189231337478)) (node (lf 1450033) (lf 1026938371845161046) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 9371864819434403758126) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1007727) (lf 9372026973210245202010) (lf 1007727) (lf 1007727))) (node (node (lf 117657878806662) (lf 3318163) (lf 91269800181786) (lf 117657878806662)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 8412697181293080428596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577312605488510795824) (lf 1022431474555158548) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2617548835) (lf 688133) (lf 108862791794726) (lf 2617548835)) (node (lf 12819243169) (lf 15033172052) (lf 12819243169) (lf 12819243169)) (node (lf 16980386011) (lf 918836584202731578) (lf 16980386011) (lf 16980386011)) (node (lf 16712130775) (lf 1022435873809694758) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1187975) (lf 3227925) (lf 81373255860236) (lf 1187975)) (node (lf 26941055131661) (lf 136347495350279) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 138550008512556) (lf 1663171) (lf 1663171)) (node (lf 135805189808295) (lf 138553095569492) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10805715087) (lf 3244349) (lf 84672327663636) (lf 10805715087)) (node (lf 16174686383) (lf 1144034161180262490) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 8855446057362144362542) (lf 16174948553) (lf 16174948553)) (node (lf 1859787) (lf 9372063007504822370404) (lf 1859787) (lf 1859787))) (node (node (lf 10805780629) (lf 3539303) (lf 101165807632416) (lf 10805780629)) (node (lf 31339772813353) (lf 12080037940) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191327264458147414166) (lf 8855473082258443518004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974947) (lf 16845553686) (lf 974947) (lf 974947))) (node (node (lf 88255274414894044227608580) (lf 2064517) (lf 11811651632) (lf 88255274414894044227608580)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 9150548933142830039098) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905775325369) (lf 124806918275128) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089087) (lf 1859644) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 810743599364210734) (lf 882809985133166652) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 136355548954736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025179345) (lf 1008918473160163404) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 2885902347) (lf 3506467) (lf 8560081960708442816524) (lf 2885902347)) (node (lf 1062946280693907596) (lf 1144026463994478597) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130306155323589) (lf 9371981911925203976236) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205487591464) (lf 8265123247394833252438) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013707411) (lf 3211601) (lf 107762072190996) (lf 12013707411)) (node (lf 12148170915) (lf 138553767026788) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 7896044232040197341236) (lf 14430134419) (lf 14430134419)) (node (lf 16980484301) (lf 1022425976460066828) (lf 16980484301) (lf 16980484301))) (node (node (lf 120409073868939) (lf 3539315) (lf 7231952429390097743908) (lf 120409073868939)) (node (lf 34638576115739) (lf 15435874358) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048137830297449857048) (lf 119852807913526) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1728691) (lf 1022431475360464928) (lf 1728691) (lf 1728691)))) (node (node (node (lf 106501) (lf 3195139) (lf 1022435875957178438) (lf 106501)) (node (lf 7046832169) (lf 918833288956182580) (lf 8560262132181328658494) (lf 7046832169)) (node (lf 5973286983) (lf 8264952087519248678956) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 9371927886321861476428) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 108861046964236) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 131950321729620) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966988943) (lf 1008901980485500974) (lf 14966988943) (lf 14966988943)) (node (lf 136905372803241) (lf 8486511200076538052698) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12147925139) (lf 3211609) (lf 972859988790181910) (lf 12147925139)) (node (lf 93091568007182266614972436) (lf 139654889193479) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587159) (lf 1026919677798547508) (lf 48934106587159) (lf 48934106587159)) (node (lf 1958119) (lf 1022435872199081998) (lf 1958119) (lf 1958119))) (node (node (lf 158336117121048) (lf 3506559) (lf 127554355527716) (lf 158336117121048)) (node (lf 1564735) (lf 13690896460) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 1035953265466703926) (lf 50033349713947) (lf 50033349713947)) (node (lf 8523817079) (lf 1022435873675477028) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3195149) (lf 15571116136) (lf 1630343)) (node (lf 3154468875) (lf 123151745204229) (lf 127557308317776) (lf 3154468875)) (node (lf 15638077641) (lf 8043699245025388494892) (lf 15638077641) (lf 15638077641)) (node (lf 9003056068993060733092) (lf 9372026965513663807564) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1187857) (lf 3211577) (lf 101164599672846) (lf 1187857)) (node (lf 62125695688745) (lf 1080981567373705302) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750395921) (lf 1026916379263664174) (lf 53331750395921) (lf 53331750395921)) (node (lf 811051) (lf 8855464099248444571744) (lf 811051) (lf 811051))) (node (node (lf 3825410071) (lf 3473761) (lf 104463939911706) (lf 3825410071)) (node (lf 31339772796951) (lf 98967723868206) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 1135026964945125428) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507057856721) (lf 16845537300) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013838499) (lf 14362402902) (lf 8191327237512327004198) (lf 12013838499)) (node (lf 12752191648) (lf 16643981396) (lf 12752191648) (lf 12752191648)) (node (lf 2072795) (lf 8855355991966666555450) (lf 2072795) (lf 2072795)) (node (lf 1144050661371723990) (lf 15235072038) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1187973) (lf 3162391) (lf 84671790792716) (lf 1187973)) (node (lf 33538393350181) (lf 1026922978548154426) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504331) (lf 9150548925446248644652) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 138553498271828) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 3547567) (lf 738671706776043540) (lf 11879456909)) (node (lf 11879686289) (lf 1080987064931844192) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579145) (lf 8855473078959908634670) (lf 132505178579145) (lf 132505178579145)) (node (lf 1663147) (lf 1144052859253276774) (lf 1663147) (lf 1663147))) (node (node (lf 14563942553) (lf 3391851) (lf 7969876233336327274528) (lf 14563942553)) (node (lf 66524279136281) (lf 117659824472116) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798001593970114710) (lf 1135039059573211188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 679987) (lf 124804905009178) (lf 679987) (lf 679987))) (node (node (lf 99517413531813) (lf 17046757502) (lf 108863462883376) (lf 99517413531813)) (node (lf 46734412128323) (lf 139652607492186) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202699612375) (lf 8855419042361449857082) (lf 140202699612375) (lf 140202699612375)) (node (lf 136904835801273) (lf 1022425979412856888) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 155653) (lf 1121531562716496056) (lf 12348842040) (lf 155653)) (node (lf 8412526037914533249156) (lf 918828890909671468) (lf 855785088431390776) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 16913268832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018385) (lf 8486511182484352008250) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1384593) (lf 3326231) (lf 738667308729532428) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 138550948454458) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386436) (lf 9150566939844758159404) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 57731273498697) (lf 138553766740052) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7674638256168252850316) (lf 3342661) (lf 96766955749396) (lf 7674638256168252850316)) (node (lf 8855234388183685070992) (lf 1144037459110920199) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609772716176) (lf 918833285130797108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194605) (lf 1022395190134030348) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738707979) (lf 3285391) (lf 122056528871456) (lf 50031738707979)) (node (lf 11511308765289750265880) (lf 131953475846196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287348809) (lf 981886979388424246) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007251) (lf 15234973722) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1138823) (lf 14093884496544902398014) (lf 972881979761164350) (lf 1138823)) (node (lf 1035923583082487942) (lf 95666572001326) (lf 12751192124) (lf 1035923583082487942)) (node (lf 14430052551) (lf 17047715966) (lf 14430052551) (lf 14430052551)) (node (lf 123709622460577) (lf 1144026463994544204) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624254603) (lf 3309861) (lf 8560117989505461846028) (lf 13624254603)) (node (lf 34637904994343) (lf 119852807913477) (lf 34637904994343) (lf 34637904994343)) (node (lf 15906480325) (lf 1144052855360962604) (lf 15906480325) (lf 15906480325)) (node (lf 136905372803303) (lf 8412724221582542372950) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013756563) (lf 3375445) (lf 84672461881366) (lf 12013756563)) (node (lf 1482805) (lf 1117019160485757030) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 9371783757939645825076) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584211047) (lf 9396051980) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094669) (lf 3449251) (lf 972867685371576356) (lf 10403094669)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930377) (lf 1035945568885194806) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131061) (lf 15235022880) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1022435876628267088) (lf 1220741)) (node (lf 15637749927) (lf 1026919680013271092) (lf 8560181070686570725444) (lf 15637749927)) (node (lf 5973352521) (lf 918828887084285996) (lf 5973352521) (lf 5973352521)) (node (lf 107598678076771388835266596) (lf 8486529206778466173004) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11611021453) (lf 3309873) (lf 81373390077966) (lf 11611021453)) (node (lf 105015105872015) (lf 16912523348) (lf 105015105872015) (lf 105015105872015)) (node (lf 14966907023) (lf 8264979110216524578862) (lf 14966907023) (lf 14966907023)) (node (lf 9150666052579047833768) (lf 8855464095949909688410) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10256632912558071889926) (lf 3359067) (lf 8191291199919214952470) (lf 10256632912558071889926)) (node (lf 101716973625493) (lf 102266124582956) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641470535) (lf 1144013269855010868) (lf 52232641470535) (lf 52232641470535)) (node (lf 1974385) (lf 1022405086275698708) (lf 1974385) (lf 1974385))) (node (node (lf 15100813465) (lf 12080685108) (lf 101166210285606) (lf 15100813465)) (node (lf 12819325103) (lf 126457528238156) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825607806998102042) (lf 138553900974134) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800663) (lf 1022413883576811558) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204817) (lf 3162383) (lf 5534689831825006821388) (lf 204817)) (node (lf 11611234443) (lf 126452763508790) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 963864884029325356) (lf 6107537483) (lf 6107537483)) (node (lf 57731273252903) (lf 1080981565829988436) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731789) (lf 3391803) (lf 114358739402766) (lf 2214731789)) (node (lf 97318524526761) (lf 1008926172358901850) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078722576) (lf 8265105211006091182126) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2056429) (lf 9372026976508780085344) (lf 2056429) (lf 2056429))) (node (node (lf 3825475609) (lf 3424613) (lf 90170691190816) (lf 3825475609)) (node (lf 65424767508503) (lf 119858445107246) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 1135030263480057908) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919587504) (lf 124804636573718) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 24741763391523) (lf 15301927012) (lf 828759092486406192) (lf 24741763391523)) (node (lf 4765294659) (lf 125358687682646) (lf 4765294659) (lf 4765294659)) (node (lf 138553499271372) (lf 1008908577555513402) (lf 138553499271372) (lf 138553499271372)) (node (lf 13872496543863466164312) (lf 1022431476434206768) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 548871) (lf 1007707) (lf 114355853721660) (lf 548871)) (node (lf 30239321546787) (lf 1026915281966759980) (lf 107764488110136) (lf 30239321546787)) (node (lf 918844288368394372) (lf 136354743648356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1585320401457315920) (lf 8855464078357723643962) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1646761) (lf 3277083) (lf 7969741114352389636108) (lf 1646761)) (node (lf 97318390243469) (lf 1008918475777507404) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 8855446056262632734764) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454227529) (lf 138553900974164) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422724115) (lf 3260743) (lf 101165002326036) (lf 3422724115)) (node (lf 3557187619) (lf 1080989262411497479) (lf 3557187619) (lf 3557187619)) (node (lf 5704933443) (lf 1026919677798301748) (lf 5704933443) (lf 5704933443)) (node (lf 16175177957) (lf 1022405085738827788) (lf 16175177957) (lf 16175177957))) (node (node (lf 1270064576834265098) (lf 3457393) (lf 6789194542823244169252) (lf 1270064576834265098)) (node (lf 16711622837) (lf 12482723894) (lf 16711622837) (lf 16711622837)) (node (lf 53332287332377) (lf 981896874993221686) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023635) (lf 1022413883174158368) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1204363) (lf 140203773386943) (lf 16845881406) (lf 1204363)) (node (lf 3288670247) (lf 1080959577006932014) (lf 13959299132) (lf 3288670247)) (node (lf 15503777987) (lf 1135002775152082988) (lf 15503777987) (lf 15503777987)) (node (lf 843875) (lf 9371909871923351961676) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3309863) (lf 999876089398919180) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 123151745449991) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415751) (lf 8043591159733843034158) (lf 14027415751) (lf 14027415751)) (node (lf 136904835915945) (lf 9371972927815693402198) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801122323) (lf 3490133) (lf 8191075027137100775446) (lf 46732801122323)) (node (lf 33538930286629) (lf 138554572316784) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 8412634130898297126964) (lf 64327135043605) (lf 64327135043605)) (node (lf 7449927727) (lf 1022405085873045518) (lf 7449927727) (lf 7449927727))) (node (node (lf 1319061) (lf 3219847) (lf 8191210142822503530532) (lf 1319061)) (node (lf 1126004372998013082) (lf 123157785346106) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117015867454570648) (lf 1008926169741606966) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16980582645) (lf 1022418281489170468) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 122887) (lf 3178761) (lf 1022439175700070488) (lf 122887)) (node (lf 12416589993) (lf 1116991671687872519) (lf 122058944790596) (lf 12416589993)) (node (lf 14027399367) (lf 1080958476085542956) (lf 14027399367) (lf 14027399367)) (node (lf 134705812644005) (lf 9371972922318135263308) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1171471) (lf 3522869) (lf 7674566188674247294990) (lf 1171471)) (node (lf 8781505959783715651726) (lf 139647037456468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 8265060175009817395246) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893003) (lf 1135033564565127258) (lf 893003) (lf 893003))) (node (node (lf 83573018345606) (lf 3490139) (lf 127553416003606) (lf 83573018345606)) (node (lf 828761849185206420) (lf 119858310889516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 65426780905495) (lf 9150548929844295155764) (lf 65426780905495) (lf 65426780905495)) (node (lf 13577312605488510992464) (lf 1022418280415428628) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 15100813465) (lf 12483354682) (lf 104464745218086) (lf 15100813465)) (node (lf 139650796044462) (lf 139651667968076) (lf 139650796044462) (lf 139650796044462)) (node (lf 14698569883) (lf 138555109081142) (lf 14698569883) (lf 14698569883)) (node (lf 7986667575) (lf 1022424878693253158) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 598041) (lf 3326223) (lf 7231790286609372577804) (lf 598041)) (node (lf 12550758539) (lf 131948911968263) (lf 12550758539) (lf 12550758539)) (node (lf 1679563) (lf 1035922479140995116) (lf 1679563) (lf 1679563)) (node (lf 131407277777063) (lf 1026940568519524436) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436088337) (lf 3522875) (lf 5903633724897170210836) (lf 5436088337)) (node (lf 11879702697) (lf 138553095921754) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 9371927869829187059758) (lf 16174948557) (lf 16174948557)) (node (lf 2056431) (lf 1135039062794436708) (lf 2056431) (lf 2056431))) (node (node (lf 10805780631) (lf 3408231) (lf 96767761055776) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 9150611980239078457396) (lf 135804653068439) (lf 135804653068439)) (node (lf 1085497268139327664) (lf 1022439171270885398) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 88255274378863047984037892) (lf 16644087928) (lf 972874282441343024) (lf 88255274378863047984037892)) (node (lf 97322144410151951708749891) (lf 139652339056726) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825498701911) (lf 8043744288718243676218) (lf 69825498701911) (lf 69825498701911)) (node (lf 13872496542763149099064) (lf 15235153968) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 286739) (lf 2056411) (lf 124809468690492) (lf 286739)) (node (lf 56628540203047) (lf 138550008913964) (lf 118759604551736) (lf 56628540203047)) (node (lf 1026932878649892996) (lf 136354877866086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101321433) (lf 1135043458022441018) (lf 15101321433) (lf 15101321433))) (node (node (lf 1812045835) (lf 3277089) (lf 7231916387398939181068) (lf 1812045835)) (node (lf 792728653582860428) (lf 138552155930629) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980293) (lf 9371972904725949218860) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642313) (lf 1144046255204073556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5570256915) (lf 3440973) (lf 8191210134026410508308) (lf 5570256915)) (node (lf 3691405331) (lf 1117018060974129252) (lf 3691405331) (lf 3691405331)) (node (lf 102157552558725185994768402) (lf 1144013269854765108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980484325) (lf 1022418279878557708) (lf 16980484325) (lf 16980484325))) (node (node (lf 14698111115) (lf 3424627) (lf 96768029491236) (lf 14698111115)) (node (lf 1116994424494424216) (lf 14630469686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103971162662587912732344344) (lf 1080976068271767606) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056371) (lf 1022421579755667488) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597587) (lf 1148555359906676926) (lf 15235317828) (lf 1597587)) (node (lf 3825541157) (lf 138550143148078) (lf 107764890763326) (lf 3825541157)) (node (lf 1646665) (lf 7527082324569524437036) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 8855419052257054507084) (lf 1892579) (lf 1892579))) (node (node (lf 42334217707533) (lf 3359023) (lf 7674728317161321299980) (lf 42334217707533)) (node (lf 97318524510351) (lf 125351037140999) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730823) (lf 837765192095285294) (lf 16040730823) (lf 16040730823)) (node (lf 136904835899593) (lf 9372026971011221946454) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840614172431630340) (lf 3473751) (lf 91269531746326) (lf 83418980840614172431630340)) (node (lf 64325524299797) (lf 138555109204088) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308434414017740820) (lf 963869282075836468) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1974511) (lf 1022418280012775438) (lf 1974511) (lf 1974511))) (node (node (lf 1318945) (lf 3408255) (lf 114360215797796) (lf 1318945)) (node (lf 1423171021246464044) (lf 136351925076026) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1794139) (lf 1026943867054456886) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 1022424878559035428) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1171591) (lf 3293449) (lf 1044959923018727518) (lf 1171591)) (node (lf 3154485291) (lf 112159112134710) (lf 118760544075846) (lf 3154485291)) (node (lf 14564270277) (lf 8043618180232095678508) (lf 14564270277) (lf 14564270277)) (node (lf 9003074085041039229124) (lf 9371981929517390020684) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11745239183) (lf 3473719) (lf 7969741115451901263886) (lf 11745239183)) (node (lf 26941189365801) (lf 1035945570965700694) (lf 26941189365801) (lf 26941189365801)) (node (lf 1712209) (lf 963865983540953134) (lf 1712209) (lf 1712209)) (node (lf 909387) (lf 9372063002007264231514) (lf 909387) (lf 909387))) (node (node (lf 1253401) (lf 3375457) (lf 96767358402586) (lf 1253401)) (node (lf 1098977826827436180) (lf 136350985551916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610110882003) (lf 8486484157588052852788) (lf 122610110882003) (lf 122610110882003)) (node (lf 13577312604388730732592) (lf 1022435872601735188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 87650737709102135901454371) (lf 1089620) (lf 7969930279830390702118) (lf 87650737709102135901454371)) (node (lf 12416589985) (lf 15301640276) (lf 12416589985) (lf 12416589985)) (node (lf 1843419) (lf 8043699252721969889338) (lf 1843419) (lf 1843419)) (node (lf 17114783975) (lf 1022439172344627238) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253511) (lf 3277077) (lf 7969669056758351577100) (lf 1253511)) (node (lf 33538124898341) (lf 16912523318) (lf 33538124898341) (lf 33538124898341)) (node (lf 1794251) (lf 1144008871808499756) (lf 1794251) (lf 1794251)) (node (lf 9076870068535266394310) (lf 1144034160575987796) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456911) (lf 3277117) (lf 6789122476433113088020) (lf 11879456911)) (node (lf 132503030849681) (lf 1026943867054456839) (lf 132503030849681) (lf 132503030849681)) (node (lf 16175079633) (lf 1135030263077404718) (lf 16175079633) (lf 16175079633)) (node (lf 1859755) (lf 1144052859119059044) (lf 1859755) (lf 1859755))) (node (node (lf 12416393365) (lf 3228009) (lf 855771894291857440) (lf 12416393365)) (node (lf 31339772813337) (lf 102266661453876) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571222) (lf 9150620987438333214772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974931) (lf 1022405086678351898) (lf 974931) (lf 974931))) (node (node (lf 99517413499043) (lf 2064391) (lf 104465416306736) (lf 99517413499043)) (node (lf 14161600707) (lf 131956025983066) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 1135024766324490298) (lf 15101321431) (lf 15101321431)) (node (lf 136905641238745) (lf 855785090914435128) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138821) (lf 69826975096895) (lf 1007676) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 95666437537838) (lf 936853181466918972) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 16913399920) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179297) (lf 1026932871938080844) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 5033385995) (lf 3178789) (lf 96766418878476) (lf 5033385995)) (node (lf 1062944631225090188) (lf 1144026464464650316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 1135039059036340268) (lf 114912724033677) (lf 114912724033677)) (node (lf 108807751488355205353373736) (lf 8412697199984778100822) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161191059) (lf 3244369) (lf 114359142055956) (lf 14161191059)) (node (lf 12148170899) (lf 1144039658604183652) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 8043618184630142189620) (lf 14698569923) (lf 14698569923)) (node (lf 16980484269) (lf 1022431474018287628) (lf 16980484269) (lf 16980484269))) (node (node (lf 981886983751221386) (lf 3252619) (lf 8560118002699601379364) (lf 981886983751221386)) (node (lf 94905178124558541550665770) (lf 16107044918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622509769) (lf 123151745450038) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056518695862450) (lf 1022435873407041568) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 172037) (lf 3227907) (lf 1022439174492110918) (lf 172037)) (node (lf 7046897705) (lf 98964972666932) (lf 118760007204926) (lf 7046897705)) (node (lf 7047028807) (lf 8855247897879028072492) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 8412724216084984234060) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887797121270329483268) (lf 3522863) (lf 114358605185036) (lf 9887797121270329483268)) (node (lf 105015240155279) (lf 136348368306260) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040730767) (lf 1026916379263418414) (lf 16040730767) (lf 16040730767)) (node (lf 9150666052579048063176) (lf 8855446081551400173658) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12147957909) (lf 3227993) (lf 10066821142) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 139654889267326) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1035926877187506228) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040911023) (lf 1044959917650018318) (lf 16040911023) (lf 16040911023))) (node (node (lf 158336117121040) (lf 3539327) (lf 6789194543922755797030) (lf 158336117121040)) (node (lf 34638576148527) (lf 117661435084876) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696389844703002698) (lf 1080989262411497526) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8121147495) (lf 1022439172210409508) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 139271) (lf 3244301) (lf 16846225512) (lf 139271)) (node (lf 3959775243) (lf 123154228576310) (lf 122060286967896) (lf 3959775243)) (node (lf 15638143177) (lf 8265060173910305767468) (lf 15638143177) (lf 15638143177)) (node (lf 9003074083391570215076) (lf 9372062994310682837068) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140973581) (lf 3227961) (lf 9529950222) (lf 1140973581)) (node (lf 62125695688721) (lf 1117010364258517078) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192777) (lf 1035923578652622894) (lf 62128917192777) (lf 62128917192777)) (node (lf 614443) (lf 9371972933313251541088) (lf 614443) (lf 614443))) (node (node (lf 5972893719) (lf 3490145) (lf 114359544709146) (lf 5972893719)) (node (lf 34638441930791) (lf 11677384750) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653084887) (lf 9371927873127721943092) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057856689) (lf 1022405086409916438) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11476983971) (lf 14630838362) (lf 8560262118987189125158) (lf 11476983971)) (node (lf 12752126112) (lf 2064468) (lf 12752126112) (lf 12752126112)) (node (lf 16980385997) (lf 9150503897146556252218) (lf 16980385997) (lf 16980385997)) (node (lf 2039929) (lf 16845684774) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1253509) (lf 3211543) (lf 6051252709085342334988) (lf 1253509)) (node (lf 26941055082509) (lf 1026922978682372154) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1135024765384966188) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 1144037459110920276) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940557) (lf 3490115) (lf 7010501419716539875348) (lf 14026940557)) (node (lf 16174686381) (lf 138553498271749) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 1135033561612337198) (lf 132506252353741) (lf 132506252353741)) (node (lf 9224444023323630321834) (lf 1135043461646319728) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14564139161) (lf 3441003) (lf 107762877497376) (lf 14564139161)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 9372026952319524274228) (lf 1777753) (lf 1777753)) (node (lf 111830139851395718072385586) (lf 1022421579353014298) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 125906229469349) (lf 783720902088310828) (lf 114361021104176) (lf 125906229469349)) (node (lf 55531042021443) (lf 125359358771296) (lf 55531042021443) (lf 55531042021443)) (node (lf 17114587355) (lf 9150566947541339553850) (lf 17114587355) (lf 17114587355)) (node (lf 1121531563521933528) (lf 1022431476971077688) (lf 1121531563521933528) (lf 1121531563521933528)))))) (node (node (node (node (node (lf 548869) (lf 1121530463204868280) (lf 15235219512) (lf 548869)) (node (lf 8412526040113556504708) (lf 94566926155820) (lf 972878680487854136) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 139653010145376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018337) (lf 8855446063959214129210) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1646737) (lf 3162395) (lf 7969732107153134878732) (lf 1646737)) (node (lf 97318390292645) (lf 112155823800325) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 9371927868729675431980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 66528037642343) (lf 1144039658134208596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3162439) (lf 7010591491709087449108) (lf 1204243)) (node (lf 1466419) (lf 1035953267547095140) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 98961684086836) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 1022398488668962828) (lf 7315693645) (lf 7315693645))) (node (node (lf 1270046982567772170) (lf 3375473) (lf 127554087092256) (lf 1270046982567772170)) (node (lf 11511308765289616048152) (lf 136351522422836) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769431) (lf 1008908577555300406) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 16845586458) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 1022435875420307518) (lf 1204359)) (node (lf 1035923583015338118) (lf 981880385338818606) (lf 1044942872669356092) (lf 1035923583015338118)) (node (lf 15503794375) (lf 6641611587432091074604) (lf 15503794375) (lf 15503794375)) (node (lf 1013431976446263456) (lf 8043744298613848326220) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403045515) (lf 3162407) (lf 101164465455116) (lf 10403045515)) (node (lf 26941189316623) (lf 119852807913479) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 810743594062610478) (lf 13758931085) (lf 13758931085)) (node (lf 132506789404873) (lf 1135030265761759318) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161240211) (lf 3391829) (lf 6789122477532624715798) (lf 14161240211)) (node (lf 31339638579221) (lf 138553901228134) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 918833285667848244) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523751535) (lf 15234859020) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269909) (lf 3473785) (lf 999889283538452516) (lf 1269909)) (node (lf 105015911211163) (lf 12482936890) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930329) (lf 1117010363385823286) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 16845635616) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1022439175163199568) (lf 1351813)) (node (lf 11879653541) (lf 1026919677798285319) (lf 8560226106682844512324) (lf 11879653541)) (node (lf 7047094345) (lf 94563637575724) (lf 7047094345) (lf 7047094345)) (node (lf 130307766132933) (lf 8855464088253328293964) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13758505101) (lf 3375413) (lf 82472901722126) (lf 13758505101)) (node (lf 7010555477762724118670) (lf 16912121863) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 1135009372356165678) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052578913616040) (lf 9150612001129799385178) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10256777027746147745798) (lf 3391835) (lf 114359276273686) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 8265105214304626065460) (lf 52232641470487) (lf 52232641470487)) (node (lf 62129856913489) (lf 1022407285298987028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1319057) (lf 1089590) (lf 855775192826740774) (lf 1319057)) (node (lf 17114325179) (lf 131955086458956) (lf 17114325179) (lf 17114325179)) (node (lf 14967070931) (lf 1144040757645852726) (lf 14967070931) (lf 14967070931)) (node (lf 8523800631) (lf 1022418281623388198) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 335889) (lf 3211535) (lf 6493920523659648335884) (lf 335889)) (node (lf 12550791339) (lf 126452897726518) (lf 12550791339) (lf 12550791339)) (node (lf 5167996939) (lf 981879282807242796) (lf 5167996939) (lf 5167996939)) (node (lf 108203214782563847118798918) (lf 1117010363385823316) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3440955) (lf 118756785979406) (lf 3288473613)) (node (lf 11879702701) (lf 1080983766262743130) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 1135024765519183918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941707) (lf 1144052858850623584) (lf 1941707) (lf 1941707))) (node (node (lf 5972959257) (lf 3457381) (lf 7969741125347505913888) (lf 5972959257)) (node (lf 34638307581975) (lf 123156980039726) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 9371954894725486215220) (lf 122609976631447) (lf 122609976631447)) (node (lf 8892402629997261095088) (lf 1022425977131155478) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 55528894308389) (lf 15436144742) (lf 7231952435987167510576) (lf 55528894308389)) (node (lf 5570601027) (lf 131955757547606) (lf 5570601027) (lf 5570601027)) (node (lf 1826911) (lf 1026922976333430842) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 1022435874480783408) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 155659) (lf 1007675) (lf 124808529051708) (lf 155659)) (node (lf 30239724216359) (lf 1080958477495304236) (lf 108863999754296) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 16913301604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315872) (lf 9150611983537613340730) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7379454317793767374980) (lf 3178785) (lf 8191102043237306908684) (lf 7379454317793767374980)) (node (lf 130304007577765) (lf 1026932871938015237) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1135030262943186988) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454227497) (lf 1144040757645852756) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5570207763) (lf 3293511) (lf 855765297222090772) (lf 5570207763)) (node (lf 3557187603) (lf 1080989263955099748) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 1035926877187260468) (lf 6107619411) (lf 6107619411)) (node (lf 16980517101) (lf 1022407284762116108) (lf 16980517101) (lf 16980517101))) (node (node (lf 12550627475) (lf 3482023) (lf 7969786163542802956324) (lf 12550627475)) (node (lf 136901614280857) (lf 13690830902) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865737) (lf 1008918473160097846) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023603) (lf 1022418281220735008) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 1022425980218163268) (lf 1335435)) (node (lf 3825541159) (lf 1116988374025961518) (lf 14496235580) (lf 3825541159)) (node (lf 127008023044291) (lf 9371729710346070769708) (lf 127008023044291) (lf 127008023044291)) (node (lf 811075) (lf 8265123241897275113548) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3375405) (lf 9395732492) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 123154362794068) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966989003) (lf 8264952088618760306734) (lf 14966989003) (lf 14966989003)) (node (lf 136905372803301) (lf 9150621006130030886998) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801155093) (lf 3359063) (lf 87970996813846) (lf 46732801155093)) (node (lf 33538930286613) (lf 138554572333168) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 9150503893848021368884) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523735087) (lf 1022407284896333838) (lf 8523735087) (lf 8523735087))) (node (node (lf 1319053) (lf 3416479) (lf 104464611000356) (lf 1319053)) (node (lf 1126002723126591642) (lf 125356808634426) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1117012018962432152) (lf 1026940568519524406) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712114405) (lf 124805576097828) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 188423) (lf 3211529) (lf 1044959922616074328) (lf 188423)) (node (lf 15637815465) (lf 138550545784884) (lf 127556503011396) (lf 15637815465)) (node (lf 14564270279) (lf 1116987273641377836) (lf 14564270279) (lf 14564270279)) (node (lf 128108474179749) (lf 8855473095452583051340) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1215980696489771014) (lf 3359031) (lf 8191075022739054264334) (lf 1215980696489771014)) (node (lf 8781505959783715618958) (lf 981902375571374166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 8412634127599762243630) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 892971) (lf 9371981937213971415130) (lf 892971) (lf 892971))) (node (node (lf 963853893275631750) (lf 3539291) (lf 87971265249306) (lf 963853893275631750)) (node (lf 1098979476296319140) (lf 123156845821996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151174) (lf 1135024765921837108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 124804502355988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15100813457) (lf 13691297868) (lf 7969876236634862157862) (lf 15100813457)) (node (lf 12819308721) (lf 14362001492) (lf 12819308721) (lf 12819308721)) (node (lf 122610245066907) (lf 1144050653250650166) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114800375) (lf 1022425978204897318) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 598057) (lf 3178773) (lf 8191020978444014092300) (lf 598057)) (node (lf 6862972516324592599178) (lf 131950455947318) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 1080958476085788716) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 1035947767908483156) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3178813) (lf 6789077440436839301140) (lf 5436219409)) (node (lf 132503030849705) (lf 138553095938138) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027432081) (lf 8412724199592309817390) (lf 14027432081) (lf 14027432081)) (node (lf 1958091) (lf 9372026978707803340900) (lf 1958091) (lf 1958091))) (node (node (lf 12416393367) (lf 3424615) (lf 7969822190140798730272) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 16912859182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 1135032462503346228) (lf 135804116066455) (lf 135804116066455)) (node (lf 974965) (lf 1044959918186889238) (lf 974965) (lf 974965))) (node (node (lf 88255274414891845003001860) (lf 16644104312) (lf 999895880608219184) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 123159932829786) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 8265105217603160948794) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905775456473) (lf 11812167728) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 548883) (lf 2056379) (lf 127558583386172) (lf 548883)) (node (lf 88858040197222780681601030) (lf 138550008930348) (lf 122058139484216) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 16913317990) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 1144052856300486714) (lf 15101321425) (lf 15101321425))) (node (node (lf 1812062219) (lf 3326241) (lf 7969786150348663422988) (lf 1812062219)) (node (lf 1062946280693907620) (lf 138552156397644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 8855473077860397006892) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 1144050653250650196) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10134659219) (lf 3457357) (lf 104463537258516) (lf 10134659219)) (node (lf 3959840787) (lf 138553766739973) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 7527109350565335220276) (lf 14698602707) (lf 14698602707)) (node (lf 15906676941) (lf 124803965485068) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698373275) (lf 3473779) (lf 828752495416639524) (lf 14698373275)) (node (lf 1531963) (lf 15033172022) (lf 1531963) (lf 1531963)) (node (lf 103972048106303450790821912) (lf 1117004865827602486) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1859795) (lf 1022424878290599968) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1597603) (lf 9408965512754617893054) (lf 16845930564) (lf 1597603)) (node (lf 7046766629) (lf 98964972421172) (lf 108864402407486) (lf 7046766629)) (node (lf 4899528773) (lf 810742496564248620) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 9150566957436944203852) (lf 1859779) (lf 1859779))) (node (node (lf 9887652990688889487364) (lf 3408175) (lf 8560172032700990390284) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 126450682986501) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027382927) (lf 918829986595913774) (lf 14027382927) (lf 14027382927)) (node (lf 136904835899561) (lf 1144052858179534934) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182981059645284720644) (lf 3490135) (lf 96767089967126) (lf 10182981059645284720644)) (node (lf 93091568025198314593337380) (lf 1144050653720461432) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486509076) (lf 981883680853753908) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175194287) (lf 1022425976594284558) (lf 16175194287) (lf 16175194287))) (node (node (lf 158331889188880) (lf 3441023) (lf 118758262374436) (lf 158331889188880)) (node (lf 173726931304500) (lf 16912957498) (lf 173726931304500) (lf 173726931304500)) (node (lf 52232909905947) (lf 138553498271798) (lf 52232909905947) (lf 52232909905947)) (node (lf 16443547829) (lf 1022425978070679588) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1237127) (lf 3326217) (lf 15235530846) (lf 1237127)) (node (lf 3959791659) (lf 112159246352438) (lf 118761215164496) (lf 3959791659)) (node (lf 15638012101) (lf 8855274919476792344620) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229092) (lf 9150666036628746534988) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11745222795) (lf 3522871) (lf 91268994875406) (lf 11745222795)) (node (lf 26941189365777) (lf 1035945571099918422) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750395977) (lf 981880382318870574) (lf 53331750395977) (lf 53331750395977)) (node (lf 909355) (lf 1144052858447970394) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 3408225) (lf 101165404979226) (lf 1677910037)) (node (lf 1098979476296204436) (lf 16912842796) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441748167) (lf 8855419039062914973748) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192074417) (lf 1044959918052671508) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11208532131) (lf 688135) (lf 8191291208715307974694) (lf 11208532131)) (node (lf 104465954111648) (lf 15435874388) (lf 104465954111648) (lf 104465954111648)) (node (lf 16980336845) (lf 8265060181606887161914) (lf 16980336845) (lf 16980336845)) (node (lf 17114783959) (lf 1044959919260631078) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1384583) (lf 3293461) (lf 8191029985643268849676) (lf 1384583)) (node (lf 24741897609229) (lf 16912539702) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 8043744281021662281772) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266394278) (lf 1026943867054456916) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940559) (lf 3309885) (lf 7969714097152671875092) (lf 14026940559)) (node (lf 11879686313) (lf 1026943869403299936) (lf 11879686313) (lf 11879686313)) (node (lf 15101206673) (lf 9371954891426951331886) (lf 15101206673) (lf 15101206673)) (node (lf 2056395) (lf 1135039062928654438) (lf 2056395) (lf 2056395))) (node (node (lf 14563877013) (lf 3309929) (lf 10737909792) (lf 14563877013)) (node (lf 66524279136309) (lf 112162266251316) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 9371981916323250487348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811091) (lf 1022408385213284378) (lf 811091) (lf 811091))) (node (node (lf 125905692565667) (lf 2064519) (lf 7969876242132420296752) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 8265123232001670463546) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238713) (lf 1022421581366280248) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 2056252) (lf 1204357)) (node (lf 783718705347707014) (lf 837765197128482862) (lf 972881979022753852) (lf 783718705347707014)) (node (lf 12027736550504451858438) (lf 139654083887216) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15101272273) (lf 1080976068271833164) (lf 15101272273) (lf 15101272273))) (node (node (lf 9597722763) (lf 3195173) (lf 7231952416195958210572) (lf 9597722763)) (node (lf 1062946280693858444) (lf 1144026463994478599) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15906513101) (lf 9372026947921477763116) (lf 15906513101) (lf 15906513101)) (node (lf 132506789404901) (lf 8855419057754612645974) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3260753) (lf 8560289130689348747284) (lf 10403111059)) (node (lf 12550824099) (lf 1144039658738401380) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 8264979113515059462196) (lf 14698569875) (lf 14698569875)) (node (lf 15906480301) (lf 1022435872064864268) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805797013) (lf 3375481) (lf 101166076067876) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 16643981366) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930391) (lf 125351037141046) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007157) (lf 1022439171941974048) (lf 2007157) (lf 2007157)))) (node (node (node (lf 303109) (lf 3260675) (lf 1044959921408114758) (lf 303109)) (node (lf 11342766245) (lf 98961684070407) (lf 122058542137406) (lf 11342766245)) (node (lf 5436416069) (lf 9150395803058917769260) (lf 5436416069) (lf 5436416069)) (node (lf 64328208785445) (lf 8486511192379956658252) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11610988683) (lf 3211569) (lf 118756651761676) (lf 11610988683)) (node (lf 131404458762415) (lf 136347495596039) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966939847) (lf 1116988373153005614) (lf 14966939847) (lf 14966939847)) (node (lf 9150666052579048063144) (lf 1135030266030194778) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 810731505810817156) (lf 3277145) (lf 104463671476246) (lf 810731505810817156)) (node (lf 101716973740197) (lf 95669054717996) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317923927) (lf 1080962874132299828) (lf 65427317923927) (lf 65427317923927)) (node (lf 2089199) (lf 15234875406) (lf 2089199) (lf 2089199))) (node (node (lf 1297089471455625232) (lf 9060139013) (lf 8560081975002093977638) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 119860458373196) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765696389844703002650) (lf 1117018059967332406) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8121147479) (lf 1044959919126413348) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204807) (lf 3260685) (lf 5903597691702104670220) (lf 204807)) (node (lf 11745468587) (lf 123151745204231) (lf 127557845188696) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 9150503889449974857772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1144052857508446284) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3277113) (lf 104463134605326) (lf 2214731791)) (node (lf 11215841098488869093392) (lf 1117010364392734806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192721) (lf 1080959575597416494) (lf 62128917192721) (lf 62128917192721)) (node (lf 109412288176133264657432618) (lf 8855473106447699329120) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 3514795) (lf 118757591285786) (lf 2214797333)) (node (lf 34638441930775) (lf 102266258800686) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881943) (lf 8412724202890844700724) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507057660081) (lf 1022408384944848918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013854883) (lf 15033171973) (lf 118758396592166) (lf 12013854883)) (node (lf 104465954111648) (lf 17046683732) (lf 104465954111648) (lf 104465954111648)) (node (lf 1843405) (lf 9371864826031473524794) (lf 1843405) (lf 1843405)) (node (lf 66528440295481) (lf 124806381404208) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1384581) (lf 3227927) (lf 7674566187574735667212) (lf 1384581)) (node (lf 33538393350157) (lf 1080966174076698682) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 9371909854331165917228) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 1035953265466703956) (lf 1908841) (lf 1908841))) (node (node (lf 11879587985) (lf 3195205) (lf 8560027921910960783380) (lf 11879587985)) (node (lf 132503030833297) (lf 138553498574944) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1135039059170557998) (lf 132505178579089) (lf 132505178579089)) (node (lf 1941613) (lf 1144052859924365424) (lf 1941613) (lf 1941613))) (node (node (lf 7969822190145161576596) (lf 3457387) (lf 108862389141536) (lf 7969822190145161576596)) (node (lf 66524279119897) (lf 123157382692916) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348821) (lf 1144052855897833524) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023669) (lf 1022431474957811738) (lf 2023669) (lf 2023669))) (node (node (lf 125906229502117) (lf 810742499852582956) (lf 118759067680816) (lf 125906229502117)) (node (lf 55531042054213) (lf 126458870415456) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114587351) (lf 1135026965347778618) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521933496) (lf 1022435875017654328) (lf 1121531563521933496) (lf 1121531563521933496)))))) (node (node (node (node (node (lf 90119) (lf 2056315) (lf 16845832248) (lf 90119)) (node (lf 8412526040113757855876) (lf 981879285692973100) (lf 12348522552) (lf 8412526040113757855876)) (node (lf 97926681115943860034904068) (lf 126459138850916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 1135030263882711098) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1384601) (lf 3195163) (lf 8191093036038052151308) (lf 1384601)) (node (lf 97318390292621) (lf 112155823800327) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 8412724198492798189612) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 62129454243881) (lf 1080990361923141716) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1543675923) (lf 3211591) (lf 7969822183543728963604) (lf 1543675923)) (node (lf 3691421747) (lf 1035953267681312868) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 981883680853508148) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 1022399588180606988) (lf 7315693613) (lf 7315693613))) (node (node (lf 1270064574753816586) (lf 3408241) (lf 7969741127546529169444) (lf 1270064574753816586)) (node (lf 12416622761) (lf 16912908340) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332425) (lf 1116994970222805046) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 1022407286104293408) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335431) (lf 115457101795695841518534718) (lf 1044959920871243838) (lf 1335431)) (node (lf 1384489) (lf 1008901982968873006) (lf 13153894460) (lf 1384489)) (node (lf 127008023060679) (lf 783720896786710572) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859683) (lf 8265105227498765598796) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3227943) (lf 855760899175579660) (lf 11476787339)) (node (lf 34637770711055) (lf 119855827861588) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 6862999539014284247086) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404841) (lf 8486529212276024311894) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7748434236364146507923) (lf 3424597) (lf 7674566193072293806102) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 138553901244518) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 8043699249423435006004) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584210991) (lf 16845471756) (lf 7584210991) (lf 7584210991))) (node (node (lf 1269901) (lf 3506553) (lf 1044925280483246116) (lf 1269901)) (node (lf 1126004372998078634) (lf 117660227125306) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1117015867454570696) (lf 138552827101238) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 1022408385884373028) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1613957) (lf 3547567) (lf 1044959922079203408) (lf 1613957)) (node (lf 12416524453) (lf 1080962875541815348) (lf 114362363281476) (lf 12416524453)) (node (lf 7047159881) (lf 981879282806997036) (lf 7047159881) (lf 7047159881)) (node (lf 130307766132901) (lf 9150611993433217990732) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 13758734477) (lf 3424565) (lf 84671925010446) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 16912539732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 918829987132964910) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909421) (lf 1135032465053483098) (lf 909421) (lf 909421))) (node (node (lf 84023517546404981246148614) (lf 3440987) (lf 118757322850326) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 11543412780) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 8412679166894570913844) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129722499121) (lf 1022408384810631188) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15100813457) (lf 1105974) (lf 972868784883204134) (lf 15100813457)) (node (lf 17114325167) (lf 136353133035596) (lf 17114325167) (lf 17114325167)) (node (lf 14967070923) (lf 138554572144694) (lf 14967070923) (lf 14967070923)) (node (lf 7986798679) (lf 124805710315558) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598033) (lf 3244303) (lf 6789068428839538032652) (lf 598033)) (node (lf 11745452171) (lf 131948911968261) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 1008900880974118956) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798886) (lf 138552827101268) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3473723) (lf 122055320911886) (lf 5435957261)) (node (lf 97318524526737) (lf 1080983766396960858) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027432137) (lf 8265123225404600696878) (lf 14027432137) (lf 14027432137)) (node (lf 1941675) (lf 1135033565236215908) (lf 1941675) (lf 1941675))) (node (node (lf 5973155865) (lf 3506533) (lf 8191102054232423186464) (lf 5973155865)) (node (lf 65425170161703) (lf 125356003328046) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 8486529193584326639668) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919390896) (lf 1022431474689376278) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 55528894341157) (lf 16107217008) (lf 8560118009296671146032) (lf 55528894341157)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034775) (lf 1080966172667183162) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543863466033208) (lf 1044959919931719728) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 286731) (lf 2072827) (lf 118753900298300) (lf 286731)) (node (lf 56628540153895) (lf 1116987274514333740) (lf 8191291218610912624696) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 139653278580836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1585320401457250336) (lf 9371972912422530613306) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1138699) (lf 3211553) (lf 91268860657676) (lf 1138699)) (node (lf 130304007577741) (lf 1026932871938015239) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432139) (lf 9371954890327439704108) (lf 14027432139) (lf 14027432139)) (node (lf 66527500738633) (lf 1117024657037197396) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 3342663) (lf 1044916484390223892) (lf 1812127763)) (node (lf 3959873587) (lf 1117018060839911524) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 1080962874132054068) (lf 6107586627) (lf 6107586627)) (node (lf 16175177933) (lf 1022408384273760268) (lf 16175177933) (lf 16175177933))) (node (node (lf 14698111123) (lf 3359091) (lf 8191147092427720228900) (lf 14698111123)) (node (lf 16711622825) (lf 688182) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769417) (lf 1026932871938015286) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056419) (lf 87967574491168) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597579) (lf 1148555360443678910) (lf 1022431477776384068) (lf 1597579)) (node (lf 7046766631) (lf 1116988374160179246) (lf 14898937916) (lf 7046766631)) (node (lf 15503909063) (lf 810742494550982700) (lf 15503909063) (lf 15503909063)) (node (lf 811043) (lf 8412697194487219961932) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3440941) (lf 8191210129628363997196) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 125351037140997) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027415695) (lf 1135006073821233198) (lf 14027415695) (lf 14027415695)) (node (lf 132506789388489) (lf 1135033564296691798) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10182836929063844724740) (lf 3408215) (lf 90170020102166) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1144046255673950320) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 1135019268363616308) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16175194343) (lf 1022408384407977998) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220749) (lf 3359103) (lf 8560172045895129923620) (lf 1220749)) (node (lf 9224227823600260169882) (lf 126456320278586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9150593986187843141784) (lf 1080983764853276726) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114357) (lf 137999715631140) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 319495) (lf 3227913) (lf 14496325720) (lf 319495)) (node (lf 15637881001) (lf 138550545801268) (lf 8560226107782356140102) (lf 15637881001)) (node (lf 15638012103) (lf 138550008266796) (lf 15638012103) (lf 15638012103)) (node (lf 130307497435301) (lf 9150621000632472748108) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9961448974183116652550) (lf 3408183) (lf 87970459942926) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 1026938369496236039) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 1135019267960963118) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 909411) (lf 1135039062123348058) (lf 909411) (lf 909411))) (node (node (lf 117657945956486) (lf 3162463) (lf 90170288537626) (lf 117657945956486)) (node (lf 1098979476296319124) (lf 125355869110316) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151126) (lf 8265123228703135580212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111225344864161882050265136) (lf 1022421578950361108) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1335331) (lf 13691314252) (lf 107763280150566) (lf 1335331)) (node (lf 12819308705) (lf 14630469716) (lf 12819308705) (lf 12819308705)) (node (lf 9224371956382669815962) (lf 139654889193526) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130791) (lf 1022431475763118118) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 79791760605869320014184452) (lf 3195157) (lf 8559955859918876213260) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 136348368306230) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1116987273641623596) (lf 13758980235) (lf 13758980235)) (node (lf 131407143297191) (lf 1080983764853276756) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3195197) (lf 82473304375316) (lf 9731956877)) (node (lf 11879702673) (lf 1144034161046044762) (lf 11879702673) (lf 11879702673)) (node (lf 15101206729) (lf 8486511175887282241582) (lf 15101206729) (lf 15101206729)) (node (lf 1958059) (lf 1135043460841013348) (lf 1958059) (lf 1958059))) (node (node (lf 14563877015) (lf 3457383) (lf 8191183119025716002848) (lf 14563877015)) (node (lf 1515577) (lf 139649654702126) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 9371972909123995729972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 15234940950) (lf 958547) (lf 958547))) (node (node (lf 88255274414894044026257412) (lf 2064389) (lf 1044931877553012784) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 1576329145255452758) (lf 8412679170193105797178) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 136905775456441) (lf 16845766704) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 548899) (lf 139105000128748) (lf 811068) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1144008872278605868) (lf 127555697705016) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 139653412798566) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15101321377) (lf 981896874993287244) (lf 15101321377) (lf 15101321377))) (node (node (lf 5033287691) (lf 3359011) (lf 8191147079233580695564) (lf 5033287691)) (node (lf 8707655931444491223180) (lf 138552156414028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432133) (lf 1135033561478119468) (lf 14027432133) (lf 14027432133)) (node (lf 108807751456828358694338600) (lf 139654889193556) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403094675) (lf 3490125) (lf 8191237155624174780436) (lf 10403094675)) (node (lf 12550840499) (lf 138553767010404) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 837768492375031860) (lf 14430134467) (lf 14430134467)) (node (lf 15906676909) (lf 1022421578413490188) (lf 15906676909) (lf 15906676909))) (node (node (lf 120409073868947) (lf 3506547) (lf 7010591500505180471332) (lf 120409073868947)) (node (lf 34638710399003) (lf 15301640246) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297584074776) (lf 1144026463994478646) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859763) (lf 1022425977802244128) (lf 1859763) (lf 1859763)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 1022431477910601798) (lf 7158066364012550996100)) (node (lf 3825606697) (lf 837768495663366196) (lf 114361960628286) (lf 3825606697)) (node (lf 5436416071) (lf 8043591158634331406380) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 1135026966555738188) (lf 1859747) (lf 1859747))) (node (node (lf 9887797105876965343236) (lf 3440943) (lf 107761535320076) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 126452897726548) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845521) (lf 981880382318624814) (lf 16040845521) (lf 16040845521)) (node (lf 136905372803273) (lf 8412724223781565628506) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10268876947) (lf 3178841) (lf 101165136543766) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 139654889250942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 1008905279020630068) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 1022431474152505358) (lf 17114718439) (lf 17114718439))) (node (node (lf 1297089471455625232) (lf 3473791) (lf 122056797306916) (lf 1297089471455625232)) (node (lf 173726931255340) (lf 139650460008506) (lf 173726931255340) (lf 173726931255340)) (node (lf 52232909840411) (lf 1144037459110920246) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023543) (lf 1022431475628900388) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3178765) (lf 16846143582) (lf 1368199)) (node (lf 3959808043) (lf 119855693643830) (lf 122059750096976) (lf 3959808043)) (node (lf 14564335817) (lf 9150422824656682041388) (lf 14564335817) (lf 14564335817)) (node (lf 8707908163813707907236) (lf 1135039061183823948) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 783705509597364358) (lf 3178809) (lf 96766553096206) (lf 783705509597364358)) (node (lf 62125695688749) (lf 1080981567239487574) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1008901980485746734) (lf 62128917192781) (lf 62128917192781)) (node (lf 811083) (lf 8486529217773582450784) (lf 811083) (lf 811083))) (node (node (lf 2214797335) (lf 3440993) (lf 10335256602) (lf 2214797335)) (node (lf 34638441930803) (lf 139649520484396) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441748119) (lf 9150566944242804670516) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507191877809) (lf 15234924564) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476967587) (lf 1106004) (lf 114360350015526) (lf 11476967587)) (node (lf 12752191664) (lf 16107044948) (lf 12752191664) (lf 12752191664)) (node (lf 1794253) (lf 8412634134196832010298) (lf 1794253) (lf 1794253)) (node (lf 16577781975) (lf 11140882470) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1646727) (lf 3326229) (lf 82472767504396) (lf 1646727)) (node (lf 33538124898317) (lf 918836587491065914) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698504387) (lf 8265105209906579554348) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 1080987063388209236) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 3350935) (lf 87970862596116) (lf 10805715085)) (node (lf 132503030833321) (lf 1080987064797626464) (lf 132503030833321) (lf 132503030833321)) (node (lf 16174948497) (lf 1135032462100693038) (lf 16174948497) (lf 16174948497)) (node (lf 2056363) (lf 1135043460975231078) (lf 2056363) (lf 2056363))) (node (node (lf 12416458905) (lf 3359083) (lf 104464342564896) (lf 12416458905)) (node (lf 66524279136297) (lf 12080283700) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061472918) (lf 9150666023434607001652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811059) (lf 1022413882771505178) (lf 811059) (lf 811059))) (node (node (lf 125906229436579) (lf 17046741118) (lf 107763951239216) (lf 125906229436579)) (node (lf 1613893) (lf 16913219674) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 8412697184591615311930) (lf 14967070935) (lf 14967070935)) (node (lf 136905641107641) (lf 1022424879901212728) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1335429) (lf 14093884496544902529118) (lf 891817186468347966) (lf 1335429)) (node (lf 8486285992611741450374) (lf 918829990421299246) (lf 999903577189630012) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 16913465464) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101272225) (lf 1117004865827668044) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403029131) (lf 3227941) (lf 7969822179145682452492) (lf 10403029131)) (node (lf 1433647) (lf 1144026464598868044) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 1135043457082916908) (lf 14027432077) (lf 14027432077)) (node (lf 136904835916005) (lf 1135026967226826838) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013723795) (lf 3342673) (lf 122055723565076) (lf 12013723795)) (node (lf 12550824083) (lf 1080990363466727526) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 8412553066105004310580) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298240007367613317292) (lf 1022439170599796748) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805797005) (lf 3408249) (lf 855774093315112996) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 2064438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136903762043081) (lf 136347495596086) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 1044959918857977888) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 565253) (lf 3293443) (lf 15235334214) (lf 565253)) (node (lf 11879653543) (lf 981883683739484212) (lf 127556100358206) (lf 11879653543)) (node (lf 5973286981) (lf 1135006073687015468) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 8855446073854818779212) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13758472331) (lf 3244337) (lf 122055186694156) (lf 13758472331)) (node (lf 131403519221903) (lf 136348502523988) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939791) (lf 138550142484526) (lf 14966939791) (lf 14966939791)) (node (lf 8855486620552901755048) (lf 9371954915616207143002) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1237015) (lf 3293529) (lf 107762206408726) (lf 1237015)) (node (lf 101716973740181) (lf 98967589650476) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1116991671688134708) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718383) (lf 16845488142) (lf 17114718383) (lf 17114718383))) (node (node (lf 1297089471455625232) (lf 8926167047) (lf 96768163708966) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 123158993305676) (lf 69823216705583) (lf 69823216705583)) (node (lf 12765696389844702937114) (lf 1144039658134208566) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8121147447) (lf 15235055652) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 335879) (lf 3293453) (lf 7674485122781442850828) (lf 335879)) (node (lf 11611234467) (lf 123154362794038) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1135019267826745388) (lf 1663051) (lf 1663051)) (node (lf 65427989127239) (lf 1026938369496236116) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 3288473615) (lf 3309881) (lf 107761669537806) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 138552827502678) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396644407632368042000) (lf 138550142730286) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958125) (lf 1135033564967780448) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 3375461) (lf 122056126218266) (lf 3825410069)) (node (lf 65425170178103) (lf 112161863598126) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804250415303) (lf 8486511179185817124916) (lf 135804250415303) (lf 135804250415303)) (node (lf 132506789224625) (lf 1022413882503069718) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8338730055520019054755) (lf 15033171975) (lf 122056931524646) (lf 8338730055520019054755)) (node (lf 12349472928) (lf 119861129461846) (lf 12349472928) (lf 12349472928)) (node (lf 2072801) (lf 963872580610719802) (lf 2072801) (lf 2072801)) (node (lf 66528306077785) (lf 1022424879364341808) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1646725) (lf 3277079) (lf 87970325725196) (lf 1646725)) (node (lf 33538124849165) (lf 1116994971095728186) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 8265123224305089069100) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243941) (lf 1080989262411497556) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14027071633) (lf 3227973) (lf 90169885884436) (lf 14027071633)) (node (lf 16174686377) (lf 138553498591328) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353737) (lf 9372026949020989390894) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194661) (lf 1144052860461236344) (lf 7584194661) (lf 7584194661))) (node (node (lf 1269787) (lf 3506539) (lf 114359947362336) (lf 1269787)) (node (lf 11511025036863824265240) (lf 125356405981236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48934106603593) (lf 918836583665713206) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056437) (lf 1022435873004388378) (lf 2056437) (lf 2056437))) (node (node (lf 6641602578041397330052) (lf 94566925910060) (lf 122057602613296) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 131956428636256) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621479638) (lf 9371927876426256826426) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521802424) (lf 1022439173552586808) (lf 1121531563521802424) (lf 1121531563521802424)))))))
set_option maxRecDepth 524288 in
private def p39910 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1684079808c99e71e3c35193971f923b7c9c885a11d4a17b43e08729102a381c168880705f60bc46468cf304aa0efc97282131b694e4657f93769f931e3c2f486eb0dea1d7c7e4938fa72e415c40988110bfe16849bb505b82f2410607e808ca06b0ef465fc3bf197d3f26029805909951e3e53d93970f1e1e1c375877f0ec61d843fe938f0496040481a808d256e016433a8fc9164d40d6022804720b63f0431d90349f93416c7ed866320813d661098fc894f74e5c3c787870dd61dfc9c88a7b0d5a1d8c3b086530ffa19541258101008e0234013824b07160bec0ff4a7ba72e1bac53d8f5904961ae43b153978f0e1bac3bf86b70ec24e4e22b87fa9eb34e447ac93910dd61d9c58b8b19270b13dc046500781fe023253dd3910f0e1dfc3fe86b90d6e29ea7accb1716324dda6b6c1b307bd29ee803901d14f635b41d8832d19224e4c7ac4a7b8dd6205453d8a79270a4e5c0464d6d8f261bac3bf8d6d069e010c58c808d26ee4e5e3b380ff07bd4e560e283dea7271bdc17d83df03520a629c8c7930f0e1dfc9c786ad203a0e443ff900702ea0d3c7ac832d1ad94e3e3c3877f0ff605ec3fe538d90b226ac43d538b8bd23a6a9c4c3f70a594e1e491852ea70b29ec53c9376a7072274426485190a204c44c18872a5a301bc968893ca6ff4dfc427538192764dfe4cd891a85fb0bf4046537d8dee1bac95b808d00a60b3a44fc99b113d4dee07a808ca6f305ec046537786020bfc04653758e6a0b2a9b9c31f063a4c3a475c8eb11f225329b8c8110fa61cdc4175341901a0ef44ad5303a68220ba498c9a3126125de36e874b260625da9b7c17b04964db6080808ca6d723e4475536985ca0b2a9b3c8d312df26344b752df901a0ef496f53658c52257c488864304fe122a9b1c42f0ce54d8628685e70b75205e13e8750874f205440b8785074d4d7e0ca83aaa6bb1f04394881ea6b711cc37d53598e821bea9abc70d102d4d5627584caa6a71154046535189a619f43b0534f830a2234442c9a911094d36449934ba5a201ba9a4c89111b7266c46d493f927e237e4a888dea68f14342a753458cda1b029a1c70f0ec14d063c683a6a67f1c9440f533d8e6a1d9a99dc97d0db94ce6398882ca66f1f544165311902a1e6418e831f2622173a1d5c81504ca0f0c1d5533584ca1bea998c71d26614cce1309331818e0a62997c9b1128520964048824875b2054135819907594cb63998760a57f1ccc95f495b8f8a208a422c84512b54cae08e8150a6531c943e2881e8b5715f42a745a78b4e02242d54577902a0eb22b8c5770f1615c2410c72d10121f141e08820a64f20541d553258e661bea991c47508e200da990c42f0fae19ec26884c7058603d406b531f90121f0439488208cd318ac334531d8c661ce421787d70cf54c6e2359300a633090c11e8654a62f18cc31b821e909321244bb86dca62b1b741548979135a22d24a5c845129525164d68944a62711e4988c477006d4c3e237846d006d4c3640f884390862512985c71b05294c2697589b4a60f18d431b8036922b263448a53058a3a2612459c70325d21d34459930393622612980c71d257d4bfe28485baa5fb1c9497dc80910414be638a86faa5ef18c43d887130ca94bd638b8294a5e7099416552f18196132a977c6310e2e4afa45dc2d70ea1211e42388baa5db22dc975c9a312d94ba612982d705514b9e37786eb074d26be4d786dca5cb209c96cd2d905514b8e36e8949131a25f2970c0c705354b7e187839aa5bb095c187839e903f202440f52db928626c448848b9931a22e296cc8b9131a26da96bc21d0e76088296ac11502794b4e1c1806f11ba4b464c188508cd7015c33582b9043d0d56022823d03aa080a1a5c34b0f0a0d52967c057047e0ad410e52cd82ba042409781b9259721bc0c5c9ab111d06260c5800d03114b2607181b48237046c08c879aa58f0c5c1d3455b8f1a1e642b745538aa6156c3cd52c5808605cc04652af8cda113c95752c383aa0802960c23f047a0a5295fc81504c21bea95ec739257711ac37d52b980820a4425080c8a55f015c95752b780ae090404652b5846e0dfa959c00f000208cc0f452b1935622f2957c221006a10c2956c059089e0232955c3cd22d54aa631988110fa61e6a953c19d06a54a961e783d323e522764d5889ca54308f495052a3801e00040f4870703d94a8602b81d504414a7e15a929d80ae08fc111529b8022001c000806f082e212c482c9a912094a6640887cd252f1cfc1e3882ea52b098414d81a707594a4e40787130f62205a948c38f07220232947c45901194a364c989a311c94a2e04085a8a5131f442cf856e91c326c4470528790120c3c3e2839f24d22082942d26d0c15210e42189b28a37146c2e75283885200da853d219214e120490d5281902a09841d5527f8e360a62933c6290f4e1c1c933527d862e0d4a93dc71b24ed49e62be860aa4ef203c40b52758c62194a939c87d1336219a938c38b069d49be22987faa4db14744a941f9838207e4046526b902614542fb84730b9d49a64d988e3935a238a933c1e70c85499640a83a6a4c70dd43f352619012208c4d98843128a118c38492610eea16ea930c8090e5a094c410925f8dba26cc4d7c9ad12f11af61f684490f5a103a28ec9b1135d146e28d851d006d1aee35d808b0d79) (ReplayFast.packedGroup 6 0x170640585c08c8318a432046438c52190a9fdc63527f528ce02a8a32a7c320449f04afd90222bf24bdc63312f54fd627593f4a7e31c3c9f853338e3a4cca375c80f0dd54d5e4079356a673204499c533790224cda335c23f0cd54b5e02b92d6a63318c498c52d580864b52985c26126154cae02a932aa58f205496352c3847a4b0a957c243255d4ae607d92b8a52f204494b421d80ae087210fc057043d088602b8220844b015c112443180b210c2418c811106120be408882e90672044419482d902220b241ac8111069088e02b82228403011410043af902a0eba2e7c8130b9d077e31b81de87eb18d41fa467b8c6619ea0a6c0550299054602a8150829f01540a740d780a6035a064c041019104f6021813c829701540a546558c62195232cc6310cb119e631986788cef18cc33b46758c6619d2339c6330ce507fe02281fe840f01141034203808a080a102c04504091036023840c8817011c2054411808e1042207c047081d104e0238412875320541d446578c62195a32dc6310cb54fce02293f28f0f1c2c3c353c18e224f0298bc057262d1af602386bca84309f413c9088906f20dc00c40a981ae029c05486faa83f47843a491d6a83b16148a3541ba40247f43f091e8a8331bcc13582690f36505e28b8519006d50568ba922b0c1248b2a09c6f328254e660b0803f2731504e37880af260d50463948666a81f097407a80fb05924a8414b540d8f021e243fd540b80a6015c1644dfd901620346fe54098f5a1ab43fd54078e0e079c1405405980617a45fb54039016202476a53638fa21ccc31986a326c5500602c85708ca71eb49378652a7ff1f442b987830ffd2016396872919f5200e401877d10094ff628c93f6a7f7113422983f4a73f168c9cf53f982de05b43ff53f78b4215d29fac73308d613329f9c075004e080a9f8c73309d61d9a9f7c51d12bd4fb6315872b0f92084c33353eb85f60a729f4c15f25a54f9e3c185570ffd4f9697682a8a7c718a44af88c50c820cd433e836f0ff94f6e31993daa7c31f3457e53df919222c64c688b0a7bb46a4888832f240d4f6e35187cf12f54f6616882a8a7af1ccc2798766a7ab1a8c9e9c72f0ec54f4628685ed0b794866910863b24314f3e2f6881ea79b010c020801d003606c42e4819aa733149c9cc53cb8aaa1e6a9e4c3210f354f1e406825707760e6a9e2c043008a4ee29e1c043008a49f24b2c965131a23229e0c041008a0ba412e8296a77f258c4d188aea77b231419a53bb949a4ee61c5834aa76f1bbc3b3528da51a1dea9dac5f30c494ece31d9058a76308a47ea4cf399e601ba9d7c06f19e602ea978c045008e46c296dc3ff23612bf6398882e94f71ccc279876092fb1ccc3b1497b8e5e19d24a1c9431362254c3054979a5b6120a403c7d10b3a1fea3c7c73505e21d8a3c3c6310f5a1ab432946eb8f0e0104022878f14f61bdc375875f052e13ac3518629102620444038815152a1c145758b3715022c94509846304aa1ca436e897d131a2524279846315fa17a497f8ac292db26344b246eb8f0e0104023878f0d4619f453d88131022201c37a86eb102a1d9c25482d10c522bac59b8a81164a2a543e0872905f60bc43828463142628c412a83bf0dba25ec4bc89a3135a25b445a93ab055610549784863809626a443180cca75b224c0de53ab8e521992427c99b109e01ba44ac91f036e23dc44a53a989c64dfe9bf806ea70701bc9c181e8a74f05b404653a5856a087a9d1d05b20821ffa9d0c93710f326a443c539f8b4a0232820c177208126464d689910ef54e767b883611fb52146428806ea73706dc6dacdb510f94e669cb8131256324e4437c9ab10dd216642c92b105c14e5e21f859899e73a944264a83912206fa50ac10702891e1e3c786a30d7219f453d93970dd633cc3b38a150f0d28ce0b7814a8f0f1e1c3bf87ff0dd61bdc403881110262a0c5198f59270b13ac2f14faf836a062e0c588589eb3169453ac501011928ce314805300ae2bb459d8b27059213cc39487c1146629d457f82130bd23d643334a8387722a0c7d7808d02f20f727d7c3b901fe0f72662c3c1198932fe6c48cbf1b9d2a0e408881516762a0c1de8a74942b1e3c3758cf30ece1ae453d8639272e1bdc1c58391142a3ebc948802704060a527d7c6eb0ece1bdc07d8298942b18e41039385102a2a0c50a8a4f0762079c7d75391936a23464d188d0a71f1e9c4c9c9a313261dea49dc99b12754df644690579352218a7e4c1b7127636d64cd889099e71e3c9cb87870efe33cc3ff83911b693af63e087290aea3af42b94f59a612209a76fc7c10e5213342658ebd8bca105441393090cc936d635c87870efe1ffc3af86f50dd636d4179937d255a0aec2654db58d461e1c3bf87ff1b6a20541e69377253a2a0c5938a3314ea0efc7ac4db590222cec1c8937699e71e3c35c875f19e64e5c4088b3b1b6a3b9475e8813060202342d085fe9d7b20444098ed50dea1bac82b85e71d6a131c26685a101e64ab26dad3970f1e1ae44088cf316761d7c37a86eb0b4a02340798613099933ce3c7875f0d724e5c40986f50dd633cc2d2859d1b6a184c82b491992323a964d588589b6b179475285ed15be36d2752c5e515da36d604680f3099933ce3c7875f0d724e5c40986f50dd633cc75e8aed271e17942f58e9f099a)) (q (ReplayFast.packedGroup 6 0x264a4d8c3c5296a26c493b55118f76264aa87c7b324ed543612e8298aa17097437d550981c602eaa83c1e70669541628485bcaa071cfc1e48834aa030ffc32154ff83fa0d4aa7ec31728324b1a419c73d106553ee99186faa9f320c4419878d25cd53de3eb879aa9eb13a4235949d8e725272a79c71529e31ed493a54898f5a5222a77c6d70b7553b63e68830a9d7027401b54ab8e7e52aaa74c7cf0cf552063d6948099f31cb467c54e78f9e5372a64c3c3299153961e194e385ca0f6aa70c7d129b9537e3e694dd8f5e0e2c3ff54db82d2052aa6cc1fd0ca9535e98493eca9ab1f5c33a54d38f92084c9f69367a6ce0da2a68c62b0f92264aa67c317075153361359326a99719f433a45138a262102a64c265258d531e063871d04ba0b9414c54c591e221c409754c382a24cac08f83a8a98303ac9a6d34d036952fe04580870b6152f639e882e8b57141c2d552718f5e49c2a5dc6f90531398e28685091cc552e60b7814ea96f090411149b18dbe1b9c4d854b58efa1e14973882ea9671cfc13289b0a963020428154af862e0d3aa56c16b029552ae1e38834a95321bc42554a783fa529638b865aa947098493254a1862e1e6a9bfc92712a2264c29783250fcd13869bf84e0a93f252c4dc8822a9131f3ca44549d885e131aa4dc3f1081552663e987371059525e1e19442a92b1ea44c9549387161ff2a48c51d0b761b4c40f548f882a1532a46c67d0ff5522e33e84150ce5522634f947ea90f252c2de547f8ce619e436f873b263251fc10e54858e7619caa41c1d903fd52063e7869f0ff61ff42bd838f0a9a105433986790dbe4b5ca3fc1d50ca951f6382857d0f4a141ca3dc3ff0a5a120ca3cc915125151de3cf850d0b024eaaa3ac7370fa61134a39c45b0ce551c62d186a90ff551be121821ca8db149c88f546b928a16eaa34c1c90c49519e20088f700dd5196226844f0ff5518e05484caa8c325744ce46538d66194aa2fc991136551761b7834ca8b7252c47d54358e2650d29d5c3ff2755516605280d6a8af1eac9f1845b0ffd5156a2487faa8a715cca28c11d289f05b40a5544d89ea1892a25c1cd2521512612786bea88f1e7c34087e4a88b09842bb544384ca4992a20c1e725c150fe8c291810fc245c216fc84d11860b7aa1ec68126431c1499053aba75625caa1dc9b3128a25ca41cc83910c950e60a3943790f22102a1ac7b124e94cee3e880870b42200c99d87fea8671f34416543185de0bac046542f88c6262aa16c3c70e7e20caa15c63f285314b44958966a84f1f5494b54258e7a4cdaa08c58524b5503e23185baa7fb1cf42fa882ca7ef1f542fe92e8a7d708dc96953e7848a081a9f1c7ab0ff94f4612686bea75f0be417a808ca75714b44938946a74b04740a553658f4216243f153618ae215bc28c814aa6771eb435f532187fe18fa981c7cd25d1132637684c8a4a747743319252a5ff0fb421852e98e7a20b2972c5810fc525ce2318972a5c31e9c9f14ebd90123af276fc8091dbd4b7639c9320a55700e49d752958e0e4d92943c80925c9410640a92948153014c0544f5985ce503a50ac4ff1eb122ce16b88b28a37204c28d46538c62194a4d8c811260526b61de9286935718aca0849a982924ff24d1c78b27cd26860268a14933718ac9d549998e224faa4cbc057274926561259040931f20249e8498d8fa24fda4c5c80b26c1260e39392e893031c74970497f87764b724adc80912b525ce40592fe92d30f3c955463f8c5218fa097c03b025d1996315866483df00f40f741eb807a07aa0f6c03d03d907a601e81e8880700fc2014401807e1002202c03f080902e601c80b8816b00e405a40b7807202da05dc0390175051e0268146828b01340a24143809a050a099c03b0265033e02580ce819b012c06640d18096034210bc04f042d08660278218842b013c10a4135807604d2203c03f080d07c601e81f08437013c10d4131807604c220cc0510831106e028841a882f014420b441f80a2107a20ec0510839208e40488228ccf18ac3334925935a24924b0c9ad12c1225e4d8889690a726c4429495d936225a2496c9b1125923364d888cc907b260c41e490193062402454c983115122864c188a090bb260c42e48c193062302434c98310d124764c1891c9217260c485483b933620ea484c99b12e523fe4cd88fe914f266c453487d933621f2438c99b10e123e64cd890891ab23e446a48cb91f2232a1f5c95d07d524d64ae893492572574495491792ba245a4bac98d2675258e4c6898a92a3268c4d048c79346231a493c9a3124d240e4d1896291ef23dc481494191ee250248fc8f7123d243e47b890e929f25444ba48f592a223d2461c951118522ae4a888aa914725444514839935620e247ec9ab11f923be4d588ee910f26ac44345139352144a41bc9a9106d24864d4894e914b26a4452477b93321dea47dc9970ef522664ca877a912f263c3bd46dd93021b7242ac97f0db9144e490851287d723ec1f541d39132074a429c89703a501be42a806e909b214c037484b909a01ba420c84b00dd00664208018907b20f400c483f907e006241dc83b003120e641c8018a8470ffc38287a5091202c414d81e10c850e6e406839a873f20341cf439d901a0e72413c809104d16fe40585be8b87202c2e145bb901616ea2dec80b0b79) (q (ReplayFast.packedGroup 6 0x2af40a6808902d2430c0de85271122437c48483ed0d2e18e4207569f82da57840a6831b02421e6a567d0e5009e435402890e125fe437cb4f92a1255e434432c90e90c762acc567858116215a7e957969f02da200ab4fc14d255e00c4401969d84820882b4dc11502d20532b4cc66d0ce21feab4bc05121c2182430290e30962439a96ac16925a95a560ea81fe8cf308fc1268678aac71434ab1569384060d541248674ad230c741349264a8df19eca378672ad1f196c1249274ad1b1c54204865aad171c7414d54cd83325332b0ac79f2c2959963e69664a3db03fc08083daa34b42ac8d2827b23d95a2607c810109515a1e0789458ad0b1d743ab86faa6231e6498856838df209a4135851aad0318940e581cd2cfa1adcb3fc76907a6200ab3ed291011a1ae4401567b87fe58cab3cc2fb0ec559de3e292faaceb091c10356738fae53f2b38c72f0d461d82b37c869111559b6386950eacd726743f35669acd2200c2d185a50ed74ddc3b4c76b0dbe1da2b34c5010c3213fc9488802accf1eac9ab5665878a20bab31c3070f96225ab30c42f2a3a595c2bc867b1466090cb2fc03104395976b24874aacb705b40a754ed878a53b2988c5cf08f24c42b2cc5150add595e21787d70add4f3e3e193ce9507213c541546d8e2e0a6295ec6890fc5496e31992bca497492ca36925aacab4dac4dd92faaca7584c32048bd81ca0b7405a8ea511795946b0987e2aac30dd4ab0564fa5f61b541cd564d918e25444c983370a461f9ab25c7e52c9325444c456478fae19cab22c48309a61d82b21c69d0e5e1d82b20c731266d58fe4ba8898ac7b552c97d563b8bea5262b1cd49b08160fb42b7563792da2522b1ad631091158ce31f84832c63245c4b3526f88261154937562f864a225ab16c249040d58ae22a8412ac530c1c44b562787ee120ab12c7252c471c04b10c4d70e95587e12a839aac3b1c943dc86892c0e4beaa2ec9b7136a25b44a886410fca0784a2e561b8f1a0d32b05d60b136d4bd60fe92f4aad355a44da56198d121904b0bd6130fc95856344863eac2725844cf551f92da547ab08c31b02720d3ab07c13b275d583633f863eac17258c3a65609a60a207aa6cc71729b153f640a94fcac0f4c143a548d5a7da084c4b888d506d9581635c89f10119580e28180f509a1580608f81212bfd5676ace840aabff1fcc3f6879aaa9b00c401581492a9957f606e81b4abf70cbc0f455f982da1fdc3f8814d2bef048408f879aab8311ac3a095c0abeb105c435c90f10d557ce0b78561029957c62938107026557be36f86ed095157b635f94e90d892256075889509bd57ae18e82690aed57a6097837f2bcf237c43a55e5886a0f8c09895bf0801578e48d84deabc305b41208392a577103c20587152575191643c81428933191424c840cabbf038c01c804d020e2142aeec17701e24d4aaedc06d00d201947e48592abb30d0c09e55bb8ff256ec38586c0abaf18743b355d5921e220a267c52707c61002264c4c9099d574e39b8834aba3182492d55cf8802573647b8860ab9704042815253a4a64972ae4c49f0a05571e2508502ab8b050c0098214ab8756fc0984c7998f216242c28c6298f331bc2be8c78ab831c74a8555bf91ee21daadec67f080556ee3fc86c290c7025443155b9a3fe181c8fd55b78876213aadac6e50df20a52250c49109421beaad9c233007a01340ac934aab63093c22d87f90d8956be0b081070a82051a1c0c1d100c6019445588df114608641c0868103d956b62ac85a8aadb03bcab655ab8c9a103aad4c26f0401569e091879aab4b041c098558d820e5632ad1c1d90405568630e85a8ab3f192c101559d89d216a2acdc23d0439566632686c4ab2f01ac033806d03d2228c43a885f2b2b04bc00680b4ab271fe41c95591892e102aac7c109026156364d0958b90f656264378130ab0f003405b5585914621d2ac1c36103a20862ac0c3ed25fe1a7c2075579812255e2abfcea510c954fe097953f028955f604880ceaaf30334abc8864aaf7043c0c3814510fa2222abccea5016d215e4428856aaef1dc43bb9269a5f649a41cd5575848a080aa9ed3232a7955ce0ab9559021e219c43e8144a6a7011c9a955718886182407593a8aadf1934209556d813a0322ab5c5150ae555a64a887e4aacf1e943d3879f1a7d559628685071ce1558e3de85850bce1532ab0c79f0f721f944d2899d12da147431f86c725f5557e3f3955d912e2672aadc10f0285556604a80cca3eb110c21e91f4aaaf21f40a155558886411aaa9d0391fa2198c82655518bae17faaa7c84d129e1a6aaa6d4170ae5266e3e0931f2612266a97fc44925fd552e4a889b4aa9307440f45547851608029c5ceab27163a8a936c82524da183aaa2c26124f61e142bb554382d6053aaa0c12f2a7f21bc43d553d8e721beaa9dc72d104d54e63d9831724ee1b9c2bb5537860e5342a9ac235269554ce1d493270f1a1bbc41755318e0a5402a97c85d10e554b62318488aa534d2ca94552b8f72208aa59c3c9296554a649e859492331f0c41140b981ce139448c80b8aa4f04740a655258ee61b4c2dd5523860e0daaa90c57b2919545e3d49516a50f1cb49435517aa2e34f2a8fc1e10c81547639c87d7085e19caa8dc45b0d8954660f387a70c81545e3d28d68aa2b1f443fd5513860e) (ReplayFast.packedGroup 6 0x120405b5771812602dabaec15d2eb95dbe3ea85fd10615db621b8416a737055c9cd8144ad8b093c046558b82aa562cb62557981b655e2bb5c09101b60332bb4c6ad2ecf1c2c3b15765836a4d241c1576390de5d8644781b4aebf223c0df575d820e5c5abadc3e30a8e105abacc249255927e6939955893ef27e44fb808caeaf115c31185aeab6f0144adb57558036008c0464345868a0cf43cd55959d4a5652af3d5e702695d4e026934caea30fbc206574f932225ac334574d867a080a1a3c24f0d810cfe09e833f068e1e6aba5c7390ce9028e0ae958e8143028405186faae931574b9e574788ae05bc2ae85a8ae8b193420655ab88aa56aab4ac23d2d295d0e44881b490a300ec4285741807605842218850ae7f0f8c3318418ae7b05bca93573b808203dc0465739895e12ec37d57378e825bc2a81c5fd2a050fc61f88410ae6b1c2c53d5733a526178ab98c2b3057e1beab97c5410289124607d849101460322b96c109065e04baaccc4552b315cae0b7855d02995ca6426972791be0dfab92c8ab04315c8e01a8202ae43055c087939b02854ac609892b10b255c7e2b2812102995c7608e8a32a5170214945571b845207440f65719849e091c32a558d82aa5632002c90b2696001420b5717836e4b2c098528f82024a3aac8c4512b215c5604a80ceae2715047b649618c8225844b55711a09a1814829570f814a4c1aab9c0dd2ae55c367bf86091ef95c1e3799706ae1718247fe4f459e8a3eac7f883311e955c2606e8f36ae0f0a6cb738298ae0b1d247cc57039e8605847cd57018e365bfe3c092769cfb1a1473e56fd8902039c05d56fb865a057c09756f982aa5b1608381429cab18ccb7c96c507fe3954727c67f1c9d5be634486811c9a0ffc74356e38c6218cc818cd671ad61a146b4502fa05e40c421e9046a7635b8c9d88fbcadef0cc4aa456f582ca05747a952c1a5820882b79c0ef2de3027406b56ef808a010414d56eda6961f8446e8384add7038cb74c09301695b9e31886372ae95b960ba85b09aef35dc6b94f45adca3d341958f44adcb0cb41978facadc708d41178fa6a05f1114220902ea70707449c156ddadba212ab70c0e301d63c6ab6fc84f1096216cacac86f2b295b764378134adb7129420856d98dd21bc426356d786865aeab6ad0470c124132b69c04f00963cbab68d6490e995b3eb678fe704563f52b67c239045e3f0ab4fc44d2d3d5b36b668f9b1f3a180c7cc56cdad9a410c3029044ad9b1824303904aad973d4c3048f50ad9305ec22685b0ad8f04249cc561d8dfe5872b62c6310c663a3c744ce810cfe3a22b61c1452742164a6bbc67f1aed5b060718093016a5afe0c581b6ad7b191444656bb8c6218dc6f656b9ad6e3b5c3448edcad6f1a043428ed8ad6b23844624ff79ff63fdc2408f129f2b18ec7ca56b382ae0512b58c051009a3d92730c6310c6639843408e5ead5f1e243ca8575096215cab56d05920a21f8480256ab8db61702a15c70507fe50aab54d0330a4e4142b53cf950a4e3e6ab52c5e70a1a16f2b51c6310c6a103ab50c94f10995a7e31986350ab210c2b4bd051209218247d15693892e5726228840c85ef0bdc1278762a9b30d847ad539388a203ec24d8502a68b18c4319807700ea1afa968c0fb2b914ade1aa82c69ed71e243c08459272537b6123820296231e9c31d833495e740ec82585411ed52b3e1748762958b18c43198abd8112021c35f418f8326063c01b4a4b8e4a1ee497d4a458f6a53624dfc5ed0bd237b249fcdeb0bd637d202ec04d00ba4312338d2d10b2519461c1893f0b2919261aa96950acf1c5c93a434982de158402fc44d0b59017602f805121c2159c2b090e50ce20d24861805d21be1af41f689090f6a192432890e880bb0d24861867100a243842b3856121ca15a4873853700be013c86a8527137e291451e8a4b00ba18e41aa90d10c760cbc87490d90fea5782525c0550c0a180c86790e302d603fc04692b7047a436419790d0948b149c3d98ac4869319c402890e10ace1584872805f009e435496a8349068e1ebc3da90d121b2242486f8a4521d2090c9a24a458fc218ec588490987da103a338c05121c2159c2b090e50ad2439c29b805f009e4354213844f0896112495090e921c6437c86886030c76017429390c325aa06ac3da862515e50176005805d00c2164c202866f920224f22b3c5670112053a2b3c56721ca0144870804f21aa4abc874815100be014487080330062045421890c30cde19443da840f21be149c55e8ab30fc218ec86c834521a1194602f804f21aa578486c87e1157a292c293832f21be4344328840e8cdf0144870804f21aa19bc3be87af0d7a1eb4b4990df21a2149c31d8ab28acf0144870804f21aa4abc874805f02de11340a685ad022a1ebc35e87f70f5a430c86f90d906aa4344197863b1489017e02790d500a2438479f8f3d00be05bc2b0844d029a00ccafb86710861017e79e8f3f00a2438402f90cf02d6159c02f9543219d159e0a5811f0acd15b623984cc8acf159c2b6879a80bf013c86a805121c23cfc79e805f0ace15b43cd95f703ba2424110808702952426028842f21c106f60de888f10de04ba02fd0e5009e435402890e1159e197433686712d3243a479e8f3f2bee5a5c02790d500a2438402d805d00c2017cb4f90d90fc2)))) (q (q (ReplayFast.packedGroup 6 0x61de017851eb0eb202c2848990b0e75a0c98883aeb0e3196cb4781fea8d74f3c28685ed28d626caa8fc6890f3e1bfcc2a8a4b05a226dca8f8294b0df0becc36c7110ecd61ae12b830f30d3084c469c369055222e44695867a35a09fc858561b8efa586ac32c96d12c6190413c874cb0c719f43a64d9f8f721f146cf53138f320c6c98985ceb0c3055c1b5585f862e51121f4c30f04ae26cc1f488e3073d617638882610529616e3449569aad2292a9f2c21327ca60fac2cc70d15fa615e3be9276b0ab1c9437f8a4b0d12582ac29c70d0e3631b29b3c21326ce614634093ecb09f097438886fab09b1e9c344974ea57f1c4423992beaaeb1c74b45957505311de6404872d04ae0efc4ba88e712920e7c3bc85c0ac97592c3a6584b8e0e1e9c344974f2c265462c24c6893089611e69a84631a49258637f867f12c260fac22c3c12e9e610eaa58a4a94eb13fc53a58418f92084c9b3983f8cfe4fb2b0fc3090762587a1f4c9b7136a25d4468899301360da408985b907d2084441e888b030d39f63448e7cae9f0dd43df87e4ac0b18acba7465182ce1942ae3c0fb2b8d54f635b9604a5bb18cca9e4ebd8c563af276fc62b1dbd497e31992dc8deb202492f40ad8dea02b2337c43f0cdd5e1e0b09786867f05cc19f400580a20012b8bc15d2e2d5676225959cabd3057caf455f98c6657e2ab8c1652ae1506640a9418acab1f14b2a55cd887a5732c0cc1673031600e2239802a737043c9cd49bf82ae06da49fc9bf127d553603d954cabbf055caef55fd82c657f246ac7c911a955de3679576a7571e949d5533b81124cea459c72711654b3601d92ccb06b0c3cc1a58338e6e60cab3bc7252ced606e0ad981ab01b0934c0657f982be5fe2bf9c4512fe5401e02a9006afa7092cbe9572d82be5cb2c1ec0e12ab160ee07080ccae7f1104b9f572f82b65cbab7bc2292ded60e60ab96c085ef1c4417b582182ba04c2aeec24f2bb9133e21c84ceabe3056caf855fb846657eaaddc45b2b75560622a9580a8e31f3ca3854478f76511a0e9c62f03a5214e317885287d718b41f5580582de6082babc2493009126622c8498ab3f0924acf446f82f25d5a060c46f01815d36123974cae8f1864ba3559984925662ac9c24f2b255d1622a9744af03090cbc055038faa540aaa4c2292a91585637f9614ae0f1b84b8355d982e65762b21c70b2c8555f606d957caa8f0914aa349ab8f8226aa4d4c7d1135126860aa89a0932f08fc4cb497f901a25fab9bc0ef2e6d0176025805c92131124484583788a65a8aae9c7d32ba5529e3da94a68dd71b8c37552c3808a4b0ab2ac3bd2caa4b7ac1ac255077a0e6ac19c7d328dd497e315925f263d02b6ad380ad03355fa618d97e8ad1b4c3c9b9818d0aed4ac60b092b0aa1b0ba4a8642638f6a07f44c0968d04c6097c01b831b02720d4ac18c7b126ad60ae73c98311cea1ec4c1558318e0a38642f08e7891d723ac1ce582f8b7e60b64218826b0574d5c73b87010bc23862c14c45b0b614de61259378b04f103401780c8b04b09140ff582388b21d7c12686c4b043158c0a6581f9322233c1b457b388165ecc207581d888603b442055cd81ce120420395cd0175606e2a0810f028d60663f08382b02f022c044821d00620532c0ac04d02b6213ac09c1ff29e20802c08c1d103d5603e3d68654b01b1d6c1468302b01701b403280bb2b9a100ac04c6e50999601e3a084caaadf1154ab758058c9a080ac01c23b3003059c42757ff807e23fc427800b08015ff60799458aff7062c96457f9865e04d2bfbcea52f695fd636f86ef05295fce02380fb09360234014840c9183230444957f18fa215e2bdfc0fb2f7d4a3e126928eafdf02b405586fa895712ac37d57ed820209343af8302afd703fc28157e9863200dabf3c0350401566e0ea959aafcb0fb4ac857e38e6611ac38786faafc3065c01b500782d6401a337c66f0801528640a94a0afbf0c6418d9322afbb06440c69306afb71c3c23593f52fb35cc4bebc0f301515f563c1878b0ffd268e2b887d1134615babe9c24705255e26aac810f2f110b3682b8879019a00340a142c5859a1bbc16257d18e4e0aaabe7c31724e15f363518802ac1b1bfcb06537585e24dd2be5c77d0f1a0d3a060c0c104c602babe4c25713595f1e3978672ab17041cac5575b887a5d6aad2c1552b495f162b4814caf874d2c49e8596af83102cbbb83ef098d5efe24d80c8af7b219caac57bb8936102abdcd74b0861569e09295a6af6b0244bda57b78fa216c2bdac0db016d5ece38a865485130a2437d4017802e07aabd8c3e32ed95ebe01f843d2695218e0db886311195afeb5f80b6af5b113404657ab807203ac0ab9752af531fc43fb811aaf4f014454157a590c2247c26f57a3921e01babd0c47b016d5e7e0499772af3b216c05b979b88f6102abccc09301ce33ccbb9579788b21c5c3ac86c4af2b120444a579390ea237c1c257918c3e05e42d8429d88b65cea149c2930dce0a72bc7c905082d5e360a3978babaa106abc4d27302855cee0bc973aaf0f1654ac48938af0b5654447466f8cde164aac9c17b2b255e0e11092d70ce55e063368220aeff0f8c20b577d88aa103abbdc44f0861159e0ff856704055de60bd87f908b616b2b5ed6bd03695d8ebb1812eaeef0fb4224840aaeeb114c2d4577381ce) (q (ReplayFast.packedGroup 6 0x20f47d081bb912606e60dc8063037566c631599b0a68713ac9a159b3abee0542cd8c685322d66beb14966ab30b1c2ccc259a78f42669acd6c5150bee669493559aba5420b1a97ac25d25e95aaeb55839eb3534d04a7789b50d9e264ab28c6892ca25852cd3c5070b02408c4c9543d8f4250f2cd2c7d7085e595ccd1d71d0af166861218222b33f084cc7153cf8f724cfa421c843279d667639293ceb3371c1c42a599985e24fc2ccbc2fb27e153be405881f136a53bc4d959178f42141cc8b59958c661aec82c5993a77e501ac80c507320163be4a889270f4214d4c7787e2b1ff225c491899d31fd66462258502a7df4fbc32156b5861209540f3839d2d6a0cea99ec2f1267949a61df872d04ae49a29c3c7a10a0e160444b9386b31f0b5cc2a598d9d7660c475b437d87620df2cc5c52117f566264c989470b75148634486290f7220243d089b7136a25b44a885211325232e38295012642078433e97f50ec51a46404862b0e5258fa1bec30904aa1ee440486290e0e079c44c877b12da22c4465936b2a32501c141833507361a4434780e506fa0efc16f598791c2257acc2c69d0ec50b1617882c4b30708ec9a65981834249aacbfc6ef053165f63859274b2f717942e7447988120fd20c9c19308f2173acbcc711053165de3409518b2eb1ca4334548b8bda2f82972c7bd0b02141c49889510a9a522c972587f8dfe25d2c3ec1ff30fa61facb9c23f060565c63c0863125860d32cb7c195288965b612e935ab2d70d541645969a45a48c43f09206b2cf11443b259658e0a654acb1c7b10ca965863ea879ab2bf1144263595d8a2a17e42e7595b808a010c1a959598bf620c2cabd64d11c965560bf926ab2a70dbc1ff87a11206249ca80932103c21f841a581290a69654621787d70e7251baca7c42f28dd6536a1d8822b2971e3441a53158c561cac1099314a61b4c344b959498cfa1a749908e00a8ef17b4a3b56358e0a0ffc386880f0e6a0ba4a85825d08be56d414c81e1016258d4a8059458e0a0ffc23187310e1a4ce42f28973129225b448a99452641651eb15841308a21d82ca2c67d2c89650e4a58972b283084c33454ef93262514a775939901264e2c7bc80d11c663dac9fd05701a164f639692fab27730a467681e70e0e190a701d9371c05593e472964eb27355dc3bd899326d6593e4da964eb26f4c7cc5e89b2aaef1b64abb59358e6a4cd2c99d22d244e149c888584f8e6a613ac98c4530b6164be2278570afb75f6c9f8592d832a533ac95c7d50bf220c2c94c5fb25d1649e2c08c76a66f17e499b58f7b1ee2642c92c69d0ec9648e275846b0951648612e9330b23f114420958db820e0554c6d591da86e0512c8dc42d28dd58a63df9628b2331cdc33959178f7a5574972550b8e365c04a85591588a6104ac64d8c90289644e1688752b22316243d098c70d1264244b68773134a1f8ac59c5093165643e217867ab21b011c022865ab21706cc0d859098f420ffca1498c6b11b19f4a8e53898cfa62323f5c7a1124e25443f587e70cfa1dcc9c49274b20f0a4c0d7834aa75714249d558b98a0e62e2c82c1730279640e48a8482aa2318aca8859018b0263fe97298fdb1de14b2c7dc6f10f3563e622397c2a6270c6498958c38a0e630ac7bc6d90eee0e6aab5c7d12ad563d631d8402b1e70c5c2bb58f1888a213a38fc6470e3d63be33e83f724e963b63e78672b1a30ffcc6858cfb19e14ca290c7e30a425852c75c05700b219eab26c7bf2c9963a6a278572ac9b0c1cb2658e78426260ac72c1d5043d638e39186850f76199ac70c7d52cb1637e01f8039091563769be81b6ad7f024c07196beb1b755040a158d9821204ba0dec10902ba06f2c6bd2cb036d635601d803f0a65634e34287bb0fc9630e31598c2b1a314cca9698cf8252633605881b08e8b0ffc3d2862908c61c044b6891512ea4c843a28482b19704e41a558c9907a21fab18d6312a5961e6314987891f714b449588faa5cb1e8497258878f42621ac5ec7a131794d6e3a0935ab18f0ffcb0a52e58f7a4b92c62c089010e1b12475c8eb313162cec599898b1871f1c4c952ed85524bb433358c1827e15e2c5fc8b912c60aa43a68209299562f631587bb30e962ee39b87d30ce962e62c0852eb16f09444ba58b5822e04f2c59c80d128e25344c9936b0db20e7ab26c7a12c9962c6229840aa5c7118c9715877b0ee066ac57c04500820a4ac56d4a7148a62ae22a840ab1531c0437f8e48b14f00cc0cd58a5ab4e066aa7fc7b529fd544e3df9512b1471f5c4bd58a181f20322971d2e33131627e0d1829ab0f725bcc285683842661ea988d683262215da77dcefb1dd61a0477a4ef78d123bdac4ec78b0b9d129e60a8b9f04262db224ac495094e1beac4ac7a507fe6254c4cc5093131626e183945aa84725b448a9422ac331bfcb0c589988c61702c4bc89712bd6256b1b864287df0fbc208440f88a6103ac49c7270e99624634f988f8f9e19d2c46d62724e9622e1f7840ab1131eb434f94890caa196422483ed0e2a102ac43c7bd0b021f9ac42c175027910b602c842d006d51ce2d6805f28e5620e4ae8984a8c71bbc37986f928c56206bbb9275089e5a3a2adc55b146615e2c3fc6c30ca95a3eb4786c324e961f6c38808b08aa07fc32a587b8f761c8c342866728c21f92c3cd875133d) (ReplayFast.packedGroup 6 0x1484187929300320ee471f8bfe927f0dd4aaf45218a4266fc3df8019077238246fa8e07127e65342f08dd48a4366fc7018bab180614844efcebf203e4a4c76d49dd83fa641a290d9bf1c062eac601830f101a1efc00c83b90f422fb4284993713be27745ff8bfd0e4a292c29087d7136e26d45fd896312a2264c3d887130db21b24316862f0bc226b41be8181030619f441b95690fc61d2c3a6837906ee6072701d9bf0f7e00641dc87a11c0620341878c030e1a4d5c949950f0efa178471e8ebf1db6359472085090c520dd4b1483ff0e0a607c4af863f041250f433e897b1dc138f6cdf8e0318061784386950f25260c3c3a187bf00320ee43d083cb0f1e19f471e8509177e2fec5be9635337938f600c83b9331a38b46a783ff2ac1380ecdf8019077238247038df510121c349ab85092526543c3be85e11c0234746ea8629060e65247014e278f420ffcb284d5f936a413c4c94ae38efa64a223bc3b11911008628a8a45315a529c22a8021005200d423b8ae30a3533c6318871726b533be344986499cf231c19a442d885a19ea00cc0191729338e3d098b899971cfc9b44cad80e604f21d3d3f109d65ff4265401980320e9c4d88c02874f0e9c6024c2981020c0a571d777334658e2513c9450a12170436b9874874f3ae42848ae30032300cb4887bf0f421f6c1d385e11d46339c940932707520944377826b060a1e3418f8cad0782289c6658cf11852118c384872528d61a44671991b19dd32b600c96910f421efc673932704a21bbc13583a9060a1e3418f8cad06ea1e1437392810a1220243ed99371abe61c4bbb946f1dba38f4c3e87250e02118cb8c8ff32c7d357e00c87bf19ce4a047134cad8a1216cc40487bf0f4229046b08d29195a1c0423183c10d22669cc8d8d5e99cf05fc6734ea398062b8c75c85e10fb600641d3850910121efc3d083ab292e05fc1828799177e2ffc23198990e4a51ac4a3930d17c254442f299a517f90e9eb48870d05ee4d5c94983a70f0a081413283a90342069c0d28ea322ee42c488a9223235a057407181bf30ce0cc4bc24eb9980617645f64ae38032300cb4887bf0f421eccc9694c9062e4b1c2f094cf26ae656c973826b02fe06340d294af24fa0dbcacd8ae319cf2d9452e89b3128a4bd2571cea30f7e2b8c6738ebb006e55a4b41867d1d7210ac33b547f85f64cca9b3c389070e4ddc04684fd0ecd4bd6c4c8bbea47310a41fa4ea387822d92713cbff17f62d34c258b7c9a8b16c42ba4a5d878264f200ccb9518064a4c00c496b8b021e84c7f465d85ca4bd21bed2752eee51fa00ccbab061e1efc00c837d0f421f6c32e93670b4e297476d8ed91d464dc42c086bb1dae5adcc5e923912d6267c6a298e294bb4d9c32e850917560c3c3df801906fa203460187a10c5261d444b896b133e257c80f93710bc21f6c35d85a70f7e1e8452e8689318e389c71e858131c6351491c501f8a120c3c3d0880d0f7e18a444b895f203d4d9e5fd865d0a122eac18787a1101a1efc314889712be00641be8c032ede407e77198c70bc239026a2c35b0fd12576caa897e8cbb2eac18787bf00320df44068c030f421974cdf8ebf1d6e4dc43148eb90bc238b4c63895f12ba225cc2899c3284e339a32ec5d91d75006600c8b94883f013c1b6401997560ef46a28a4b13661c94cdf8bed11c625141de830f0a120064b5541bb8302060c0dd40198f721e845f689df13ba1424c9b987529de06040c18bfd0c5a18bc2f6801917c2243c316865d085e107c80f4e3fb316292a6a2c37d17fd33b628a94f699130dd41de830f0f722034b2795772c99321ebd1976c94bb3b6471f943d1db929662908a4a86fb300cc2c8c050fb6300c17b870d2a1e1d0c5d587a1337e321c52e8a591a1231246d5850906fa4a4c6d94c8798064a4c5d583bd061e66fc3dc87db18060bdc6a2870d2a1e1e846448ced190e1e3c33e8bed0a1266f45fd4ced9abe353c6ae8d2918721424383846304aa1a42644cbab077a66fc3dc87db18060bdc6a28c893332321a644c30f0e1a543c6af8d4f1aba62f49f8896b05e2614465642f78e1a543c17d83db07ae05dc1c982472fea0bda643c375061e322476b8c8719da587c10988e511a20da2644c375061e20343148c892c3e0ec4cab4c8999124d9c6144d8d84aa0ec4b2a4d45a6e23014601870d2a1e1d0c5d5880d0f421ee46a28a5d14b2342418499bf1b5614242f092931b1a36cc314837d112e31244af902385f6232a6a2cc03252666eccdf99c318062eac1de830f0f721cbc386950f101a1e848118bed132623946a2961f324e13c427b84eb338a49ec17d98af07b60f5c3be817705ee63ac04659c5990e31dca3b8c5ab24f670c601870d30de1d8433e99269a8b35146ae99a728ee0bc49f88d28b38714242838e98b24f2eac1de902306ea0c3c3dc992717d9408e3ed85a70c52408c2c08ea2b24f20343d098751326267c47287e92c3e649acd3c7db0b4e1ee46a28d4f195a669c2f6872d338326d441359bf8bb2300acddd9ad0fae2eac1de830f0f721cbc601870d2a1e20343d0951d085e1a74cdd59bd901a18a444b877b12be4dac990961f18b566ee33d820917da2df45fd83750c521424c0f59b982de60a2cdbc77d26ad65266c2830706ea1efc3d09629303e257c104994912f506ee41e81bab36b))) (q (ReplayFast.packedGroup 6 0x17a49a089b311c625144da895111a20ef43df830f329a50bca07982f0ede1dd4288850f03061de43828aa330a60fa45eb4aaf901a1cb412b897487d323d42f49341136a254446883bd0f7e0c3c40693572a1e1df45bb83752e9e31a41b494470cfa0bec02782092f461d8c4bd8721156a0fa466d4aa391ea17a41de87bf329a2a945eb870d2a1e2dda3bccaaf156639fc386950f1a720dd4ba782110cfa5e8c66c45b58b6a62e42f085df1c3116d647a880f077a1efc2318aa30c521e7cc5c8c8906460dd455298530bbe612c63382fb0b6a1cd499e825d0ef2542a644c5df309659b469b4aa58f3e0c3c1ba81e72c3e0ec467388e4954762e42ef8e7491eb1764c5b8c89077a292c4da8951124e1efc55187b10e26178442f8e170f42162475187e31c4a19f4342951d1c61217e38987b1077a292c4d988e3136a254446888c7136e258c48a87250f7e0c3c406870109ae1d2c3a8867d32c649d40f083f70906122c36d86d701ca0e7c96f827d2dd2216c42f887111ea0edc1ba87a30672544c3f3836b0a460554ac74aa3877a0c3c6a98d5514b22a8c552982a9aa71c046a94d558bc238ba6a9ca4b137221144db89630e4a135cb0e874b1cd619f434285891d8262043054c898bb232243d8935717e53226c5b85d9077a1efc187880d319218a43cf8d531cde16246448d5506ea1f9c4cf899d13221474466850725f64c7c1b4872104122fcc9ab85e10efa3894c878e309cdf17645e74c898f3e62dc2ec87bf0b1214d45f9870d2a1e39ba29ac3ff0e0a1e7c3df837519121f9c4d2899f12da2494a8083310a6939be23d9023186e257cb1a851d14ba32aa6a9c5d91aa6355423b85e11c2d355669385e11c65349e38685e12a1e349a6a9c26f3192176494a872d1aa639bc66a870d2f46543cb168d3503ce0ec48d44d53b1924a54394872d0e421b4c23d87070f3e62dc2ec88190f7e1f6c187880d072a162423b83ff11f6141c2828d550e1a354a6aac80f0f7e2b9c5728d5531c6304474e87b3122626d431987d709064d043cd84d30bca5f7ca4e4d53b28e543c9248cab1aa65e8c35295932f224d9a94ac70704aa1e7cc5b85d9077a1efc97d8d8d2caa26dc4da851d12da638c386950f1a6a0ffc990873326a24a52c71c9510f3e39bc6aa98e18b12654c3f358c98bb22fbac5bc5d9316e62e62ef8eb8b16f177c73453898e02118c26b93890e9562b62c8934cb13b1e8cba758818bd6547474d42118f7e0da41b587e70422056cc64587186f20ddc9a6582b877a292c4db896d136a1efc187880d0c521e7cc2a985b2c3a58544c980ed06f20ddc26d83e528cd547e187880d0bd21424cd4447d877a292c4d988e3136e1c9440680191cea60ac23e879f19df33bcc1a447d949626dc4b687251cea3864c158c670c525874b0a871b08fa62dca8f52bd8f3e4af26afceb90b121e843df87db061e203429b85eb0a0e169c6af934098d30dd41de87bf061e26d44d988d112a2238c1b487e72e9e587c104867d18d150eea1d8826b05f0e7c36a86db305d5a0e279873303921894b4182f105fe0c04c38987d02fe62040d889f50b364b12b41c4f32d0656ee279862507be4f5c3b486e52b75620627981c90c4a1cccc409871036205d402f85ad098e116c3728a7ab1035a0c1ef587d861e0e7c4bf8255185556eea4e824f2b7561c6ab698a108ea1332555c79f0e0a1902554c71b2a1d1de614a84af32d516d65558aa930560ef4187880d19ae1cb412b877907d258fc2da8826b097006473b5023a52630dc6938d511aaa1c6c81141eb83a207aa63cc5850c1531ae34e973491471be416442178bd2503a0f5c8ab1146085ca2381ea98d31f6c6348c79288e628c635581d89ae5872be4c42f0af14d0e3999342af471c343c756b784aa5adabc2c25d05915c6625f86faad6f1c94b2a56ab8fae1cec33a56838ed25de4312564f83920f6ab26c5071d51591e76d8bf6ac2f0a1414686faaaef09f4858556187960f5aa91c1c907bd54461248a74a9ef0f7c96783d8a8db0beca3654f58e5e19daa36c71127ad4da635287d70e5e109c339536787be0f6497ac2f1079523ee31483ff11f5482e39697c8a03f17cca7a4ff38c5e0c4444b4ee184c251b276ed9ad1dcd3b6e2e98eb980322e52751c7a132013a661ba95229c831a1410988b29c7f1f542fc8515266e5904a4c86ed31026574cd198e099db18cc6764e3d8e76591a5f0c7d706f91486187839e8033006429083c5180a148400c83c307723ae471e8e3f16ca1cb45ff8a4b136e26cc4b78945333e2efc231989928d62f845fe8e0382fe1ce47014e3f8bc2300a71eceb91806148400c83c30e1a4d5ca8787b10bc22df45fd850910121efc3d086292a2658a44a389b512be4bd40bf9545177e0ffc52e993a9c0757ac7014e2d8e665f6a701c7d7329d32b60128cac9bab17ec239989d3251353e388876293bf1cbccc245218f4266fc2908bab101a0c3c60192930bc2277c6a78bff27ee2fec3148689322e2f826a7d29326ae1df45fd9945177d277e2f092930f7e3adc4ef8e2d1d76389c2c093f71d31277e9498eb70f7e00643d087310e1a543c2f08d4f1c5a651c1ba83ff244e482c1d883cd18fe1d8c465867d2c2d07e638882fb0ec661bc22c80c709fa4d9c4cc81f907bd1486cdf85211c06300c4ef8c031c06) (q (ReplayFast.packedGroup 6 0x6ec232879f0f423a0c23287a30f421e740f583e503761efc38b990d150a217c4db896f12c6350466f8a450a1e1cb433e8e2127da3a2c34e96231d2111960f585d70f7e06ec1f281eb0ef2217c4db89b512a226e4422830f077a234445f8511042219744b785b304de203452e926924160edc0bf88ed150e18a4c28899308ca162452c85070fc61f9c33e836f32ca394472b8e2905f6628cacd990688cb044c4428e210c5e11940c34a87962a3a0c2c48a8f0bd649ac7544a5d99ee337c667870511e908463df81bb07ca217c4da895111a20ef418783752e9e0da43f3867d041216242c2821104263a2c7418e6731466134748421186ea33dc672984d288e084242fc3bd25f64d0452e88050bd666b467245118ef207ac1f281bb0f7e26d44a8885f0cba2914a53867d008e1f8c2c48ac70a21217e4da895107ca06ec3df83750fce16242c28cdf150e399a3bcc1eb1026097467881eb07ca06ec1de8ab50ef20dd41f281bb077a1efc18789b511a225441b4974f0fce082433e85890b0a3a0ca238e672d563a2a3bcc25d03d6204c67881eb07ca06ec1de865d0ef2217c55ad341263e17ac60a99ad17d1217e31494c703d60f940dd83bd0f7e0c3c40689b7136a25b44a88993156a1c14c0e88f505ca09744098e910e220a540f08aab0d02217c7454ab59c42162428387e31c521a04557d9ad1ca11de60dd8c0c8cbb06ec5c341eb87ca06ec0f5879d0ede1e7c3d087a31ce217a49a089b3128a503c7418717321a3504710850f958e098a0f5c3e503760ef43df830f158207ac55789b511a2254455a8ce90a1e35641ba974f06d21f9c33e82130b0a31ac765450f948a19f43f185891ce107ae1f2860103762b0c560865d04de0f9430081bb136a26cc46388d112a2238ca028bf707ca06ec1de87bf061e20343bc982f33522e1c0c181810a1e14340f5421199fa628c67d41eb8f7e22fc1ba974f06d60da43f3815b028a08bc440887b10de04c419c803d042207aa560cac107ca06ec1de87bf061e203455a8ec71c6e18a43828aeb155e33a44db89b512de23444a8899330a23b2c63487bf06ea5d3c1b587e70cfa14e4635d51d1d3d2bae0dd8ac11c6e0f943008ac30e0a18a41f281bb077a1efc187880d136a23444a8899315d631a66ac88f51ce12bae3df83752e9e0dac1b487e7288e19f429c82091d965aac74f4ac3a80a4d02560c3e503761efca638aaf136a26cc468895111c631a4575830f0f7e0ef445f94c707ca06ec40685e90ef260bccd48ac715822b0c66f81830302143c286826304220dd46a04c698f7e06ec1f294c7155e26d44a889b712de031c1de830f101a2ad47638ce91ce218a4c28858914b2264c76587e31d9e559433e89991d3e566cc514aeb95d62bb473882630b12498c6ac4ab587ca2ace0dd877917b52abe9a08a5d0bd233a2551c72f32492a3e3df87e30fce2a363f0860d0c1603ac2229870950f65549054a858e2e204c318996c93bb2114269860a918323040da48f592a2638236cc73329f5107e409935a87cb0f9400c81bb1cf10f961f284da87d3056cb6143e587ca0fa439283bd149626cc18787bf0f4261d436c89ad0302060c0e489b511a222fc0dd89ef083d22fe027804d06d90f960dd964707c918be3148705155d0fa61f484db83762f6a20fc62d0c5e66d21f4c1bb18360ef418783e9326e3ae426d81bb083e1c2c45f82fb27ad22fe6358c96883f3ae41f483bd061e64dc26d81bb083e2f2427d96431829107e12a826f1d720fa41de830f0f7e1e84284880d08f6118cca698b30e1217942f681830302072445f92fb2c7e26d4316862f1f42249c46881b931aa223443c88372d66107a45fc1c903760ef440c87bf0fb60c3c40683950d9e264c472968326cd136e0dd84db117e39e40dd8e9128da31c245fc3e903760ef43df830f0f423ae42da81c90a12203423198b302fe303431483ff0e0a225c4888923319e122242fc63326b519be279862489b706ec26d866f1cf21774710466f89b606ec75c85b58bba2f2226dc3e903762f6c384846303760ef43df830f101a1e842849939181a18a41ff889712be2444321827f09110fa60dd96471cf20f962e98e7083770fa447a81bb0ef20f9442f847d8bc22ee21f2c8f503761de42f483bd07d2292c4d988e30f7e0c3c1f2847d17a6587426d982f0f3e0ef4b0e985501da292c4db896d2c2a1bfc31489b50f7e0c3c406985b13260de41bb97ff117e16e455782dc88fb277455143e58bd2292c4dc8845136e258c48a87250e02135cb0e874b0ea2637c305860f15661a5434980e9315906ee94983bd07d2292c4da8951136e25b447a87bf061e203423e81bb0b6a18a43cf985b2c2a4af44c9837907ca143433749dd8f3e0ef452589b311c626dc392870319dd16d673a85db1c3506ee1de83e9149626cc47188f50f7e0c3c3d08eb914b261d42ed81c9151e2a3436c862d0c5e3e840dd839e88fb0fa423d85df08f90fa694983e88a2329140fe94a70cfa11543f2836f0696583c4ee43e991ea1efc187880d0b6a17a49a089b507d21de455186290f3e264c288850f0a1a2a142f08e1c950b23d43bc85e9268226cc47189b512a223441de87bf061e1c342f0950f150e2a14692982f06ea5d3c0c182110cfa5e8c6634aa38bc2386a3bcc7bf0f42547a1f4c8f50b6a) (ReplayFast.packedGroup 6 0x1644364862f0bc24a4c9168e391d920ffcc8a92268d93164438685df003216243d081130f7e18bc2f092932a1e38e47648d5b06ea0ec43f38c85134a0bec4b688ca8c5f1784c18862e8d8f225c4cf89230cab63f49b2462f8a121c342c487a102261efc187880d2a1e18b41ba87e7133e61d4c5e8629209e400c77495932a3918b66b788fb1a6116462ef81130c5a2fe400c85890f42044c3df87db061e203428485e10b221ec4389862f0cfa4d944cf894530ea1b5c2dd900f3052116c04081c10a063e3c303900a8c5b177c00c858902261efc3168ed10bc238e43808e2709ae3b243d887130caa4d944d2891512c61d2c3a986d30e4e0b442438ceb016209f4642825d24fd195633e868517c23b32316c0190b1214dc3d081130f7e0c3c40685090bc216443d887130c5e19f49b2899f133a2494c3a8a27119a3fccc6a852f0c5a0e5c0c18181117e20dc41e886d10fe26841b5837906ea04ba317c50924ea0fdc2968929124624544b188970c561b3c5f08c112712394a2c8c7a10b224d944d2899f12c661d431486c90d9e3bb4b108e4a8b2314242c4867d0a6a3bb4342951d1dd114d63d0868911f63962289c6292aba4af2287c711309e09749e082e928161d8c3b395112b69142e083953e88ef095c1cd44658fae5f221f2d613155508461f6840c83771c4439a8ace82270f94559811303762fda0f5c7330995044e1f281bb0f7e044c42f83bd037607ac08989b311c661f4406830f136a11dc3cf87bf0c52264c31c817f07ca08442eb84650e0e49ac285850717b5142e3cf8e291a9a23d473344778bae0ef40dd81eb022626cc471987d02fe26dc4b183e50c021f6c1ca846504aa587c93585a70a261ccc5e4830f0f7e0ef44da88d1117e26e44228951124e044c1f281bb08ee1cb4672853519bd11de1de81bb03d6044c4d988e330fa0c3c3df89b511a222fc4dc884512a2249c4db896f07ca203428585eb0a6a337c2878e8b27da084c33e928705a211da287c1bb1d061a7428745358b0a17ac3d085070a236354547450f9366238c4db88b9022607ac0dd83bd19be11dc31782d12eee0aa410494f48a1705fc4da8951124e26dc4b787bf19ca3aa46a68e670e161ed43d0858926ca1f9c33e98ef06de0de493a86550252042409783f72eee566c1a7886d0a5a53d43cc89050a22142c2878eae8a2714d475887250a2638a229ac8190b0a0f2c91d45138e123ac467284d71175143ebb6994089b7135c380875088cb0ef40dd81eb022626cc471987d02fe0c3c3df89b511a222fc4dc884512a20f94508926b18f617ac6389365151a621a089c3e503760ef455a85d71366238c18787bf077a26d446888bf02262034314879f132611944a881eb07ca06ec26d86cd04aa317c2878c3f11ea31c2287c79f0f7e0dd4ba783690fce511c33e82090b0a325cc518c7a89b726cc4718113101a0c3c4da86290f7e1e7c4c984db077a0e7c0bf81bb0a26044c38383bd1366238cb0f89b50f7e1e7c1f281bb17b623d45c344db8f7e1e7c0f583e50376317c3828c710b1223d429a8c3e88cb175c0f581bb077a0c3c2328c9b04aa0e7c0bf850e8227044c3df83e5136a25449b284da88ef06ec741870b1c420c3c1de89b311c60e7c0bf89b9108a07ac1f2876f0eca134c23b86c688c31c943a541138bae044c17887350cfa26e442289b311c626d44a881eb07ca06ec1de87bf061e11841cf817f0ef2164462f8e49152a2a5c710961f0e161e842c48d2f0eca1f9c3da84d306de63bc30581290bca4c4c1a7477985e21cd44d988e3136a254449381eb07ca06ec1de87bf0f0614143cc876f0f42162429787e702520dbc1ba834f170d1dbe741862f0e16659ca4d459187ca07ac33e830f077a26cc471839f02fe06ec3df85910ede134c3b2870b18191dbe4dc8845136a249c4db8915101a11dc36387a10b12264c29786110d9204a40d998cd090d1b1e4d988e3136e2454638862f0e12589a2c8c30f077a26cc471839f02fe19f43df89b511a222fc4dc884512a226dc48a81eb07ca06ec406876f0b2211dc28886c731be121c24183f7088218bc2c487e70c220de41bb865d81c64d32317ce8318e21c2cb0f92750f6a35022c8c4d30eca1c2c741926b2c9914463ba89b9108a26dc23b89750e1231c4283926b18f511de22f85cf0bca182c2c4858524d6399a230c81303d606ec1288255192218c4385935a84b71c0462f4113861e0ef44d988e303760f940f5829f04b60e7c0bf92df0c0219f44da87bf101a044c23084771c42357c28844778d2a1c940bf89b9108a26dc4b18915136a135c38087510b22121c36b899308ee1e843ef85150c1617ac7334591812609f445e4477937221144da89b7132625d43ef845f32f6182a230c1bb07ca180440981eb0f7e0c3c4068c9b1d223bac5968b2b08ee1e842c48d5f1af253444c98eb10f6a3bd48278ced1c7a15649894113861e0ef44d988e3073e05fc0dd83e50f7e26d446888bf137221144db880d0226143c39286930d2a1184289ce210a0e14469358e2888c31dd42828963122a16cc26b87010ea2637c4ba845f08c2173c2f2860f0c1603a42c485850b22144a287ce910a0e49ac758425b936e258c48a86cd0daa1b6c12d82551936317c34a84d70ea222f4243446587ca06ec1de830f303a2964549982a83d7))))) (q (q (q (ReplayFast.packedGroup 6 0x14461c385108d930b941ef46c788c6121a1f2c68107ca511a316c15d10a115463e999188a6b0954620451184920d2a0fbc17f036100861d88ca2803307dc28385090a6a00843df87db0a2200642d385511d3e175c31645518fb6008428885a7003216240fb85350f7e141c28485d90bc238949498e9b0aa20ffc398870d328e4922316ce290c5a17ec39885890f7e5264a16882d1d5e33943be8a1104263aa48ee870b2632088a316ce291d62135c38087791d5e1f4cc9445518a0e142474d8e9d1c4e3892215c42b28dd144601081f70a0e14242ef85d31d3d07e612283de83ef00843d087bf0fb60c3c40686c90a2207dc2a885a703f1154628885350f421efc187880d0aa218b43b789908c5b07dc28886c90f421efc45f455183ee1444364896a83f3413c48941f78a2207dc29a86c900421e843df87db061e203431680190b4e413c4c88897125e267c49187e70fc614bc1b7867d02520d2c36381f911964a848ee83610aa2198c60a41f9808a19f439887a115be3aa447d86811c523abc0fc87d3258625ea363c70b0d8d18b628881f70a6a1b243df830f101a18b43ef876f8c561dba3efc7a11322225c4cf89230fce14bc1b781290c265f2c99c462d83921804191851103ee1b243d087bf061e203482791811326264444b88e5133e248c3f3852f06de0f7c1ec82fb05e20ee4966987c8a2307dc29a86c90e6200843d087bf0fb60c3c406870d0bb2177c9ab950f0bc2616494980190b4e1df4ca383b9209e4ce492489910bca267c28887e711da0dd46a841f780421f6c364862d0b4e1f7c0fb896ba09e1e843df830f101a244e4c888be83ef1b243ed80210c5a169c3ef80190a6a1efc187880d209e244c0fb8eb092271b243ed80210c5a169c3ef85350f421efc187880d1322645c9c3892f133e19f409487e706de0d2c42f88cb8e6e1f4cc8c8675082a566c2a685e5295507de3d085131d521ed44c98991112e18bc4ab899f12461b7c38a87e70fc614bc714836f0cfa1a1409484d706963abc30581fb03ee1f4c33a85e5295608723efc53500421e843df830f101a413c9498991112e24bc4cf89230fce1f8c29783750cfa04a43ef88cb127e244c3e9949932321794a47493f8d0a1a046b449139ace144c6b848cb9a92144c6a347df86de4a4c3d98aa90696584496191dd06c205448a3462d8d9214d43d087bf061e20342ef87df132218b445fc99f0fce0dd45c347df8c56413c3b7c61329323052316c62d101a0c3c3df85350d92177c0e486010f42264444b9917270e233c4cf8923007604a43f3852d06de0de41bb844107be0f641a583b9078e22fc3b786132932217a3b7c24523022a0c06c80e306060a2c85e462d804218b2364c0210b12160475c862d8bbe2fa229ac11300421f7c29a4591a8f2122229ac76f00421f6c46585810b22169c316904f0a6a044c3d087bf101a1604187876f1cba23ec779870b132225ac4cf87b50d9118b63ed80210b22169c29a876f119616043d081130f7e0c3c406870d2a1e4a4c827893f0c59232e3d081130f7e0c3c4068e2b1d6a177c94980191d56162447d476f8bc21dba29ac113004214d43efc5071196176475a46c78f6a18be2c487a113221b1a29ac7db004216442d380190a6a16248274535901a0c3c3df81130042164400c87df0b121e844c98991322e4e1c4ab899f0cfa04a43f3836f06ea18bc29a89131dfa39746be8ef33362135c3da834b069e3be4308896b03ee1e340d986df29ee19d2489c7a11326251c2ec89130f621c4c4b549139c9650bc764462f8b22006408985e10bae18bc76a47df9d663ad43d085890a263aac2ec88bd0f621c4c75085e1122626243ef8e2b0d9e4e224aec051009a1542465c5090a0e3a822c8c5df0edd064e389990c804316444ee85f92c8216444ee85d90bf21f54a5580210f421efca4c85d3003216240c988cb09ae1c043bc8c14919716442eb8ccf11962aba0c9c7bf19fa35e41ba87e7133e238c4ae40218b2227742fc9641004227742c893370dbe543c2fc87d529561f6c2eb85d30032064c3da8e3e832716442eb85890f7e29141dd819314b23bac6488e411db929662c48e27142266b477a41939cae392452c8c5f31520b5c39396d1257900862c889dd0bf21f5428a87a10f7e52acb2093373256526455486df0dde1bb439083b932ba05fc2e980190b12064c2eb81a700420a6452282d104ae25fc47388e51172254415493650fce084c52c99651dcd296672b86891c91291667e8cf71c4e333a4eec9dd0edd289e34e865694231a04a1e961326c917c62f8851508e6595c30e949c93bb17642c847798e461a143bc49558cfa5e8a490c3bb196123d6389950e91db16243d083ff0bc21efc6938375154a1f9c62c89a713ba61ba466d25f0dca196a465c7bf0d0a667ca3093648b234fdc2c848bd8e261ec42c487a1124e254432a48bb87ee19f4a1a45118f7e1e842848589061e2034c3a8897119e25544cf8923117e144242fcc150d0a306a3efc5890a121e84c3a86c68ef359749b246c98fce0dd46be45918b221dba317c58902261efc187862f0e2a1b222f7c9210bdd1dbe0898c228ea70c3c9e346c98a121e8408987bf061e2034c3a8897133e248c3f187e70a5a19f41ba83f729e235f2317c7a11dfa3bccc3c92bc8b23044c2ef80190b12) (ReplayFast.packedGroup 6 0x3faa9e0c24504014e267cf97051f154e1e0f38c9ca7070c243d3825503ce501c9ef8334a6ff0034c10537b8ffe116c9e8536f823a5c3a9b3c45b0d7d4d6e73d8c00a6b311647c753558dce1bbc3b153518b6a656ca7e53498d0a305a9a0c0e3266f05740da4e7b9d7239ea990c45714ea16c298cc45726f54c4e75c8c00a6131b7cc0452f78f7217a43d086731d2259aa807c6730fcd3bf635b86b901193a3e239900e9cf301dc03985a895f31ccc02c805308d64d5257bc07300ee16c256bc7370fa663aa508c07300ee16b23f5c7330dca12b43b045d5889a115c26345d18d4663b2232c0452eb1107e7478bb1083e119460d81950bca17442ea85eb15ae2b6498845d595ee2be4988441f883e11962ec8efc883f17942e9926b032e06645ff8bd713d2279c60d93070baa2f14232877d0f1a1edc3eb87d1182230645cd86731422302438987eb136a20845b48265083d1fae38987eb31de0dbc1ba8129069e2e0a232c5d5178a49ac0cb89e7033227a49838bd70a2a204c97b8c1908ca1ee46088a1118121ec473c52f78f5639e673c879aa507015402c85789cf3156c02c831d2506156e3c6855a92f71f041098821078226dc4da896f11a239e44bd52e5b1221c5c34f959b301d3a3e5d883c51762179441884730f163a3a96fd731015112ae25984aaa59b0454a6d52c780b25eb294acb9d07822daa946cbf50bd2308247dc7a511f5497e0b69526a4331ec493b520b92761662827c3c5106717d441946f58e52095438486f4a047092c181500f8e7a1342805d31f261226aa7f9c44b0861173e40998fb0b9d3e863e088268d971424a4a448b8c5261fa242c48b0d9612127c7c6330c621b0277ac3bd2ced3a86314880d04aa666a718c24f0725359e12482009aa71dcc4134c69813e00da571d49f0b7d22ce104988d11651ed62da831732b659ca3d9cba700322e423d7c67b1c6219d22dac7af18d21ef43ce8ea10b0216d43f18ae306461ecc77a8d668f671ebc75087b30032354c5da45b59d421ebc2da87b50f661df43448c1b173e3a2400c8bb49deb179c2c085070f7a267c4ce8925125a14bcc6d93469d971054ab14ae395c63b2a6b3cd671d713bbe04d883c98d33bbc3d987af1d42354c6344eefa7ee16d26f9cba900322e4a634cda7003237ca31fc04f18d10ff61fe868f0c7d3bae9fb8dde95c72b8c2da4d679ace16d26a9cd530b693ba6397946e9dbb06841ef4ed58e2254322dac5b51da93b6e489896d134a16249b2877328553b563d98c229d9f06ac1a54ec78e2259e26a6cd4d1c2917c63dc8ec688cb5474b2b85f133721192766d035176916d62da85371d9916d63d98be91d9e3a842da87af0bd63b6a767c5b51d9617b4766c5b50bca1ebc3da87b30f061df45cf8be902263a7414f88211c5626dcc3d8c149d971ecc5fb4ec7b0864af2322c64511ae4ad26cdcd9b1bc53ace39984c685030a0c07282809d63050c757d72711013a4699794908ce7162475c45b58f5e19cc7508eb90f663abc74889b3128a25cc2da4eaf8f662fdc3d786731db63a82755c429098d3aa60b181bf26920dfa751c113173d366e0898d9a9d431ecc5ed4e9f8e4a1cb466e46db8f724f3caa592bc8ce719cc36d4e919d221ebc3dc87b3103e1cb474e46739d221ecc33988211d3b2ed4a648b6c8ce71ebc3dc87b50f661df44da895117b616249b292bd0cfa1a0460d8c150e5e4b94339842f17d13a463d781130db71ecc5cf42758db609d2747c1950b9d3a261e28afc8d33141c34c45338a120ffc2994e87a432467a741c10702aa550234cc57d0a59122623185090e0a0ffc404862919de25cc9d58949128e25b448a8975124e244c24484830e5214cc11a844501ce058434c4e7d87fe58c44ee4e7986da1054c604e7190120c3c94692de9cdf19fc6094e678dfe0ffc231897309ae25e272fc7c52a3d395e39288249c930b5cbe84e41821238fe0ae97629c7b1424c684e37a7ee397a718c44f04921b12715c7392cc138a63ad86fa9c4b13cc3b44e21803237da6bcc3c5258e1bbc41a4d678efa4ff26afc73f105d35662ae85a69aab24b42d5498f8bda60b44c74d53878a52d23dac7b50f6630326a6c0191b9d35265b682d716a91ebe3d787b3183d351e73f8e8f0d023a1a697ce7d1d11349e342867f1ddd339e3d68ce699fb079c677427584ea1222673c7310f9a339a34cd6a10d3133c626b928499df25ccb1b89dc99db131c675c44d086133a617d997899cf1c2c35697692812194c3b0936f0ff93396bf798a499bf02940cd4ccf8be65a6a663c4592d89326e392946a992f17ac3e1933e99231ea4a774c89860e1ea44c84c7b8bd24c32638c16504724d32635c5ff098d076e11f81db055e0872634c2292705317e43e88a72b8930fe0a7814b0fa257da5f0c7f70aae1e6a596d1fd2206149c8fb4b15a2f6460429390f695d70c7c1d7413390e604ca567c91307fe58c2561c5090a592b06405942f0a1a516a41ec83d1116061255ac26526b12ace9658134955f041c4284aa588c625d2551d2f72d2a19d2549c70732ed2a3e3189994951b1e5ccb84a87902a64d2542c44131e9297611d981894b301ccaa64a458e162a8a4eec7a52a6125ee3e0997492d71c3cc9149138f4a4c82476c7072a31232e02995dc917f0764ba647df8f3e51723b7c7a326fd)) (q (ReplayFast.packedGroup 6 0x2142789d0331d5a39943c4878110023d94ae286310c6a10442528f1d1e363c4c3f086090bba3002756c6f30c621b843198637044e3ab411d8235045e3eac7e292c104013ab611386330c6e400411682211fa939967328f65309640ccae295551d5a3d940718039206618c448497a720793ab681995c51d5a39947b280e30072612caaa97ef2f4e3fe2756ce651eca038c01c87890f022004c2590330c6218d47568ffb1ea61044484847b207256dc42d8f389ff71f8460094f120653ab67328f650f121e04400984b20665714aaa97ef1d5a1f84a788c009d5b3fec81c4e659eca612c81995c52aaa18c4b6a8e652d963ab47fe8ffb121240e27fdc23b1eca038c01c903300a256dc42d8039109621bc31886370c6a5a8c208808b08f602dc955800d04de04bc10094609d5b3d9481995c52daa3994b6580e300721e243c088013096555402387950c6618247fd87e104765c2cb86903700a256dc425885b10de56942be98212d463cdc03b808b26de59342ba95931d59569637486f12b4a3d9c02a936f09955c36bf79032ae173d9481995c501c65c34b8597ef206d5c2e04980390c6218d4adb885b305939967b280e30072612c81995c50c6218d4208890908f60694b868093016e216c73295b72072182481b4e659cca08ecb85587d847208c411b8fbd2dae40027bfc24f26a53ce605b97b501263ce4b1a8f7eb0f73c34b6b8f129ccb08ec11a8ffb2dae3eda730c7890f0239843fd8e64960f18c431986890d0a2c1a454c055115161e622184df2702164ac38c0e901c63c42c35c16502ae3da27e6c051009e3f32c2dd02d2761612e0b2971382c63ff298bc227262e4ec2b84c0eb2e115b8e6008eb91a6d5936319863704413fd68269713207935de7e2964d1fe935c631996e31aee59e43448d70b087043c1f4582daf4210427b2d82d1f4640ccc1b9033301240ccc218f3d30963d926bbc6331aee5b8ac25c6310c6a130c0d081ab035a612cc29c47b0821612eaaa903f2092414482c8f251f063d5c028803901ce5dc40b0885b109e600c11c900507a63faa7b2c1c90dc21ba43b0940d20b23d94b5c5843ab8a40cac18c6e90c621b8431986bb2a021d9ac17c7890dd20f44417450b82aa142ac16d0332b8a40cc06586e90de25fbc265582b90ba02d2c10c6310c6a104423d84a52f6a3c6a557c155155d607637486f10995606631886333031600621c9800b0331d7c9e858098c6218d4bbe53c7a0b24f1c82457ef8c6224227b2d04920aa180c8284af395e65fbc29d853f1ec95fbe81c85471ed131a602a811d18d155fe048976b2afe02d2befc6f10dd21332a4fc44d293d5e96bd297b4af97038c9cd57c98f121e54bd6c05500b215d2b5cd6b9180153ae02994eaad7b055c08796bcac3b21e4b0e57a388ae16a2bb1c4572dc95d6622b85aead7318c431996b891530454983421582b20d8410a838311522372b1ac0532c693fce31986351fe55d3e2c986730b2d31a631b8635008231a2ba6c23f056e4c5ab93c09301ca02d2b8ac99f0fc50ff644888db111e2274437815f007608cc19797f9025e0e141bf80090026043408587bf0f42213c0f481ed112e1c1c4af83fcae1f1c14b195705812202d2b7fc2bb28b15a0e0849682ada318642d456c58a6e2682b61c24f0ff24d62b55c44f098d5aa6027822f10955a9e00780b4ad431e5c3c0834f2dcd5a4e2199501205d5a0e0ae812eac6309fcaa44215845a0d8410a48c182c60b7607488c105b952d606e80e91e61511e37486e1296a58c4a238762992b1c943948c94ac6358c4370878f267a090c9ac56318f121e0481696310ff959e6340867f18314e469c8836cace70dd462b566b9ebe04547a456618dd21bccb2ec05300ae0b3ab26c3651ec1591e3c487810ffa1ffc0ba8efca6f71e2431886330f024dec3fe56418c6618dc11f8220a9b353647c65635808618dc31a80a5022e00dab18c6330c6e090c110562781ba5884067562381ba5c54b10d0572c3b22340da40219c2a00846be56159eba3db43318f64ac271e04370927718455366a6c8f88ac1f1b84b7f4d4d9a9a3a5aaeec7c90e560eecc355593ab2640daab2d5651f2d5556aaa8447088a410aaaad5552099571631886352d25564e82386631f9d55967c486631f3d5576aae9058a05b18cc31b969c9f6b40b431d8fb4aabb3f64331903eaa9b5a9c7a14fb98c763ee2aa0d059206618ec7df553f9f2a3e7a7efcfdf1fc954c67ab96c71f05549eb638f76a70f3bb49c38d7aa9371bcc3cb949aaa3f373c68083bb1c2924864908d22aa33093c3c486310c661e04a2493a329e9544e47699872c3d544622184e4aa1b116ca804edb8f4a3b6aa85c24f26b154061268f8ea9fb18c431b93c09f673edc78684811f6553ee7c582791f2153d637486e10ecd402678a900909024032a78c6310c6a177420854dbad523d5a10fc243043d52d6319863705fe0bc410f54ab8f121e043ff42fd8c6218dc022824505fa0802a4fc6330c6a15842184fcb9f4e18ec7e5549d99421a0464c549bafba15da7cacf951f0d525619795e88f8f1f1c33354918f2e1e041a7548f807a51e61198a82a8c30cbc7dc545d8612225a7efcf490a4e3f7aa2dcfbf1fd609ec792544784864c5aa1ec6310c6650d604280830d7d502e26b8c8ea7db06842bb53c78e92) (q (ReplayFast.packedGroup 6 0xeac03e807b29920e4c1e181a107b12c1612a940695a71e94a154a658e0a079cc4a4a6394a229042f48a3e921b2cbc33f8b28906b23b41d89992903b079c8d8481b87fe499a400c2e5315d064e3d881928ca313cca3446278b3a189a31ec25d0e365bba313c7ab31d21ffa2bcc05700a61be437682ce802f18ec00b8a848a8703cccb944498486113c33686be8423112410843e9abf65614b9643af8e92111416f4399865e443a171d54b310d0266382967a8027016c0098099035a3d6a0a4c7e10ca10266009809900b606a47d140998026069c009805b00c601a41fb87950f2e18c431b8127013205247a18f2b020e038406f8f991f16551c7f196411f0e54fc7c48f91066204bcac2971a829306b40094099808218dc31a94ea8027016c031806907ee1bcc3708f2501ca02640a496af1fe6004c7f08f8b1ebe3f942a081ab1e923f7c14c81072bca02cc631401382920264b578ff31e4a036c02d80d900d20fdc31886331fc60b8c009964107a63d6c7958f9b1f3e3e24ab28f9706ca15047c98ea705763e54a2c96d70361004e1718f2501b6016c009974d07a63caa009c2e302923f8c04c96af1fe6016c031806700ca01a41cc83d31f363e24ab28f9707c6150420d978d121a004cb92439985c6016c1e98f5a85c705247f180992d5e3fcc79280db00b61e2431987811002590417183991ed23db47b096150fc237021ccd6410f123f8c3c088012d5e3fcc31996ad1b823694aa9854115e612e479a42e3ac8253641718f6f06c23f62171d64107a235da0a4c1491e49026679280e720920e6479280e501b63cc425a82e302f2115c04c83ae87330b8c04c8f2501b60e6425a8f3c87330e647f1964107d23cec79a86631e5d0e667f184572c820f4c1cc83e982f2115c1d7c7890f2a12e42bc85a8873301a431886331e523cec7978f3306c229946dc8a630c76416c1228f2c85c73c9407280db00b63cac7c584b9096a016c7f1974d2aca3e7c7cb80531eb6115c06c806907ee1e243ca86310c663e742bc85471d4e2b4c7ca9379048a5a840ba931881333c9404c861d0293039c82440998f121e5404c85f30ae5026602d80990c423e8a04cc0991e4a039c02d86e90de23e6430b84c68133180479280db01ce019c03483f70de21b8431986351fe65dec2548f671e6e410c82384c3208a14fc04c8f7d2c6a3d442938e60813314fc0348631021e0fa45f183ff1775016e033806901c60374634805b2dc23c0c7f1974d1e423c3c25a8f1907c6198c04c8f0702923c2408782e308365754b5942e3896a3c642a384b91e3d052603484b51e320f8cb1a84b91e0a3c7c2a3978b13410266071805b18d25b847f18f2101ba3c0cba68f0f096a3c64331814900a64dbc04c414980d218c4319804502922c1204cc05b01c631a406e8f032e9a3c3cb708fe31e4212d478c866300a601a43c487950c6218cc04c804302d25a6c25c856f2632091460381498c763c3204cd90b00b731a407580d90de61e5c31886370f020104aa3805b2e123edc04e900d034e3df42bb8099115239941a98f5120420cc41cb8b728133016cb848053008202747bb930680b7037479e81a71fa2014c020809d260e0414634974d1fc618dc318954700b6018c033806501b201a401f87890dd2189c25c84b51fa6052481e8f6d1faa3e047de8f0107c622a473281d11eaa20d4813961310362074171812f10da21cc4828885106e228420b809b01324a8cb8d85430bda25d431e818907322262171cf550c6e18c4aa38fbd066240520a4c63718d218c4aa38fe3013a014c0209307097212d47e987970f021e243ca85cf2e9a019406c806907ee1ba437986331eee399441a83af2c26035c14f81491f9618ec7da973f1f62198c4868baf11560ef410d4149896a12e40298041013a4c1c3c487950c622fbc2f685e917c62fec2b7814909d24c64171956c9eef1e543cb8f769fa731a4ba680690c6218cc7e98fbb2076414c31d8663180d3f8e22c98189fa302740298041260e1e543cb813f1eed31a607480eb0f2a1e5ca5a98711fc6014c04e8041260e31a409f81a71eef06bc0934c6980a6010404e93072cd63d7c6348f771ff23f447fdc0a310de223c0dc4fd19ebe31a43cb87810f121e5425c85cf00a6010404e93072cd604a403483f71fbe127c30e8fd09ff33d7c25c8c690f2e1e043c487950b9e180424f8fd1aada5c042f14f659d4a21bc9bf80b69ea754bcbb84f47886e4d2a78dc43b2695399615d80d6826b635c09a4069a06660dc81998091cca3c6c034904d045e40b47e84069a06618c431a96db00d13ab631886372d9e551c9d840699e363ab41178f531cca40ccae28f651e8e3f3c30480689e8f40b4732406980d2019411386310c6e3d1c78793b12d760804191826f1ff13ab67a98f1b00d201941138e65206657147b286310c6e5b547aa985b2d760804191826f1d5a3c847fcd5952ebd3eae07996fe9ea73c6c73296d730b53c6e82890332b8a3d940d99697206618c431a985320665714aaa8e652e1a3c4c7b2816506de40ccae280470c6218d4b51841100ee1294b708f53109601bc752891f09be40dc78d97711efa02dcbda929b1e6e15049b78f669ea700ec01e803930f63c12789d02d1f993ab681986310c6a5b6a732d0330c6218d47568e651e265b6c7904f398212) (ReplayFast.packedGroup 6 0x1e418189e113fe2982500c043008209fc198906493ff0104022879f0dfe1a248c8964b213247bc1958d7693c30ca453449c3865229a416898af13f60b5c4ff439980fa0ca403f898703261f6c36287b903ee27ec0218045135a0e6416882d7315e3d0c50089fd0f3e1a241df8a272ad20cac19690fc935b1ee44c38193065227ec5848a7d148e18a43cf83bf061264f44d98ab930ea1764572439983ee298403e832900fe261c0c987db0d8a1ee44fd872d00861e7c37f868930aa1d34b2583bf131228dc48183990c8107de4c3832913f61cb40218045155227141a5836f03ee1ee44d68a6914c227fc3cf86ff0d120b5cb2549ad865227ec1e0811314fa2804cc78a7883ef01140218987069627141948aa9278a27ec39680411832283c5378a7f04a60b5c1e089ad254a07da4c3c043008a286c52689c3130e0ca431e8079008a01f44f08303232527864f08b310f460ca459589fb008a011c5188b170e2e28fc32b49e1930e010c02289e1142643fa4f0c079065218f403e8a07060636e458b87a716561bfc4e1898713f61cb4020804514e61f144108a27136e2a044b6896313c2190c3a8908309022a52509ca07130e27ec022832d143e0f3453983c12359281e4e18987008a464a4e1c3291656270c4fd498786522cac4fd898713870b4451649879386010c02293bb06522cac4e18987142636e458b86ff0086011c50389851e6e18ec88c8331244d261e4e18329165627ec39688090c7a01e4020804700fa09bc129870303ce0c0c58b91f721363fa43d68a2b1e76261c54a847f135d270e0208b311386426cc578a1314b709fc8f849c386522cac4fd8a5b162e270cc2a4a5b80f20ca431e807d06062cac4fd8045008e1c5ca53865b0cae29343ce8a3f8cfa61145394a318f4661245394a2d85ae62bc5094a2b808a011cc8686590dfa618a503c9fb0a3a208453949c3878229ca194c329140e01044e18a2b04f642b2515ca070652287650e89c380820114a1043298652270c4f896672cda28a603d807d144328841c98a1e9443010c022832b065a43fa50fc043008a4674198910a938727c4b3689c2943716d41a5927d14e60e2c54081131661273610b877324c10ca64fd8a0704a61d0c50d8329143e3cb458b89cd14422c92513c30924d1288659887b9149a1cb45398be307820c1cc344a1f8652286c5268a0703ce287602291a88653286c503807b00860114023807f0326599c9ab901723524444913879d0652079c51d83ff0a4e28e491685db0b610ca64048a43161e2ac419783290f72149c292955e943759b44fd8a0704a61cb44e28a732caa2a02504c79f008a3ca48c5863b0fc9281e02080451332286c50787b91e8618a4504966d13fa20242ec89e7136a281450385090ede177c3394a09808201145044a1b80820114b338a099332284a4fdc9fb0b6a18f4021804524fa286c50e8113278a28b24fdc63d146227ec51593570f56288431e8a2d032628a403d804700fe17842ef8a1f0b6219cc1ff924893f718f4510863d143218f4518819314521bfc39287430f4e010c020804500fa01fc51389fb05260b4451a8a2d0d8a28243dc86892c960e661958398946b1eac93d4a278c7a28c40c98a29008a011c0f391b107fe178450f4a098c7a28c40c98a290dfe1d0c3d386291012010c022804700fa01fc51686c50f721a24b0c864121fa46bc4af85252c5d279e31e89fb104227fa4f0c041008a0984b4545d18e5e17424e9c2612ddd27363858045008e289a4e2c5b5278520061838f008c7b27c431e819313c118f64e287ab24ee1c644e6863d0bb227143d585df13a64d5ca6483ff1002279c4e98b37103228240f38a4114c6399c51f4a0993a60ffc9784801938a1eac93b871926ae20045048f188c7b28d453c8a81138a4f1451b863d1402079c4e98045008e178496d8a76946b2a4451a8a7294af26dc529c96308c128d6548863d13fe2a444e293c50bbe17842ec89d3166e298451a8a5b14a6295c0f385e919dd2a464e288011b1a2a44509966714192a464e98f330f4a18a45948b370f8a010c0228255152229341d881e71ce23cf429290f895232ca44e989c5008a011c3d5927726ae1c645238a911ea30ec40f383ff23413cce4e28f2d03261eac9ab8b089deb16d4a494d8d9002274c4e28d8d14263d0c3d592770e32280c1ff85df1413280c3a18079008e01fc504850309ae491a6c6cb29166e1c946c68b29166e27143d592770e323bd40c98255166e0ef44e98809136e26cc471961f148628e43a28f329b1b36345264f439426064c5054f3d94262934c1a998724cd3cee02280470e2a196a79bc7250e993cce2ec8a3e9b7301140238db89e631e942444f2f87860f6a796c047162e1e1c5954aaf809a2aba795c7c51ce13ca60208045008e466484e827b23c93c6631e8a0c9e130134a1c4f078082011c860924d09024962588cb1124cd3c163b9933e9e0717a49e74f018c524e3a753c27d231d2cde4e29299166d39960ca81b09cc3147c9e44b37966e2ca4564863d142e064c58d8a5103ce064c58d8045008e178496d8a9a9b731eb4a524b29a78a27124f5c043008206c24e4c163220d271659489d313d6272400c89c49aef09fc4fe4a7994f2064c5404a6194c2064c5394c698f761a149b24be394e629341ba8b309653)))) (q (q (ReplayFast.packedGroup 6 0x1b9ca314a9b90164b8a54ac7a330891c8e39193e495235a8c95d4a818fae38aa53fc79f2ca129f63d396b494f31e8cb14474590161d1253bc79f2c3102b637880ac94e739540344a6f87da5672534c25d1995298e00d845b049a416a530d83b0c0e6372023c107025d001e24097ff10b602dc0038011008d296e0758f4694a312045004a4d949a488c94985e114a246b4c33827923e66284017802b082248cc52d8d1f1a2a0ffc68b4a5b86560cc490499052229294610382050106091401691f3019255da526d22325265a441029867034e0ea499387850dce49da524c7ab00e6016402a80770efa1e0c6a24a478dbe1b942654a438efa1e0c2ba4a418226272a51fc05900aa1454bf84a3b92e658dc4894a39803609a4bf04a37a6864fc4275870f08d61ccc31a86330f1201a4bbd83f7098e132c4b596892de20aec57e85dd2aa128c600d934327e20934275873308d64fd426397db01e6113c95687810f2a1e247c785a127f215ca1f4c1d107d128b6262971886a316d41a84a2b8aba52e2514cfc92e9d28865108673180215f45f34a2197a22f342c28bd8943f05b40a5814f0ad657da50ec0691e2e12048104a1b898a5f5a50cc70f27b618cc37593d52ce2076c23596848d4f1a9c9e94a1784fa5c9a509c01b2521283e00d8cc68ef7151c9cd45b781e651642359730873f14243e28725077a61d43bd963f13664dac41385b7073d21a6434890b019a004420b4a0d8c76149c69c440587c610d42024a0b83a25c6c3408218941310f401f80eb02c6212a503c17508a616c42d487f70fe21fe4bd4833f2bb2145cbd94a0581c603ac85d4a0380a2162c2be8c869403038cbb849ff887a111492149fd8f7a161495e49fb89ae50bc2f3932f12a631e24f8d1a12c5a48924f5c01b0f264dcc99a434d8b6a0d324f3c01b0f1a1e649419239006d27866028b95077a2eaa4e2c03d2a69270e33993130afa37c24d6c16b2749099e0ad814481ab099c06a80ae93171eac33e867f0ff61f3c5d7490d84ca0b1a416c01b02024a3c9bc87fc8c7b1cecc489695311107de38586ad301d064e00d8055274d034607080d080ff1584af98033086101f61ae96f880f716d41e6834b069e09140ec820080f33a4cb368d42808f00fc240843d28cd011637c84a88037006c4f840438f9a20ba020c7cd27f9007eb0f81e711c24b8200ec4b12931006e0218045003a4ee403c801d2cce18f403e87ab24ee1c6c181801b143227f44f08040803b07dc0218045003a16d41a5995b138a543c3c686df105e20b41e793cc803b006c2ef819300f6011c03f8a43148229242d88a3b0b1249241ff85e11471006e03d804500fa0c8c00d801d003e46a41978393240d007e00d83231451007600d832300f6010c03e8a212221006e19181f70f9a1eac93b86df105a20bcb3385df032618f403d801f00fa01fc10e801b079e4f8c3ff95ad2bd9006e0fb89b1003a006c3e687ab24ee1b7c41686e1101e007c190879b0b8a066c4f54041808201144e943998f4e541a194c7bd158107de0fb898b03ee26b4528890d166a064c58d8045008e11ec4e18b2f0652285c0f383992361270e23d85df032601e403e807f0e861a2436285031e0d26b60fb890d166a177c0c98b1b00f201f403f966d0bc21b142818b2f15361a24783490d83ee2b240fb890d0bb22bba486c1f7121a262e2f08a9a921b14240fb85df1602064c58d87a50f561c141ff8463135a503c486867d2856180cb19490d83ee177c580846303262c6c3d589ad13162b843e883ff0e0a14243d2951d0ff615eca15852d121a24a43868733122a59124d6c3ff0a121e940fb8949128e25b449389130d3214b433e8ae10af654524c3c70d0e621d8a1ccc1f715360ffc564432985f662ba0fbc98703260ca44fd872d073226b438d8a35315e5bbc60c8b0f05a2098437f8a7f077e07dc590867f2c164c7a0fbc987135a28d41cc81f714921c6cb77826114fe2aec18489fb077e064c58787a70c520ca460c86ff0dde0944c5782d10e5a20244e192fd136e26d4c5f89930fae141c56d49c3930e26b451a83990e365bbc377863d003e1edc3e1946f085e2b6a4d6c39903ee261c19489fb135a27fc50789c30f56011c93b8a01244d270e5028987073227fc50787ab13f60ca40fb89ad141a1bfc4e189e10e5a010c0208047066249dc83891190e3218ec50189e70902581a502c987073227fc50787ab13f60ca40fb89ad008a011c8d8927714031c6450183ff140927fe4fd832903ee270c4f08987135a079c50e49e1948e0b5c4fe49c3865207dc03c863d00fa0c0c0208045138627f44e9d19314b6426a4e1c079065218f403e8303008601148c99103066247c24d6c0790c7a01f41818193008a2c245058a4305ae464c50091f0873307dc4c38193065227ec31e807b00f20104022807d0fb60e641c989ad0606270c5848a0b14860b5c1ba91e3231609fc84849c3865227ec3cf89c313a60b5cc2489fc93a701f403d87db072601040228a47141a079c1ba919504fa42024e1c079065218f403e830313f620844da895100f61f6c1c983c10f7261545238a0d06ea28224d6c399022627ec1e081f7130e1c6cc5796ef05a209844d6985514f10e664c3839913861c6c4e949c39386261c03e832900fe064c3ed86c50f7207dc4fd872d0c7a) (q (ReplayFast.packedGroup 6 0xeacb48878d0f320c7c0bf926f032206841ed8b5703ce2c8454f8037143251941fa49e79362303a44cc8990482090c3fe4899841208744c183b92d211dce4d88c0f0ee622642f089b11cb626c42ec8ed308c61c6c1308e95284625244b985df251a4c4a44cc6290ee617644d885df26b6279c2f08e73113238e47118e59101614243448cc691331efc18387a70c521c6c1308ebf1da23a4c40584630a12508c44c4ebf8e0a1efc1ba8689309a29dc26b89a503c2258cc89930a9ce736c46d08dc91b2e1424339990893cf098417d9545034e49fa3b9c5d91362279c9478ec91da6079c4d885d91d921e9c2ef85e11d7e39cc71c858913ba324c4b68773134a36c43d39262a51f26c460787a70c524a3c40592910a12177c951867306ea1efccd752a38f4e279c0f38707252226c42ef935b2536178472d529b8a12118c1ff89dd19de324c4b38603122e120a948c9b117b94a3e4d8928f0a123682947d28f13623682947c9e71362177c6df81e71b9a1ea43398c930bc2365a649c3ff285227724f3c9b11942279c2ef8c8e93cf26c462889b119261efc18386010bb232144058c730a1219cc47d85e118c10fc63c6831d063e0fc44f3527d811252c2939c249049e0d42934c4f705e6034c926ca470ecd0b9e06982e72f0949261848f009d03559c6b587a91d0133e6394872519f1329e0878157072e4d3c0da492192420ef41e08ca69ab70424a4a4cab9ab632ac1e08d06a4870d3418c821ca473041cb7d5225807203949a551ef809a606c21c9436a3cb056c21c85412e9d478e0ad85972742099a8d7c0e72ee146863dc85e9103d1b662bb95eb0f2e0c7c36c46cf8da61b3ccc45199aee61204ae75195821e061a7b4c1951ed1463e31887ad0f3542be24485e9290d2ff62ef85e117fa2f0c715c4890bd2650a411c5e90912208c412894b2a49371e51d95212755370e38b980e875f08e41d74dbb82ea5dd26d3c3bf2a75367e1eb8cfb848a0d32165c26507860b2a644c7c50912252c2f488090a1216ec36986d7104e32244d94a6b87861f3ca4b87850ffa0f641eb86ab0d5238aa533c7cf0d3e1eb43fe482d8f561a8c9ea967131d64f8c3fd845702f620b250cc2ef1426256e3d593e30ffe298c1ec4919a15e09fc8d5448992b617a44dc8e571232599c2448bd692b712242f489b91b3e208a48cc5e9137254ac48c895b1b9524662f489b91cae299c53589191432371a48cc5e913722462535c5e91372256a533c5e91372256c2f489b91f42370a50cd3631b4d122624485b30c0217a44dc8fa12a56256c412872d1432599c5ce4a199b96178c50c8cfa891317a44dc88231372463c3e2876d0bd254ac72b8c190f5629ac533929324ee36ec38c8d93104a1b54244518f8bd2395c4ad8dc69f431ca47d04cfb99f666642f143f184220fc4c8a856ea233059cb94510fa6262f42883c7330e1a1d8232ac5890ca943f611e98e4906b0b5c41a50f9a4e65daa050c0a10191426626384592c05424622c850283fb617c130831729fe1c5c0fe989e8fd31e7cb2987e8a10711acb4480f325fe132a832c2d731252a964058aa4a0b70d84b5e504d878a4f82822c1c503823bf22c8c039007e118c38085911ff140ee3d2960ca06703e418148a39146601a783c11b31091ad63d6859d0fa21fec3ff86b30d6a0e4481980591e0e3512819c7d10b3a4d82783cf072899409e3569734a0431fe41ef50078716548a7fec7b124f53fe628498d49fc30cec9ef82828c8b05641ae86449fbf043c0c24fd386c2636a679c0e5045633ccb934fd1adee0cc44508873008d3f2e11583611f930cb4af4401b8036591a454c01b11513ed600d93189f63006cbee4f958036526a7c9c01b2a313df600d93209dfb006c77e4f7780364b1a7b4c01b30e5339e00d8ce68ed7006c3b546d980361b62216c01b08593d9e00d931094eb006c53a4f658036401a7afc01b2d19098e00d82629e8f006cbf44f4380364de20c7c01b031d3cf600d96809e77006c9474f33803659f2796c01b2cd13ca600d92dc9e33006ca0b4f17803650c2783c01b28953a3e00d94189cfb006ca094e7180364eba72ac01b273d38ae00d93a29be3006c82d49958036265250ac01b142936e600d93769b37006c9914d8d80364c3a6bbc01b260d146e00d851a9a8b006c9564037803600da046c01b0119332e856827b2351331ec4e8a791339321e40899608f231e543c587910f0666ca63cc01b08ae4db25f1c15902852f8630092f6966f1f445f04b358be656ea1d3c46b074d2cc63d2994494b7014452d46cb90161b2a597c0e31ec9005e11a801696570144c004215845a0852366c31726a1156e3cc855a8c7f00f431f42758d9a09d2558ceb91b35263e3e1898e8def1bdc5584a39815628e2503d837140d2ad640a8ab4906b095441a4b2987624e0a299c7a50a652b3e3828ace964b1c1473e42f7946a0bda53ec3b114f92c863829894963716d4953404782aa011a58bc1092df52c3e21a977e88eb0c5c1a640d588ea0352584c5b524f901fe226807e8a870adc2a145178a2e48e2580c5fb1d1d29a61e38a6895df16d4a574ae58b6a5282570c5b52c210d4e2da8352869f16d41a74adb8b6a567a564c17302ea200a55dc2fb30b91f7e2da87de874f1ccc1d34ab98dfe61923bcc7bb0ef11a463e086909563) (ReplayFast.packedGroup 6 0x30245bf8c0f0a120c1c3e287251921279e1dc8aa313ce2e345e58bc517722dd418387c50e4a14243d294ee93cf0ee45518a3717ae2f745c78b4716ee135c18383bd13ce2e9251bce6719de2d440f38b82941b03541dc8aa30bb2177c94985e1146a2fb45e88b4d177e2df467e8bfa81ab0ee42ec87ab0bbe49dc36f80430dce1784b3380d523da140c84884570ff61e343e8926513c210865ef8bf90bce2faa06ac5e501aa0e443d59277077228dc5b38aa30bb2177c36f80430dce1b9437092930bc2599c51a880f084230fc61682b707b607140d081ab14260eac2ea895b141a27846138bdf8bd617a45ef45d58bca1b9436f85d4941b17944ad8c6b04224abc92c922b2366491c88d8a0d24a9256e3e8895a985b17949844b298c0e181492a442187220dbc1dc8aa300860b1c1e98f17187e179421087d10b3e256ec9787fa88430ee416382d10bca31ac2ea844f0ff61e349328b290842256c8eb4b2993c22ca4893860322512ca63039144941b0cc4506495b93c2180c8ee442186ca2d045c58b7116522e5a06ac7ab24ee0ee451b8b670bb2177c36f80430dce1b9437085e12cce203c1eb83d905d60bbc0e081a1035606b461f808d12b61e343c587d1024e30b415b81df194a03546358421006d32967da9091100530b62ec87ab24ee1b7c1dc8043146e177c5b3895b0fa217fc1eb82eb05de0f640e0808d0dca30b44018459099930b62ec87ab24ee1b7c1dc8043146e177c5b3895b0fa217fc1eb82eb05de0f640e0808d0dca1752613ced118092d9e37386df2cb928de3d58a350bc24a4c93b86e70bb20ee45518a3700f24c9c0bf8bc3184e0f0459e8b5f16c62d9c5328b60984f2d045cb8b93171e29945c64bc396e20f045ac4aa387163b3c1ec4a378f5649dc36f83b90086177c6218a352cce178494985d9184e30b451b8aa3178528de1d88a36985b24846878cab1a1634146818d130bd2399a51bca371859309e1dc8043184d310e6218e091b6e0eec67a4c439886330c1e08d8498870efc1de8cb8984f46a46138a4d15472a8c5268b8a984f2d745a28ca5184e079c65d4bc397862d145ae4bc3994a309c1d88cb2968b0ef45b74aa387822eda526c3bf07762e8233ac043040e081433a838f048a5a44ab04675ad2a081c17582c686fb2a8c4d9837d11c6587c5a2437d954626dc1be8305060e19d46bf896d2cce1eaca4b92772526364c65a86df1b1e22645488d908ceb28d4621437d968a0df45e18aa30cea26dc45c896d064628d45488cc12526363cc738a4d07863332660caa3136e25b433a8a912526375a33ad66717890df655189b511a226dc4b696670f561f3c1be8cc11bb2391403c88ed24ee364c33e86df27c619d41b7820906d10df63e787ab0e261a7c1be4cc18e061f3c55189b7064628d43d58cc11bae01e43929277149a1b7c1e18ccd05ae094cc5f4cc18f9e2a8c4da88d1136e22e44b68323146a1eac0f388ed0cfa49dc9f186df06de0e3c33a82070412260c66083691afe32d41e191ac86d31f141b44cc180f2377494c8cc095472d1470e80791c9a2a8c5d14bc18af625b44c588ec954728d4191873915461f3cb3387ab06120ec4b0f88e11c663914b0f88e107620c243d5870328822f02726ce1d168a3bc41848e4c9de301e4b338ddd1bb22ebc94c8cc105ae094c7788d7f0e46375a726ce1d168a599c3d583b12c3e23847998e531c9a1f3438194411de2390a799d667178a2d14b0f88e107623874381910d1e6619fca89510d8f561f34a208bc11de31eac7784e338e0e5102551c7cf154538762ec8bbf2cce38743e28d931b1617a472b4e1d977e599c97e8e331b26322470e4f33a526392a778c71324ed2a8e34f8aa2968b28d45a24b118612544cb0f867d11ce2394401896d118e0dbc5884ed384765eaa74ac08b010e16a2742c9b51f4138b631d84412a9d373668b83071b010b0616084af0df530b662883bb185928de1df83bd184d28c65188a371c5937268cf9203065e44326e2c319040136fe0e681cb1b7e3bf42d186230ed536fe0e681cb1e663bf427f967e9b63140427f8a1310061d7c1ee4da9846e2a0a548c67f11d901e6948928f00f217644d892631b6237342848079251e53244d8966d1b9216d440785e10bbe365c75f8eb90ce61c044fd99090ef236a46df8dc50e262a42584c201070e07e203cc5df00f11dce395994080f31784947953902fe4a4c93f85d91362069458481e100f23b4c72d8e9516423bc203cc5e1251e54e40d28aef06de2c240f089b102fe4a4c2ec87bf00f2403c4a889a5128e25b43b98e3913ba3b223b9d899179501e63b989b100f229dc742500f8f42403a947c77313622e2293fc77313622e24931c3172a7206949384a918e72654498e951d006a09a40ea86a11522196a768cbcb09ae307275fcdc91b2e135c6db4e73993a502c6304a1986ea1efc3f34773a52617644d8877317f1256e4ad83d68ee726c43b98bdc93cf118c0f387a724ca4c9c18f817f034216fc1ec8949128e0dbc1c8896d122a231c0a5926711da121c19c84410d1a02cc557912e8ee728644f387730f5649dc37e85e1146a599c4d885df16ae202c3d3862903ce2f2c231929b13ba3b8c67a895f04a61c9c42448998f9e25b445c88ed1132532a50cc9e70ee61eac93b86e50bc228d44d883c3292e))) (q (ReplayFast.packedGroup 6 0x29609292930bc264542bd817f042a035451a80a50bbe23ac1be83f307e231fa1f9c0d50bc2177c1be929317a21ea4c4c8509128e249c29683ff17f50fc67348eb707fe2072052c3f31032202406a87ab0bc218041be81250af649dc3709293101e029433a83a307e217a42108bef17261f4418387c50f362f3c28288fa87e328d4949821507e223ae103838f048a3b7233ac3f3042a03543d592770dfa4a4c51a81a10cea0fc4103838f03f119d640c85e908422d2c5d48bef0fa216fe184801f8762007a1f8c5bf245e16fc09281a525261784c8a8a35034e599c8db832b0662442483691172b622fac88e40a58b7e1eac2f08601024a49dc37286e10dbe599c40783f103420f643f895a70336029450643f18b7e0fcc40c80d5034a08549498a352d2208141f884212226487c19891aa87e34a4c3d592770dce49942f086e503220fc22dfc3f310321eac2f0860125260494c8a92770dca1b84b33880f0b7e17fc3e8859f0ab2145c2a995a707460c740c88aa3006e014c52345bf87e62064300898f0f5618041f98819024a49dc370880f2b4e16fc2a985fe8b7f08542aac19b005a0c821f9c60102fe08543d592770dc2203c03c8c2700f203542f0837d25262f744bc83f307620954b0f88e712da0c24475881b1d910fce7078a651bfd04962ef8125146a178406a92930b7e24641be83f318ca39ac734867514a637821f9c0d50bbe1eac2f08a350aaa04942f285bf12320df40bf821524ee1bf437286e10dbe4a4cb33880f129a294c6138c050bfe1f441f987fb2b4e19f40cd80a50996134c5848c811d86544c6fc4c278f9a4fdcad3819b005e00b47304c0581aa4a4c61389789613179440c8e57136e258c230867d131e1fea529c5e501aa1eac93b86fd2cce01e44d885ff17e61f4426b8e570ff626dc33e8a52929b03542f0837d2526599c51a8c7f1b563adc75d8b0907fe01e493387250f8a257c28e8826923308545bd45bf8bbe04942f2817f042a4a4cb338a35129a2d3c48c85bf187230d47338c3a8b7f246423185bf1296251c51a9293169e18a406a8c050912312463383070f8a1b2a602c7ab123228d49498b4f12f21f346e38b46929b177c3d581250bca05fc4a6867d0ff61f344c7c7d10bfd25364c784630b7e25244b6894b042a03549499667129a12245fc88ed147634da5fccdb31cea2fe476c494d8f56263c23185bf129a4dac4a4896d042a03549498079180a23b4b0f8bac980b30142908d231a2e347c3e68dc6980b342c51d8d04931f085406a85e106fa34a46818d250a125414857894d00f24dac68a852184aa148248cc21501aa178451a837d186511266028ee31cb23bb49c3929a824b177c51a929312322d3c31487ab24ee1b7ca1982150aaa06940bf86e50bc2599c092844912f2263c63f85eb18ea1f441f9856e931f20242f48c5b18ce30e462487a9313214243e2989a92f328d49498b4f0f5649dc37e85e12cce2f747398c61190a0ffcc4c846312f1112651a9293169e1eac93b86df28661784b33844917ba323c64e8c611cce3212224c0d50f5649dc37286df0bc2599c51a84492132131c3fd96030fa21f3c2288c95186e263c62a90af18ed112610a80d50f564a4c2f09667146a08441f98c3718aa11248578c2d06fa319c64587b70e4a50ea62ac50d0a12318a616ca3525262d3c10a80d50f5617842248c2d06f930de9258c64985b42bc6e38c66889330e48578c3687e71f44217842328a904963c581250ff64264227844907e6512498e851e97db13d4277808c923303542aa9293042a28d41c782070f56069c48c92770dbe50ccb3385df28a2256c588cbed08422c42613cec90cea37fa602c7a50f5235ba4adc7d10ae2256c3fd842f28912fb62108c049623522c5f6491996220f3448c921e96232c448d24bf98e4a1f14a1d4b11962209e413f909696233a9c8434b0998fe3adc6fa867587622c422ead5d124ad15563d592770dca1b7c94996670ffe200c3e687d10f9e177c0d083df27a2113c22c8c6a885b611c2df8d34842b0e2c3d592770dce1b9436f92932cce177c5708215069a586c1a5831929ba515c9f181a5027606ac0d785a907be53dc12693d12bda10b46a280f3015d08561c58ae10bb21eac2ef929324ee599c51a87db25862fe41a781a5027606ac1ef8b09048a009c0e7855527c6200c3e687d1300a31e42d485d5178a0a7c2ff8215184e19d210ad12b22ce08548b74c2781d6477c8af921520b645222aad293146a1eac1c58bf9069e06ac584803507be09149618ae10bb249dc37086df2cce203c61395ff08b6147c2aa95ec984f0e2c3d58a3525262fe41a781ab07be04ec58480271e7600d42ec85df24ee1b9436f94df29c2539cbbd8c6a97f31e3418c8d6727c52b063e58ac092cb0e644b2926697d709fc5efc63b169d2f16042808b06052efe1e08b6896cf14fc8f14b51a2a6456c3a49160954747b42814a3784f642a2506c4cd09a247b4cc84675a41e450c10a91d481ab0ee43d592770dce1b7c9498a3501aa19d41c583d707b209140d5820103b20d3a4f3ce0b1bf2545c7028c551a4237640f3929a81ab03541dc87ab0bb249dc36f80430dfa1b9c94985e12cce28d450683b91546279c5f98bbd17f22f3c5f78b9316962dec99487a507fe079c9f749e787722a8c4f38bd3172e) (q (ReplayFast.packedGroup 6 0x20549328f290f1a63aa1b5c37906d6056c3f34a9b8c561a146634015a732149c00680152331001e21e800693a7274ca108cca94cb1b3ca774a5388a2140a50ac38b07b122ee029956d013a36341fa80368a0303e481143dd9b6213fc2808a1514260bfc1ee474b8b3a4ed2241c70112c6245424188bb0e9520b63e7882c941b363498049f182ee03fc50749eb84ba18c438b86fa93cf1e5c4f549dd803e30024e6d4d7104126ee0298fb4931f0f8c47c88ff2b7a10620f7c04710e6217445081f103de0194b53498b888e08ec3f097c292f3075c0ff4961821e110cc21895b8ce6478a4a6c23b0076057cadb491982c205940b390f291f700ecb6f48eb8c9a5f9cba24899809a0b340668001108119ae0ea866b00ae115432692c32c2e3634ba8481d820e5aca40bc1790b5119563d086548e9f2e6c1ba8c18810f021c61446fd83ce501c9df89dc8deb15f464b85eb25091b762be8c970bd633c235ac74118d51a660ee82208ceb2df45d58b4d2a262fea313d14906ca477a29ac5350bd217ac63a4535990a179c63e45058c12456a242c3bb077e365a224c0f3011910b639e804287e745c4909860924210df6326962c84870efc5b0421792a6183210ac5f30d69049618387c529dd035602b82430119007e2ec801e814b0844caf8412803f007c9498bef0bbe085c00f837d024a029410a80d50f5649dc37e86e725261784b338a350f4e079c224842d00f257ac2bb83ab040a1e349378bf303ce1e9c36f91b107fe366466a896110420fcc736444983ce0ec412a961f0b7e239c3e687cf12da22c493389dd050611fc5ee86f51cd910b63d592770dfa4a4c2f084491bc237d41ff89dd09ae259c48189171256262424184850d321b4c6f587d124de205c91343f3913226da10bc01f146a2d2a00fc0a50f5649dc3738a35003e01e42bb878d0f320c7c10b83f30bca17a42f68b4d0c4e2d221f9ca352cce007c03c80a5042e0df43d592770dce15dc182812501aa10b210bc2170c5202943d592770dce007c2bb878d146a085494995eb040a0eac03c812508c6202c1be80d50dfa599c0f383f31b8e14142ef8cd71d3e337424484d71cae245c24391a9136e09dc245450588c61cb41298aa5129226dc6a985ba87e7085c1be81e70f4e029400f83ab2bd601e406a96670bd2177c5b2948b172a2ffc5e8896132a22ff210bc01f014a0eac03c812501aa4a4cb338a35169e4a4c2ef8217073f17a45fd421797f238ac2448cd91296273200fd293003e2eb41cf80d506fa587c474894b003e085c09287ab24ee1b7c94983f3181d10864ad93fe87e750cc2f2897317a5007e10b839f06fa03543d592770dfa18a41f983092c3e007c47287b70f9a1b2c5ee43f386fa1e9c3148217024a08541f9850517ba36046e68ac11dd50fce1cf837d03ce1e9c10b81250f5649dc37e86df19de4a6c2f294330bbe382210bc39f024a118c405837d042a03543d592770dfa4a4c2f09667146a085c21086290f4e079c224872507e6141428483ff13ba324c592895f0af6212413a898b04ee469cb1589f08a0b177c6f144499bce177c4f34421873e085c09280d52526379471585df1c010fce2f484d71cae0fc45e089b6842f03541be961f11d2252c4738255061204943d592770dfa1b9436f92930bc2599c10b85df12da2064231880b07e61ea428489730d2217b440d85e527163b5ca8e842f21310fce73a8e770e4a122a10bd61f26d626ec474894b061238ac2f482171cae398c73f87d1003d0e7e06a837d024a0e7c1f98421061228d4b33842da5262d3c31484630f5649dc37e842d0bbe1f1422489730b7631b46338c55267e135c3e889b707e2258c2bd948d08c111264a3894b0d961224633442d989631143928dc70f6e50ea210c5e9146a177c5a643f3946a2d0a1cfca3516ae28d49498b4f024a1eac93b86df0f9a50cc2f28dc7146a2d1a1bec215146a2cfc48c8125014a085406a87ab24ee1b9c949966706fa01e42bb878d0f320c7c5c1872516ee1eac715839f1b8e50ec3e28d0a873f17942f68b7d0c4e2de21bec125042a03543d592770dfa1b7c94985e12cce28d41be8d3d1ad2177c6b08e2b08921f34a1985e51b8d0df6092821525260df41f9839f0bbe35721cfc215073e177c69b439f8c52095440582150f5649dc37e86df0f4a1d144a489730bca50cc2ef8d091aca0c3c1cf43f3842a177c68e437d824a085406a87ab24ee1b7c949837d1a3e345c7158e671a461794a19437d824a118c405821501aa4a4c12a837d0e4a38ac2f48d391cae122c4db437d842a4a4c5bf87ab024a135c231880b042a035493b86fd0dbe0df41f9929917110fce6588ca928661794733437d8c52095416b87271d421b744248917108e261424182a90e9e0ffc104867d0cfe350cc5d8d3a84eb081cb16838f1005049610a80d50bc2177c1be8b74814b177c052817f042a1eac93b86fd25261784b338a35024a0fcc61c8d291ac2357413a80790842359213ac6290e4a34dcc4c83ff16422a6c4a4891504e90fce09280a502fe085406a85e107e617a424490af1296142421643f3814a08542f0966700f210846bd83f31a61108610a87ab24ee1b844078c2687e701e409280a5042a1eac93b86e1252628d4407817f184e35bc5ee8d233132252429a874487e34a1472b41259232) (ReplayFast.packedGroup 6 0x12e422b87cd2e9220443a18e952516205c2d48e6102f611ec235873d0bf620bc056801f2cca37f45ca849719ca1bec1ef87f303b639ccb0b826f1a4a005c2e6c0dd01c6418200bcd251972223c752889d11fa02ec00b8ccb1e460ff484440ad8f022b143fe407b815a1fcc3fc845b0f9a01144088743102e16a456295a7003e361441583c50b9a57fc2e485e319be33942aa83df0e3a01ea2e6c5cd30ed36163fc83d899bf1fcc318869f2b4e337c6c28ce519d6291a056c045034e17ec94c80452516516474a801f1b6e1f343a194bd015a1cf41e287ad0fee36142078e0f08d6132c2548f770e3a021c1ef40ad8f9a1ff41c78045102252f439e83c5079a02b49e38d8d020502b63fe80ad02f63ddc2658fab19be4f1cad34db7834201126c9c3cf0ff901162fa80449a7b27fc5418db71b2533c68b8912d06c245a2022c8110e86169c74a928b008a115c2d488170e7a05ec678929907be347e9bd8303050e571a678c04508ae16a40ba8817036101162d3928b1d2a39ac3a19299008a5bcc23580c7060633c40bd8f77035a0f6c41584ca99e31d0c2d3929925163a540228e6b018e0c0c631c1ad07bd01162d392990f9a4a2c74a8e6b10221d0ca5e846b18c6393402287f7079e0e2c78381b098c70f44181871d036236ec2544045808a0f7a5a8c1b503162802022c5a71cd611ac74a94b925324a2c0bc881718c63ddc219947508b601142549331044606ac38a8dc5040e347c69e8e6f16a239a467889d3283e33cc764c15502be44da750cea1240132e665c81b51a493b0e38e82989d6f055c0b191369d4f452c89a874922893a868df866323f13a7e3a4923e9cff0d941b092089cef44f4899835b226d39ae73586130bf6007c2f14e758662464a739c3c7060539be84d90c10e9242ea734ce69220539b625f92de9cd717d42d345afa4fa16ba734d1210e92446a692d12d21ee45c48b48d2522c5398e11b934c9cc3115c2814e4d8e8618cc3189367278d1aae355808c9c87041c7e5402f8152035c372802f19d938ce239846b0bc5387604f80c8808b1b9c0224e0f8b92178a34cc1af18890d46950869906a137161a78dc5069535963cb87951ac9382e7a3834e9b4718cc7ce8f8d1f2e3d6c7c495650a8e0d846d14db793fe36dc5414e0988a6622a6a9c085010216b269ec03f007234f200bd09d2102005c8514d319a62354c8c5823523cd38160bd83929c035a7cc0e4dff8dc21bcc14d4df5850e0a3c37d4deb8dc21bcc14c4de78dca52ea6f1c6df32fd37863d189912e2933d634486851c8532e665c8cf48e7f574c39f99aa85231bfc3cf965325790a2614882889bb32e145d983b116a5371e0ae934c9b6f110421d92409b674cdc96580a284b71c0c12d4d279a4e3bdc7734db182ba3ce26d5c1632ec9066e016819a87ab0bd41ea4d9f84821a626c9d24f086a491267accf521d605648794d319aa634c269ecd3d212536463a186330d764e226c6d5a719bd361601798a68863132422684309b0301a41498f111fba3f9c5f58fa89aef35dc6058685180d35fe23584ca9af70d74b5e4d778d1239ba136c26d033700c40cd4d6fab6a13326b4c095194935960938d769ac303ac02681572f5e4eb2218c73d099a1324238843093ff03ac0db88911126213c52d89fe9a5300fc0758d289a3f013468f4d5dac3a5aca65cc15d1971354e11c8231046e19248cd4d43a5924df4bb545678ace00d40ea97b89a7b42d43a490b29a6319246984d37805e10c2324c2270c9230a2698c23304764642694c43d150532ce1968cb29a4b0cbc7e94d238cc6343268fc051009e44c268bc057047e0232594d2710f1a53722eacb290ba9343e0af81612425342e07380db21c5342601d96dc9a0b08ec64249c992322722681c0e701d641fa67ec6e9105d15e62bc98068e3f0a3438f4c9581d6325267ac15f02ba05548924cf1a3e247ec8f491f72206426c8a98b1701ce12047a94cdda1765c148714cd7adfa02d404890de8893014c2244cd5aeaa0322666d1fb2ee647da665ccb920ce41ac831906f047600fc22097529987415cabe4cc1848a092c1a54cbb9976330407380e120b9330683e80db219532ee07180eb01ba417a65cc16302ae43b265ac05301de023264ac0dd21c52ace0ae8ab30369071e2288c948387070c0e3808c992b03ec64a4cb382be579c1c246c38d862b5c0464bdf84f62f7a658d93f111932ae083814685b30b649a64ca5ac42033264ad7552f7d32460288f1a826b057409a42c38586566a642c4472dd9320607d8502941321bc5044c7f8ad20542322c10f0c8931de570814a98eb1c5c636c7ad24e9002e0ae80a31e7221cc0058901080131ae0ae8fae98cb21e4b6285a895ab150456a4c6382f25dd262ac3871b3d312e21e9798989310f41f19198988b1b8437884a8987760f44358b0e9873039c61bc84120ae5daa1a0c5b506821e6a616c28b314130a66148c2d047208ac8e04c2d985246ec11791e6985308b411d82372379309e0ea92ce980b0cb4198919697fb0cb41d94bfb894203223c8d5bf080915962b2879097f3058ca474be182de3dda5e0c23b31e12ea67bb845b29092e5630a849d24f92dd62a0972f2baa10725b2c2b716bf08fc10e4b578a122f825a6c31f0ab52d265c683c116bd2c261968fd2958314248574aa38e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a4c6898c72a4c7082490252599b720f5a2e1c50d0b85484e3429212a49f084c1e087290c560c1c3e1924f13225814467854706d936963e18da4a4af1f2c400524f8e5a0f0418394d133814926bf6880293cf1cec4f34da58f8a369277dc3c11df5491e3928efa85231a2414850238c56408a77dc7c30bda50ea693cd271df540d681a951e87df1ce421286a931d902961f780a4a48b39c43d54da58f723692920ce550ff5487e3dc993ca42b1eb43fd4de186123782909d99f31063bc2907c71d051212a2902c739311d480e3c687fea3d748b489d853f245d479e39a82f12ed1478ea1a86bf1a8a116426451df8e6a0ba4c3651d58dca1bb43b051c78b6a0d3c8e0c78d0ff9460e3c1878b0ff91fae3f581ea9d3f3a7c8f9506f807652a458b50698b9a036c8674ddf83ae2b6a622c06907ee31126a5c03b007241a2136c24703fd02ae055826c9a7f37a42c28dde9a6734cc2c4857d1a9534ce69985851a7d2dae8378b6a8bab17548e045058a0a45324f5c9eb04ba4ada2eac5d5230547062ea918090b3039411b88588d5f1ac4357808ca37b075c9e04d6b88a2622a6abc093012a4182696cd6b1aae34fc51d8d2ca37712bc3ae87572fb1216613e8859142d46ae8c58b86a13f378cbb4909ea34f13ac39997672b91469622a80d4a3470aec1e5519b85e25ff2848c1010ebe42428ccc7f50fde1e6a8cbc6e70dde1d928c1d1830c0645fa097c161025d4656616828b005a60928c8c5850afa387a88ec757223939be737966f2ab1463607c8df50141462e5aa83b1176945be00f910e99d30984674516785e23cba8b0c91d2a21457e09d86b71b71450e29d84390b2d1f7e34487dea273200c3ff87ad2c55381e22c8c809ac7242431e92fe991b358c64683b11c0d1046209841101165c8a559c32d156522661968e3e80070b3444c884110ce000caab508580024d3251bd085234628dc8f5513181ba44ae1968e40a24f00fc9a6512581d65af288ec75d05f6424a88dc10f2e5d445e27884f72589444e043813ca21b1504435510982ae06d2879d7fb2a11427e17d871113320a64be9825f0405295e52b8e56a12b3b34a8f4b4989ae2d22843d0871839422e5b48c1c9daf3b5caf64bb7859a2232526cb6f149a2eda843d087183141ce84f907306c2422a842d085212a09fc8c650eda40a471c1b09138a10b09f413c9084994b03746524d1385ae3382490cbc31242344a875cbcd0f662f9a682c1671a09432e5e295caa17709941e193749dff114422583f49a9b210c6a64ea38ebe0f7a6a6cd4d1dfd210e7518c1e8b871c9442185c2a16b18a44068309312e499a859c80d249142be2be93aaa15350d484850a38f061e2c3fd509d9dfa1fea27ec4fd09f2023284cc1d7048a604a716c2351c59425e11c934a9ad303746b4509381f60282843cbb102262e6a840cc2120fb2edc5d0801917b941ee3889324a0df2d845ad801916b941ae37286ed0ecd3a8e7518bb499a35ae454744cb8e6613ac26593f0890b33442428ddc98670cbc13d8c32a0cf1ba437098310ec129962f4850914c94196398986ca0c703ec5fd505f88b6115c3b2505da18a0a9489950478e66134281ec17532612bd622d84570ed12ab60348441086a40f2545caad15ea0ffc5454b3d8b9228fa265d7d9099511de029805909910e6e23b839b04aa2cf2179c7331afd0bb617682f301192da65d883bf16d140de91e91770c0e48da811c8090f82517c9ae4fe7891e1d9a7e5ce9112a516fe38385be9edb17a45f94f2180d20fdc8178f9f208e3c84bd58f6c9f6b10a401b4faf86ba442a7d4c0dd2d7920c63ea88309f3b2d147cbc3c116b938666008eb91c3136d607a8e60903b36d440e4f5f8c0e06da7a9d26b0bc53ce6bb590d690bf217c60f486b934221a443f40cd90d60332799c4a52eed3c8e0da888d111e21e4752958702893c6e0ab810f1ab93c4608796b29e0f03740db400781ce001a530c0eb14c13b8e21b8ee29c9b52dc72649c982ba272238fc75b0e3d2d161dd8b44905b1c344164ef78e6a49a2778c70320c93bb611495829c033804bef4cab82aa32aa475c24911d53b9e22897ba88f308a4c08446d88da11e228bc4710a2d38f63828e3c8a271e7c289450f8e6a143a505c22f14153b8e07397a4875f03b41d74edd8df23d7a74fce9f246d3b660468f4724e53b5e12481de9da3114cbe04d3198022ac49ad46498c9234c2767c879111a4cda737c095232936ae11b8daa9cd7433cabc907e99eb039c7a947f399ea1fca676d2fd260a3cda664c6350c661bc43748cec98b3316416b8cc89cd306542ff4e4f84f209f483d4e4dab36089418c834c9c8f0e8c1e54dfd848a36126dbc03b27d13636b0487509b0b37141034d5381ea51623f9ce4f1c8d1eae1c583de8b5f1eac93b44318212448a022c0e101da435a00bc0450fe6005a017c0e3016d005e3a180450b5e005ca4c8045285a4ba43c4873d102210c46a9802e9a4b10ec9124d1f858202a2672c0e501ce47ea2d7c4570c3a16ba66fc233045a4622665c15d02ae43ba65cc15d02c6442a022d303002f01140d28016972b0d0cb3a47f38bba169a00bc5f50b4e17d400b407b80d22a0c6948435206d005e03d8457002e02b60bd85a8802f011403d8017033e1d0c22b873d01f6204494c83df1d2a347a00bc04500f6) (ReplayFast.packedGroup 6 0x3e0c0ab94b91e810b3e37486f32ada0b3c2804fc7818a00543fc86e91d8e3f1c7f2c4570c3a572a7e3c015018a0b94b738dff2de63802727d0191eae0cc47df4c819f463e0c7ab40c587be1bcc3708c81018a127c14c80150ff23faa062cc8100d20fdc3cb80c51c9e1a641a74e4f818a320462280150ff2393c0638f489c9f01a41fb87970d320d4a062c3df190201a41fb86992d7600543fc93c729ea320462286310bba02fc06281a71f8e0e3c87d8e4f16193f1e73c94b91ac93dae034803f1ed52cf62f19021167a06c2640cfc7002a1e243c087fd1fca115c37086e90ec61bcc30e8c8120093c3613c827d1e19408631b86350bc6063c0d84fe59f8e1e243c087fd0dc21bcc7f2900585323fae7a482969fcb00547e387890f021ff47f2838b2d753f9637086f3052a55b47004fc7a04200527d8c15d02ae3d027d3d6d7052d3e0e034803f00b605745414f6ba69a3d2e0ae81631e953cd613d8a0980d23e8c8248fbf1eae3e0c802823314125cb214bc6f30dc20a5c03483f70c624b7a727c06927663efa664c0150b3a184c6644015802a52aa568d12700d109ee79a974d1f99005600a817315a209ea62dcf872a7e53ec5a7427b802a316c0d796d70f1218c431987810ff63dac7f1824f289240b45628feb04f63f647d39117009e01a401f805500b23d6c81c934d1ee63c2c7278cf29e9f0e2c646427b80d200fc8088f7925e23c547d68fdd1f8e10fc13d804f19e5316e00a81a518b533166ff80690c62331262dc06907ee1bc43708f4f09520054b6b90252d2e37fc7d88f991f0e3c2c7c8848104fe316a7d8cf4f002a5b5c6ff86e10f0249dc37987970aee5a5c821902500d200fc02d838b205a32347e392f11f5a013c1148a829e9f06bc00ac0151f452f7e03486311e2a3eb45ef9014802b18c43c487810ff600547f1805b1e9e069c9778069007e1bcc37086370532359c7f58391205a3f647d393a5009e5abc7f9903926993d3e00a81b11e9e3f8ca064f4f893e03ec379838b2d760e3c1c886e1052a3dac66a4ac580b63e2c0728f0a95173dac5094015a04a2b1400f80152d9a383c0d38c44802b0e2c00f806907ee1bc431886e1034e12a400a970715163ec46464ac5a04a1f6c37486f30f2e2b1400f838b079a15dcb4b80431e9e3f9462182e519193e6e2b4814e9e9301a41fb86e10c6e091cc094ac5a5f253d482187db0f121e043fd9697049e2b14a1e94dd205a3514b5d8f131e923e6a97cc05b1f3203b47c54ad1871662d2544c0690c622a2455083ff15a140963c487810ffe40943c486310dc218cc3c087fb1ed63f8c9eb9448a07340e403450258f121e043ff9025034a4be42ef90250c020e2c37987970aee5b5c6ff92d51eb646ac980530580d200fc4258a831d4a3e647b9979f1e154c0603483f71f22402478a96bf1ef14be60d790249f133e1c1148f88a5ef3efc1148fd8a5e33e440b29010a04b18049789024802b410c3ed80692022403478a80151e994bc60d387db0c0201a4a9890509fcb01a48088f4d2d8e3de27cdd2ef0fb601a401f934b150624f47cd8f7b272d3d260348fa71fca549c7a44f5bb0d63d6a971d2e32e263e6a79ac05100963cd2821c069087a10fc82152efadea5c0a812c06920a210fc3ed806920a241247ab80151e493dee03483f72a993d3e3ed8069204a3d3cb638f7a848701a41fb94db1fd6090c814503584920d32662cf871f223c2c5f58f9e997f32fc81a8cc4a5c7059c0b28f8c9eb73e6c0ad8f5a9ebb013c0268f5c9f6f3f3c1148fb69f4f08c41158fa691471d0445152e180ee01c428144e181c2138296fd54128b62d3a96ec6e90dc24b743b14f6180ee01d47c74eed9f123d6c0098069007e5ac442688ab2aca3bb2454c8a91f1a05647ad48a982ae058c7b040af815e22a296ed50b0ecd133eaf895bf099d4b6e91b8609247538a63aa8e28a5970bfc27e52c79cee0d7493f52c582b2058c8964fe78e1e3f9c37d52c18e164f0295dc3010dde1b9c6dc86af0ec21144cbe52b781fa0c0a947cde30526379c97782029e131ccc37d84ad0ecd30f661e928f1e111416282915c9cff472c73f913ca55b022404583928e9f1d3c5c15039886a10fc81c4c73806a102a121cc7304862e9267ec96b08d64bfc2654c878faa33f464352a792f24be410352a393d65a525a4cbcb178e2e8c0898b8c877f2dac84083c1077e2e2a242c9e1169212122b9cf770ae51f9e3dc963d0fcd4a461178c90a37308cc11d91b8a51f482493fc365238549f65478f451ae149a62e6906920fd30f60ac8c3c8d4f1a9c10e51798dce4eda8b6c60323f91a9e35382248cdb19b410f4ebf90fa099a67fc7b90f8a33fa28cc03b109d049e28c831f024d38463be87830ae535be3dc8cff8f82370261ec35d1e11157e2af93ca9393110c21e91789233272448c916c986b5fd46b74c2f986230d461e8019185d12162428c431d7e135c70883bb19fd45b68b690f582be058c87a51058886137c9c09268a1f716842cf808c8d571aa43554c05980a43ec1959104a4e722fc2bb526f9a8a15d2749d7011d2549a622185969d27098438d8de31bce1bea69dc44b2fd534d64a2942e842f3a4410b4d0d9a762ebc00c8d0c9a3734d468d80191a0d20b6397882c83a7252c0e94d13a50a4d7250cc7a31431138621b84e098e7)) (q (ReplayFast.packedGroup 6 0x5405f82cf25ba0f7a167c621002a18c431986bb035e3e9c1ef40bf80361b849eb80b98c3a18ea00dc0b9188a1ba400d801500d218c43708633017e54343b0905920923c945398481115102fe05c86e90036187c00a86f30c621b8431995d70d760a647f583de817306bc00d86e10dd200543cb86310c6e02e4aa3950d06a61d8493e801b0dd21b8405c86310c6e551c3cb8353002a54343b0901901f201a41fb96930c3e180412583cd02f63ddc13d85dd017e538c81682ce817f3efc37486e10ec2005498b8f5706623e0c6b88f9e8173006c37086e90c26187c300801500d20fdc31886330c6e575c35d902f07be17740d380b92ada5a7475696d3190102e605e8d65293e5b6200dc1c90bba410c300801500d218c431980bf05fa069400d84e5142e19247cc8f0b198a3dcc7cf848129fa024c3f9826f01711926272805b0c91285eb6b86b489cb0054a80844f04f618cc31886e90d7661bca7e94470e86410c30092cd00263d6c9828f8900b601a41fb930509ca06fc7d9888f04523a947878f7514a23f3a42cd04300d20fdc80492f109c9192697190430c021894667964100f63d74982401b85fa069405f85dd0bbe180400a86311866287400d8f0b1f223dcc6c88f8b10b23e3200dd2e30de61b8414c92f9208606fc4478ea5003619245468c29260a013c7878fc3142e3dd2324c6e10dd21d9400a806907ee18c4319878125aa19246938f20943b30cc31896d71b0261f437086e90eca4be430093c7259a410c00a86311eb63c849828a7316150bf605f85df1f2a06c417e8a1d0dd21b845474a1da5de410c30080150f121ba431886330d761d0c8cd986f05e2511c65d96d329fa13945fc83cd105e28747669612951f1d8431dc01500d20fdca6d863b151d0bf637987970c621b8431b829919d60d3c10291ab05f933ae37086e918661d9437982990f2e3d245278353235530ce00a86e90c621b8431987670d752fe69779043002a01a4318863330621aec2278743288e09ec5fc8f991e163dec7c4800697f301a41fb805b09ca3ecc5fc8ff695e71d8493e463b802a18c43198d2f0c7502fe2ee85d30bbe06bc0d380be94133d241a740bf8c6218cc31b86250bca02fcaa38c332ada2bcc1ec89972da62822579c6012ada18c431b954725de410c81696d300d200fc7d192f715e530ce3cb86310c6e551c1a980f9002a1ba431980bd30de0bd46b286bb18663d14b568d711a5930ce00a92ad03253026034803f15e7016c54140bf8c4a3e5400a86e90c621b84319876704861aec5798797002a18cc31886e90dc21d9c35d82431e920d4c9e380150c6618c435d91ab017e3022579c06907ee1bcc37080bd01860a546b28247032611742b4965a949f311400a806907ee18c43199009017e4054454c7f31c8913964548f89037e224c48e84e51f6d22a6034803f00de2a0c48f84e51f3118ee00a86310c66351a121c0150dd218c437086330ece1aec9e396ad1831005600a824303561e5c31886e10f0249dc31d834f27e6293a31dc015035a18ec57996c307a61b8412180750de618c431b82990402140231dc6e10f0249dc57986f30f2e00540d085770c76090c0d588a9069e5a84527cf45149d2bce12187890f021fec02c903900aa004c03a801500d21bcc3cb86310dc218dc0d081ab035a49dc2bb8af31fc60a641008353235640447ee8fad1e9a3d8c1188527155d2bce00a86e10f02090c3c487fb268a1ffc37483d30ecd2a2e5798a888487090c00a81ab0f2e0d3c0d697071f2a1b843c0927723564062121c015048603fc54542c7858e404a121cf95002a090c3c487810c76298c3fe88a987a6005231dc015035a06ac37987970c621b8431b82990c760d3c10282fd003e46aa31dc6f30dc20a643fc8f490a01090e3c4878104861ffa17ec797069e5c1c622806907ee3f747a68fad1e2a40246198ff0858f01a431890531e3e2fac7dd4243802a0f4c3c487810ff600547c986b70dc21ba437981ab1f2a06b414c83cf205a20bc1638242818b2ab403d88a91f1a3bb47c340bf80d23eb431d901480f701ec11d822f1f8901ee800822d1fa9006e034900d1e2a29447bc4015818a1e243c0807b0ffa3f8c00d801500a6380200dc0c50f121e0403d87fd002a116c9bd801b0f2e0d3c1a6817505f9006e06287890f0201ec3fe8fe326f61b8493b801500d20fdc3788ceb2d1212a400d953d02de02fc0d38d6499d70314b738f410f121e0403d87fd1fc61b8493b80150c6618dc31a8f530b4205d42f18ceb031e3cd27a9c0c50f121e0403d87fd002a116c6dc937a9e8303143c4878100f61ff400a845b26f616946dc4cc98c3a3d4a03dc07b002a1fe459ed6d7035e1ad66ff850080f70e2c06296e7049600543fc817b00d200fc1fb86f10dc201ecb448f771e262ab459e86b508ae127c8168193198a4ec40098fb126991ad600a80c5049605ec03483f70de21b84b448f770ff21e24374876106064a5c1e696611992175c87d86b4967b031403d96e7018e37fa280c0690c62406482c8f2517d63efa03dcfc70dc21e0400a9277018a092c0bd807b08ae040430e80ad19aa2cf203dcfc7018a5b9c3708781002a49dc3fc86e90ec240b41e693b1059e331403d8b3d1cf2408203dc05b002a1fe403483f7205e00fc31986350c0216746758f1300f6) (q (ReplayFast.packedGroup 6 0x106a3b0c6e70dde1d823c0c85f15291d9612b8253168509ee388826104f51bce5f485ed17ed1bc655d82fb04c249cc1ef46e997260f045b146e1974a044c5c746d98c561a146f046d1a6923082367cb8918420dd45d046b58f0a480a353cb5f0d4d170e2f685c28d3317aca0846498fd6132231dd1a70ed118de3d390b487bb36fc1ee4635816241a2319c0db2afd01ee044807a8c631874bb145cf82ce43d2246c48d1ad515be14291bc8097012c61c45558f4a38f2280c43714050dae3df836a8843384421044ed807233ca272c165145112160ad94ee88bb5a4455142fd8076312a167c03d1c590b1e276908284f7205436c415b8da21b3a09cc15b23dd03163d2929a817f08dc46040b981d236aa057c1230aa901ee0458ba880d310e45ba405b8882263a00dc7a5192500561198d5a8027004c00d801500e601dc2d880132f9200547b0805900ae015431990511ede557456a903e8037004c02c8055002a1e243ca85dd00364a0c5088a8a8037177400a80131ec2016402a80770c62184c30a90672f92006c5448ff5160e29cc589401baf9200547b0805900aa18c43198ad9161a2c7cb3c8ff480271b843c092770026016c0d580690036005405797631fc6005405c807b0496445a05cc015018a3342057c05b035e09ea03dd6ad018a3002034d60f00b606ac03d805b0026006c00a8069007e0fdc3c487950de61e5c31886e10c6e18d43c08ac5034a0a642e7827b2ec602e405796d73026081496192e3044e0c8c09c85e3006e39f423d808f096a2ab42b78fcd10965a6c05f884f1d4a224405b8da3037e181478e40af8de61b8414c80150c6213946c082c717be3c345a780af18023ae4633427b8f2e1e043ca80130f12016c0d285cf003631142f140bf80d200fc8298fff190a412a057c0692e2218147dc407b835e016e370878124ee02fc02d807b015e0f4c16740af80f602fc02d801300361e243ca87970f023f8c62281a1015d02feb0786f30f2e18c4370807b05320bf43248d8106a62f7c7ca91aa80f706b402dc0bf002601ec13d82cf04f601a401f8fa31eae4164792805b02ba110435a96e729fa0c8c13795952d5240b47ec42cfad421ad213dc0150dd21bc47f196ab2a01031682a8fa30c0a414205fc7970f021e540098789034e173c00d80bf093e583c2f140bf8036004c03d80c50c6218dcaa380bf0dd21b843b040c58c6218dcaa380bf0c6218dcaa38a16817f1e5c1a980152a1a3f8cb668e4f2dc502be2e785e280f7004c00d86e90dc201ec0578763142e19246f580fb093e398431d40af802a18c431987f30d7501ee37486e10ece005466890552092181c7d14013815e031400981ab035a0f4cb508dff1fc61402009c0af018a02fc00981af034a3f8c35a96e715c21d92009c0bf015e5a84a4880c51fc622a47f186370c660f644cb807b2d423d14a4884b1155a09ec00a86e9034e127c0098a091ae23b1cc50802b2e565ab46b982cf2ac902fe05780c51fc62cf43c480af0dd20f3441780c504863f8c2588aad04f6006c05f81b10b9217fca2896ae817f3f8c31886372a8e285ca2393b1017e3e8a062c0af002a1ba43cb86e1018a06ac7ca83d32d420d3c7a2982f07a211743b08d7120b11176b508f450f2e0d3c00a86310c661aec178892120510316370878124ee3e54057801b00d20fdc2428859018a06bc0d28699127e5b9ca7e813b15c239c42f18e7d002a01a41fb85f70986169c22e493f803602bc7ca8485018a06bc42c86b4818b2164b509491127d004e0098f6b0189282680a8f9f20023ef47aa8f8100b63d2c119906e90b3005437487970c6218cca8686bb2a025a5c3a1986f288e113c50494fd04f606bc1a68c8d10b1282600a87972d420d3c7a296e2890b3e54057801b14122cf41e6902920921e24374882f2c261b843b08f950c6218dc50b954729fa3114a71848516d1285e82c801500d20fdc3cb86310c6655041a98e4f2061282600a87890c6218cca8686bb2d2e0f3457e8d3090b33e4402d8858927f005437486e115e522a6b8385008487040422b8f42815f02bc0d58242852f116cb724243815e006c00a806907ee1bcc3708637035e0a6412196e50116116cc0982968487090c1ef4765897239f2121c01b015e06bc05c8243158a18c4b6b84e51b0261f42588f1320722b449668f5a8487090c37086e90eca1bcc14c86312dae36045278f0d0dc21ba43b29697278e322a3f9d50b1d45139637986e1052a01a41fb863118b502be05780150dd21b8427287f320be5e423f9c6f30dc206b414c80150c6218cc35d82970c931e5c318863714120812272c3df05fa02bc00d801509ca3d246f580bd034e35646b244e58dc21bcc14a85010dc21ba43b184e5278e115c96844e5802a30643cb83530c6218cc6088e4f127e416217ec01b002a02bc22d94bf1f1d0b3e02d8f6a817f4bbc034803f00b64d32057c6e90dc202bc370878124ee006c00a86e90f2e18c431986bb0ece4b749ac834f04923d1405c84eb002a5b8c2f199811a66414205cc0150c6618c435d92dd0dd21b847518766815f1d8c31d401b803602e405f8fe30c3a188430086f10de618cc31b81af034a0b3c97183d9132e01ec7d182fd1fe612d405796ae85fb40e413d8c08859f3f8c50b40b9803602fc7f186e114f602e205fc01b0c42) (ReplayFast.packedGroup 6 0x26c46e9409b80321ef4283880b14fe18343d88713117a251c2de85bb01361b5c233862f06220c4c496900f0caa0d646aa8922925b00643d087bd0a0e267c4ce8925125a3fe44ae883c94ff202c00c87bd0a0e144c95e8a7f06220c4c4cf899d007e0fec4a2892d0b7a16ec4ae8eee8c1b375c4d88e4a8b572eec3de85df1c3246442ec8d8b1652269c4fe8d8f0f7a2ca44d385070f621c4c45e8655128e255c49185bd0c1a182c49684dd2d7a16aa34ccbbb003e2da45e385b31032177c34c4b69803e2da400f88191776177c2ec86999c32169c2ff869896d3176471a4b298afa24d250bc17f1581085e28485e9042d1eee3dc952b2a964d9236cc7bb0db125de314868912ed24d64a58845126a5a94306860b224a4d1a50ac59f0b424962466d59b24851e5e3cb8c1c90d316d43e8838b29ba1ff42d08efc90ab038443442c9a2f20b22421c5ed16f11e5e3cb8be4900b0f7c3fc8ea68f2f17b45f947959d0e37248538d2a8f030984a2281a732f11d2e10991dc8e3f085418e84f30bea51a218ec5df063a308a328cd9b1d5600da18ec5df17b6177c5cf85df0bba085418e86910ca2210c8b38bc916da18f63e2872d0e950c7610a831d0bbe2e7c10a85d30bbe500c2ee86910f02459c279871f1e7a20142f28bc90a121f144b9943b0c7a251a3c0cbc928da2e1c5aa87c50f02479c28487c5181a2ed41ff86368f030f2c65f83dd1e7a1794813897328762524396896d195e30ac40d8cf6863b0c743c08f3c8ca3179432844ff89fe1e5c5779523027636e236ac6d51e611e061c58b290f56457c796471faf9a1a8c3e78769079a0f6c1ec82ff06020e4477e92410f0a1d8493246f199d2069c37846918bbe174c5fb4215842a13d62ef8041209e2cf2277cbd700322ec210ac5df0ba608545fb442f87860eaca4b9691031a06447da8b4c88431e245e7425b8f7e3a6210ac5d30bba177c12d84211792306c5ed872510862e7c5da87c5077a50ec3798a17042a305460687a50cfe118c1ff8a3b2e1e17942699468863b0e2c59487ab100604ec79d425b8ba617742ef825b08420c745e48bdb18361a442f294690de62e1c60f8b9f09ea13bc5b6842f0f010c765e48bdb063a306c348c973129626e49e78c1e89eb0eaca4b83c30f1a1e64a2983d888e34c746ba442f8fae10bcb2b99512a3a4c74b1c93610f0600b4b4898c52b362332210c5df18450c7618b85e528d21e54a918aef069a04ec1228bec84b7174c2ee85df0e3e096c27a8bc9063a285442a85e528d2306c42a84630a121c045c387a9173e1794183842108e209443488c1490ab142442a8b9b17061f1418387a916d121563928b9f16da1f143a5c3c128750c7618e874b0de61ea4284885517361f141838b6982b62efca1d48558e4a2e7c5f48efb16d91d2e5e18b83248e2de227ac5df17b5096e12d885504c210863a5821509ea13bc2f984710842284c58f86b50aed215612d8a150be6215250bc74b0be611c250ac7d10756525c797818d0f0a1e6435a82eb05de513c3fd839124dd11c627a84ef085e284c4d1425b8bba2f2c18e825b08e251a427a84ef14261ad41ef94451ce20694995817c88e3177c2e994030e3e2f74284831d04b617944b989471afa11c439c92e51d6a373c92b8c0e88e335f46e787a90bca25cc4a385092a6e305a18ec3ab292e3cbc0c681910f0a1e343cc86b5063a0bac17780370ff60e447bf8d4508e20fd212dc5df0bba1c7c5ee85d32806096c42ad4690f6e0e441c78bec8f6f49241ef425b8bca307412d8e5d0a12118c4b989471296340442a87b7171121564b9894912da251c2848d7d1b9e24c442a881b1d6a3bcc3e5948090ab24c463e87cb24ae52045a747b78f523be4a9b885504a6314238fc8150ba6177ca0185dd29920c5c59494dd142a539c1c587ab034a04ec3db961b0772200c168985f0aee1c7c33e8f3b04a21bbc37c8a1728d217945b48cf91dbe3a2ca1d8e5096d3179460e825b16d22f2c231897312962dbc42a8c1696d3388c6708da11d1a118c98a4b63af96426a5a1cba3171a00645e34b4196862d1c5a0801916a7007c5a948558c561cac42a4b3d976a307c5ed8019173d2cde50483ca963f04749d2944f26752c361e69264921b1d044864b0b965e24e2009c0131c512c1e0098fe695fb004c67e4af380264a9a572c0131e11157e009855e95b3004c9074ad580264632568c01323312b1600991ba8683004c1a04abb80264472265c01309952ad60098df4955b004c8494aa3802641ea54ac01320c52a3e0098d1e951b004c736428980260a22506c01314192a2e0098bfa8583004c160466b802619aa050c0130141287e0098a1e8b6f004c2db4a1b8026286a24ac013092928b60098a2c9513004c55a4a878026585a255c013095529ce0098c3e949f004c59b450f8026143a514c013263528760098a86942f004cbeb4a1180265702504c013309d280e00992be932f004cbf1498f80262b9249fc0132e61248600995a69183004cb9c434580260d1219fc013067d22a600997a890b3004cb4247f3802657da3f5c0132c01128600984a08153004c054411b8026046a2a9c0130aa51bee00986fa8f37004c3cd4797870e0e2453a4795870e0e245f647899be62fd231ecbdb170e1ea4400830707823034a688b6d182a539431e441b87c6)))) (q (q (ReplayFast.packedGroup 6 0xf4499987570dda09844c082450e3a205492d84e7096e12cc35f826113024ccc1228101011a054c2eb80c708f609bc0d2849701564cac0b78b1f08d9102685f840920fd11b68878e6b21e642fc204c605217902ae080808d02a620540be80ab162214dc73590f30b9a418485b9071218241dc85c844110d5030699985d7018e1c743348261102a55d476e8a0d0bba030417281910b6e2d7c01b8409095219bc0d281a129462c341e286750f0611b233ac4090e3a12a423d826104de205493a8f3b0a2e12dc0a98b11265605f4055c0ab2156423483a906d16124282055c0ab21e64332337c79908db12cc23640c1a66619a4172947f018e0984aba85dd141a1c7440a9281288a0f441e68785036204f4c4280890d6a030424b925b2d1d030638e95ef081200dc0608a1b0baa443a334c31f031a511232ac6130e3d18be4b98947124e33bc1988532824f063409343598c5e16741ac87d1100e1e0cbd6871e8c5f16741ac880307a638941acc5f30d6e0d6435c81c30b3a19ba1acc59d0be60d622b6c9cf13ae276c51d89e28a232c645638aed14762a5a22fca9f15962bc451d8b1c86db019c0db429ba542075496b98ec83bb0e5c7ef419b812a0612003c527000d056e08783650285012e01c804a815702ac23d9578815721647f2404188b61444046401d87720f1c1e686550dfa02ac00e801f0f9a20449fb873d008264a40ad801729be2f6c3ff87ad0f3a09bc187880d05a22db46018bf7170e30345f482570e4e143431486ff24ae1f2c2be963f116e117cbe88ab50335056e00f82fb1835007605582fb0dfa195400e93f7002e2f5c00c8c18803b19541e383c516d6095c37e862f07a20b441dc801d253e24b43e487b70cfa1c7c3a593f71441007614d83d1079a53dc0ee8031006a0f1c39181db2b360824a4c85e50fa60ee41e2862f0caa1bf4055801d16d6095c17d830f05a24fdc9fe856d21d6147c88784210f964aa41f9850d0f3a1d3c4c0815b0bc60aa404d8d3511690a6ea4c83c70fa61cdc38980ab04de204433d93f727fa12f45108ab521ca066e31990bc803b0bd417d82d103360a6c49698bb2f2e007214dcb6b04ae0c3c3e4872b0426577415488b7116a234497588e306da19a44bf815902fe1c7c9fb8dd521d62884210854722ca060c8ec8ca50972434a0cdc811253a566c0ed8737053658ec3d840ab8dfa19541e383c527ee19d45b587651442169c0cd80ab2fda1d2c94e94990fa612c4be340ab8cea1d9488793f70b4e28841e383c516d61bf432a83cd07a250541f981510e4602ac3a541519bb200641ba8b768157195437e867507720b441e383c516d64fdc87587cb04ae19f43db892d0eca0f440cd910f0b4e175441485e5079a0fcc17f83010e622884187880d102219ec2b684bd082a3514210801302a61434055854d0a0a24cc49788b9128a16ec36986d705520aac4c883611ad21e740a891288f6f1cac10992ec833719d43b2910f27ee169c51083c7078a2dac37e8655079a0f445e287b7282a066c3a5824d0d8a4a4c59e419b810e08fca7b8723206600c48d5813d0bb2066a3a5d8bb0e9624b23dbd3f7078e021c0a78bc50cea1d942d38a21078a2dac37e8655079a0404bf692d1219639cc68b9073092e127412298bb21da195c4968213230e476c5f591cc8ecb0f1433a85df167919d69fb862f07a219d438f801f0b4a005c2d18db9183519d69fb86fd0caa18bc1e683c7078a0f441dc86751d2a4a2c3b28e728ceb007c3e687b70ffe200ca6f87ad0cfa46aca0a86748ecb007c18782d106020bfc673876523560e6c47388b1181a2d545828b86925b304c00c8bd4919b48ac917860722e91fce86a8361218915b639e87f30bf615b245ed9b725d11fce7d58dd489431fcc519429b8e3a128414d46fd8dfa17645cf46fd878e195445e82fb05a22e7c94993572cda1df42f086fd172e2e345988b8e8dfb32dc6d68d99188e341c6c5825707621bf245ec8bd003e2e7a45ecb9b0c5e0f4446693f7117923368878b9b078e233437f892c919b2334496cb9f25262e5a466cb9d17362d6c34482d10e4e1d344c4895113fa4fdc5c84655878a19545c5476599ce1f343b248bd802e1c7a32ac655078a211e00f8bb48ecb16d4a6f8dc50ffa05d477e419b833606c200ec7372932204400e983304be12b437d4723847e233232ac3c7078a0b441dc86550efa1f4c5d78bb516ba4a4c9ab927b175a2ec43b287228cab0f1432a8bb28f63572c22c844b0aa119561e283c70caa2ebc5ae82d10f622ed49498bad17621c9c9fb8ba72c7617845d58ba313fa592426d47b1878a2ed494985e10bb22eb45d28b4316621e22389c0f301ae130c016946e8cab0f1c1e28b5d078a2ecc3958213079a0f141e883b9176a4a4c5d6985112e2211c2d5876515520bec5b98bb106ea0c1cc20462f878a272c1e683c707a2271c56b860d0caa18bc5178019144519565918019156d18be12b82130e5616ac45b92eb13ea27b4949985113c5183600f89f48b7b41146c945ab87b20f7c1dc93d886b30154a0041518fe60542189c01729bd026e5dd86990136388c2ef8e190bb2385c2f3850d1016387c3de9191136237449498e1b0a264af41878935134d026e5e385df1c3217645dd809b0bce2ef204dcbbb0bbe38648c885d90d3216ac00c809b1c72) (q (ReplayFast.packedGroup 6 0x5a6c881857b034e454c0518f331659002e07580dd0da647ea004d1ff0c0a0a2405e800923f210e4272974f01d6038c49b91fb213624140508b0f23ed00262bd91ff0c0a02f4144836d0d7244d496691030016454c0d3909b23e251448f4832d0011002e05e828906da1ae489a92cd220615ec08487132136002c03380eb256247ec0508b2c801715ec05e828906da1ae489a92cd0e26426c881810909ca5c5c0368b2d00165dda389d10302120a2407196bf2e2e11ecbbb8b2c8d731c4c35c436d910621e44a0888d06da5d3a36bd61d13411ae64d091028c770d840ab955a8a1f143c22691f88a1f025422b845323f647dcc1e83e31071011686b84b12ab201148fd400b88f6127c25281af23f647dc596910301d647d4005446d80a200fc21a8a82814302f49c9873301410fa690080bd088a110421d91fb23ee47e49c983ed0c75053e0718227186d0356ac48906819305ac9d2846d23f64b3488180c902c2057c8fe91e908ae053a064d2cd2206454c084846d23f605ac02a80c923d227c4900814f08ae03520a7d15323e24a941cb83cf08da47ec07f92cd220605ac02a808d070e091c0a59193023e0cc41d48b7281ab47f4223910308a2112c8fb8b2d23f204c44368873120a2404202814f0a6e5e1c340841a81934b348819153021211b48fd836f019210cc22b845908a247f4596941b2f0e14dcaa140c9a2a6143c436890508da47ec07f816b00aa02f404686b923ee032474a85370ac22c3c8fc40c98d7247dc0b5805508da47ec07f808d22a6143c43a88df06de4b34881810923fa2cb421f86d70296550c019802b0a6e5e1ca0d83750492035476c9193237e0fa413789d3019217846a046d7802a29748c9824924011ae60b5846d23f6125c20580330295166e3e887ff0d7a268a287d2cd22062c5c8f8446d8b364b3488181b312d247a48f889ad22a62c5caa1850f0aba47f42b491f90872057c028805502d6052c019802b1c1621cc42e81c5035a426c0738093016a41bcbb9826f08da47da287d1ff00aa4b342cd816b220606cc4b491e923e226b48a98b17029600cc0158e0b2a8614dc439885d10da241419680bd16fa180c8fe81ad0ac2426c8fc91af2f6211ec287459b87ae47cc8f889ad22a605ac05e8fef0296550c08f81210752166c3cd8c87143e158c4f0916d23fd166e0b5814b006247cc1cb92cd220616d42cd919306622dca2cdc5b5048e37b43d683928a8b0a4c6f18de713d5143ec5891f686f7158c2ab833e843f0374431419b91220dec90540bd817a1ae2061c23b192102f605e91530366151489a93a500aa05bc38f40bd851206cc2ef8545226a01543008fef03365b0484d8b55018602f410f90d701ae0974287816f042a13cc8358aa28a1f0a24300819b2d82426c10f90d72e6e17742ef81af22062d5406180bd01ae04248f881b30a8a44d402a8fef0a1e0854309861d23f63b4407591f7037a06dcb8b843d06460cb4198888d112a47a48c9890507f2091c65a8be11caa116c8fc95e11d42106210fc2890c02066cb60909b0bbe06bc8818b55018647c40d98545226a015406e81bd065a0cc48f4919302da091c046965b0b361c7a0cdc545226a087c2ee826f0dae0a24300819b03791b5e07180dd213655b486b419b821209bc0db888d110a1b5c84d956d23e2435c1d8819a8daf04a40bf81b3319915160e4854523f618748fe861523fe14fc8b586010dae1c4e0d281af16c6454a2a2c545035e426c2a281c922d603ac0ab8601036e223444788791d4a1c4cbb980b723ee11ecbbb91f90e5647fc3bd85488e5706943099153223647f2389c0930a9306948a94545839245ac07581570c023fb47f49103020e151484d81b72e2e2234447905710f221bcb5996f9008e141c3e583070f52225c491976b21ae014c38f857b0a5a10f4bca4545a206041c0e4916b01d618047f68fe90e2647f430991ff0dfa26fc0de888d27361decb90971720ae15142a491f9060e1ea42268897124614b46b0822706e247a40bd8cb50dd91c4e0e4916b09a618042bd8625096e1bf60d39152896f03ac4df888d2736415c2a084b723f11bb6aac90d6896f130c25b90d68daf06e440e91028da712d486b46b9839245aa358c1652136038c0db8891127647948fc888d20ae130c79c467598ca22322dbc29b23250ff60bd86130ff260a2161c235045e464c16191be8013440c01d91fd1fda3fa407181bf026a223c1fe8b2d1d4a21bc8c996fb0012003468280b7240211ecab7447981d603748fd84b921ad0a260ab815d226a087e96691028143126c228988b093611442098fef01f6126c22880a11546097c144919323e228246a7826f0c72277c358821f237e11e444d90570b6e4d4c65a805521ae44d47e891030352068c8b591530cdf0374aac45b79fde03ec24d8451014207047f78289232647c46a7826f0b6e440c7e8913502da3a8a2dbcd4f02e63a8a050c0a10e16609a273d6f3095e2824ab64133820e56cc1978132896f0114aac446d88da0df48d28cde88db08b411d91b92d2a47820facd0b19ba342c66b40c1865a08b468440ab9452177438e80c12bd64ccc40a85b72d2209844c081d503ea076401a80c708f609bc05595ef034a0684ad5840f132e496c58688031232443c1f98e6b0e9e43cc6bb90c081574ccc1308b0d078a) (ReplayFast.packedGroup 6 0x18041f1803f00a208d4037890f11ee2a1426b82cf2eda1f6c29b85a6801300248b580c9226a02f48fe815b0a8247e414491ff034206b48a991f12136024c0228865110e0774081404589860112081c00922d647c40d091530206440c4378b17029d056e0819103001245ac064815b22690a260819103017a47f4004916b019244d429f815b934221ec4378887034206b48a991f12136024c58b81dd029f4a948f44103801206ac8b540bd829e47a4004916b019244d40d5910323e20cb47e991bf00ae02f407f8457020502f6004916b035a426c0d09153012606ac88191f1029e47a458b887310ba032489a832d0a1614dc05e87db1fa646fc43a88df02b247ec6729773235e5ba48fb847b070a274cbbb956f044e0a6a05ec00922d605e405e993108de33320a7c00922d605e40649135017a06840d6915323e2426c049814f326216c48fb845723f64a94bb9885703b9053e3fc800922d606b484d81a122a6024c8f880c9226a06ac881815502f20714952838f03ba3ddc444887110fa63640ad83310b6e46fa081c00922d605e40468227019244d405e81550b621f6c50991e9065a5e4c91c40a3833a63ca004c14f23f6028c8a980bd001217248ff8607337d002616184b7226a00248fe80a322a60694881817b029e47ec081909b01c60a2405e83110c0e06dc887867515ea167c5ff801716210c4616184b7226a00248fe80a322a60694881817b0206426c0718289017a47fc1998311064e005c0db910f0b3e19d2199c2c3096e44d40519153034a440c081909b01c60a2405e85ff0a6e1b5a193c2c3096e44d400491fd029e47ec081909b01c60a2418884d7002e14dc7914311829e0b0c00491fd23fe0ff43b49201096e44d40519153034a440c8f88fed1fd22f5c5f985092a0a251c18885370ab2142c8fc855106660c9c608865f13250c460a7876924020b0c25b9135009a00248fe817b0206426c0718289017a16a42d38e9508a611341f787db23ee304416785b71d410b0e8f481032136038c0519153034a440c1619135020e22648f8414f8146454c0d291030206426c0718289029e435c25c84b523fe47e41619135020e151c6ae42c38146454c004971d23f9053e081909b0512350a081c6fd014700248fe8289017a11e40bd84b7226a043c05185a70b6264c4b64853708ae47dc8fc814523f60f8c43f890b2ed9028e23c84b7226a043c026800923fa05ec0a78103051202f43fc920107d2028c0568537028a21fc4e29193048e32d4ab990d6814747c40a78479001247f43fc83e92402028c081828908ae114c22691fb23ee47e40d791030a56149418890d72e6e5bccba1803f096e44d4026810305123fbc47c8871109e5d6cb9f9683046a0b0c8ff91bf0646464c25f92a2862300248fe845323ee00fc22691f908ae47ec25b9135021e01341b7810305123fb47f480950a1e30ecc1e8ca70a96219cbc488f906225cfcc0f44b7801247f47f784b709a911e60a781af220647a4081912b23e1053e00491fd017a426c2738175259a44d40a791e90a9211e42d44549801247f4219845708b647ec7699200829f00248fe84e7259a44d4087909b051202f42a4808b0866115c22d844d029e47ec90096b32f5608d41178537232646fc14d85a68a9300248fe80bd08f202b2273c17f3215135600491fd02de02f488785b11ab2115cadc44b782de1fdc5394479821e0a2429b814f0289040e00491fd017a3fbc08140a3801247f405e8fef0146040e07580e301ba47ec84d90d708ae0282051c0a3035e028c9669135021e0a2484d814f16a200248fe80a302ea02f408196b323f614dcbd1414f90f21bb2081d09b13ae274405e8bd108f2435c02e800923fa028c0ba82890366134c26a84d70206053c5eb8af5011911e6051800923fa0a2405e847923f62f440d7909b16a211ec26b848117ae47dc3b4903d0d5a645223cc00923fa05d40bf80bd137612e48ff86311d2a2f44981926b17ba17a45e740a39b66440a050c49f09ce4b42004c54922061ac48a98d6d0d72002423c91f1036602f47f780a3180206f4b6381b106460cc48fb91930142129420891fb0f5a12dc50f913481471ac42a481b30c1247ec05180a10361028e35891530a92440c00484790af62cb405146b1834e35b40048549220647c435891fb0e261d2c73a872a8d63002405e860928a21ac489a474b801217242a491030af602f4389872b0646514489a958d165a125cb9984108e571524881850b28a244d2389c53724be44d4258854123f115262a486b9001211e48f88289036602f43958c01035e426c3d587128e5706cc0d7872b07be426c3698343226a0a4c4e9810f2dd62d1c42d857d1d7d1cae0d7909b001211e48f882890e2705fc0d981b5111e3a94b75826f13a60f7c1368b952bd64a4c8d546b99ada1ae438991528d731ae40d291028e271ae488180bd0ce61b4c89a8bd1021e1ae488182890b0a099c0d7887921361bb644692c88da70454a2746b9817a19cc00484790d7236cc8a946b9817a19cc36994510d711b4e8f88ab323d11ae689a81072b1a1614b8b40a38012028c436905709721bb2005d5f52ab10026004853723fe14fc89a969b0a7647e4302857b0366002c84d871322a6497c1ef400ba3fe181414480090a6e14ec8fc800b036e223c437853f226a))) (q (ReplayFast.packedGroup 6 0x14c02c86490e66291c02b807500ee4a4c36098570cf5101613c800888072be402c80530c9207ac33e86ad08e6007c28843ef80b2014c6bf42c580ae014c16243e9938e01cc038807500ee29044fb43e5947e16c21bdc37b157e1614550437b8ce615f456e434395a238c2199c3c307a25a1c6f18de7099906663e48772832f49ac0cc819708e617dc40987330e161bec5448a3904d210a43288d53208d0c9e38a8c6c8637352460d4311938634fa167c46b059d0bce2da8f470f350ba638e825f0df50b3e38e86fa85971ea4c6142c38e220ba4bc281d505290a26284846328f509f699e8a1d095e42ea114c3c313ce510a0ffc5e9129226dc78285ba83eb20441e38a6904ba0b94516873f052907be0b180e91b5107b63a082ca83bb4b6c8bb41d18942158ca5c41c78bf2005a0adc4630b85053e887801f1805051e1c58aef033a533a001c04d01c2000a081c44d0c2656b2064c31b069d02ee08a837b0299008e86d8023219e06b401190cf0356418401190cf028e436402b90d500aa431401380752186055408190d1019202ec0ff93f304de056c0e340bb80aa431402b90d52186040c8688023219e051c86c8027005201d403b8323008e21cc42e814f04021034137847b0176056e072815a829f430c02a90c50646011c439805721aa040c868814721b2055401190cf00b2438402e864d21d208bc21d922502b5032602a90c500ae435483081030046433c0a390d901920c8c0a7827d02b70f4c00440c980aa431402b90d50206434406493f2829f016487090df086a0154862815520c2051c023886d10e621dc482885d120225040fa814f21ca150429384cf0b2a106c1f28404829f016487083e3086a0154862814721b2015c86a80730c46105cb9f81ef21d1040e13f8fd08193437c02a90c502aa041c01190cf028e436402c90e1004e01d403b8639019243440ff81030a4e4394bc887f918e9040e3c8813080470164870805721aa0154862802700ea06cc0ab8023020643440ff93f304de18e40e890610b9a32b486181c721be0f8c0a7822f0456602c874800908f61204871815b21221874872414f80b2438486f843504de01548628157028e4364039807700ba4aacaef84810a4e438c872814f0c3a31d42d841c780b2438402b90d500ba1934874822f08764aac23d81c683a3008c08190d100ea009c0ff805721aa031c1458009045603a41678055218a055c02c90e100ba00ec0e390df086a4d320e3c02900ee102a081c02300aa43140ab805921c2015c86a807300ea00f411481d121be077465690c31fa2040c1378873038e296c87141dd80ae43540118055218a418413f8fd1059d074602b90d5045200f402a90c502ae0164870805d086a074483085cd04fe212c7e88ea521865bac0d290c683a3074486180231959074602b90d5045200f402a90c502ae0164870807300e201d403b8fd1020609bc4398cd514b6127c871402380ae435402a90c500e601c403a807703ba430c0e885cd01d23254004802321a23f44137849f19a9008e011849f185907461918055218a0774861804710e6240442e886f0076055c0d9814721b20164870805721aa01cc038802900ea01dc02e929121d20744868833d03da212cad590df07c60a2431c94ff080a100c0a7847b21c6335424090608513015c86a822b0012051c86c805921c2009c03a82012a8e09bc83081f502b6608c3fc90e483db01648708029086a0c420e8c32300aa43140ee90c3008e21cc450803b02ae0164870805721aa01cc03a805d04520744b1881ed14b64d2c830863921c610d4bf990de83bb0c8c02a90c502ae051c86c805921c2015c86a802900ee0d0c86881dd035e418413f96310c7e227c21a885b21be5e6c05d41dd81d2002402a814721b2015c86a90c5079a43741b289c6828f015c02a90c50fe60bcc19381470512430a0a3c32705e6015c02a87f321aa08b48628159028e06a40d190cf218e3abc7884147a0c200e4179805921c200a40a3863503ba10ec21a90e921be56acbbe90d10c720b0a0eec32700ae01543f990d5045a43140ac805d2e51051e19382f300ae01543f990c502b2067486d90c71aae043c0a3888110f6237c44392b503b90c9e19390c3065a436a193c323195907760ee800907a24372179c055218a0164870807300ee14dc2a0854721ca439cb688055218a0164870854121ca14dc02b87f321aa08b40ac807300ee0bcc46e85ad0fb60e0a188d5ab21bd0bce02c90e121c610dc02b80550fe626f4862854721ce150487290d5045a056402e8a5b2696433c30d8a5f09ba136453682f314a90b3e65690c28587015c86a822900aa43140ac87f30586430c65683232e36227446c837e85870cbc144ce83195507be29b854121ca1fe4bac415b88b2089c0ad822b0452436400490d10202064c862854103de149c86f84972add07be22c810103265634862415b8872433c0ae863500720174116934b109621cc752889d02b6149c86f81ef21a20cbcb8d812f0c720034bd0962a83df0924326956f2b5611ec01a95a92555056e02e8635219e057401c884b11fa3a949a588732ff221446848b2f21a20034191847b049202d413788eb040e437c31c8404829f149c872817b0ff21874c1441038662011a064c27f066207ba05ec34f0f1a1c8ca428350808b) (q (ReplayFast.packedGroup 6 0xa5433991a114ca26d43bb876e83eb07d414ac01f0bbe443a12fc5ff0ad207aa0fac53f0e36203c0fa881905f649ec17b87850f020a520fac53f2cce1c6c40782c130b24d5c94988bd10521cc40fa82fb1d8e61bc22c84b115ca097c6ef8ee913320d1c63142c18e36203c17d927b05ee01e414ac3cb0e6a09743c7933d052a2b6c16082c286231804188453f8a7e17645f9453f97ae14fc00f8c19176200645cd453f97ae142400f807918321ee45ab85e917361e84242830506ae285ca22452b81ea2a3a292c7ad0f9e51c45338807311252241c797770acd051e1c5814707b10f761ee87688907118c26b8482878f13c403842d786020e820cbc19716ee2f644d88ba5101a0b5c5b09427078e2f349b88b8f17aa2a6c2ec850d179d0b5e4d88ba504ae1c9c0cb8b77061220345ec929317a618a437f8689106a2d1c93d877d05ae0b4429283b9171e0dd4c268cc729a626944cf8bd512ea238ca4c897f0b7217ec5e74525905e0f6c0d68de285af2f645e986890dfe1e8c3a180090e9a00744c49371120625445ea86bb0c82634c1959230832f2f643a1860115522d1c2f0929317722f4c26b8689171e065c5b082d7242600245ea801d26e1065ea1383c71442169c9b892552152497208dc11b32090006000819685e700041794229800208a2020c0010081146e00086548a2300042de40ab800202aa18ec0010639143e0008a1489ff000443442158002085227ec0010e3d10be000842e89cf000427f427b800209ea121c0010485136600092ba89ab000496544cf800227c225fc0010d5512de00090fa895f000492244a180021aba24ec001222d123e000909c88f3000427e42ed80020bb223bc0011c15070e00081c287bb00041ee446f800236fa22fc001208911760008f6888370004535440d80023dfa201c00118f10fbe000973a87d3000453143e78002283a1f2c0011ef90e860008efc86f700043da433d80021daa190c00119cd0b160008f668553000453a42638002098a14ec0010539063e000818e8543000479d429780024d4a144c0011e5109660008f188373000478b415980023a3a068c0011ce103360008e54812f00046f8408d8002265203bc0011b7101d60008d9a80e7000428d4037800200da038c001011901660008a1280af00043664055a28e44b43049144804b2e7c00f8024809350bc26b8942804b2e3c5cf93f71722005c4d88b8b173a141c2c08025173a2e64342880d0e861b6492e8b7111ea1aea012cb9f27ee2e44a4c963b0bf6053c5c989fb0bc22e32001c7251b1900064fa85df0c1a0094001800109a6443c1bd804900aa1f0c2f58057154e143402940578006443c012837b009201542f5805715d22ccc2f097330d324eac58940578f42000426980030bd6141c3e1860b00521bd44ab89530e5a25447488a250fc62bb44aa8ae680ab0094001800109a62a8456e8acd0a121ee42f480539f96182a024c5d913e90096039805900aa01dc029857100ae0f9402b804915fe016402a80530ae215ec001800109a62bb42f48071004a344c593407180ae016402a805315ee15c202bc05900aa014c2b8861d0001014e000807100ee17cc4fa8a4926ae1784281404980021784524935725c100a6942881e804b1ce402c805729d1000e0128002804f47241b09206804b177c4fa40238e0a0a22001c40315ae000402c805300ea01dc9fb8b01000613ac01185e3003e1b0473c805900ae279451092528047000400184eb00b2014c5809732800701640298b0127ee1cf456b8811000201cc0388025005201d403b8503091e178424b849d1cf2147c37d8023004e1b0c00140279022009401387cd231e1eb441783a10d6a196c19e8320804701dc03a86bf000739e402c805715fe2c9c56f8ac70afa494a000c2c513d2014c02a802307d200040018049225a451464a80d120ae22340da81b919963adc0b28601079a451c7538805052d01261f480010006014c011804900b2015c02980551382228c1e68cf1138d012664a8cb12211000e02c805700a60f4445189c080030fa41f784770bca014c011807300e2016402b807500ee106c00091d123ae27dc07084371fae1c9c1dc88091cae26dc4d988b912de000c00482a10e921d1c4d589af07ce025c066841880070ee416883d1055245a412c840c8003106c029802300b2015c02a82a500120f441e6800122fa45fc6789171086e08b40ac80028003014c0118059009232540ab81b5194a223400082cd041a0d849a6920d086e484220dc0530046016402b804900aa4514899914120ba038421b800907a20f3489691371d6e08b48428ca487d30fa41f7840380e601c403a807713ed0fa6201805300b2291c1f7807108361bdc4e3805700b200941e091cb0426279439c845d0cf60fa43e789ec8837100c4e0440d82ae32921f7c2c500b2014c26489e9081a17f400b814f00b2015439e83ef13b2273c26b9251228a150492a440d8bea11da201c05900a615e2162c40313ea4a4c02c802700a601d403b82c5003e4d5c3be8ee90d821922201c05900a6100c2f284c88807100c029805903d611cc399924d0c9219f420686ad15f215b2206c67d15f201d403b840d2526117c56b86c0881b007459d440388060ee457c805300b207ac239840d166654ac4d98945152e2bb44b98ac6881b) (ReplayFast.packedGroup 6 0x62642998251012604ac0f2827d127a222cba7853d28ba06120f2cb891226259c4958acf0a121e9c1288a3b15a6118c04c86030886039c01c81e50bbe2ce49d441e59712244c567895f265e62642848a3b15a6118c3d380990c06110c07381e52dd2218448f84e283cb202c314850908c60ffc3828acf14762e243d380991226257c4b38ad30886180c495932f3132024c299812b04fa222c0f282270bca18e413782070512212439080a523610a26c4c8255030909f6073891d09c509c60e4821484a314241ff853302c214b2114c50904aa0c241ce88e91296170210cc72508c6120c0ff41e18bd2135c001418d88d62a22092c5df0136007c03c818d221e078437f8629024a2f3c39288090bc22ee426b846303fe25d448a8963090e136cb1282710d1231ba0f0c12525262f4a092c01f024a177c9894125831a01e4407827d2526049410c81e104ca2dec30086730f722fbc148991103ce2d2c5de8741059d0786949818d03c22fba10cc6010ce61e843dc8725101214241cf91a114ca1b6c4da87770ede2dfa092c27d252601e40c687251012007c4d8928d170a3a04114881f136e26d44d9896d1172258c493894507aa14245328ff92a0a16ec0928305061a0c2c0bf846708d2525c2bb929514e232f46de8261107e31344558ef113062a4434682188453007c13e818d17ea01e43e087c5003e4a4c30082891b82094438c8228851301e400f87c5252a36946b78e03158109f600f8079299209f494a8289158205fca9c4289803e2fd413ed293299201e40c68289136a1ee413e42898f724bf478186e884fb180433987a1124e254495e9365201e31a433e836f15de04a42978ce30a123a6ca8e8ec084a3443c2f485090e4a2e1474081251b2a399c6de418d852a1804244807913620c94386935704fa1784949878304a2146c0c685e5162210ac5408bbd1db61a045f8418d89120a5428d832500f206341dc851c831b0a5419293570f0a1e0c94985e10e1a09f43008489003e26c4b4883a924ca4b9c0c681910342069437c9947006e0f641fa82892d92492a28ec5892a561eec4dc867d108a182c26991068a37122414a832504a20f5600f8bf484a34d5c3ce8785252617843008079003e0e7c02983d51c5625cc1dc894707524994605892703420f6c8cd82511ff2017479843d5803e2f1a029c5090f7216247488053133a134c9b2867d220d0c9614a8601091201e4404801f18320f543dc87a10b122fcc2848a6516ae3a44182836f124614bc0948325069e2e0a244c4890bbe2f42244c01f0bc22f5c5ec809b168e01e49ab8785292e4a4cb368bb9179e17a4300809b136212241dc969107524994102818d0322069c01b8289217e48bc13f91b685130a242ff448980f21ee49ab8785292e4a4cb36870d08c617a4930882309122b8c6548cd9136e252c0bf81e712da50bcaf5857715562a4c66986a70dde19f4a6a8cda8a1f210c5bd447d8f421e8c3cf8d3888570e7c5f741e180f21ba40f043d5873e3db475d439f8bd2053a0f0ca4b136e25b4c2a85f1073e0b4437f879f0d1219040f0930b0bb62f3cc638c58873f19cc5e743578c2e146a164c3a109ee034c77b92af05910d1e2fd9302862b1e843e2880914ca0d5c5ab42f78a1e167c2d087f900b247b419e42e78e820b9a144c5170852104cc8f80850ded085e3a289290a6507d639c842a81372aa404d80ab0bb207d410b88090e4a007c14a9293062a07841aa839f05120ee467f92fb136e26d44b189511aee589417b8bb9288a4d941828e8114ca38d218ac09b0e3641043c2927a8513026c949871b04c219a440781e106aa0e7c1dc834705120bde10b81f501364a4c2ef801f01561764407817f034e0bdc74982d1062a3694676439fa9464a04ad188bf03420f521a3c67d25260d541a3927a851357ac14443478efa5d2a17bc7010dfe0bdc5dc8ac11c750c563928f3719da26244c2876d0f82240c28e8641104a0e7c98e8ec085ef1c0437f8e2e842f01e404dc2f70136085c00f8c2085ef026c10b907c813728d404d8bd903ea28d42ef910f013617645e785e117720b0c38d910f0bc22ee42ec8bcf13f64a4c71b92770efa4a5c88785e1177217645e789fb09ae1c04231880b27ee334c393825712ed0b0e6f489fb1dd5026e2ec8a350bbe443c0fa871b0586026cc8893f7062a0bdc4fd92931bdd0c560fa8a350bbe0b0c9fb809b221e64442ec8019062a07d451a85df221e27ec3d94315a52636b217bd2191bed026e2f0809a8587178451a81f50586026e9fb809a8587176451a8bf51ffa07d451a85df221e4fdc23184d717ce51f460542c1846a36c210bc01f0bb2085c5c282c11bf60a546f485090f5207d439285e9024a361a160c217170a17640fa87250e360c242ef910f17ea17a416084630e02135c0ff891512c6120c24384db1d0202c4168829904a22a943ba877109090b068878bd90f52397c2f08d94842f176410b8bcf05820a540fa86890e4a46844db89632c4a11f2160c217179e07d439282952342085c5e789b705860b046f242c383ea1c942f08bb909060a52160c1131b39085e6f981f505820b0c28487a10f721c9440485df052a19cc8d08a650bd2085c02989b5062a13744938e3f0a5d0b0e3dc81f50e4a0a5463d85e11a290b0628487a10f7207d439288090bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x444401d8283240e0afc856813903de47c418582e12bb619c2170c2e132650a5e14b91a8861744449168439203a11ec1859933092e128c249922b1dc6436c49f8a1a861705945858592827348b421c805122ea05943009415027212e41ea90db08f6125cbda92273266216c47f830a8273505425c813887ab481c888803b245a4244080923132d208ec4269529129e64ccc8f8a530c721d0c34d42bf8506481c9669111007615749168569245210e4028917502ca15ac1af82bf0c02505425c90db093e069c8ab8e6323e2424491898032f790afe888922d087214dc15f9933094a0b8689c85f3221d0afe958810905c10a0e15f828305c3069c8ab42838506407450f82bf259a44442ae922d0ad248a421c805122ea059429b835f02124ac4c9984a50be616d4ba7910f127a1fd43d69231082227148d442c18c2a647c3d6910e8507407450f85b5057e05b496691110aba48b42b49229087201448ba835f282a03ec1f3849f034e48c48ab81090506002411c862d289e64cc0198ee6850705b407d83e724624444141919532660b048d442bfa59a51440d842b388860a96258922a8273436c8ba9207012202c4004816301d206d4b13888f053e0a9475291c9016a566c4e940ef8872181491484b1245d029607f85030e8602748568039096a48a425c922f0a8e12ec026901d021e0514440887f1186242c5879227014a481c562800901de039491180c30a561d6491840ef86ba42b401c800901ca08dc32280c305c204e4191923113a6075c91640a5899e023491880090472349204ec09d01de035cab682b30dbe1c5c25c80a5244e0afc0d69174857f0acc1438009013a4ae48d482312ada1c4413784b9245e12d4914829f001202fc90382bf029e36d4302922c857f0024074860108da055c0ae913b0da64442159d56d04ba40744604287aada4074143428fa03a03ac07480dd245647c486d82b32ada0a1e143828f11810ace075849f245501f6094920702c6407419193dd07aa488c03e8879111a442496480d901d603a406e90ad245647c486d828b013e0afc1598a8a87ab0a7c0b183d523920d841168c5f1122442407480dd23e23eac86d43d5853e5a5415a826f07a90fae0ea96952b364b3c137829f07ab02fc004439fa2ea481c0b1803b109e22440b7910922750a5e903901d045a08dc11d91c923e20a5c918439d80a2017426192288677039c06d833a86cf0d9c30c922b088a10dc91892290ab25de21b3c17b0b5216c42ac87f9245210ec918435f81d6037419dd22b0972436a192c1a122ad080e14686471acd05c60b8820307a6481a0b8c3e9245a03f41228171022a045c23282a12276455cb2f922924560adc2a08c3b21b5080e1f4922d02ce0dbc21f8105005600cc0ea83f7048a444423b99332d2a080c1458639064a48ac19d847b0c42424219dd5c3080d0c9685681d5040618e4b4a826f2b990c3667a958e83f30e1c0fc834c86170f8c21a8400859f11ec4754097848a025a151c4570c46205a14bd5ab006619aa14ac7cf0fae16b2148d7b70b510a260ea97808507092c2288101032509f6126829684e303ac7af425188ae56820ebc45307d25d5c1be8249006a075c1f78ec32e8908a6533869f0716149210dcc710c1d079628a9659143e15d2002c0eb0009070e0878b66801f0134119832f11f6011cacb8873001e60aa0c1c7fd0ffe09242d281c301a20f7a0c0c73d145104ae37f87de821b117c9aa40b389f61da200dcc230136006a04cc10d0212170200dc09917121e9c314880b02562f74284801b153a2a646308ddd0e0e079c18483b104aa0794114940705020a0c11c8183016602dc096885b067629f445388c9118a06044b688e1112e190cb0f83fb1076214c1b382a3043508a61d8830903ce14243d388af118e42cc19a87dd0521060e12a83b10612079c38385090f4e213c42d818304520a0c45788ad118e42cc47083352c3e1f741af8db68437198410d4229816602da0c1c25507620c240f387070f4e29f47f08183016d079634786830d16396c7298e59105a3972059c3b1012611a4114401b82562f74284809917121e9c1ff81e50c0209c40f3881b164a33bc00d8967007202cc49582510bbe008470a8b39061218dc4b2853d131509c66518b8901322f740f28271003e3282138c67d0d1232743868a7a83cb19f40f28c8f194609f4a8e8271293909f62d98c7d0a6a42ba138c67d2a3a326433f96671939079638281e704e2031473d89dc82572e24095807903ca328c74b827183ce1c140628ee483cb01e4651812b039201e45c48e9703ce206c590896702fe245c4958554825701e472e409981322e24095895f11da0794630412b813204ac5c441e581363972095ce230a1218a4405828904fa396a04cc1e517121e9c314880b08c62f74284859107fe2b3c51d891301322b4c4af896709ae4cbc49598990a66024c09582710a7614f41f5889706120c2c41e8b030bbe2ce2138cbdd171207943a1850915a615ec14a82710ce50a562848a3b15a61e9c231809909ae110c4898967125609442cb85ef126d07960f28bdc8523396c144c01f1cb907960f285091712397404d8c6111da257c144801f1cb50a26314880b04fb29e46cb41e58a122e243d386291016118c5678a3b12262b4c04c895f12ce110c301932f1256) (q (ReplayFast.packedGroup 6 0x247420e841707c25644002922a80234bfc35e95812d324812005c02f244e004491580cf245e00548ba800b245a18140758537087e03a42724011801648b400a917502ca14dc07480cf245e18140179227087e5d3c49d8891002248a425a8f0721b500be067922f002a45d4005922d0c0a03a429b802f08f6045424b922a822b059407598791d724412017c0112eee48a2008c01522ea002c9168165019e48bc30280e90a6e10e4ba78937127224147528b0f082e489c1f08011022a48ac228840b22ea11ec24d802f2159045629b800b245a10e400a917502ca03a4067922f0c0a5d3c49b8905083a105c1f08b0f244e24f448e800581d6001427184df0d0e11ecc55923082132c3c91340ef81c60a3c85640a18cc64722005c0e902de00548ba80cf245e03bc303922b08ae16c42b092290a6e4074966971d1466455c01987eb2b2248c4913843b03620f8c050828f0016436a077c14f01d300548ba80ef2222057406780e90c4a1584914922b0c0214dc21b801522ea033c9178271112a223423d89052f625db491383e1316103be074922b019e00543128561245210dc02885570ac645d40758601203a045419f92d5035e481c1a090ad017646a401c947881d3005430e80df89e6085205dc16f002a45d480e816302ba481c05d911080df03a407180dd23e242b486d84e9050d00560d581c900de0054067954301be26b48ab40dfa45a44440b085372456110c91786032e9e24e44378ea5021263649588323035a64cc98990ad0b361f4407391af07a65ba423d89d32c7210443278652802b06848ab95430a6e01bc916816b035606b488890ad02c20424a568033023e564491399332b1e037c21f978710e6481c077834f002a65a41ba82a1147a489400440df8212058426783d32462002422380e504722754428401580de48b40b581ab222205840d68d4b215a06848ab80ff2a8614dc90380df002a46a40f78f65086611642289231326605220f7d207245a08f41228249239200249189969009e039422393ea833712d49144167b266123424b8a532eee411a037c1c902d64074a5c85370ac2158c2ab922900a226b48ab806f08ae03fc7b294ad006600c4015811f022a0bcc0cd9111244e10d40f7920702be059c1e8800904825cb48d4823d0b6247248c781ad040a42b413784ec848321b44828b0e82cf488c0b383d683df40740b594b9295a047c0378457149e16c20b3d22904960fa46608d17012e19e4903923123924f741ad8d2280df033ca5c8561245248ac21b89ad00a2155c2b1853702d6407451992cd006600ac08f91110076059c1e8800901da066c9138b0f121e0f3c90380ef02be01ba0cdc453081e463c2d8416790620ea426480f102ce05c60d690ac82cf48ac26480d70e82131c372846b1c6638242d7922709022d22067ca2b019d03be903822d046e08ec11981bf239247c491891a902e2489a067c0cf01de0cec856413981c20a92082c4b92455033e06790ad01df06b407740cf819e481c916816703de455c077816b027248a42b482b32f8a5a6c0829111096248ac0cd830d0902489c1ce81bf10a1066e01c9207245a059cc99839d098606fcbbb90db109611ecbfb413983de455c0498039019e481c916816701de014421c813916564d2c426885b10e6253cb7480b704de11ec0cd92cd222264ccb9698d923520c8c30b956f08225a5433992310c72472433186968337033c903922d02ce10e401c805102724d2c43981ef22ae03bcac781ab222104e60f791570126033c90380ef02d608dc11d92cd037e47c49188139054248aa06fc227047601c422c9230819f03bc0b5901d01be47241e780cf2445037e50f85b50f0a1df4b8f8241289e3e6c1a180312f05033e0cd90db03de455c04a80ef01be017480e8a1f0b6a1e140b5971f054e0afc067886714564b341a1922d222248c40b084470a31037e06f8296857f03bc115829787a647c20f7c9ad01dd066e077954301de26b48ab80f1203a287c3c2816b0aba15a4916922907a60f3c028800924460ea40d581ad2222352c8568161012612e4bb7922b027210349188769075e1d2414f908a8273489cc998c4881df04e4b2d81ef22ae481c8ba819b0c0228aca0a922d01de059409c835f2d3644440d8803b0972127c02e8e6323e20f54848857d246208ec6d841ef82724caa0cdc13922ea0d7c0f792290336497c8ab84c321b6218c0ae969b2221066e0f79229098607bc9148297245a0acc8ba813906be0174b4d819a852f45d4903816303de48a41af974922ae06dc44690570986556486d42838986436a0f7c297240e07bcba49157050644448ba815d007605bc028835f037a06dc9ee888d1122415c4a69747246248ac22d8249086e60f40388e6321b603cc8f8429783de5d248ab8283222245d40ae803b02de04e41af81b7111a224c82b97472ef248ac918983d14b64a4411c90db044e47248f88449056e605a141c1392d3507be09c969b245a10e48ba805102720d7c888819b24be455c0849717326606c4252922d087245d41af922d02ca06dc449891d203a287c0a782c1042a48ac3a184e28337444401d9175245a05940cd9933150606fe9038233052d066e8ba803b02ca2a0c903917502ca06fc0cd8134827345d41af85370aba15a42b5922d245205940288439259a) (ReplayFast.packedGroup 6 0x41c02691eb0a8248a4008802f2e820a92017c0052276002c888810702aa004409888771282009c9168541245201b42cc802f22ea0114ac5407d84720a5a022c377240e0f4c004822b047208c48e49231051246a2017c011000a44ec005975d22210046013922d000a44ec2a092290a6e002cc998581005e0044600402f804e48b4002913b0a8248a400599330bba5dda013c0052276002c888810702aa406c80b80450c0201f48ba802f004e5c5c0db888d111e21e443789a12df2011c29b85070f520c1c1b89663240e2314bbc8335046a48c2013c04500fa45d40178601000a44ec005911102aa00ec0268a83004e18749154027808a01f48ba802f0c02001489d800b2222055421b8445245248c40db888d10f22684b7c8537004d01f60e48045813a48ac002913b001644440aa804d00fa022c2198453089a116c91392292462025c4d085370b4e023402281a122ae06b485682fd046a08bc8d4829b2391011604e9175246248a4913922b000a44ec005911102aa00ec02680a523920a6c8d48235008a34f2052c03b009a08bc6e34097a46248ac002913b001644440aa803b10fe21e4446808d1922030c11c920723e20f4c99b9174811b03ac073817122e901f604e922b000a44ec0059111020e055403e8179102e16c429b814510fe023404b850a811b001489d800b2222055401d804d011a1fe4004923101da111484b40978646001489d800b2222055401d804d240e4f7404b800901da08dc9a597af088a489c0eb923080fb02948ab809d245645d407580b900fa027491580052276002c888810702aa00ec026817b015a0ff41b381030a6e48c4914814510fe4d2c42a82270472436c22491f081730274915922f0c0e053a052d1750016444404e922b01d6001489d810702aa029429b8ecf028902968ba809d245603ac002913b015a5af4002913b22ea002c888922b01d6481c6bd922306c24724720832307d64f7204ec0052276002c8888155014a455c05c81b30362127c04e8d6921b502e6002913b08ae02948ab800b222245d405c82a30a6e142c0d690ad0126041c0aa814510f6221c0c283091102237cabd81790b621f6c07f8071044e134c2bd9017029e0164308920712ae0e0c1b186ca8173001489d800b2222563429b82a2814b06840528537000a44ec0059111020e05540a28879111a45d40d39341215902962d380a52cce17849458e60814b0294151917506be115c056807da40e001489d800b2222041c71f910927ba01f444688792df20d84acd91c8814b069c856922f0342029491497e5244e069c856917501c6115c0059111000a44ec80e82510b4e3a5405687db240e02ec91880270172636c71984b300120c8c9ee8a8715e6424205dd20700164444002913b009a110411d839e814b45d4002913b0016444408385472d6621e4446934080ff125c052406fa55e472201fd22d000a44ec08791eb13f2099a019c84110f2099a005c1ab0015005622181048017002c1ab91750016179400a81a522ae06bc8568033245a5054002913b007e15042589228807f038c0028f1b227500ce04980e30072001489d810f245a055c0268bd1221e5afcc1c97cb2e4206dc29c857f006622345419227110a11fc1fc8187030a20dc2dd8255061e082c0f181d2806748b4002913b0a6e15040089228802b002c3098175000a44ec8ba8157002a06940d79157215a038cbe581b70a6e223c6dd82511d4a489c528922a802b45d407781750016001489d8157009a40740819229002a16a46dd85a704a210cc22d9227245648c401f8045235202eccc19206802b45d4002913b034a455c0058175020648a40ab85371e2221ec43f81af1d4a242c8568093140255ec23d85b30bc64a4cc8a8108801745d4002913b245e002c30086070c0a48ac9168457034a18c40ba85a922ae14dcab98f11035e436c43d90ad1d4a280423d8db52cce3322005c14f22ea00bc002913b002a5c840054015802a00cc29b922f000a44ec2a3922900fe45d40ab802f036e224c026806f150605d4002913b009a407402f8027246208ec4e29207235202ee45495d880ff00e40d790ac80df05d40139231088211149138a6f2455009e002913b2ef24abc0134033800a44ec8ba802f2736002a00ac4fd000a47ac9169175000a44ec0ab836d1e22002e0d29156800b033c00a80050066002c037862517a101be005801501be00cc0028bd0801700cc002800b002a45d4b4d973d22223fec8ab4033801600548ba80cf006648ba002c00b002a45d4067922f000a00ce3038605245648b40b78250800b002c00a9175000a48b40b7803325163a542d48be108a6115c22d9229244e48ac9188051007e5cf40a680bb22ae00c44ff821f047208bc86d91f116ca4722019c005245a00548ba802f00de0d24226816f001600548ba901d2d365cf40a6807f2222455c019802b023e04843f58295240a06f48c795f905e60d549ee406f802a45d40178005245a05bc005922900a201bc91584372d365cf40a680bb2222455c01981b7112a00ec10f888d112611ec54190db120a2474c58822709c6489c1f18481083242b43438cb508b648c2037c0050c3a48b2017c0eb00de48aa002c0150af613f400a917502ca15ec00580cf245e3ae4887969b3266004491484390a76450c49b893d120a))) (q (ReplayFast.packedGroup 6 0x1f407e83d307a2001c03784531eee100c9049237246648d40af837700a206840d6915905fa42c2003c1c1011a01f407e83d307a20fa4150827d2412343c91d923724660ddc00381ad216101166fe8dc5008a2e12049c097003e4a4c049808d03920f4c1e882d10382026c2f08dfd069601145c28c2f0f7e094c04e8077014219f435287b71a19028604b83d107a607240469293003e026c2f08dfd06960114617809d038201dc2789106813b37f495b8bc52196093420981ad0696619c3ca4097811a0f4c1e892090016023403e83d307a2025c04e832d16e5025e03e832d02be024c04683d1012e0284052959b16be46b401881cf046652b489e923910e621d445088df2bf60e14137811300410296196815f239600bc1168213135a550c8ac8b1710ea237c1c2811308e102869b8929d2396084c5c04097811a0f4c1e8809c8127023403e83d307a2024c0058097013b1c8c019802e812f0cb45ac4093811a0f4c1e89208811b03f41e983d1011a024c04b800b013a26b4a56802b023e035c1d491c322aa43641cb82a716b902761e883d3011a024c04b927f226d025e5af929d2d224dc47ce8a4c8127002c17282eb053e0f4c1e88093069e37143c688f51abe027474e409385ca023403e83d301260cc48ce807f304a470c0188365295a44da049c2e507a60f4404b881901262cfcb4883ab304a067c8ce827f2149025e17282f103922e0c0a78b8929664a645b991ab1bb200640cb408d80fa0f4c1e8835d011a0b94005832d012e02845779691075660940cf8b3f225e09fc83b40a187a6023403e800b065a025c17282f106ba0724050942725324a5c3c6834f170a054468e8d211a32005ca0e40a187a6023403e800b065a025c17282eb06ba07244f08093069e0d2c6e281d911ea0274050878d05d60f4c1e88e770572088453381c128e60c448a340a1811a0b94005807d065a024c17583d31b8a0d2c1a781d9012e0d741e88e77044207040dc84270d4202f204ec3bd1845025e4d6954300660eaca13809396e60ef45c4408d80fa0234196800a811b0d6c1ae83d307a20234577969117862d7c5c49533135a44ca046c3d307a2024c1dd8b4526e22d6494e808c81270f4c1e88b730e4602360198e7680fb01f404683d306b6442a03ed10107a2445403e83d3006601fc002807d135a43c41cb83d322160f440ed9327069643fc1958b72811b0f4488a407fab360b94b4a407d87a2445487783d31f5d00be017913c80df482491d87e1247d01a61d4831f295901166028dc8807f1e643c685730ab500ce96680c9295900be1b091ca802b1acc4014011897614aa005c011000a03bc8ba4005804e48b4002913b001647ac2a092290506009c91680052276002c2a0922923d604e4008400b8022009c002913b001644440aa958d326606840d69157215a039c06d922b21b61884228807e8023009c91680052276002c88881070022005486d8033282a00bc2be81ad215a43e4133402f800a44ec0059111020e05540988027245a001489d802f0a8248a400880332456180c9178443001644440aa803b009a4074439934b007e481c099822d046e08ec8d491c923e248c40ea866d0982080c25e82af0df500fe002913b009a002c888803b02aa009c91680332456110c439934b005e15049148537002250541e98009047208ac03792308067005486d8027245a001489d800b222200cc01f910d245100fe00a80110c02009c91680052276002c88884b1245e47ac302917501fe059cac640338022009c916800b2222001489d85830b0e563200ac011004e48b400a922f0c0648ac0198439033500ce013922d002200549178603245603d43029175000a47ac89d800b2222055401d804d006664cc24b9591007e5ddc1f088412f1e48a2019c027245a004400a922f0c0648ac07a860522ea00148f5913b0016444408381550076013425a9229008a2c3c913803f00650116002913b00164444083815501a900fe228808c802b009c91680150022009c2619229097248aca0a81a101e2009c916800522761504005911102aa00ec0269157035a42b401f806901161154022923101ae00b403e8841120a0874050841c80fb01f40df4069807e0044013922d00164444002913b011a041c0aa803b009a024c428806907c21402046c227037e05dc038406980766054bce4045853e001489d800b2222041c0aa803b009a115491883af23e20f4c15d82b7037e30f4911403f804e001489d800b22220554913993309020c32008c027245a001489d800b2222041c0aa803b2036405c008802f0a52148c0229229087200fc438887d1276605409795af0b2e0c1c6638a7906ee08d49de403f80164444002913b02aa224448d803f036e45d201fc027245a0114914843900164444008802f000a44ec083803f245618844ad403f864a009c9168011000a44ec01f861712c100fe013922d008a48a421c800b002200bcc99800522764444083815500760134917803f0386436c271826700d221fc342934b2462232c0df4045804e48b40058011005e64ccbbb847b092e48ac221808d2bc6009c91680052276002c8888155007621f449d9815195601142cb408d8016009c0179933245a5ddc24b922b08f645d42ee8114805f001489d800b2b1a4442008c027245a001489d800b2222) (q (ReplayFast.packedGroup 6 0x1ad49f640fd879e499207ac8bf0aee65e476180b9042a03d2077c5cb0bc501d602f87ab00be5f3c0ce985e80bf098403a878d24ca525c2bb805f32f23b0c6f38de307be5a1c0e483331a761342075c41f0f2d01d603a805f03560f7a03ac26132f23b841498de300be2bbc1aa87af0d7601d433480eb295a002c8a58009242e4784721912081d70a4c7708de304c265e402f8aef06aa1ebc05c8d2680eb0f7c02fc0ef04c265e476180b91dc20a4c40a97d3117e49942bb83b9079e017c0ca819101fa38140f9834504b203aa02fc2931dc2378c05c82611d8665e407797d3117e49942bb805f28a21f6403a8211322a15c203ac0ef05263b846f18de70172098476199792fa622fc932857700be1f643c5877d079e20540ca86690322040c702855f03e601d2081c4fd0bc5017e45f94972b360f3c3d787d701fa05eca8d805f0ced03f627e80f481df378c1e280ee81eb06542f140efb296528a03bc17500ee116c17f840306023ddc32440ed8bba03ae5e48be918462fdc5ed9247183503a63798c2281cf53141d940df88de13f206dc7d9131d035630e8621042903263e692148153072c0e6800509421da2039c5c500e5025e275991e80fb1ccc054407587ea00da034c38b00260f7c05281a1005e0a7c1e58317021a15da022c0130f5500be017845f005e11bc9f083cf0026200c57a93f7102d00be00f8b9f00260f7c3988013003e4a64190904d27c20ee403a80970f9a4ce403e867d1a9e1da4064836f07160e3c03482a9061e0e6c47288c7008a03543ce802e81ab2e1c19b812900dd0116009876901f6011204bc0c90e624134009801f0f560f7c8d590651a9e025c067c0fb07cd0326009839107bd01f65ed8c0d17922ed45b68913330e1d4a03ac01327e101a68268846805f1f346068b87176a16fc5aa4013802600749f0401385fe004c0178005060201a43759551146100ce0838fc8805f001418082ff006601a4375801f005e01d455d85e3014a399497a407580fa001418082ff006601a417d82f1003e01d403b82d723064754401876127f63ddc22985e30ba21e1c1118207018a077c0c78033014a15dc97a40c58f0a470203ac02f0026001418082ff00d20bec178801f0112178c03a92f5032a57ac0d882c5043a55b4c5085c727b634dc0f54075800a0c0417f803300d2007c17d808d005e01f40a781dd00ea1e1c10391ad222a48241978b86811b0ee4052402f85fe00cc17d82f1011a5fb4564802e811b01f4002830105fe00cc034801f002606942f180a525ea0b14af582f1043a0e542d981af2d361bac062875b05ae02340a981751976053c02a83f30a0a043c73781891112221c43e888f028644241b090c8818b2b243b0813d023215da03ec2ff006601f409d81a5014a00bc16b92f50ec263ca03ec2ff00660bec03e40c39026079204bc38b012d0236262808c817b00d40fa40bb847a0a6a05cc8151d25021638280c480f7021403d40ad88fa3a02052c3d7000a0f62050c809249d027655e91e2812f0bec84f409390162992046c0f3151901fe3f990d880fb371435691c680eb02242059915006a60940fb4069819a0c72019c2ff0602001401980cd09f900ce18080590d6e01d43b091d507220f34019969124ca4c9c3c2878d0f32048c24793fb032200da019c0750602016435b839107160f3417882fb003e001403f807d011a55b40a7803300d2040c324408d8d6e1d84375899680ff0e441c586eb003e04f44548069029d01f618080590d6e01d43b0838b0dd60bec00f8005132e01bc019407586020116278805880271bac17f82fb0602007c002835909fe1f4425b801300b20e4435b848f214601143ae875708f2112c556928914864b54037ce0f036101163e8830105fe12dc0098391091e1e14178805926d24a7435b90a3079a502417d84ff04ea0d6429b801f000a1d84932804500de14140ee94150042003c1cb8f9680df1f6c6218f4f243645cc90e919f238a48840b280eb007a08d402798f880d342540ee4045a8a2108c2ba4013800a0f6418082ff096e200c1d097cd05e266843ad875f0eaa1ad43e8940905f613fc13a86eb008a296405480130df21332022c2ff060212dcbe682f1100666841d086b50fa2502417d84ff04ea1bac02289a925ea01a41d280138026077c03a406986020bfc25b880307425f54022898d25ea26a43ad86eb0eaa0bc4054875f0d6a1f441ac85772bd61be4135825f006e0fd42eb9138808b0bfc18084b710061bac17883a10fa25024002856902fa242425e85170796004c134826b026e00da019d1ab119a053a007cc4f1b120ec4688400587a600cc00380050356003a003c5d9024900160198045000a001c5b88b8b07622d02022c09b0067001c5cf400f9982003a003c1ab000d00be1508403100500569638e7e801f4a4c5548dc4800f01f41e983d1011a001c5779691002a00149048ec9227a39fc0ed8b5f056e01fc99390dd235a067c858986701b6003a00ac9ad00d1001e0038093038206e4175808d00fa03f41e983d1000a48240af832d008a00545c28033227a00bc91c835110ea1a8446f923f04760e1200ad20920561acc3d6801503a2114c7bb802f05361962022c08d07a6001404982eb05ca001c0228dc5235501161e983d12526007c0224007812607040dc82eb011a) (ReplayFast.packedGroup 6 0x614017815e833f0ad496795eb079506762e9814e8337127c0d84197832a04820c7c22d1d5106260108113001d061e3e784bf0ff904de1d88136830b00547444183879220ca0bed45115d6513a00ac3c5106600520bbd2092cb644f200ac13d0fa61f543c68811078a04d4a4b92652d220ea4a6182250dce1bbc0bb8015034e06841ed824b02aa2bf4163830282ef0f14a7c4171824a006c09781192426043209ac3c5294503ee07d845700b101b6036832d1966163c09a416b839213f2074c45b02f601c2003c00701d103b600380ec80df001c037400f800e003a0b3c007063505860038e3282bf001c59e415d800e1bca0acc0072355055e003885e82ab001c7074153800e462a010c007004105460038e9c829b001ca024149800e27ca0a2c00713dd050e0038be8827b001c5cf4139800e327a09bc0071c2504ce0038bf68263001c5da412f800e3052094c0071b9504960038c1a8247001c5c34121800e178a08fc007179104660038b54822f001c6064115800e2f6a086c00716d9033e76a81bb019e477a084c0071a99041600384a68207001c62740ff8e6a0e84176876281ef001c61140498afa179c02440f58f1a1fc41a740db8bee55aa056d23b247a18148bb409b91664c7204cc7a92045022e380808a812f19cc56140078bbe001a042c5e5085d006e00d8c1e81070a2c819405388866052011c8d90709007e1458245092240cc55d88590eba126c84c401982ba5874b7c40078032001c0114019800e006400d86e10bb2007c00380191032020c843801b1562014c6f94083803600640038ab10f72007c39284d70e021b8433987790106389c63d86dd0f661e24cd68c068107007c003801b00322ac410c85d9084101e62f487b9062a653203ac1e714ed006600c801f00f2420200cc5df00ea021423d80790036007c407809b221e4a4c00c966d0e1a1cc445e9859015a0ee400e8829130e1d9c33e962d155a020c3398b31169e28dc9fb85a681072f4c31480831b9a0ca47754083968e544c5bb401980f2006c00c84ef1735006600f85df010a443c00d8083003264440cb4019a5262e5c00c8bd28107007c2ef808500ea443c00d929300f20b0cc888bac80eb177c2ec8083003e443c03a809900361efc04d80850e0a01e45e78d1b322219cc00c837518a637e40f398590fd2007404b4099810a01e400d966d0bb22f3cc8880191bf101d60418085003601d4b3685d9179e64446d74075813601e400d85d91b06311c03a8d1a810701e404188f5172e006c2ec8e21179d020e03c809b0bb24a4c6fb80831aa1025e33e8986810b01e4011c5e11772007c5a1401b803e178404d92930bb2008c2ef8c01010a036c5c280970132306438693570e661df4ca380f500160ec462e8c6f169e2cc431785e9003503d65e78e3519063d4476240998136036c00f8b850046176404c80751905026600f809881b7036c00f85d917e9036e00f966d183202662ef8c010bb24a4c2f08bc717b2302c23184d728fa399c5f393f72519021600f8bd9003e178404d92930bb2177c600800b18162d4c0028bf5178e10140424097a7ce59d41ef4023803e008c2ef8c008047007c0038de9252638343d285e11bb6026c62b870907fe17646fd8463010a079c0058b85076a09cc13f966d11e254b460c88711222135c10b932f0046026409740538bd2014a041cb4f00eb0ec4005404580e6025c0419179062e15dc02284fd2cda205488785d500ea383a04bc083062e01cc8bc85770ed241ac2da8815034a0d3cbbc85530abe3aca041c0970276036c04b8317069a16d404181a50aed036e04b83cd034a533a04bc3170b6a0d3c1a98b0d0712020e26c856e80e716d404b808301ee0c5c07a83ad01fe0d3c1a98389070e0654c2f85772bd61be4100807301b613644ef40ff89ee13c407f813b00e103fe18b81ab03f103d62da935709ce4e1204bc317078a029462a91ed07120f1a041c4f7062e020c2bb8097020a07e204bc0ff078d020e07f83170b6a1be4135826104d20964041810101ea136403882011dfe0d341a98037079a045ca67408381fe1b9c377810902060c5c07f86e70dde09a4084826b01060e1c1a68ae1012e00da084c4590ec504160ce8b1b048e0d3a04bc07103f6025c28b40ff871203fa07bc0f7071a03fe09d8aee81ef0e2c07f80f70742200a07fc0ff008903de22b831701ee0d3c0bd8353048e040e27b807081ef0c5c0ba810301ee0f9418b8175020604149aa824f2069041618b8577033a07e2081c0f5080503de08183170fda4d5407b85768207040c07b98f282070c5c0ba85b502b2094207bc19d008903d61258cfa81df445419891ac817345bc57d408b88c6135cc8181fe80eb1ccc583405fad224a3a01fc25d05321b8c2a24035806a017c0bc80f704c219a40e4819f146615dca5f803f0b4d017e01a826100be067c2bb405f806a017c1e7819f2501017e0e48785006a0c5c3c68261033e0eac99396f30a221ff4055829d1c0e092461a403584c202e4761805f01ea01d407e80350c3e178a01ac2611d8602e477082930206041401a95a3117e022c0c185e2806b098440a85770f362484077859d0b46147c0c180351bd904163fb83de82071fc41ef40fd832a0b1207ac2611dc20a4c08188bf01fa0984770829301ea040e1ef805f04c2)))) (q (q (ReplayFast.packedGroup 6 0x3dc0a785eb247a4d7c2ff4043804a04f41ca801501ee0f040a88123060e043400b802f0286010c052801501ee0e3c3f880cd00b2053c03d81150bd604bc283809880870bbc06981ec805f005407b8025027a1f1440a80170a6e1f4417b80570b3a167c0928123029e04540528059060e1ea43fc87f7023603648f6809303a204cc01783c126be0432017d1151d3e44f409680050dae45da012c017002a03dc098813d0f8a0ef4052838b071e0e443fc8123004a043401782f70b3e12dc0928a2702b203448f68e9e805f00bc0a78025021a005c05287f906de04c409e830f002a03dc1de87c5028617ac6d389b511a20da401fc209240a0412017c025021a02941c58123002e1fe41c7836f026204f400a80f70b3a07240668143022a141c3d480a1025e00bc0ac82f907b500be18783bd0f8a63dc467926306d10096052838b0246005c3f887f7026204f4017811902b20092017c017014a1fe41c8838b0262005407b813d077a033c172803f024a03ec74f4025802a03dc1de96b70b7e04948f38116802f00bc012801501ee04f41de813100860f0408680490772005c03a96912d3901d6a4b83910fa21e143cc87fb0aea113c0dc890c8093009400b801501ee050c0b5814f0bd600bcb2d813d077a0f04098810d292e0eac6cf8e690c4d00be046802582d600bc09e88030716048c183801501ee005c097814f022a3224099804902860094a28926a804b00bc3e887fb0f5a045c8518025002e04bc00a80f714863af4225867f024a004c3b44049901217ac1658e84805f009400a80f7002e04bc33e86b70d66049408b813d02d6053c8058105022a005407b86ff0f824bf44db896308c213744d988e312da402c107899b0e5205143d289132076047c1fd94c70a02046491d8ab9078660d40984025827a005407b8017025e1ca401288030d6a19f4017814300923e844db896f0f8e041403a8123012f49c41a6813b049201c40dc939480eb005c0978025005e050c00a80f700923e844da8809060e0b2c08a40498286005407b85eb033a001a017c8030cfa5f5400a80f7002e04bc39487c10fa2538475e87ff0246045409f877f0f5a0c1c46a8117021a4bec4db896d11da244c08c8a11023d009600a80f7002e04bc39487c10c560dbc1c5839100b2048c18380250cfa1fbc3fa94d3021a00bc02489b7136a25bc3328415022a030c365813280930e4400a80f7002e04bc39487c125fa209c09286eb01be29cc06d814c805f06e433e801501ee005c09787c1028600bc97e81250e660b22017c01501ee1ca44db89b312de238c3e3820901a60b9c01740258716048c183805907220dbc00a80f7002e04bc3e08025024a4bf44da89b311a2238c1b48209020a0b9c0dc80d3005f07b408c961f0261009602c839109ee0cf200bc01501ee005c09e8115005e04c41de80250a0e54740a1402f802e04f400a80f70f9e1fec08a87850092050c283802f0049012600b951c808704f400a80f707720f040be8265021900be1e09497021900963e780170ff61eb408b862929ce048c09e8307002a03dc3e2880306de1e744048801303e26d410492fd27b6049200bd4e70246005407b867d0d461a7c0928117002e205409e87c5004a4bf44db896d11da046413081151226047c38e925a804b005c09e86a9002a03dc1dc83c1021a1cec012839100b206e497980f107b5009600b813d002a03dc1e0841b0219005ea73812302620c2434f81170d46049400a80f7101204f43e283bd25fa26d478081150a0e14240a199ad0265005600a896f005e0494012810d027a005c021812f333e4c0c00d4043a932005e09e84f5029e00544b1802f024a00940868727002e012439b80430bf617f400d813302861efc2c2880b0a1a01d408b86ff0d12144c3a68305061e059c09a813080eb00bc092814f003627ec08f801512c6009408680750cfa3bc408c818102bd01d60178125029e27ec08f8715004a62ec2a8959b082a045432b95630f420fdc4978925012d012600b813d002a25bc0178125004a0434097999f085a006a00bc13d09ea00544b7802f024a0094086872710220f1400e88290012059c024812f020a1f24ccf983f0cce066400d81170cfa1d2420a87ad1dea032463a8dc30ffa02ec8eb801701f6154c0e38a07079e02bc0d84049803a20ac41483c509ea053c024802f004a00240b3810d0262095c4068015024a1c9c9fb814300ea047c23189fb0916006c972811680eb02f4408846b018e0ba414998332b3612c421297b92b562b6200ac01509ea053a00ac015005e049403a84d7023e11ac39e84d3004a20440ab801d022a057c9fb80090286005c18981670e9215f4174871d018e0a4c92e97570951055e39e804302bd0056017812500ea135c08f8181002a1cf44998025027a0f14bb79959028604ccb329691003605c4765946e80eb269403a85e50306055c09e418584124c740824157802a00bc1e294ed1af2574c00d81570309060e03a85e5030604cc2f3942502850616c4e812283070d1c0af407592b24fdc0a19279022901262fd8132804b00bc0928025023e01d400a81830792540c0a79959028604cc024811480eb4a640af4025804a509c0a14025804a4a6400d40258f7a20445088119005e04943ed802502be0634a6487150246045c1ba8074805f) (q (ReplayFast.packedGroup 6 0x44bc04bc361027902561ca826f00160ecc477888f2bf901a6005803d065608cc1d988f111b6227c427838500d207c4aa484330fb61a3c0e786390d8a53dc8f0408d8016434419583b311e2227c0349549039e53dc86a407b8016458c19583b311e2227c0349549039e53dc8b4406380960f341ca82f905ca09bc024800b003a00147d580d700ae067c0478cdf00f6018c041832b076606c447892cd11b6227c1bf954919e2038c8474083a2c6038c844407b80f6020c8b181632ec1020e19583b311e223cc44f885d2a9202d4847407b9d4a23bc05a83b30656422203ac1a3036a062c02d4069865608cc0f4405ba1a25c148444059a29e434489890fe80970b9400e83ca80930f34002917100960124852805721b203740da888d20ae19bc0d3915480af0aecb794049879a016489b80b1000a4b3402b8049036101661e6800522e2012c964888d110a007402b90d901e63eac15d91a301ae45541ca808f1fbd015e1e6800522e2350c025ccb9259a3ada024cfab21b1011e122808280871be437786e709362b52020c495314100fe8b891811a0a461201ad11f0c4e562a017c01501ed009e0b281b722c2224a012c04500e602a200bc0f70e5a002601280170232005407b800700361ee4086813d07824bec4da895111a2231c00482d305aa04240058279004e00bc1b78375024601cc5779179014500be09e8015000e042408680f70782006c3dc92fb136a231c4688951004e07248078114804f001c00d814502920f7c022836f02461e8c183825b313a286419c836b088e2abc08398873239009600b810d002a03dc09e83c1000e042408c825300361ee4404814502920b4417f8005008a048c3d18375060e234c1068025079a4bec3f39171200626dc4da8165117223444a889930556096c3f2853902220374223991c804b0294b48839304da05cc077800a802f043400a80f7027a0f0400381090232094c00d87b9024a059c0b892fd0e06002467689b7136a001404386950d2622e44b18951130639243a8820909a6005c091831703f240cc012836f079a0dec858814302ee05040254025827a05140a48c7719e23adca60401786ea28642bd84fd029e0fcc1e681dc800f005407b8017004a0ee40178323006a046400381250e4a1c0c0138159078604f408681670f8a59dc129800919da26dc1e680050cfa22e401f85aa800f00d40178007004a0ee400a80f7027a1f14020810d0e5a011c4138043136d011e00a83cb01ee179407e814c808700d408c802f002625b4021811727e2047c40d811480871ab4385897c808304f4183874302320ee400a80f7028a052414f83c323ce04c40a9811704aa60d4a8981e70e0e239c472896d1162231c933940705020e64220823906e60b7a01ac017006a004c57a871127aa01042d0804323be1cd47ac80fe8087001c0a78025077200d409e802f002a03dc08a8c890266280c1e54041806a004c38893d5025e1bac003814f004a050c0209997023d010600a80f7077217ac7d089b3128a50bc099847314062cda01ac007002e00bc01a8125004a15ec09e81150646053c1dc801501ee32241e581330156065408f82c509ae17941f84035802e001c00a812504de00bc0a78025077215ec07b829f05ca04f400487c5060e59dc4db89b51372258c4688845298e047cb1284d70472184405f986105b900be00a8123005e04341c585b5002e03dc02083df02f2071401a81871dea04bc33e89cd02790106091802f021a01a40928115002e001c00a8027029e00941dc857b01ee0b44020826f05ea0be41db84b711e2050c43887c30bd6141c64b86dd136a047c493893104c6153c2a68117008e1e9437f853100b633b2020c2d1000e0054017810d00d2049401283b9002e03dc08c8087178a1c0c2d482911dea19f467687c1013604ba017c38b000e00941dc8017002a03dc14f8151027a1f145708a33005e049497e89b311c601043d586c905760ad408c807f19e2148404a8eb72c4d010600b838b000a05e40e280351dea116c04b80410f261e641a081a913a60a4c08c4035835603d2017c5b500262bd43d5817905221442003c025000e005c2d185a5005e034408a859d02860ee400a80f7324251b408f8125248e1a42003c0170b46169401780d1004a00541e58035000e12bc0914007802e005401283cb027a03dc086872d0b3a050c08a85070f52028409780430bca03f40034043827a0c1c00b859d02860454283801501ee1f0c01283b91012209c4da89311e02520408b40358c3600d2017c02f002e1674012801500860124314862b022e04bc11487cf064e3bd41e58d632911012608c802f0262095400b859d0286045428385a30b4a009400a80f7027a0f2c0dc9007024605643d48f2a8087005c3fc802f0b46169401280152a4606e41e5402f802e16740a18115002a03dc3e1802507720f0c086872d0ba604cc0ae943b0bba047a012c017004a051c091802f0ff20292017c01501ee0124086872d008600bc0a1813d0f8a015c0a785eb104e26dc4b1805905a2004c092923d09b617fc02fc5d7023d016601283230092010c00b8059024a3a7c00480a502ce0e3c07d805e80b32bd43b480a509ee016202bc05700260f7202bc015005e010c2e980ec8093005c02485a50b4606e4b274049804a010c0178143002a) (ReplayFast.packedGroup 6 0x43dc03b9181287e111c969400f8032001402492c50042002c1e6829f07860ad415d8041004e00ac83f9169219e003c116832306fe330c46b4027a58a009c03f813c80834b1489690c520ee0244b134027827a589c1b08091211d00660028049258a002c1e6804300320a7c1e182bd05620ad415d813d00fe0374013804106c2588c0a9962722a200340d18e3f2201010602e8005258a44cc8a2822d1ee203740da96271126023cbd78041227d009e96280451ee2009a022c3611fb6009eb13808f1529006602180210092002c1e6804700ae011400c959b00fe009c9ce801e804f03740098005004e0d848eb9109111e22444379239220201dc27e91dd0c1202e4600837700a5009e02e8005258a44cc116802700aa01dc87781a7065a39048914027a28a1c2c694913f0c9a4cb200cc021008e015c0228013008601240058019218a3dc406e801f2c8643f4899822d004e3aa419191950bba443a013c00500aa01dc87781a7065a10c4af440198042011c0218049008a009c04f81a300325fb400f97bf0efe65f200cc005258a325400c9109176e430a013c047009e007c64a96bd004e006403b90f0804f3254b5e915b008e1d0c002804b06464574282919508f6009a00fd7ed003d013e79f8fa91f09012e64a96432d7a43f48a88505031d01161e681af1bf9010e0028021079a00ac09e403d847608b48c291690d3a43f2015cc2719e10086024800b003a0f34002804b00423e948b1832b0466013c033806b005641fc02c90f7007a011489681072bd233c411f82b516be076c111805b206600b4397917f008210f48bd403d800a00841e6801d0092013c033806b005641fc030800b22c60cac01e8fa5230200fc221843f087245fc8bd917d00860fb424c84aa808b01240028021079a016400e804b009e019c035802b20fe03e42198fa502de5c740dc8071008a09348bf8445230901660028021079a0074024804b009e019c035802b20fe03e42198fa500b2018c678823f056a2d7c0ed822300b6345c819802d0e5e45fc0ba80411391018e00280210092002c8b1832b16e2001401083cd003a0124027806700d600ac83f80f908660d3418c94f700b233c4031813b049a01c202cc00500420f3400e8049009e019c035802b20fe03e403084330016458c195803d2d3605a4038824d230a00fc21d856122f900ae8b1823300160cac13f802b11b20dfc1c287db00f60e540899080809f001401083cd00b20d341a5831929ee013c9668cf0809f001401083cd00b20d3418c94f722d2013c3cc834b319601248b1823300160cac01e804b020604ec13f907f01f2018c12682a11a8a09f4038917f1176116c867918101c24462031c021000a002c1e6834d0696458c18c94f722d2586c02482330656461477a806306fe4b34962406391ae2364452889d141604a202cc049000a00848b1800b0656048a010c049001600841958123079a0d3418b801d07960aec02e805900920084119803d02c60f341a5934d086604ec0dc40598092002c010832b009600741e680d901c601647d582bb2346015c06b819f072a205450280a7158a12e4bf684b5097615dc16290bf21822d3433b8317018a03ac28786d080b7124411f81db10b240ca02cc0dd0096002c00e83cd00b20f2c09e8159056a632c1a5813b029601fa02cc00524d2012c64a849101ba3cfc06c804900160084195801d079a0f0c02c97ed218a43a402d819f218e435403f863b0702220202dcf3f074a0e8c42c834d178a021c5b88d1700fd01661e18491259a01141d293a510b2021a022c00503362aec06a8bc525a100ae44e8ea5065609fc95980b48043012c024800b079a00848c4802b07860aec868809700b644bc0b48074805700848c4804919be012c005801d000a0f2c0418063060200ac04c8005008a004c04180212312013c024816300164b3487f832d170a0164b8e91b509fa19cc03680c080571d0c0278fc11f56015c56280d7229e42248d9802b20b600e48979571146646d2031c08700b643440798fab01ae453c015905b029644ba02dc0cb012e44bc96693a500b100860248163009608fc15a8b5f004257ac7d590d100b640cc6a1908880b70ad41e687230412016c024801d0772004c00d82d10d9e018c1ba813c80c72d6490f872d0119008615a83cd0e46082402d804902c6012c005801d07720b44010800f0f8a018c009806903122d74396993d011b094c96c4069826e2e12031c23f04120b442a19033060643448448101012209dc8d9962714c24a1a02dc04b001600741e68063072a023411f82b524862d7c0c480310272004c0348543206643fc2e68c6b00b5020e06e808300ae4342046d1890092012c0818361225e018c1ca804b00160f34966807586960562031c04b0092002c00e83cd00c646240818361225e01d41e192cd069643fc1968c3080eb040c1b0912f00160f2c23a92cd21fe0cb459f4063879a08fc15a9243041201240b1804b001600741dc800502062d7c018806321fe01a404a95eb1f5601d40464095ace630c2034c0132225018e19680e7184a3104083810b10421f149c8404b8092002c00e83cd000a09bc17a82fb00960e54031805d00f602340b180dd00d202540cf807521fe2ff4479885d034e016a03ac0dd00e902560059189012a0cb487f92cd0133))) (q (ReplayFast.packedGroup 6 0x5fc0ca8133001e04341e0993d13662514c4c8114801f04f4000817f032a00bc099815b02861c943e28115010a4c32000c0070036001409e800f003a009c08a802f029e000403c81328003053c00e8815005e1f143398023000211cc0a18a890df617ac086872d078200a43dd84d30cfa00b2007c47b001e174c00a819726be00c400b810c801f045408b87a5072a00bc0a48145026600d40a180370bca053400c94690c3e003a01bc509005e04f43e2863d090a05441838122806b118ca3b85ed0daa51aa012c025024900160028124806701cc092400d801a0492000c001024900c613d8124805b465c092402b948a0492007c00f0249009e9eb812480471ccc09240218e5e049200fc70f024900763858124803313cc09240138ece0492008c70103c1003e0028b34801b0014059400b80a21382002c00f0016001400c8013001a005400882f105fe0c0427580a5221e1c3c0ee8161268600740b68173077e2054b488997099609ac2148127006d00766a2840d03d65bcc4b5400f8022003c9a1400d8022177400580a5002a00441788013000a443c2d385d70bfe2c4405685d509aa13e424b8173077e5a44925800c8023002c008881500320bec0028121325a0654a6683a931421e143c681b102360292008c01100260064887802f05e2002c002801f003a40da00fc019024200440098019221e00bc178800b000a00740ee85f70b4d007640c83be80230044005800507b2004c00c910f005e206417881211026007200cc01f0022006200fc00b014a0bfc180816b001e05ec7bb91d506ae3aca00ecabb003a01bc056845d077d007617f849c8033001427e40118016001412183d8801f0bfc180800b01d20292006c2f10016001417f8301014a02b40c98b5f006a4522005c00d003a0f3400c971d00160e8c35a81088017003400c971d000a4b3400e83cd069e002c17283cb015665bc27e81208017003400c93a50102001496680492e3a173c0118021048a002c0ac8979102a0f0c008800f0606037427e81b5029e223482b81a7003e2164256976b0811007e006800500420064b8e800b02b20f0c12293a5010213f40a7811d0baa31fc00f4019801a4b34010800b079a00140d8828b00320d3c0ac95eb30490066002800d259a0f3401081b105160064122801d29061ad4577810880473eac02b81b08023002c0248005001a4b3487b832d079a00ec02e8021023a004463f8027004649a401f4011801a4e94040801d07964cac0108c27263a0044145804727ea3872008c00b0092001400692cd21ee0cb41e68aef0076460402e8021184e09149348011007e4f9c378809c804f003408e8021184e00741e6800507964e949958e470aca31fc57783a5011215ac3cd8adb0c964f9c3788ed70e724f42011c01d0796064402383a71859007e00e83cb06ae055405583a7060500660b78a3318ee0062008c03b0b9e45a401f822d0c9a45ec58a843f1a11003e0248021001a309c86a822d000a433c0b1800f1e7e0914005801d079a007c96683cb1b0a430c577832d304a00440188a3321c9007e934801f192900660189824802300ec02e8d0521d2193486f843f0a4e3422007c049000a433c0b1805d001a0084122800b04de0b9417c828b24d24184acd90d5045a003c8708be121ca4b34861832d11f601b4aca858d0045003e024802105ca566c86a822d05164184002926905f609bc86781630016003c861832d2b2a236402e88fb070a10ec21a87db21d2566486f400fa59a003600c8021001e0a2c172826f000a012496283cd002249a4006907f0c66433a006c28b04de4424446800d20c20b341b0802c801b223c752888d10f202d4006809117c6566c03f40118042003c146828b004e00ac0718a051e4e0042015c021001e0a2c00280271a060a141468fa5118245fa013cfab00320084007828b05ca09bc02483cd000a009c015907f229a043cb74938d17c5009e013907920b600b6acd908e804f44244478ea5111a21e405a96eb001a2f8c1b0959b22a10066010800f051609bc0028049258a44b483b80e3036a223c75280b52dd602448918fab2189003e0138f71001e00841228019218a03cc18180d700fa00b49604019800a009c896801920ee01249628d42804f003c010959b009200cc116823b00ca009c00780190042478484797ed23ae00e486a91090122223c7529773016e0b3c8e74039809200cc116800f047647847ed8021048a03cc181980d00f900ce013800f003200140248021048a00cc0438bc5089204f496283612b36423c6a190d48067009c026800f0032001402492c5004209140058301027a0d84acd908f0072038c884865d111e10cc4378071247244040ba91dd0886111c8eb97ed23c1009e0078019000a01249628021048a0f347d2802b004e03cc7d58303229a043c019803d0e1601f201ed3e706463ac2019c22d007a4b0c8b44027800a00840248027045a566c8b44027800a41fc01c9269004e45fc8678091009a0084024800b006643dc0209185008610dc21e917d22f60fb4ad540438072212cb948ea506465dcc1be917a808300148bf907f219e02449348039004201241e6867d088a2f04969972910b650fc19197b52ee601dcc12847b22f62f146394027809a0084122804900160f3400281012fda0c0c8c2823b0066) (q (ReplayFast.packedGroup 4 0x1609e8001023e000c00489b712de001c00d801f000a00cc005811730a204bc01080128017000c019802f027a0f04396829f022a000408f8009136a25444db896f1172001c00d80050f8a05140fe8025005604640a78673201e04bc726810504a64d941b7837706f20664156867d15de002ca79903d23a5002600f802f104206340864003800e006c0178725072a04f43e2800302460c5ca648151078264f4095811703fa0022001c115000e006c0078133027a00bc1ba800302860b8ccce4003805e20240078133022a142409e8003000e006c54d812f0002407c08f4003801e04cc017813d0f8a053c0018123060e04543d48092800700bc09e800f029a4ca44db896f0002047c40a83952992054400182610e3a07f408b983f24b604ba007c00100bd000e01787250011000600885d30002053c26b8011001e1c040178725027a1f140a4814526be0b1408681150bca0f04014800324da295c223858b05b60b62008c0010e0200bc392813d0f8a05240a2813308c600540a7814d09ae07fc0458011265200a448a8963137210fc3639625108a039410d40158266118c0178001002a326c0a14015801e0eac017813d021a0f043e2993d136e22e400780010be606144c1811904c257ac2bb9951060a1e343cc897b025d003e017813d0f8a) (ReplayFast.packedGroup 1 0x800702bd00061ca802f027a1f14000811f0006001c00d8009136a254408a800b024600140a8400b86ea6274807867d0019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39910 : (runProg 6 (evenMask 217) (s39910,get4 s39910 0) p39910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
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
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h62 h64 h78 h79 h91 h94 h96 h103 h106 h110 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39910 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3102,Z6526,(R u1 Z4 1)⟩,⟨Z913,Z4134,(R (R Z7687 u64 64) u128 128),Z913⟩,⟨Z1734,(R (R Z5039 u15 15) u79 79),Z1734,Z1734⟩,⟨Z2454,Z5566,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z168 68),Z3428,Z6795,(R u68 Z168 68)⟩,⟨Z1098,(R Z4414 u62 62),Z1098,Z1098⟩,⟨Z1937,Z5168,Z1937,Z1937⟩,⟨Z2668,(R Z5776 u106 106),Z2668,Z2668⟩⟩,⟨⟨(R u68 Z379 68),Z3637,(R (R Z7106 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u96 Z1228 96),Z4670,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2076,(R Z5312 u62 62),Z2076,Z2076⟩,⟨(R u53 Z2756 53),Z5947,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z618,Z3809,(R (R Z7482 u64 64) u128 128),Z618⟩,⟨Z1418,(R (R Z4947 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2245,(R (R Z5421 u91 91) u106 106),Z2245,Z2245⟩,⟨(R u121 Z2932 121),Z6286,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3233 u64 64),Z6578,(R u65 Z23 65)⟩,⟨(R Z967 u91 91),(R Z4214 u106 106),(R Z7739 u94 94),(R Z967 u91 91)⟩,⟨(R u103 Z1792 103),(R (R Z5055 u15 15) u79 79),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R u110 Z2495 110),(R (R Z5670 u62 62) u106 106),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u65 Z207 65),Z3493,Z6836,(R u65 Z207 65)⟩,⟨Z1132,(R Z4556 u106 106),Z1132,Z1132⟩,⟨Z1966,Z5191,Z1966,Z1966⟩,⟨Z2695,Z5795,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z428 65),Z3697,(R (R Z7172 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),Z4698,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2138,Z5336,Z2138,Z2138⟩,⟨Z2806,Z6022,Z2806,Z2806⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z3860,(R Z7523 u94 94),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1484,(R (R (R Z4965 u15 15) u79 79) u91 91),Z1484,Z1484⟩,⟨Z2278,(R (R Z5472 u91 91) u106 106),Z2278,Z2278⟩,⟨(R u57 Z2949 57),(R (R Z6345 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3327,(R (R Z6652 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),Z4286,Z7797,(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),Z5087,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z5692,Z2582,Z2582⟩⟩,⟨⟨Z264,Z3548,(R (R Z6883 u64 64) u128 128),Z264⟩,⟨Z1169,(R (R Z4581 u62 62) u106 106),Z1169,Z1169⟩,⟨(R u103 Z2020 103),Z5223,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2716,Z5823,Z2716,Z2716⟩⟩,⟨⟨Z503,Z3732,(R (R Z7277 u64 64) u128 128),Z503⟩,⟨Z1322,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1322,Z1322⟩,⟨Z2198,(R (R Z5380 u62 62) u106 106),Z2198,Z2198⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6102,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4056 u15 15) u79 79),Z7586,(R u96 (R u78 Z796 78) 96)⟩,⟨Z1571,(R (R Z4996 u15 15) u79 79),Z1571,Z1571⟩,⟨(R Z2320 u46 46),(R Z5500 u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 Z3010 57),(R (R Z6400 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3380,(R (R Z6730 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u117 Z1058 117),(R Z4346 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1877 53),Z5137,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2622,(R Z5756 u106 106),Z2622,Z2622⟩⟩,⟨⟨(R u4 Z341 4),Z3589,(R (R Z7021 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z4618,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2053 u39 39),(R Z5276 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2738 117),Z5846,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3776,(R (R Z7397 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1349,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1349,Z1349⟩,⟨Z2224,Z5399,Z2224,Z2224⟩,⟨(R Z2906 u128 128),Z6190,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z864,(R (R Z4098 u15 15) u79 79),(R (R Z7632 u64 64) u128 128),Z864⟩,⟨Z1659,(R (R Z5022 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z5543 u106 106),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3072,Z6466,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 (R u53 Z3116 53) 57),(R Z6538 u94 94),(R u1 Z9 1)⟩,⟨Z917,Z4162,(R (R Z7704 u64 64) u128 128),Z917⟩,⟨Z1744,(R (R Z5043 u15 15) u79 79),Z1744,Z1744⟩,⟨Z2472,Z5571,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z172 68),Z3445,(R (R Z6805 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1108,Z4480,Z1108,Z1108⟩,⟨(R Z1949 u46 46),Z5173,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2677,(R Z5780 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z3645,Z7125,(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z4678,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z5320 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2763 53),Z5966,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3828,(R (R Z7500 u64 64) u128 128),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1432 96),(R (R Z4951 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2254,(R (R Z5429 u62 62) u91 91),Z2254,Z2254⟩,⟨(R u121 Z2936 121),Z6298,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3256,(R (R Z6598 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z973 4),Z4230,(R (R (R Z7753 u64 64) u94 94) u128 128),(R u4 Z973 4)⟩,⟨(R u103 Z1802 103),Z5066,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5678 u62 62),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3503,(R Z6843 u94 94),(R u65 Z214 65)⟩,⟨Z1151,(R Z4561 u106 106),Z1151,Z1151⟩,⟨Z1973,(R Z5198 u106 106),Z1973,Z1973⟩,⟨Z2700,(R Z5805 u62 62),Z2700,Z2700⟩⟩,⟨⟨Z440,Z3712,Z7197,Z440⟩,⟨Z1296,Z4706,Z1296,Z1296⟩,⟨Z2152,Z5356,Z2152,Z2152⟩,⟨(R u53 Z2817 53),Z6034,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3866,(R (R (R Z7530 u64 64) u94 94) u128 128),(R u78 Z689 78)⟩,⟨(R Z1496 u94 94),(R (R Z4971 u15 15) u79 79),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2290 u106 106),(R Z5480 u91 91),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),Z6354,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z88,Z3341,(R (R Z6670 u64 64) u128 128),Z88⟩,⟨(R u68 Z1012 68),Z4302,(R (R Z7811 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z5095 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2600,(R Z5696 u62 62),Z2600,Z2600⟩⟩,⟨⟨Z277,Z3568,Z6933,Z277⟩,⟨Z1178,(R Z4586 u106 106),Z1178,Z1178⟩,⟨(R u103 Z2025 103),Z5250,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2722 53),Z5827,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z523,Z3738,(R (R Z7291 u64 64) u128 128),Z523⟩,⟨Z1334,(R (R Z4912 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2208,Z5386,Z2208,Z2208⟩,⟨Z2878,Z6122,Z2878,Z2878⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4066 u15 15) u79 79),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1594,(R (R (R Z5000 u15 15) u62 62) u79 79),Z1594,Z1594⟩,⟨(R u110 Z2325 110),(R Z5505 u91 91),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R u57 Z3014 57),Z6416,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3386,(R Z6738 u94 94),(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),(R Z4354 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R Z5151 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2639,(R Z5761 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z351 4),Z3595,(R (R Z7036 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1212,Z4640,Z1212,Z1212⟩,⟨(R u103 Z2058 103),(R Z5290 u62 62),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2742 117),Z5856,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3784,(R (R Z7422 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1363,(R (R Z4933 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2233,Z5404,Z2233,Z2233⟩,⟨(R Z2910 u128 128),Z6214,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z885,(R (R Z4108 u15 15) u79 79),(R (R Z7642 u64 64) u128 128),Z885⟩,⟨(R u1 Z1677 1),(R (R (R Z5027 u15 15) u62 62) u79 79),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2404,(R Z5548 u106 106),Z2404,Z2404⟩,⟨Z3076,(R (R Z6489 u64 64) u128 128),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 (R u117 Z3142 117) 121),(R Z6550 u94 94),(R u1 Z14 1)⟩,⟨Z928,(R Z4181 u62 62),(R (R Z7722 u64 64) u128 128),Z928⟩,⟨(R Z1763 u106 106),(R (R Z5047 u15 15) u79 79),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5583,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3471,Z6818,(R u1 Z176 1)⟩,⟨Z1121,Z4498,Z1121,Z1121⟩,⟨Z1954,(R Z5181 u62 62),Z1954,Z1954⟩,⟨Z2681,(R (R Z5784 u62 62) u106 106),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z402 1),Z3671,(R (R (R Z7136 u64 64) u94 94) u128 128),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),Z4683,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2102 57),(R (R Z5325 u62 62) u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2783 117),Z5982,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3835,Z7510,(R u78 Z633 78)⟩,⟨(R u96 Z1439 96),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2261,(R Z5449 u91 91),Z2261,Z2261⟩,⟨(R u121 Z2940 121),(R Z6310 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3260 u128 128),Z6622,(R u65 Z31 65)⟩,⟨(R u4 Z982 4),(R Z4246 u62 62),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u4 Z982 4)⟩,⟨Z1815,Z5074,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5682,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3531,(R (R Z6855 u64 64) u128 128),Z228⟩,⟨Z1157,(R Z4566 u106 106),Z1157,Z1157⟩,⟨(R u103 Z2008 103),Z5207,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2705,(R Z5812 u62 62),Z2705,Z2705⟩⟩,⟨⟨(R Z462 u14 14),Z3719,Z7220,(R Z462 u14 14)⟩,⟨Z1305,(R Z4722 u62 62),Z1305,Z1305⟩,⟨Z2160,Z5362,Z2160,Z2160⟩,⟨(R u117 Z2834 117),Z6054,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z3881,(R (R Z7545 u64 64) u128 128),(R (R u78 Z699 78) u94 94)⟩,⟨Z1505,(R (R Z4975 u15 15) u79 79),Z1505,Z1505⟩,⟨(R Z2294 u106 106),(R Z5487 u91 91),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2977 121),Z6366,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,(R (R Z6686 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,Z4310,(R (R Z7822 u64 64) u128 128),Z1023⟩,⟨(R u68 Z1857 68),(R Z5101 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2606,(R Z5700 u62 62),Z2606,Z2606⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3575,(R (R Z6958 u64 64) u128 128),(R (R Z306 u15 15) u39 39)⟩,⟨Z1182,Z4600,Z1182,Z1182⟩,⟨(R u103 Z2029 103),Z5257,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2727 53),Z5834,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3756,(R (R Z7331 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1338,(R (R Z4917 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2213,Z5391,Z2213,Z2213⟩,⟨(R Z2883 u64 64),Z6146,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z7617 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u96 Z1640 96),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u110 Z2377 110),(R Z5522 u106 106),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u121 Z3028 121),Z6430,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3415,(R (R Z6747 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1079,(R Z4359 u91 91),Z1079,Z1079⟩,⟨(R u117 (R u103 Z1909 103) 117),(R (R Z5155 u62 62) u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2659,(R (R Z5766 u62 62) u106 106),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z365 68),Z3601,(R (R Z7067 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),Z4648,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2062 103),Z5294,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2747 117),Z5861,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3792,(R (R Z7443 u64 64) u128 128),(R u68 Z583 68)⟩,⟨Z1396,(R (R (R Z4937 u15 15) u79 79) u91 91),Z1396,Z1396⟩,⟨Z2237,Z5408,Z2237,Z2237⟩,⟨(R u57 Z2920 57),(R (R Z6232 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z890,(R (R (R Z4114 u15 15) u62 62) u79 79),(R (R (R Z7651 u64 64) u94 94) u128 128),Z890⟩,⟨(R u65 Z1694 65),(R (R Z5031 u15 15) u79 79),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,Z5556,Z2428,Z2428⟩,⟨Z3088,(R Z6494 u94 94),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3211,(R (R (R Z6566 u64 64) u94 94) u128 128),(R u1 Z18 1)⟩,⟨Z941,Z4190,(R Z7733 u94 94),Z941⟩,⟨(R Z1788 u39 39),(R (R Z5051 u15 15) u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2485,(R Z5665 u106 106),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z192 1),Z3485,Z6827,(R u1 Z192 1)⟩,⟨(R Z1126 u94 94),Z4509,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1962,Z5186,Z1962,Z1962⟩,⟨Z2691,Z5789,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z421 65),Z3690,(R (R Z7151 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R Z4688 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5331,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2787 117),Z6002,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z645,Z3841,Z7514,Z645⟩,⟨Z1459,(R (R (R Z4961 u15 15) u79 79) u91 91),Z1459,Z1459⟩,⟨Z2268,(R (R Z5465 u91 91) u106 106),Z2268,Z2268⟩,⟨(R u121 Z2944 121),Z6326,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3319,Z6634,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z4266,Z7789,(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5081,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2560,Z5686,Z2560,Z2560⟩⟩,⟨⟨Z251,Z3540,(R (R Z6868 u64 64) u128 128),Z251⟩,⟨Z1162,(R Z4574 u106 106),Z1162,Z1162⟩,⟨(R u103 Z2012 103),(R Z5215 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2710,Z5818,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z472 78),Z3726,(R Z7252 u94 94),(R u78 Z472 78)⟩,⟨Z1312,(R Z4731 u62 62),Z1312,Z1312⟩,⟨Z2193,(R Z5376 u106 106),Z2193,Z2193⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6082,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3885,(R (R Z7566 u64 64) u128 128),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1553,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1553,Z1553⟩,⟨Z2313,(R Z5494 u91 91),Z2313,Z2313⟩,⟨(R u57 Z3000 57),Z6382,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,(R (R Z6710 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4341 u91 91),(R (R Z7842 u64 64) u128 128),(R u53 Z1039 53)⟩,⟨(R u68 Z1863 68),Z5130,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2610,Z5704,Z2610,Z2610⟩⟩,⟨⟨Z334,Z3582,(R (R Z6991 u64 64) u128 128),Z334⟩,⟨Z1189,Z4608,Z1189,Z1189⟩,⟨Z2045,(R Z5271 u106 106),Z2045,Z2045⟩,⟨(R u53 Z2732 53),Z5839,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3761,(R (R Z7369 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1344,(R (R Z4921 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2220,(R Z5395 u62 62),Z2220,Z2220⟩,⟨Z2897,(R (R Z6168 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4088 u15 15) u79 79),Z7624,(R u65 Z845 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R (R Z5018 u15 15) u79 79) u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z5528,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R Z3050 u91 91),(R (R Z6446 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3422,(R (R Z6778 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1087,Z4398,Z1087,Z1087⟩,⟨(R u117 Z1917 117),Z5162,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,(R (R Z5772 u62 62) u106 106),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z372 68),Z3620,(R Z7085 u94 94),(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),Z4660,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2068,Z5303,Z2068,Z2068⟩,⟨(R u117 Z2751 117),(R Z5868 u62 62),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3803,Z7463,(R u68 Z590 68)⟩,⟨Z1404,(R (R Z4943 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2241,(R Z5413 u62 62),Z2241,Z2241⟩,⟨(R u57 Z2928 57),(R Z6254 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z901,(R (R Z4120 u15 15) u79 79),(R (R Z7672 u64 64) u128 128),Z901⟩,⟨Z1717,(R (R Z5035 u15 15) u79 79),Z1717,Z1717⟩,⟨Z2439,Z5562,Z2439,Z2439⟩,⟨Z3098,Z6506,Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3103 u128 128),(R (R Z6529 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z914,Z4142,(R Z7688 u94 94),Z914⟩,⟨Z1735,(R (R (R Z5040 u15 15) u62 62) u79 79),Z1735,Z1735⟩,⟨Z2459,Z5567,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z169 68),Z3430,(R Z6796 u94 94),(R u68 Z169 68)⟩,⟨Z1101,(R Z4416 u62 62),Z1101,Z1101⟩,⟨(R Z1945 u46 46),Z5169,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2669,(R (R Z5777 u62 62) u106 106),Z2669,Z2669⟩⟩,⟨⟨Z384,Z3641,(R (R Z7117 u64 64) u128 128),Z384⟩,⟨Z1231,Z4671,Z1231,Z1231⟩,⟨Z2082,(R Z5315 u91 91),Z2082,Z2082⟩,⟨(R u53 Z2757 53),Z5954,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z619,Z3823,(R (R Z7487 u64 64) u128 128),Z619⟩,⟨(R Z1419 u32 32),(R (R Z4948 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2247,(R Z5423 u91 91),Z2247,Z2247⟩,⟨(R u121 Z2933 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3234 u64 64),Z6581,(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R Z4216 u106 106),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z968 u91 91)⟩,⟨(R u103 Z1796 103),(R (R (R Z5056 u15 15) u62 62) u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2498,(R Z5671 u106 106),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z208 65),Z3495,Z6837,(R u65 Z208 65)⟩,⟨Z1134,(R Z4557 u106 106),Z1134,Z1134⟩,⟨(R u110 Z1967 110),(R Z5192 u62 62),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2697,Z5796,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z430 65),Z3707,(R (R Z7187 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1288,Z4700,Z1288,Z1288⟩,⟨Z2140,Z5339,Z2140,Z2140⟩,⟨(R u53 Z2807 53),(R (R Z6025 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3861,(R Z7526 u94 94),(R u78 Z683 78)⟩,⟨Z1485,(R (R Z4967 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2285,(R Z5476 u91 91),Z2285,Z2285⟩,⟨(R u57 Z2950 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3331,Z6654,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),Z4290,Z7801,(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R Z5090 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2585,Z5693,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z268 78),Z3550,(R (R Z6900 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1172,(R (R Z4582 u62 62) u106 106),Z1172,Z1172⟩,⟨(R u103 Z2021 103),Z5228,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2717,Z5824,Z2717,Z2717⟩⟩,⟨⟨(R Z514 u15 15),Z3733,Z7280,(R Z514 u15 15)⟩,⟨Z1328,(R (R Z4907 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2200,(R Z5381 u106 106),Z2200,Z2200⟩,⟨Z2859,Z6110,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4058 u15 15) u79 79),(R (R Z7587 u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R u96 Z1581 96),(R (R Z4997 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2321,(R (R Z5501 u62 62) u91 91),Z2321,Z2321⟩,⟨(R u57 Z3011 57),Z6402,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3382,Z6731,(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z4350 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R Z5148 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2623,(R Z5757 u106 106),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z345 4),Z3591,(R (R Z7026 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1209,Z4624,Z1209,Z1209⟩,⟨(R Z2055 u39 39),Z5278,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2739 117),Z5849,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3778,(R (R Z7410 u64 64) u128 128),(R u4 Z563 4)⟩,⟨Z1351,(R (R Z4929 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2225,(R Z5401 u62 62),Z2225,Z2225⟩,⟨(R Z2907 u128 128),(R Z6194 u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z865,(R (R Z4100 u15 15) u79 79),(R Z7633 u94 94),Z865⟩,⟨(R u1 Z1663 1),(R (R Z5023 u15 15) u79 79),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z5544 u106 106),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R Z3073 u64 64),Z6470,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 (R u53 Z3122 53) 57),(R Z6545 u94 94),(R u1 Z11 1)⟩,⟨Z919,Z4166,(R (R Z7711 u64 64) u128 128),Z919⟩,⟨(R Z1760 u106 106),(R (R Z5044 u15 15) u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5573,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z173 68),Z3446,Z6813,(R u68 Z173 68)⟩,⟨Z1114,Z4488,Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z5174,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2678,(R (R Z5781 u62 62) u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z395 1),Z3647,(R (R Z7127 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u57 Z1244 57),Z4679,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2091 57),(R Z5321 u91 91),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2780 117),Z5970,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3829,Z7501,(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1433 96),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2255,(R Z5446 u91 91),Z2255,Z2255⟩,⟨(R u121 Z2937 121),Z6302,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3257,(R (R Z6600 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z976 4),Z4238,(R (R (R Z7758 u64 64) u94 94) u128 128),(R u4 Z976 4)⟩,⟨(R u103 Z1803 103),(R Z5071 u62 62),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5679,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3505,(R Z6845 u94 94),(R u65 Z218 65)⟩,⟨Z1153,(R Z4563 u106 106),Z1153,Z1153⟩,⟨(R u103 Z2004 103),Z5200,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2701,Z5806,Z2701,Z2701⟩⟩,⟨⟨Z450,Z3713,Z7199,Z450⟩,⟨Z1299,(R Z4714 u62 62),Z1299,Z1299⟩,⟨Z2156,Z5357,Z2156,Z2156⟩,⟨(R u53 Z2819 53),Z6042,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z3868,Z7536,(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1497 u94 94),(R (R Z4972 u15 15) u79 79),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2291 u106 106),(R Z5481 u91 91),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2973 121),Z6358,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,Z6678,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z4303,(R (R Z7816 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z5098 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2601,Z5697,Z2601,Z2601⟩⟩,⟨⟨Z281,Z3570,Z6940,Z281⟩,⟨Z1179,(R Z4588 u106 106),Z1179,Z1179⟩,⟨(R u103 Z2026 103),Z5251,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2724 53),(R Z5830 u62 62),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3739,(R (R Z7292 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1335 u94 94),(R (R Z4913 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2209,Z5387,Z2209,Z2209⟩,⟨(R Z2880 u64 64),Z6126,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4068 u15 15) u79 79),(R (R Z7604 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5001 u15 15) u79 79),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u110 Z2328 110),(R (R Z5506 u62 62) u91 91),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u57 Z3015 57),Z6418,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3390,Z6740,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4355 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5152 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2646,(R Z5762 u106 106),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z352 4),Z3596,Z7038,(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R Z4642 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2059 103),Z5291,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2743 117),(R Z5858 u62 62),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3786,(R (R Z7433 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1364,(R (R Z4934 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2234,Z5405,Z2234,Z2234⟩,⟨(R Z2911 u128 128),Z6222,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z887,(R (R Z4110 u15 15) u79 79),(R Z7647 u94 94),Z887⟩,⟨Z1680,(R (R Z5028 u15 15) u79 79),Z1680,Z1680⟩,⟨Z2407,Z5551,Z2407,Z2407⟩,⟨(R Z3078 u64 64),(R (R Z6490 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u117 Z3148 117) 121),(R Z6558 u94 94),(R u1 Z15 1)⟩,⟨Z935,(R Z4182 u62 62),(R (R Z7726 u64 64) u128 128),Z935⟩,⟨(R Z1764 u106 106),(R (R Z5048 u15 15) u79 79),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u110 Z2481 110),(R Z5584 u62 62),(R u110 Z2481 110),(R u110 Z2481 110)⟩⟩,⟨⟨(R u1 Z180 1),Z3472,Z6821,(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R Z4505 u62 62),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u110 Z1955 110),Z5182,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2683,(R Z5785 u106 106),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z405 1),Z3674,Z7142,(R u1 Z405 1)⟩,⟨(R u57 Z1251 57),Z4684,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2105,(R Z5326 u91 91),Z2105,Z2105⟩,⟨(R u117 Z2784 117),Z5986,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3837,(R (R Z7511 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R Z1444 u91 91),(R (R (R Z4958 u15 15) u79 79) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2264,(R Z5450 u91 91),Z2264,Z2264⟩,⟨(R u121 Z2941 121),Z6314,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3261 u128 128),(R (R Z6626 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z984 4),(R Z4248 u62 62),(R (R Z7775 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1818,Z5076,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5683,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z244,Z3536,Z6857,Z244⟩,⟨Z1158,(R Z4567 u106 106),Z1158,Z1158⟩,⟨(R u103 Z2009 103),(R Z5208 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2706,Z5813,Z2706,Z2706⟩⟩,⟨⟨Z464,Z3721,(R (R Z7226 u64 64) u128 128),Z464⟩,⟨Z1307,(R Z4724 u62 62),Z1307,Z1307⟩,⟨(R Z2161 u46 46),(R Z5373 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6058,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z758,Z3882,(R (R Z7556 u64 64) u128 128),Z758⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4976 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2295,(R Z5488 u91 91),Z2295,Z2295⟩,⟨(R u121 Z2979 121),Z6370,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,Z6702,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4322 u91 91),(R (R Z7826 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z5107,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2607,Z5701,Z2607,Z2607⟩⟩,⟨⟨(R u103 Z317 103),Z3577,Z6966,(R u103 Z317 103)⟩,⟨Z1183,Z4602,Z1183,Z1183⟩,⟨Z2030,(R Z5268 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2728 53),Z5836,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z546,Z3758,(R (R Z7342 u64 64) u128 128),Z546⟩,⟨(R Z1339 u94 94),(R (R Z4918 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2216,Z5392,Z2216,Z2216⟩,⟨(R Z2885 u64 64),Z6150,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z833,(R (R (R Z4082 u15 15) u79 79) u106 106),Z7618,Z833⟩,⟨(R u96 Z1649 96),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u110 (R u78 Z2378 78) 110),Z5524,(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨(R u121 Z3036 121),Z6438,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3417,Z6759,(R u68 Z161 68)⟩,⟨Z1081,(R (R Z4362 u62 62) u91 91),Z1081,Z1081⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5156 u106 106),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2660,(R Z5767 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z366 68),Z3602,Z7071,(R u68 Z366 68)⟩,⟨Z1218,Z4651,Z1218,Z1218⟩,⟨(R u103 Z2064 103),(R Z5296 u62 62),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2748 117),(R Z5862 u62 62),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3795,(R Z7444 u94 94),(R u68 Z586 68)⟩,⟨Z1397,(R (R Z4938 u15 15) u79 79),Z1397,Z1397⟩,⟨Z2238,Z5409,Z2238,Z2238⟩,⟨(R u57 Z2921 57),Z6234,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z895,(R (R (R Z4115 u15 15) u62 62) u79 79),(R (R Z7659 u64 64) u128 128),Z895⟩,⟨(R u65 Z1700 65),(R (R Z5032 u15 15) u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2432 103),(R Z5557 u62 62),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3092,Z6497,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3230,(R (R (R Z6567 u64 64) u94 94) u128 128),(R u65 Z20 65)⟩,⟨Z942,(R Z4194 u91 91),(R Z7735 u94 94),Z942⟩,⟨Z1789,(R (R (R Z5052 u15 15) u62 62) u79 79),Z1789,Z1789⟩,⟨Z2487,(R Z5666 u106 106),Z2487,Z2487⟩⟩,⟨⟨(R u1 Z193 1),Z3488,(R (R Z6828 u64 64) u128 128),(R u1 Z193 1)⟩,⟨(R Z1127 u94 94),Z4510,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,(R Z5188 u62 62),Z1963,Z1963⟩,⟨Z2692,Z5790,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z422 65),Z3691,(R (R Z7162 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z4690,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z5332,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2788 117),Z6006,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z651 u79 79),Z3854,Z7520,(R Z651 u79 79)⟩,⟨Z1469,(R (R (R Z4962 u15 15) u79 79) u91 91),Z1469,Z1469⟩,⟨Z2273,(R (R Z5466 u91 91) u106 106),Z2273,Z2273⟩,⟨(R u121 Z2945 121),Z6330,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3321,Z6642,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R Z4274 u106 106),(R (R Z7790 u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5084,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z5687,Z2576,Z2576⟩⟩,⟨⟨(R Z254 u14 14),Z3543,(R (R Z6873 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1163,(R Z4578 u106 106),Z1163,Z1163⟩,⟨(R u103 Z2013 103),(R Z5216 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2713,Z5819,Z2713,Z2713⟩⟩,⟨⟨(R u78 Z478 78),Z3727,(R (R (R Z7256 u64 64) u94 94) u128 128),(R u78 Z478 78)⟩,⟨Z1313,(R Z4732 u62 62),Z1313,Z1313⟩,⟨Z2194,(R Z5377 u106 106),Z2194,Z2194⟩,⟨(R u117 Z2845 117),Z6094,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3886,Z7567,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1564,(R (R Z4993 u15 15) u79 79),Z1564,Z1564⟩,⟨(R Z2316 u46 46),(R Z5495 u91 91),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 Z3001 57),Z6390,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3375,(R (R Z6712 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u53 Z1043 53),(R Z4342 u91 91),(R (R Z7847 u64 64) u128 128),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),Z5131,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2611,Z5706,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z335 4),Z3583,(R (R (R Z7000 u64 64) u94 94) u128 128),(R u4 Z335 4)⟩,⟨Z1192,Z4610,Z1192,Z1192⟩,⟨Z2047,(R Z5272 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2735 53),Z5842,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3762,(R (R Z7387 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1346,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1346,Z1346⟩,⟨Z2221,Z5396,Z2221,Z2221⟩,⟨Z2898,Z6174,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4092 u15 15) u79 79),Z7625,(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R (R (R Z5019 u15 15) u62 62) u79 79) u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u110 Z2388 110),Z5529,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3052,(R (R Z6448 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3424,Z6779,(R u68 Z165 68)⟩,⟨Z1088,Z4400,Z1088,Z1088⟩,⟨Z1924,(R Z5163 u62 62),Z1924,Z1924⟩,⟨Z2665,(R Z5773 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z373 68),Z3629,Z7086,(R u68 Z373 68)⟩,⟨(R u96 Z1223 96),(R Z4665 u62 62),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2070,(R Z5305 u62 62),Z2070,Z2070⟩,⟨(R u117 Z2752 117),(R Z5869 u62 62),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3805,(R (R Z7467 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1409,(R (R Z4944 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2242,Z5414,Z2242,Z2242⟩,⟨(R u57 Z2929 57),Z6258,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z905,Z4122,(R (R Z7677 u64 64) u128 128),Z905⟩,⟨Z1720,(R (R Z5036 u15 15) u79 79),Z1720,Z1720⟩,⟨(R u103 Z2441 103),Z5563,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3099 u128 128),Z6510,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3104 u128 128),(R (R Z6530 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z915,(R Z4150 u106 106),(R Z7692 u94 94),Z915⟩,⟨Z1736,(R (R Z5041 u15 15) u79 79),Z1736,Z1736⟩,⟨Z2461,Z5568,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z170 68),Z3441,Z6801,(R u68 Z170 68)⟩,⟨Z1103,(R Z4473 u106 106),Z1103,Z1103⟩,⟨(R Z1946 u46 46),Z5171,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2671,(R Z5778 u106 106),Z2671,Z2671⟩⟩,⟨⟨Z387,Z3642,Z7119,Z387⟩,⟨Z1235,Z4674,Z1235,Z1235⟩,⟨Z2083,(R (R Z5317 u91 91) u106 106),Z2083,Z2083⟩,⟨(R u53 Z2759 53),Z5958,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3826,(R (R Z7488 u64 64) u128 128),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1420 u32 32),(R (R Z4949 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2248,(R Z5424 u91 91),Z2248,Z2248⟩,⟨(R u121 Z2934 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3235 u64 64),Z6582,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z4224,(R Z7746 u94 94),(R Z969 u91 91)⟩,⟨(R u103 Z1797 103),Z5057,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2505 u128 128),Z5672,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3498,(R (R Z6838 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1135,(R Z4559 u106 106),Z1135,Z1135⟩,⟨(R u110 Z1968 110),(R Z5193 u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2698,(R Z5800 u62 62),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z431 65),Z3708,Z7191,(R u65 Z431 65)⟩,⟨Z1291,(R Z4702 u62 62),Z1291,Z1291⟩,⟨Z2145,(R Z5353 u106 106),Z2145,Z2145⟩,⟨(R u53 Z2808 53),(R (R Z6026 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z3862,(R Z7528 u94 94),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1487,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1487,Z1487⟩,⟨Z2287,(R Z5478 u91 91),Z2287,Z2287⟩,⟨(R u57 Z2954 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3337,Z6662,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),Z4291,Z7806,(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R (R Z5092 u91 91) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2598,Z5694,Z2598,Z2598⟩⟩,⟨⟨(R u78 Z269 78),Z3563,(R (R Z6916 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1176,(R (R Z4583 u62 62) u106 106),Z1176,Z1176⟩,⟨(R u103 Z2023 103),(R Z5233 u62 62),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2718,Z5825,Z2718,Z2718⟩⟩,⟨⟨(R Z515 u15 15),Z3735,(R (R Z7282 u64 64) u128 128),(R Z515 u15 15)⟩,⟨Z1329,(R (R Z4909 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2202,Z5383,Z2202,Z2202⟩,⟨Z2865,Z6114,Z2865,Z2865⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z7588 u94 94),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1583 96),(R (R Z4998 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u110 Z2322 110),(R Z5502 u91 91),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u57 Z3012 57),Z6406,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3384,Z6736,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),(R Z4352 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1881 53),(R Z5149 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2634,(R Z5758 u106 106),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z346 4),Z3593,(R (R Z7030 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u96 Z1210 96),Z4634,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2056,(R Z5283 u62 62),Z2056,Z2056⟩,⟨(R u117 Z2740 117),(R Z5852 u62 62),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3780,Z7418,(R u4 Z564 4)⟩,⟨Z1358,(R (R Z4930 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2228,Z5402,Z2228,Z2228⟩,⟨Z2908,Z6206,Z2908,Z2908⟩⟩,⟨⟨Z879,(R (R Z4104 u15 15) u79 79),Z7635,Z879⟩,⟨(R u1 Z1668 1),(R (R Z5025 u15 15) u79 79),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2401,(R Z5545 u106 106),Z2401,Z2401⟩,⟨(R Z3074 u64 64),Z6474,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3123 53) 57),(R Z6546 u94 94),(R u1 Z12 1)⟩,⟨Z922,Z4174,(R (R Z7717 u64 64) u128 128),Z922⟩,⟨Z1761,(R (R (R Z5045 u15 15) u62 62) u79 79),Z1761,Z1761⟩,⟨(R (R Z2477 u46 46) u64 64),Z5574,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3469,Z6815,(R u68 Z174 68)⟩,⟨Z1115,Z4489,Z1115,Z1115⟩,⟨Z1951,(R Z5176 u62 62),Z1951,Z1951⟩,⟨Z2679,(R Z5782 u106 106),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z396 1),Z3649,(R Z7128 u94 94),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),Z4680,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),(R Z5322 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2781 117),Z5974,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3830,Z7507,(R u78 Z631 78)⟩,⟨Z1436,(R (R (R Z4954 u15 15) u79 79) u91 91),Z1436,Z1436⟩,⟨Z2256,(R Z5447 u91 91),Z2256,Z2256⟩,⟨(R u121 Z2938 121),Z6306,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),Z6602,(R u65 Z29 65)⟩,⟨(R u4 Z978 4),Z4242,(R (R (R Z7762 u64 64) u94 94) u128 128),(R u4 Z978 4)⟩,⟨Z1805,Z5072,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5680,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3527,(R (R (R Z6847 u64 64) u94 94) u128 128),(R u65 Z219 65)⟩,⟨Z1155,(R Z4564 u106 106),Z1155,Z1155⟩,⟨(R u103 Z2005 103),Z5201,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2703,Z5808,Z2703,Z2703⟩⟩,⟨⟨Z456,Z3716,(R (R Z7201 u64 64) u128 128),Z456⟩,⟨Z1300,(R Z4716 u62 62),Z1300,Z1300⟩,⟨(R Z2157 u46 46),Z5360,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u53 Z2821 53),Z6046,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z3875,(R (R Z7538 u64 64) u128 128),(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1498 u94 94),(R (R Z4973 u15 15) u79 79),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2292 u106 106),(R Z5482 u91 91),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z2974 121),(R Z6362 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,Z6682,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4306 u62 62),(R (R Z7817 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z5099 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2602,Z5698,Z2602,Z2602⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3572,Z6943,(R (R Z303 u15 15) u39 39)⟩,⟨Z1180,Z4592,Z1180,Z1180⟩,⟨(R u103 Z2027 103),Z5252,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2725 53),Z5831,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3741,(R (R Z7306 u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R Z1336 u94 94),(R (R Z4914 u15 15) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2210,(R Z5388 u62 62),Z2210,Z2210⟩,⟨(R Z2881 u64 64),(R Z6130 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4074 u15 15) u79 79),Z7607,(R u96 Z804 96)⟩,⟨(R u96 Z1637 96),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2334,(R Z5507 u91 91),Z2334,Z2334⟩,⟨(R u121 Z3026 121),Z6422,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3412,Z6745,(R u4 Z157 4)⟩,⟨Z1070,(R Z4356 u91 91),Z1070,Z1070⟩,⟨(R u117 Z1903 117),(R Z5153 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,(R Z5763 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3598,Z7042,(R u4 Z353 4)⟩,⟨Z1215,(R Z4644 u62 62),Z1215,Z1215⟩,⟨(R u103 Z2060 103),Z5292,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2744 117),Z5859,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3787,Z7439,(R u68 Z580 68)⟩,⟨Z1367,(R (R (R Z4935 u15 15) u62 62) u79 79),Z1367,Z1367⟩,⟨Z2235,(R Z5406 u62 62),Z2235,Z2235⟩,⟨(R u57 Z2914 57),Z6226,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z888,(R (R Z4112 u15 15) u79 79),(R Z7649 u94 94),Z888⟩,⟨(R u65 Z1689 65),(R (R Z5029 u15 15) u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z5552,Z2413,Z2413⟩,⟨Z3086,(R (R Z6491 u64 64) u128 128),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 (R u117 Z3149 117) 121),(R Z6562 u94 94),(R u1 Z16 1)⟩,⟨Z938,(R Z4184 u62 62),(R (R Z7731 u64 64) u128 128),Z938⟩,⟨Z1765,(R (R (R Z5049 u15 15) u62 62) u79 79),Z1765,Z1765⟩,⟨(R u110 Z2482 110),(R Z5586 u62 62),(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨(R u1 Z186 1),Z3475,Z6824,(R u1 Z186 1)⟩,⟨(R Z1124 u94 94),(R Z4506 u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,Z5183,Z1957,Z1957⟩,⟨Z2684,(R Z5787 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z415 65),Z3675,(R (R Z7144 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R Z4685 u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),Z5328,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2785 117),(R Z5990 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3839,(R Z7512 u94 94),(R u78 Z635 78)⟩,⟨Z1447,(R (R (R Z4959 u15 15) u79 79) u91 91),Z1447,Z1447⟩,⟨Z2266,(R Z5451 u91 91),Z2266,Z2266⟩,⟨(R u121 Z2942 121),Z6318,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3263,(R (R Z6628 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4254 u91 91),(R (R Z7781 u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R Z5078 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5684,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3538,Z6861,(R Z249 u14 14)⟩,⟨Z1160,(R Z4569 u106 106),Z1160,Z1160⟩,⟨(R u103 Z2010 103),(R Z5210 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2707,(R Z5816 u62 62),Z2707,Z2707⟩⟩,⟨⟨(R Z466 u14 14),Z3722,(R (R Z7237 u64 64) u128 128),(R Z466 u14 14)⟩,⟨Z1310,Z4726,Z1310,Z1310⟩,⟨(R Z2162 u46 46),(R Z5374 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 Z2836 117),Z6074,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3883,(R (R Z7560 u64 64) u128 128),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z4977 u15 15) u62 62) u79 79),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨Z2308,(R (R Z5492 u62 62) u91 91),Z2308,Z2308⟩,⟨(R u121 Z2981 121),Z6374,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,(R (R Z6706 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4324 u91 91),(R (R Z7836 u64 64) u128 128),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5111,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2608,Z5702,Z2608,Z2608⟩⟩,⟨⟨(R u103 Z323 103),Z3579,(R (R Z6970 u64 64) u128 128),(R u103 Z323 103)⟩,⟨Z1185,Z4604,Z1185,Z1185⟩,⟨Z2041,(R Z5269 u106 106),Z2041,Z2041⟩,⟨(R u53 Z2729 53),(R Z5837 u62 62),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3759,(R (R Z7352 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R Z1340 u94 94),(R (R (R Z4919 u15 15) u62 62) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2217,Z5393,Z2217,Z2217⟩,⟨Z2892,Z6162,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4083 u15 15) u79 79) u106 106),Z7620,(R u65 Z840 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u110 Z2382 110),Z5525,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u121 Z3037 121),Z6442,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3418,Z6761,(R u68 Z162 68)⟩,⟨Z1082,(R (R Z4364 u62 62) u91 91),Z1082,Z1082⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5157,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2661,(R Z5768 u106 106),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z367 68),Z3603,Z7077,(R u68 Z367 68)⟩,⟨(R u96 Z1219 96),Z4652,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2065 103),Z5297,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2749 117),(R Z5864 u62 62),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3799,(R (R (R Z7452 u64 64) u94 94) u128 128),(R u68 Z587 68)⟩,⟨Z1398,(R (R Z4940 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2239,Z5411,Z2239,Z2239⟩,⟨(R u57 Z2926 57),Z6242,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z897,(R (R (R Z4116 u15 15) u62 62) u79 79),Z7662,Z897⟩,⟨Z1706,(R (R Z5033 u15 15) u79 79),Z1706,Z1706⟩,⟨(R u103 Z2435 103),Z5559,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3093,Z6498,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R (R (R Z6568 u64 64) u94 94) u128 128),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),Z4198,(R Z7736 u94 94),(R Z964 u91 91)⟩,⟨(R Z1790 u39 39),(R (R Z5053 u15 15) u79 79),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u110 Z2491 110),(R Z5668 u106 106),(R u110 Z2491 110),(R u110 Z2491 110)⟩⟩,⟨⟨(R u65 Z202 65),Z3489,Z6831,(R u65 Z202 65)⟩,⟨(R Z1128 u94 94),Z4511,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u110 Z1964 110),Z5189,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2693,Z5792,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z424 65),Z3692,Z7170,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z4692,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5333,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2789 117),Z6010,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3858,(R (R Z7521 u64 64) u128 128),(R u78 Z679 78)⟩,⟨Z1472,(R (R (R Z4963 u15 15) u79 79) u91 91),Z1472,Z1472⟩,⟨Z2274,(R (R Z5467 u91 91) u106 106),Z2274,Z2274⟩,⟨Z2946,Z6338,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3323,Z6646,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R Z4275 u106 106),(R (R Z7795 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5085,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2580,Z5688,Z2580,Z2580⟩⟩,⟨⟨(R u78 Z262 78),Z3546,(R (R Z6877 u64 64) u128 128),(R u78 Z262 78)⟩,⟨Z1164,(R Z4579 u106 106),Z1164,Z1164⟩,⟨(R u103 Z2014 103),(R Z5219 u91 91),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2714,(R Z5821 u62 62),Z2714,Z2714⟩⟩,⟨⟨(R Z490 u106 106),Z3729,(R (R Z7264 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1316,(R (R Z4904 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2195,(R Z5378 u106 106),Z2195,Z2195⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6098 u64 64) u128 128),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z3914 u91 91),Z7576,(R (R Z783 u15 15) u32 32)⟩,⟨Z1566,(R (R Z4994 u15 15) u79 79),Z1566,Z1566⟩,⟨(R Z2318 u46 46),(R Z5496 u91 91),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z3002 57),Z6394,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3376,Z6716,(R u4 Z145 4)⟩,⟨(R u117 Z1053 117),(R Z4343 u91 91),(R (R Z7848 u64 64) u128 128),(R u117 Z1053 117)⟩,⟨Z1865,Z5135,Z1865,Z1865⟩,⟨Z2613,(R Z5707 u62 62),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z339 4),Z3585,(R (R Z7008 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R Z1203 u32 32),Z4612,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2050,(R Z5273 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2736 53),Z5843,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3763,(R (R Z7391 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1347,(R (R Z4923 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2222,Z5397,Z2222,Z2222⟩,⟨Z2901,Z6182,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4093 u15 15) u79 79),(R (R Z7626 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R (R Z5020 u15 15) u79 79) u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u110 (R u78 Z2389 78) 110),Z5531,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨Z3061,(R Z6454 u94 94),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3425,Z6787,(R u68 Z166 68)⟩,⟨Z1090,Z4406,Z1090,Z1090⟩,⟨Z1925,Z5164,Z1925,Z1925⟩,⟨Z2666,(R Z5774 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z377 68),Z3633,Z7093,(R u68 Z377 68)⟩,⟨Z1224,(R Z4666 u62 62),Z1224,Z1224⟩,⟨Z2072,(R Z5308 u62 62),Z2072,Z2072⟩,⟨Z2753,(R Z5871 u62 62),Z2753,Z2753⟩⟩,⟨⟨Z595,Z3806,(R (R Z7473 u64 64) u128 128),Z595⟩,⟨Z1410,(R (R Z4945 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2243,(R Z5417 u62 62),Z2243,Z2243⟩,⟨(R u121 Z2930 121),Z6270,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z908,Z4126,(R (R Z7681 u64 64) u128 128),Z908⟩,⟨Z1726,(R (R Z5037 u15 15) u79 79),Z1726,Z1726⟩,⟨(R u103 Z2444 103),(R Z5564 u62 62),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3100 u128 128),Z6514,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3105,(R (R Z6532 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z916,Z4158,(R (R (R Z7696 u64 64) u94 94) u128 128),Z916⟩,⟨Z1738,(R (R Z5042 u15 15) u79 79),Z1738,Z1738⟩,⟨Z2463,(R Z5570 u62 62),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z171 68),Z3443,Z6803,(R u68 Z171 68)⟩,⟨Z1105,(R Z4475 u106 106),Z1105,Z1105⟩,⟨(R Z1948 u46 46),Z5172,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2673,(R Z5779 u106 106),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z389 1),Z3644,Z7123,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z4676,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z5319 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),Z5962,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3827,Z7496,(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1431 96),(R (R (R Z4950 u15 15) u62 62) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2253,(R Z5428 u91 91),Z2253,Z2253⟩,⟨(R u121 Z2935 121),Z6294,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3237,Z6594,(R u65 Z26 65)⟩,⟨Z970,Z4226,(R (R (R Z7747 u64 64) u94 94) u128 128),Z970⟩,⟨Z1799,(R Z5058 u91 91),Z1799,Z1799⟩,⟨Z2507,Z5673,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3501,(R Z6839 u94 94),(R u65 Z213 65)⟩,⟨Z1146,(R Z4560 u106 106),Z1146,Z1146⟩,⟨Z1969,Z5194,Z1969,Z1969⟩,⟨Z2699,Z5802,Z2699,Z2699⟩⟩,⟨⟨Z436,Z3710,Z7196,Z436⟩,⟨Z1294,(R Z4704 u62 62),Z1294,Z1294⟩,⟨Z2151,Z5355,Z2151,Z2151⟩,⟨(R u53 Z2810 53),(R (R Z6028 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z3863,(R Z7529 u94 94),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1495 u94 94),(R (R Z4970 u15 15) u79 79),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2289 u106 106),(R (R Z5479 u62 62) u91 91),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),Z6350,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3339,Z6666,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z4298,(R (R Z7807 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5094 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2599,Z5695,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z274 78),Z3566,(R (R Z6931 u64 64) u128 128),(R u78 Z274 78)⟩,⟨Z1177,(R (R Z4584 u62 62) u106 106),Z1177,Z1177⟩,⟨(R u103 Z2024 103),(R Z5248 u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2721 53),(R Z5826 u62 62),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z517,Z3737,(R (R Z7286 u64 64) u128 128),Z517⟩,⟨Z1330,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨Z2207,Z5384,Z2207,Z2207⟩,⟨Z2875,Z6118,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4064 u15 15) u79 79) u91 91),(R Z7592 u94 94),(R u78 Z799 78)⟩,⟨(R u96 Z1588 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u110 Z2323 110),(R (R Z5504 u62 62) u91 91),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨(R u57 Z3013 57),(R Z6410 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3385,Z6737,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),(R Z4353 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),(R Z5150 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2635,(R (R Z5759 u62 62) u106 106),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z347 4),Z3594,(R (R Z7035 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1211,Z4636,Z1211,Z1211⟩,⟨(R u103 Z2057 103),Z5285,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2741 117),(R Z5855 u62 62),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3782,Z7420,(R u4 Z566 4)⟩,⟨Z1359,(R (R Z4931 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2230,Z5403,Z2230,Z2230⟩,⟨(R Z2909 u128 128),Z6210,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z882,(R (R Z4106 u15 15) u79 79),Z7641,Z882⟩,⟨(R u1 Z1672 1),(R (R Z5026 u15 15) u79 79),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2402,(R Z5547 u106 106),Z2402,Z2402⟩,⟨(R Z3075 u64 64),Z6486,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u117 Z3136 117) 121),(R Z6549 u94 94),(R u1 Z13 1)⟩,⟨Z926,Z4178,Z7720,Z926⟩,⟨(R Z1762 u106 106),(R (R Z5046 u15 15) u79 79),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5576,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z175,Z3470,(R (R Z6817 u64 64) u128 128),Z175⟩,⟨Z1118,Z4491,Z1118,Z1118⟩,⟨(R u110 Z1952 110),Z5177,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2680,(R Z5783 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z3651,(R Z7135 u94 94),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z4682,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),(R Z5323 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2782 117),Z5978,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3833,Z7509,(R u78 Z632 78)⟩,⟨(R u96 Z1438 96),(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2259,(R Z5448 u91 91),Z2259,Z2259⟩,⟨(R u121 Z2939 121),(R Z6309 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3259 u128 128),Z6606,(R u65 Z30 65)⟩,⟨(R u4 Z980 4),Z4244,(R (R (R Z7767 u64 64) u94 94) u128 128),(R u4 Z980 4)⟩,⟨(R u103 Z1808 103),(R Z5073 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5681,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3530,Z6853,Z225⟩,⟨Z1156,(R Z4565 u106 106),Z1156,Z1156⟩,⟨(R u103 Z2007 103),(R Z5206 u62 62),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2704,(R Z5809 u62 62),Z2704,Z2704⟩⟩,⟨⟨(R Z461 u14 14),Z3718,(R (R Z7214 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1302,Z4718,Z1302,Z1302⟩,⟨(R Z2159 u46 46),(R Z5361 u62 62),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u117 Z2833 117),Z6050,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z3880,Z7544,(R u110 (R u78 Z696 78) 110)⟩,⟨Z1499,(R (R Z4974 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2293,(R Z5484 u91 91),Z2293,Z2293⟩,⟨(R u121 Z2976 121),(R Z6364 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,(R (R Z6685 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4308 u62 62),Z7821,(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R (R Z5100 u62 62) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2605,Z5699,Z2605,Z2605⟩⟩,⟨⟨(R Z304 u39 39),Z3574,(R (R Z6945 u64 64) u128 128),(R Z304 u39 39)⟩,⟨Z1181,Z4599,Z1181,Z1181⟩,⟨(R u103 Z2028 103),(R Z5256 u62 62),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2726 53),(R Z5833 u62 62),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3750,(R (R Z7319 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1337 u94 94),(R (R Z4915 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2212,Z5390,Z2212,Z2212⟩,⟨Z2882,Z6134,Z2882,Z2882⟩⟩,⟨⟨Z811,(R (R Z4076 u15 15) u79 79),(R (R Z7611 u64 64) u128 128),Z811⟩,⟨(R u96 Z1638 96),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2347,(R (R Z5508 u62 62) u91 91),Z2347,Z2347⟩,⟨(R u121 Z3027 121),Z6426,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3413,Z6746,(R u4 Z158 4)⟩,⟨Z1076,(R Z4358 u91 91),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z5154 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2658,(R Z5764 u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3599,(R (R Z7052 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),Z4646,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2061 103),Z5293,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2745 117),(R Z5860 u62 62),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3789,Z7441,(R u68 Z581 68)⟩,⟨Z1394,(R (R Z4936 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2236,Z5407,Z2236,Z2236⟩,⟨(R u57 Z2917 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z889,(R (R (R Z4113 u15 15) u62 62) u79 79),(R Z7650 u94 94),Z889⟩,⟨(R u65 Z1692 65),(R (R Z5030 u15 15) u79 79),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2426 u15 15) u39 39),Z5553,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3087,(R (R Z6492 u64 64) u128 128),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3206 u94 94) u128 128),(R (R (R Z6565 u64 64) u94 94) u128 128),(R u1 Z17 1)⟩,⟨Z940,Z4186,(R (R Z7732 u64 64) u128 128),Z940⟩,⟨(R Z1787 u39 39),(R (R Z5050 u15 15) u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u110 Z2484 110),(R Z5664 u106 106),(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨(R u1 Z188 1),Z3477,Z6826,(R u1 Z188 1)⟩,⟨Z1125,(R Z4508 u62 62),Z1125,Z1125⟩,⟨(R u110 Z1961 110),(R Z5185 u62 62),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2690,(R (R Z5788 u62 62) u106 106),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z418 65),Z3677,Z7149,(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z4686 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z5330 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2786 117),Z5994,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z644,Z3840,Z7513,Z644⟩,⟨Z1450,(R (R (R Z4960 u15 15) u79 79) u91 91),Z1450,Z1450⟩,⟨Z2267,(R Z5453 u91 91),Z2267,Z2267⟩,⟨(R u121 Z2943 121),Z6322,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,Z6630,(R u65 Z34 65)⟩,⟨(R u4 Z987 4),Z4258,(R (R Z7786 u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5080,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5685 u62 62),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3539,(R (R Z6862 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1161,(R Z4572 u106 106),Z1161,Z1161⟩,⟨(R u103 Z2011 103),(R Z5214 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2709,Z5817,Z2709,Z2709⟩⟩,⟨⟨(R u78 Z467 78),Z3725,(R (R Z7247 u64 64) u128 128),(R u78 Z467 78)⟩,⟨Z1311,(R Z4730 u62 62),Z1311,Z1311⟩,⟨Z2189,(R Z5375 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2843 117),Z6078,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3884,(R (R Z7565 u64 64) u128 128),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R Z4978 u15 15) u79 79),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨Z2310,(R Z5493 u91 91),Z2310,Z2310⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,(R (R Z6708 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4338 u91 91),(R (R Z7841 u64 64) u128 128),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5112,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2609,(R Z5703 u62 62),Z2609,Z2609⟩⟩,⟨⟨(R Z328 u79 79),Z3581,(R (R Z6981 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1186,Z4606,Z1186,Z1186⟩,⟨Z2044,(R Z5270 u106 106),Z2044,Z2044⟩,⟨(R u53 Z2731 53),Z5838,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3760,(R (R (R Z7361 u64 64) u94 94) u128 128),(R u4 Z551 4)⟩,⟨Z1342,(R (R Z4920 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2219,Z5394,Z2219,Z2219⟩,⟨Z2895,(R (R Z6166 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4084 u15 15) u79 79) u106 106),(R (R Z7622 u64 64) u128 128),(R u65 Z843 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R (R Z5017 u15 15) u79 79) u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z5526,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R u121 Z3039 121),(R (R Z6445 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3420,(R (R Z6763 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1084,Z4374,Z1084,Z1084⟩,⟨(R u117 Z1914 117),Z5158,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,(R Z5770 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z371 68),Z3613,(R (R Z7081 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1221,Z4658,Z1221,Z1221⟩,⟨(R u103 Z2066 103),(R Z5301 u62 62),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2750 117),(R Z5866 u62 62),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3801,(R (R Z7460 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1403,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1403,Z1403⟩,⟨Z2240,Z5412,Z2240,Z2240⟩,⟨(R u57 Z2927 57),Z6246,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z899,(R (R Z4118 u15 15) u79 79),(R (R Z7666 u64 64) u128 128),Z899⟩,⟨Z1712,(R (R (R Z5034 u15 15) u62 62) u79 79),Z1712,Z1712⟩,⟨(R u103 Z2438 103),Z5560,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3094,Z6502,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3232 u64 64),Z6573,(R u65 Z22 65)⟩,⟨Z966,Z4206,(R Z7738 u94 94),Z966⟩,⟨(R Z1791 u39 39),(R (R (R Z5054 u15 15) u62 62) u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u110 Z2493 110),(R Z5669 u106 106),(R u110 Z2493 110),(R u110 Z2493 110)⟩⟩,⟨⟨(R u65 Z206 65),Z3491,Z6834,(R u65 Z206 65)⟩,⟨Z1129,Z4512,Z1129,Z1129⟩,⟨(R u110 Z1965 110),(R Z5190 u62 62),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2694,(R Z5794 u62 62),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z427 65),Z3696,(R (R Z7171 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z4696,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z5334,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2805,Z6018,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z680 78),Z3859,(R Z7522 u94 94),(R u78 Z680 78)⟩,⟨Z1473,(R (R (R (R Z4964 u15 15) u62 62) u79 79) u91 91),Z1473,Z1473⟩,⟨Z2276,(R (R Z5470 u91 91) u106 106),Z2276,Z2276⟩,⟨(R u57 Z2948 57),Z6342,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3325,(R (R Z6650 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),Z4282,(R (R Z7796 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z5086 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z5689,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z263 78),Z3547,(R (R Z6882 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1165,(R Z4580 u106 106),Z1165,Z1165⟩,⟨(R u103 Z2018 103),(R (R Z5220 u62 62) u91 91),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2715,Z5822,Z2715,Z2715⟩⟩,⟨⟨Z493,Z3730,(R (R Z7271 u64 64) u128 128),Z493⟩,⟨Z1317,(R (R Z4905 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2196,(R Z5379 u106 106),Z2196,Z2196⟩,⟨(R u117 Z2847 117),(R (R Z6100 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z3935 u106 106),(R (R Z7577 u64 64) u128 128),(R (R Z784 u14 14) u32 32)⟩,⟨Z1568,(R (R Z4995 u15 15) u79 79),Z1568,Z1568⟩,⟨(R Z2319 u46 46),(R Z5498 u91 91),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3003 57),(R (R Z6398 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3378,Z6725,(R u4 Z146 4)⟩,⟨(R u117 Z1056 117),(R Z4344 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5136 u62 62),Z1871,Z1871⟩,⟨Z2621,(R Z5755 u106 106),Z2621,Z2621⟩⟩,⟨⟨(R u4 Z340 4),Z3586,(R (R Z7015 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),(R Z4616 u62 62),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2052 u39 39),(R (R Z5275 u62 62) u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2737 117),(R Z5845 u62 62),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3775,(R (R Z7396 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1348,(R (R Z4925 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2223,Z5398,Z2223,Z2223⟩,⟨Z2904,Z6186,Z2904,Z2904⟩⟩,⟨⟨Z859,(R (R Z4095 u15 15) u79 79),(R (R Z7631 u64 64) u128 128),Z859⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5021 u15 15) u79 79),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u110 (R u78 Z2390 78) 110),(R Z5542 u106 106),(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨Z3066,Z6462,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3427,(R (R Z6792 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1093,Z4410,Z1093,Z1093⟩,⟨Z1931,Z5165,Z1931,Z1931⟩,⟨Z2667,(R Z5775 u106 106),Z2667,Z2667⟩⟩,⟨⟨(R u68 Z378 68),Z3635,(R (R Z7094 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1226 96),(R Z4668 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2073,Z5309,Z2073,Z2073⟩,⟨(R u53 Z2754 53),(R Z5872 u62 62),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z599,Z3808,(R (R Z7478 u64 64) u128 128),Z599⟩,⟨(R Z1415 u32 32),(R (R Z4946 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2244,(R Z5419 u91 91),Z2244,Z2244⟩,⟨(R u121 Z2931 121),Z6274,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z911,(R Z4130 u91 91),(R (R Z7686 u64 64) u128 128),Z911⟩,⟨Z1729,(R (R Z5038 u15 15) u79 79),Z1729,Z1729⟩,⟨(R Z2450 u79 79),Z5565,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3101 u128 128),Z6522,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39910 ok39910)
