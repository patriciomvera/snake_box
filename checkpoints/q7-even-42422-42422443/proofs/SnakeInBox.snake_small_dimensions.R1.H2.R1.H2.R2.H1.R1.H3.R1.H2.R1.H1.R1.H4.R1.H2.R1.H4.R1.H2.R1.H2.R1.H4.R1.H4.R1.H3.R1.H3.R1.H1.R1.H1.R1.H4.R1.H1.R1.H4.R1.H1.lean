import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s37907 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 1044917583902130198) (lf 90117)) (node (lf 56628540203047) (lf 98964972961844) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 837764096207568940) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321753) (lf 1022418282294476848) (lf 6510321753) (lf 6510321753))) (node (node (lf 1384593) (lf 3162439) (lf 7674701315354766327856) (lf 1384593)) (node (lf 103915728511147) (lf 139646903238768) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973352521) (lf 918836583665713206) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 6936642381429482881036) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879456911) (lf 3473785) (lf 7674737355146901635140) (lf 11879456911)) (node (lf 7583703081) (lf 15435874358) (lf 7583703081) (lf 7583703081)) (node (lf 100949364581849158054887438) (lf 1144027563506401358) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 6789194530728616263694) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627475) (lf 16912539772) (lf 12550627475) (lf 12550627475)) (node (lf 94300641405253634983526424) (lf 810734797969588254) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 119311441649815) (lf 140752723230734) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 8560172037099036901396) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1138823) (lf 3309861) (lf 140747823890458) (lf 1138823)) (node (lf 7046766631) (lf 1008918475643289676) (lf 7046766631) (lf 7046766631)) (node (lf 4094107697) (lf 9371783754641110941742) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 1022438074040942648) (lf 1859779) (lf 1859779))) (node (node (lf 10403045515) (lf 3473751) (lf 1044931877553291312) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 10604183582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 126451354222646) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 7674638245168773726220) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 3473791) (lf 140750776680518) (lf 12013756563)) (node (lf 3959840787) (lf 117661435084876) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 9298194966416557129828) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1153029266276384782) (lf 2023651) (lf 2023651))) (node (node (lf 52231030431771) (lf 1035914784640122910) (lf 52231030431771) (lf 52231030431771)) (node (lf 105016045559963) (lf 9297996769550045495326) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101272279) (lf 140752723279892) (lf 15101272279) (lf 15101272279)) (node (lf 115457101795695841518534718) (lf 7674539171474529533974) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1220741) (lf 3375413) (lf 8560081975002093977638) (lf 1220741)) (node (lf 15637881001) (lf 1135020364855738446) (lf 15637881001) (lf 15637881001)) (node (lf 15369543875) (lf 1135002771931398190) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1022435875822960708) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 8117504242315940200504) (lf 7527046280383705464964)) (node (lf 91277957943850287122137102) (lf 139649520484396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947140) (lf 963872582355566650) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 8560226075896518934540) (lf 8389501005) (lf 8389501005))) (node (node (lf 711652314142883974) (lf 12080021511) (lf 140752253075548) (lf 711652314142883974)) (node (lf 103916265447603) (lf 125358687682646) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709085556881) (lf 1022401787203895308) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 7010438369321756573716) (lf 2007221) (lf 2007221))) (node (node (lf 794649) (lf 94565516541957) (lf 794649) (lf 794649)) (node (lf 4094074925) (lf 8486466131094915432478) (lf 4094074925) (lf 4094074925)) (node (lf 1567320846489067596) (lf 1022418280818081818) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3162371) (lf 6936768487716607623190) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3473723) (lf 6936804530807277813808) (lf 204817)) (node (lf 12550758563) (lf 1035953267681312868) (lf 12550758563) (lf 12550758563)) (node (lf 127007486173379) (lf 9298077846437966217268) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 140751447810128) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600770206283894702214) (lf 3506539) (lf 936852082894962748) (lf 7600770206283894702214)) (node (lf 7010555477762724118670) (lf 112162266251316) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960629901) (lf 8412724216084984234060) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927759) (lf 6936651389728249266190) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 15033171975) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 139653278580836) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960776175764) (lf 1022398488803180558) (lf 120960776175764) (lf 120960776175764)) (node (lf 66527500640313) (lf 792714904586289172) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414891845003001860) (lf 95666438012974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341807) (lf 6862972516317008347180) (lf 4228341807) (lf 4228341807)) (node (lf 53332689936415) (lf 936838890701586468) (lf 53332689936415) (lf 53332689936415)) (node (lf 3293453) (lf 846759199626461206) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 792718203121172506) (lf 155655)) (node (lf 96218610196643) (lf 112159112134710) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200551866527) (lf 927836088755142700) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709890961617) (lf 1022438073504071728) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1646761) (lf 3342663) (lf 1153025970023153712) (lf 1646761)) (node (lf 103915728511141) (lf 94568603549726) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 102262634922038) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 1153002877862707212) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3219847) (lf 936856480941473860) (lf 14027202705)) (node (lf 97318524526737) (lf 17046683702) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858300559) (lf 1008923971792142422) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 8560081961807954444302) (lf 958563) (lf 958563))) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (node (lf 101716906541208) (lf 810734801861902366) (lf 101716906541208) (lf 101716906541208)) (node (lf 118761685827734) (lf 1022408384810631188) (lf 118761685827734) (lf 118761685827734)) (node (lf 139104664395965) (lf 936830092662407188) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3260711) (lf 7231916400593078714404) (lf 1335435)) (node (lf 3825606697) (lf 112159112495180) (lf 3825606697) (lf 3825606697)) (node (lf 1441185969646010416) (lf 8486430111093989425198) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 1022421581634715708) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624369291) (lf 3277145) (lf 7674692312553558081592) (lf 13624369291)) (node (lf 26941189349415) (lf 98967589650476) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695947) (lf 139646433427510) (lf 1695947) (lf 1695947)) (node (lf 1958059) (lf 6936804511016068513804) (lf 1958059) (lf 1958059))) (node (node (lf 10182836929063844724740) (lf 8926396423) (lf 1153040265822011472) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 13691191372) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434513) (lf 1135032458745413732) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 8560226076996030562318) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 86870345056286) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221098) (lf 8265060166213724373022) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101272217) (lf 1022418280549646358) (lf 15101272217) (lf 15101272217)) (node (lf 140754603131118) (lf 6493992586751244533782) (lf 140754603131118) (lf 140754603131118)))) (node (node (node (lf 122887) (lf 3359031) (lf 8560118003799113007142) (lf 122887)) (node (lf 3959791659) (lf 1035945571099918422) (lf 3959791659) (lf 3959791659)) (node (lf 1630279) (lf 918833285130797108) (lf 1630279) (lf 1630279)) (node (lf 108203214782563297027211302) (lf 1022431477910601798) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43433863667727) (lf 3457381) (lf 1153040264211398712) (lf 43433863667727)) (node (lf 105015240155303) (lf 112161863598126) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301387) (lf 9298167921729048674362) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676941) (lf 1153042460281896972) (lf 15906676941) (lf 15906676941))) (node (node (lf 963857191810515078) (lf 442375) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322190992) (lf 1022418279878557708) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 6789095454835348815892) (lf 8121147479) (lf 8121147479))) (node (node (lf 2617548835) (lf 1135001673023848492) (lf 2617548835) (lf 2617548835)) (node (lf 11658900734477227950124) (lf 8486511167091189219358) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16980386013) (lf 1022431474957811738) (lf 16980386013) (lf 16980386013)) (node (lf 3547567) (lf 8117360108436166410262) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3375425) (lf 8117396151526836600880) (lf 598041)) (node (lf 33538393350187) (lf 125352379449349) (lf 33538393350187) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 9298086853637220974644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 140752723837016) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 3441009) (lf 1153042463503122492) (lf 1187857)) (node (lf 8781505959783715618958) (lf 125356405981236) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1035940072535146572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449731119) (lf 8559964868217642598414) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 15301927012) (lf 14563877013) (lf 14563877013)) (node (lf 93696104730989123407855638) (lf 139653412798566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1022408384407977998) (lf 1761367) (lf 1761367)) (node (lf 13872496543862660726840) (lf 7010591491709087449108) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 125906229436579) (lf 1144009971790233646) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228309023) (lf 783720900679024684) (lf 4228309023) (lf 4228309023)) (node (lf 69825364418591) (lf 140752723410980) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244303) (lf 855766398881218582) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548875) (lf 3211553) (lf 1153022670011826202) (lf 548875)) (node (lf 8486285992611741450374) (lf 8926462006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 139650796044446) (lf 1035922479812231212) (lf 139650796044446) (lf 139650796044446)) (node (lf 123709823844560) (lf 140752723509296) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1812045835) (lf 3359055) (lf 891809489551409200) (lf 1812045835)) (node (lf 130304812916909) (lf 102265185058846) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270277) (lf 1008919572671742006) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 6493947545257412608012) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3441021) (lf 990899676470018116) (lf 1812111379)) (node (lf 97318457376912) (lf 123157785346106) (lf 97318457376912) (lf 97318457376912)) (node (lf 113813078204559) (lf 1144031961552912470) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 1153022669206519822) (lf 974899) (lf 974899))) (node (node (lf 2080563215) (lf 918821194328277022) (lf 2080563215) (lf 2080563215)) (node (lf 34638710399003) (lf 963857187447685150) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769431) (lf 1022421578950361108) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609204125884) (lf 1044916484390502420) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1597603) (lf 3391789) (lf 1153024869706203172) (lf 1597603)) (node (lf 11879653543) (lf 963883578881130574) (lf 11879653543) (lf 11879653543)) (node (lf 13624729795) (lf 1008901981559586862) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1044959920737026108) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797105876965343236) (lf 3244381) (lf 7674701319752812838968) (lf 9887797105876965343236)) (node (lf 61026184060967) (lf 113261241024556) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 918836586618650682) (lf 1679437) (lf 1679437)) (node (lf 1071986468854513834) (lf 7010609501709550452748) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 810731505810817156) (lf 10603446279) (lf 1044949469739335760) (lf 810731505810817156)) (node (lf 33538930286629) (lf 123159127523406) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418129) (lf 1135033558257041510) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 1044913185855619086) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421510402190) (lf 810742499852582956) (lf 87421510402190) (lf 87421510402190)) (node (lf 855786745484361882) (lf 7896134291938117009438) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1802394) (lf 1022431474689376278) (lf 1802394) (lf 1802394)) (node (lf 140204243271870) (lf 738672808569372694) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1171591) (lf 3522871) (lf 8117423167627042734118) (lf 1171591)) (node (lf 90067113590792198824411146) (lf 117656804851798) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 56630687948871) (lf 1135006070465806388) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 1044959921408114758) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81605370723245044590043142) (lf 3424615) (lf 1153049060304551992) (lf 81605370723245044590043142)) (node (lf 131403519221903) (lf 125356003328046) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 9371972912422530613306) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 6493920524759159963662) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410071) (lf 12483354682) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 15033303136) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482329) (lf 1022425976460066828) (lf 16443482329) (lf 16443482329)) (node (lf 8523800631) (lf 8560027921910960783380) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476983971) (lf 95666437537838) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 1026907584512950302) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305037) (lf 1044959918455324698) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 6936804516513626652694) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3522881) (lf 7010609521500759752752) (lf 1253511)) (node (lf 26941055082509) (lf 1144039658604183652) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9371972909123995729972) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 127558583386206) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5435957263) (lf 3359091) (lf 7969930293024530235454) (lf 5435957263)) (node (lf 62125695688749) (lf 138550545711156) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784587) (lf 963883577471844430) (lf 52232238784587) (lf 52232238784587)) (node (lf 17114718415) (lf 693632414249074702) (lf 17114718415) (lf 17114718415))) (node (node (lf 1270031589404983306) (lf 917511) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 3825655861) (lf 16912449656) (lf 3825655861) (lf 3825655861)) (node (lf 52232775720983) (lf 1022424877082640398) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007675) (lf 8560117993903508357140) (lf 1007675) (lf 1007675))) (node (node (lf 125906229502117) (lf 927840488345157684) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 810742494550982700) (lf 8523341855) (lf 8523341855)) (node (lf 12913288357932668928030) (lf 1022421580158320678) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195157) (lf 891795195900248086) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 936833391197290522) (lf 1138821)) (node (lf 1384489) (lf 102263507845178) (lf 1384489) (lf 1384489)) (node (lf 516157) (lf 1144008871808794668) (lf 516157) (lf 516157)) (node (lf 827491) (lf 1022424879901212728) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3244369) (lf 1153035865627951152) (lf 9597722763)) (node (lf 130304812884109) (lf 123155906297886) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 1144037459110920246) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 6936768482219049484300) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 3359103) (lf 936857580453101638) (lf 10403094675)) (node (lf 3959857203) (lf 12483231802) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 1135030259722092640) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111830139851395718072385586) (lf 1153025967741452302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375596047) (lf 963857190736281630) (lf 6375596047) (lf 6375596047)) (node (lf 94905178124558541550600218) (lf 7600896314765679738910) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210438467608) (lf 1022435872601735188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529118) (lf 6493947550754970746902) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 172037) (lf 3359023) (lf 1153035864822644772) (lf 172037)) (node (lf 12416524453) (lf 113257214492679) (lf 12416524453) (lf 12416524453)) (node (lf 97926681079912863791333380) (lf 9371972905825460846638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041039229092) (lf 104460249186366) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552835723) (lf 3318163) (lf 1153025970560024632) (lf 112711552835723)) (node (lf 34637770711055) (lf 126455380754476) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140421) (lf 927843785336537146) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 1153029266142167052) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517438318590189256710) (lf 11678031918) (lf 1153042465382170712) (lf 84023517438318590189256710)) (node (lf 93089501971846011145191444) (lf 13825409102) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085573325) (lf 124807724097604) (lf 123709085573325) (lf 123709085573325)) (node (lf 2072821) (lf 6124994653782087483412) (lf 2072821) (lf 2072821))) (node (node (lf 855771350710796430) (lf 963864887183458348) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107771) (lf 927828392173748254) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1044959918186889238) (lf 1810525) (lf 1810525)) (node (lf 141304291885280) (lf 8117315072439892623382) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 139271) (lf 3309881) (lf 1153035864956862502) (lf 139271)) (node (lf 11611234443) (lf 123154362925152) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 8264979113515059462196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 1022438075651555408) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 96217938911371) (lf 3309929) (lf 1153029269363392572) (lf 96217938911371)) (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301325) (lf 9372080998813587701818) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 1153002877996924942) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 14362001413) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 126459138850916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443449493) (lf 76972458491916) (lf 16443449493) (lf 16443449493)) (node (lf 17114783975) (lf 7010555462912068419604) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894308389) (lf 1008901982968873006) (lf 55528894308389) (lf 55528894308389)) (node (lf 138551150198956) (lf 1144001175227334686) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690001999) (lf 1022420480512458788) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178765) (lf 1153022669743390742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253509) (lf 3227973) (lf 8117414165925346115632) (lf 1253509)) (node (lf 90673421238059478307651620) (lf 126452763656294) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 1144013269855240244) (lf 7047028807) (lf 7047028807)) (node (lf 108807751456828358694338600) (lf 1152999579327774732) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 401425) (lf 3375481) (lf 972881979425620030) (lf 401425)) (node (lf 62125695672361) (lf 13825065014) (lf 62125695672361) (lf 62125695672361)) (node (lf 61029271347279) (lf 1026933972255146062) (lf 61029271347279) (lf 61029271347279)) (node (lf 62129454063665) (lf 1153011674090078222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671579283) (lf 983047) (lf 10671579283) (lf 10671579283)) (node (lf 8120639543) (lf 774706000950558750) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 1022435872199081998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675216444) (lf 1153024868632461332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526040113556504708) (lf 1035926879402246196) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 9371756731943835041836) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338141) (lf 1022431475763118118) (lf 6510338141) (lf 6510338141)) (node (lf 3326229) (lf 1153035863883120662) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3293463) (lf 140747555454998) (lf 155653)) (node (lf 88858040197222780681601030) (lf 98964099989511) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 9371783753541599313964) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321745) (lf 1022420481317765168) (lf 6510321745) (lf 6510321745))) (node (node (lf 1646737) (lf 3211591) (lf 8117423173124600873008) (lf 1646737)) (node (lf 97318390292621) (lf 139646433361927) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047094345) (lf 927843783054671926) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 7231790286609372577804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940559) (lf 3506553) (lf 891820484667686980) (lf 14026940559)) (node (lf 7583703057) (lf 917558) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 1135020364117508174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488242360368) (lf 6936768483318561112078) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12550627467) (lf 17046683653) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 6862999530218191224862) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415255) (lf 1022399588717477908) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224653533) (lf 1153029266679037972) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204359) (lf 3162407) (lf 1153049058291286042) (lf 1204359)) (node (lf 3288670245) (lf 1026932874152804428) (lf 3288670245) (lf 3288670245)) (node (lf 499769) (lf 7600977388355065577518) (lf 499769) (lf 499769)) (node (lf 1859747) (lf 124806918553656) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3178841) (lf 140749300285488) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 138549069316126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 1135033558256894006) (lf 1679563) (lf 1679563)) (node (lf 1941675) (lf 792710506539778060) (lf 1941675) (lf 1941675))) (node (node (lf 801725406134829203) (lf 3506559) (lf 1153049061244076102) (lf 801725406134829203)) (node (lf 12550840499) (lf 123158993305676) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 9371981942711529554020) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 1153030365788028942) (lf 2023603) (lf 2023603))) (node (node (lf 52228882882575) (lf 1035914784774340638) (lf 52228882882575) (lf 52228882882575)) (node (lf 103916399648923) (lf 9371783745845017919518) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 1022401787874983958) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953199) (lf 693636812295585814) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1351813) (lf 3391797) (lf 1153018272770555942) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1008923973335646294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15369576645) (lf 1144009971320356910) (lf 15369576645) (lf 15369576645)) (node (lf 57731273252903) (lf 124807723860036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891447050372) (lf 3514795) (lf 936849883871707192) (lf 918828891447050372)) (node (lf 91277957943849737030778894) (lf 98967723868206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 963872582892437562) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389500973) (lf 1153035863212032012) (lf 8389500973) (lf 8389500973))) (node (node (lf 7895918115861830975622) (lf 12080701492) (lf 1153049062720471132) (lf 7895918115861830975622)) (node (lf 101716973740181) (lf 126458199326806) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 1022407284762116108) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023543) (lf 7674521155976508391444) (lf 2023543) (lf 2023543))) (node (node (lf 794641) (lf 94566926385196) (lf 794641) (lf 794641)) (node (lf 8389107765) (lf 963857189192777758) (lf 8389107765) (lf 8389107765)) (node (lf 1567320846489067596) (lf 1022420479841370138) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 3260675) (lf 7010555464011580047382) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3522875) (lf 7010591507102250238000) (lf 335889)) (node (lf 12550758539) (lf 125351842578437) (lf 12550758539) (lf 12550758539)) (node (lf 127008023044291) (lf 8265069185507607035956) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 140752723771472) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 1153035866433257532) (lf 7600842263877932630150)) (node (lf 8781505959783715651750) (lf 113261777895476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 8486529206778466173004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 7010438366023221690382) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 15033491552) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 15435956326) (lf 31339772698647) (lf 31339772698647)) (node (lf 134155184308372) (lf 1022399588314824718) (lf 134155184308372) (lf 134155184308372)) (node (lf 13872496543863466164312) (lf 8560081965106489327636) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414894044227608580) (lf 95665028186119) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341791) (lf 7600842279266732589100) (lf 4228341791) (lf 4228341791)) (node (lf 69825498701855) (lf 1022435873675477028) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326221) (lf 1153024868766679062) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3277083) (lf 8560081968405024210970) (lf 548871)) (node (lf 127005338443943) (lf 123154228576310) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551768223) (lf 9371873825534146887724) (lf 140200551768223) (lf 140200551768223)) (node (lf 141302345474265) (lf 96763667791920) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7379454317793767374980) (lf 3391821) (lf 8117450194722365145136) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 95668115193886) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 1135009369000722486) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 6493929530858903093260) (lf 893027) (lf 893027))) (node (node (lf 936845489248256140) (lf 3375485) (lf 8560226106682844512324) (lf 936845489248256140)) (node (lf 797232803100295312) (lf 112162668904506) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405666967751) (lf 1026938370301657174) (lf 131405666967751) (lf 131405666967751)) (node (lf 958547) (lf 1153018271159943182) (lf 958547) (lf 958547))) (node (node (lf 2080595983) (lf 810734803271188510) (lf 2080595983) (lf 2080595983)) (node (lf 12416516248) (lf 810734802398773278) (lf 12416516248) (lf 12416516248)) (node (lf 135254427492502) (lf 1022413882368851988) (lf 135254427492502) (lf 135254427492502)) (node (lf 139104127525053) (lf 8560226080294565445652) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3309863) (lf 7674638258362913259556) (lf 1597579)) (node (lf 7046832169) (lf 1135019265209892940) (lf 7046832169) (lf 7046832169)) (node (lf 4765294659) (lf 927837188266770478) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1022424880169648188) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 846777891324133432) (lf 7453250302387237781643)) (node (lf 34637904994347) (lf 11543167020) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893197963) (lf 7600977394952135344186) (lf 13893197963) (lf 13893197963)) (node (lf 1859787) (lf 7010591487311040937996) (lf 1859787) (lf 1859787))) (node (node (lf 1243022086067363844) (lf 8926461959) (lf 990906273539784784) (lf 1243022086067363844)) (node (lf 12550824083) (lf 138552156323916) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1144039658134372452) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389599349) (lf 1153035863346249742) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031895) (lf 86870479274014) (lf 105014032031895) (lf 105014032031895)) (node (lf 855787295844221082) (lf 8412634118803669221406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008925627905540248) (lf 1022420479572934678) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153061708850118846) (lf 6789140491931134230550) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 188423) (lf 3408183) (lf 1153022670817132582) (lf 188423)) (node (lf 3020251147) (lf 117656670568534) (lf 3020251147) (lf 3020251147)) (node (lf 47834058006599) (lf 927840484519755828) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407277777095) (lf 1022435875957178438) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81604190059559036492267526) (lf 3539301) (lf 1153042463234687032) (lf 81604190059559036492267526)) (node (lf 97318524477583) (lf 113261375242286) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9371954898024021098554) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 140746884366348) (lf 15906676909) (lf 15906676909))) (node (node (lf 1253401) (lf 1105974) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 139652339056726) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229322158224) (lf 1022420478901846028) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 8559982885914686996500) (lf 8121147447) (lf 8121147447))) (node (node (lf 11208532131) (lf 1144008872278605868) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 1008893185466564638) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810637) (lf 1022435873004388378) (lf 1810637) (lf 1810637)) (node (lf 3383707) (lf 792716004097916950) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598057) (lf 3408193) (lf 828759094768107568) (lf 598057)) (node (lf 26941055131661) (lf 125353252028516) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466154191170060422) (lf 963869283820683316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 124809334472796) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140973581) (lf 3457393) (lf 140750105591868) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 126455917625396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1135019264605880396) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1153003977508569102) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 15436144742) (lf 14564139161) (lf 14564139161)) (node (lf 93696104730989123407757334) (lf 983152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721043) (lf 1022413881966198798) (lf 52232775721043) (lf 52232775721043)) (node (lf 13872496542763149099064) (lf 7305739396888977145876) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99517413531813) (lf 98964972421172) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 783720901215895596) (lf 8523341879) (lf 8523341879)) (node (lf 69825364353055) (lf 1022413883576811558) (lf 69825364353055) (lf 69825364353055)) (node (lf 3260687) (lf 8560145016600784257046) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 1153024869035114522) (lf 286739)) (node (lf 1035920284480454790) (lf 138547391594550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 139650795946142) (lf 9371981911925203976236) (lf 139650795946142) (lf 139650795946142)) (node (lf 140752589652184) (lf 140749300523056) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1812062219) (lf 3440975) (lf 1153030368069730352) (lf 1812062219)) (node (lf 130304007577741) (lf 112160789856286) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 113257214492726) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 7674584201973245181964) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3473789) (lf 1153042464039993412) (lf 1812127763)) (node (lf 97318323159184) (lf 125356808634426) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405532684431) (lf 8486529217773582450784) (lf 131405532684431) (lf 131405532684431)) (node (lf 811091) (lf 846754801579950094) (lf 811091) (lf 811091))) (node (node (lf 4228112407) (lf 927828393583034398) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 1035914782559354910) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348761) (lf 1022424877485293588) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060608667254972) (lf 140747421237268) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 7674701308757696561188) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1008919575154917454) (lf 12416524455) (lf 12416524455)) (node (lf 1017924579749298371) (lf 8486529190285791756334) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 130307766132901) (lf 140752723607612) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 81000834017446539126980612) (lf 3342685) (lf 8117423177522647384120) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 117659287601196) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388921869) (lf 9298077849736501100602) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1153024868095590412) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 10604306462) (lf 140751447769168) (lf 1237015)) (node (lf 33538930286613) (lf 125358150811726) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192777) (lf 1144040757646000230) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566517) (lf 140747018584078) (lf 8389566517) (lf 8389566517))) (node (node (lf 104464276209814) (lf 918828890909671468) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548349) (lf 8265069173412979130398) (lf 1548349) (lf 1548349)) (node (lf 14765605018) (lf 1022435872735952918) (lf 14765605018) (lf 14765605018)) (node (lf 141304359002337) (lf 6494001593950499291158) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1237127) (lf 3178809) (lf 1153025969352065062) (lf 1237127)) (node (lf 11745468587) (lf 1026943869269082208) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1144013269854765108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 140752723689542) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 96217938927759) (lf 3457383) (lf 7305766440476973973564) (lf 96217938927759)) (node (lf 105015105904807) (lf 126455514972206) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323589) (lf 1135009369001164858) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413527748780) (lf 7010429358823966933006) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5972893719) (lf 13691297868) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 15033368672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832836757) (lf 1022431474018287628) (lf 14832836757) (lf 14832836757)) (node (lf 7986798679) (lf 6494001592850987663380) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013854883) (lf 837765197128482862) (lf 12013854883) (lf 12013854883)) (node (lf 103916332548268) (lf 9371972897029367824414) (lf 103916332548268) (lf 103916332548268)) (node (lf 16980386013) (lf 1022408385884373028) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 7674674279463350894614) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3547567) (lf 7231970450385677025328) (lf 1384583)) (node (lf 33538393350157) (lf 1144039658738401380) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 1035926877858742324) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 17181728862) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 139277) (lf 3424627) (lf 8117504245614475083838) (lf 139277)) (node (lf 3288719401) (lf 139650057355316) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 9298122896727891165262) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 8559982882616152113166) (lf 17114718383) (lf 17114718383))) (node (node (lf 1270046982769172498) (lf 1106032) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 66524279136309) (lf 17046683768) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106488855) (lf 1022425976594284558) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 1153022669609173012) (lf 2072701) (lf 2072701))) (node (node (lf 6641602578041397330052) (lf 963869285229969460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148527) (lf 6862999537914772619308) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1022424878693253158) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 8117504223624242528278) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1153035864151556122) (lf 1204357)) (node (lf 2751782949) (lf 1135009369605242938) (lf 2751782949) (lf 2751782949)) (node (lf 4228325425) (lf 810743594062610478) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1022425979412856888) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3260753) (lf 1153040263674527792) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 125354929586206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 1035953265466703926) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 7010555458514021908492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013707411) (lf 3383707) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416656526) (lf 1144037459111051360) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023669) (lf 7305793436785970806798) (lf 2023669) (lf 2023669))) (node (node (lf 6375858207) (lf 1008893186875850782) (lf 6375858207) (lf 6375858207)) (node (lf 94905178115550791936065562) (lf 7896044219945569435678) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601495359512) (lf 1022438071625023508) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 6789095455934860443670) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 303109) (lf 3457327) (lf 1153040262869221412) (lf 303109)) (node (lf 15637749925) (lf 113258758275150) (lf 15637749925) (lf 15637749925)) (node (lf 11953940559313576148996) (lf 1035923579323858990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8707908163813707907236) (lf 1044959920871243838) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 112711552868493) (lf 3375457) (lf 7674728341350577111096) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 11543642156) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 927843785873408058) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 7674737324360576057356) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 11678048302) (lf 140751984640088) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 138552290541646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573321) (lf 1022395190134030348) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980549813) (lf 6493929535256949604372) (lf 16980549813) (lf 16980549813))) (node (node (lf 253977) (lf 1008900883457245228) (lf 253977) (lf 253977)) (node (lf 33539064504365) (lf 927828392710619166) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057741) (lf 140752723296278) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304291885280) (lf 747680007824130070) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 204807) (lf 3359035) (lf 1153040263003439142) (lf 204807)) (node (lf 11745452195) (lf 1135030260326170720) (lf 11745452195) (lf 11745452195)) (node (lf 118210990497987) (lf 9297996781644673400884) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870067985174806694) (lf 114355853836368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 113810124955787) (lf 3359083) (lf 7969885255928744820796) (lf 113810124955787)) (node (lf 131404458746023) (lf 139649654702126) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323533) (lf 8265069198701746569292) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 5682272792713718054926) (lf 7584211023) (lf 7584211023))) (node (node (lf 466969) (lf 14362386518) (lf 466969) (lf 466969)) (node (lf 9002857884217955877012) (lf 15301738596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832672917) (lf 124803965763596) (lf 14832672917) (lf 14832672917)) (node (lf 17114783959) (lf 7305703368091958116372) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894341157) (lf 1026916381478387758) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150149804) (lf 1134993975838441502) (lf 138551150149804) (lf 138551150149804)) (node (lf 69825498701911) (lf 1022424878559035428) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 7010609507207108591638) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384581) (lf 3260741) (lf 846773493277622320) (lf 1384581)) (node (lf 90673421238059478307651596) (lf 126451891093511) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 1135006070466347060) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 6051198665889813790732) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 663569) (lf 3408249) (lf 8560280146579838173246) (lf 663569)) (node (lf 3288702993) (lf 14362001462) (lf 3288702993) (lf 3288702993)) (node (lf 52232238784527) (lf 9298194954321929224270) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 7305658328797149446158) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102815008776331) (lf 1106040) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279136281) (lf 774706004842872862) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 1022438071222370318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050138345532) (lf 7674701299961603538964) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113757855876) (lf 98963563118597) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 837764092583657516) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 1022435873809694758) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 972859989193064470) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 1153049058022850582) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1135006071070359604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 918828889500385324) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510288977) (lf 1022424879364341808) (lf 6510288977) (lf 6510288977))) (node (node (lf 1384601) (lf 3227975) (lf 855780692532379696) (lf 1384601)) (node (lf 103915460059301) (lf 138547391594616) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047159881) (lf 963872580610506806) (lf 7047159881) (lf 7047159881)) (node (lf 128108541313192) (lf 7674512144379207122956) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11879456909) (lf 3539321) (lf 8560181070686570725444) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 983094) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364644899552838074382) (lf 1144027563506466894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312604388730732592) (lf 7674638246268285353998) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 837756402512576650) (lf 17046741118) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416614568) (lf 7600869293167915466782) (lf 12416614568) (lf 12416614568)) (node (lf 135804116066455) (lf 1022401787740766228) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 1153030366190682132) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335431) (lf 3211559) (lf 7674593222366639472676) (lf 1335431)) (node (lf 3825541157) (lf 112159112429644) (lf 3825541157) (lf 3825541157)) (node (lf 499761) (lf 8265060175009817395246) (lf 499761) (lf 499761)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3211609) (lf 1153049059767681072) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 139648580960286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 138546787516470) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 8560081960708442816524) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 3539327) (lf 8117540284307098763344) (lf 1220629)) (node (lf 12148170915) (lf 125358016593996) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 1135032458745348196) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 8117504219226196017166) (lf 1859763) (lf 1859763))) (node (node (lf 52231030431767) (lf 86870344990750) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015911276699) (lf 7600977379558972555294) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 1022407285433204758) (lf 14564384921) (lf 14564384921)) (node (lf 141304358953151) (lf 8559982887014198624278) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1613957) (lf 3424565) (lf 7674674288259443916838) (lf 1613957)) (node (lf 1400875) (lf 1026938371710943318) (lf 1400875) (lf 1400875)) (node (lf 15369609413) (lf 1135002771931463726) (lf 15369609413) (lf 15369609413)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 918828891648401540) (lf 3391845) (lf 1153035866164822072) (lf 918828891648401540)) (node (lf 105015240155307) (lf 11677384750) (lf 105015240155307) (lf 105015240155307)) (node (lf 100344827939109294114947084) (lf 9298122885732774887482) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1153040261258608652) (lf 7315497005) (lf 7315497005))) (node (node (lf 963853893275631750) (lf 442373) (lf 140753058463838) (lf 963853893275631750)) (node (lf 103915996995749) (lf 14362214486) (lf 103915996995749) (lf 103915996995749)) (node (lf 8265082710607389065360) (lf 1022408384273760268) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 8559964871516177481748) (lf 8523817079) (lf 8523817079))) (node (node (lf 1297089471254298640) (lf 94565516541959) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 8389107757) (lf 963857189729648670) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 1022424877887946778) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 7305703369191469744150) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3244349) (lf 7231952435987167510576) (lf 598033)) (node (lf 6862972516324592599178) (lf 125353251962980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023109831) (lf 8486430114392524308532) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 124809066037336) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574581174406) (lf 3375473) (lf 972880879913992252) (lf 7600842271574581174406)) (node (lf 8781442908838841073806) (lf 117659824472116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 1026932873280389196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735119) (lf 7674521152677973508110) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 15301640197) (lf 14563877015) (lf 14563877015)) (node (lf 34638307581975) (lf 15436021862) (lf 34638307581975) (lf 34638307581975)) (node (lf 134154915709076) (lf 1022401787338113038) (lf 134154915709076) (lf 134154915709076)) (node (lf 13872496543863466164280) (lf 1153018271562596372) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413499043) (lf 95666438078510) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 7895990184446622285868) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418639) (lf 1022438072698765348) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162383) (lf 7674701301061115166742) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 1153018271965249562) (lf 155659)) (node (lf 127005338427555) (lf 8926396470) (lf 127005338427555) (lf 127005338427555)) (node (lf 105015844126878) (lf 963864885774172204) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345474257) (lf 1044959919931719728) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1138699) (lf 3457357) (lf 1153029268558086192) (lf 1138699)) (node (lf 130304007577765) (lf 98966650126366) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012103) (lf 112157702848566) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 675616916227932172) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 3391869) (lf 1153035866970128452) (lf 1204243)) (node (lf 97318457409704) (lf 113262180548666) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858267791) (lf 1035945569556414550) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 7674674275065304383502) (lf 958515) (lf 958515))) (node (node (lf 4228112411) (lf 86870344515614) (lf 4228112411) (lf 4228112411)) (node (lf 101716906541208) (lf 9371756724247253647390) (lf 101716906541208) (lf 101716906541208)) (node (lf 135254360244374) (lf 1022418280415428628) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153060609204256988) (lf 1153035863748902932) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1335443) (lf 3326251) (lf 1153018272636338212) (lf 1335443)) (node (lf 7046897705) (lf 1144026464464650316) (lf 7046897705) (lf 7046897705)) (node (lf 5033730115) (lf 9298086850338686091310) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280612) (lf 1022431477239513148) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1155085) (lf 3342681) (lf 8560136028093227171896) (lf 1155085)) (node (lf 26941189349391) (lf 102266124582956) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663171) (lf 8265060181606887161914) (lf 1663171) (lf 1663171)) (node (lf 1859755) (lf 7674674273965792755724) (lf 1859755) (lf 1859755))) (node (node (lf 12147925139) (lf 10603446277) (lf 8560280156475442823248) (lf 12147925139)) (node (lf 837768498751226002) (lf 139651667968076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 62128917192781) (lf 9372081021903331885156) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131109) (lf 1153040261392826382) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 1134993976442454046) (lf 105014032031887) (lf 105014032031887)) (node (lf 855787295844155546) (lf 8486421095098641645598) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832722075) (lf 1022424877619511318) (lf 14832722075) (lf 14832722075)) (node (lf 140754603131070) (lf 6936714444521079078934) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 319495) (lf 3424567) (lf 1153024869840420902) (lf 319495)) (node (lf 3959808043) (lf 117655261069319) (lf 3959808043) (lf 3959808043)) (node (lf 56630151028807) (lf 963869282075590708) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608413863) (lf 1022438074980466758) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370651179753903570950) (lf 3359079) (lf 1044936275599802424) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 117659421818926) (lf 105015240155279) (lf 105015240155279)) (node (lf 112713566560397) (lf 1026922977675739194) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 1153049057351761932) (lf 16980484301) (lf 16980484301))) (node (node (lf 1677910037) (lf 12482723845) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229187940496) (lf 1022421578413490188) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800679) (lf 6493992585651732906004) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476967587) (lf 1144008872412823596) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 8486529181489698734110) (lf 139100906021045) (lf 139100906021045)) (node (lf 2072797) (lf 1022438072027676698) (lf 2072797) (lf 2072797)) (node (lf 3178761) (lf 8560081966206000955414) (lf 3178761) (lf 3178761)))) (node (node (node (lf 79791760605869320014184452) (lf 3440961) (lf 8560118009296671146032) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 125352379449351) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489772093574) (lf 9298167918430513791028) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 1044959922884509788) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 139279) (lf 3482023) (lf 1153049060572987452) (lf 139279)) (node (lf 1450033) (lf 12080513076) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 9372081008709192351820) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 6493947546356924235790) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 917509) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 16912449648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 1022418280012775438) (lf 48934106587159) (lf 48934106587159)) (node (lf 1024123) (lf 7674674278363839266836) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 837768495663366196) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 9297942734051098345516) (lf 4228243487) (lf 4228243487)) (node (lf 12913153249393488019486) (lf 1022418281623388198) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326223) (lf 1153025968278323222) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 855768597904474138) (lf 548883)) (node (lf 1035923583082487942) (lf 102263507779642) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4228358201) (lf 1135001672419770412) (lf 4228358201) (lf 4228358201)) (node (lf 140752589652176) (lf 1022420481854636088) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 2885804043) (lf 3457359) (lf 8117504237917893689392) (lf 2885804043)) (node (lf 103915460010125) (lf 113260301500446) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 1135020364117164086) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 1153011673955860492) (lf 909355) (lf 909355))) (node (node (lf 5570224147) (lf 3506557) (lf 140750642462788) (lf 5570224147)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 1071971074416656582) (lf 1026943867859796064) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 811059) (lf 1153024868229808142) (lf 811059) (lf 811059))) (node (node (lf 6375596055) (lf 927828393717252126) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 86869472100382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 1022425976996937748) (lf 66526426882121) (lf 66526426882121)) (node (lf 1139544861982818492) (lf 1153049057888632852) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1089541) (lf 3457325) (lf 7674728330355460833316) (lf 1089541)) (node (lf 15637749927) (lf 1026933973664432206) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 1026916380069101614) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1022424880303865918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887797121270329483268) (lf 3162463) (lf 855785090578890808) (lf 9887797121270329483268)) (node (lf 25841409253391) (lf 123156845821996) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 7896134307331279798330) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 855760901323079692) (lf 7584194661) (lf 7584194661))) (node (node (lf 47832447049751) (lf 11543085061) (lf 1153049061915164752) (lf 47832447049751)) (node (lf 31339638464533) (lf 126457662455886) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 138546787582064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 1153049057485979662) (lf 7852564533) (lf 7852564533))) (node (node (lf 104464276209806) (lf 918828887084204039) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094124085) (lf 8412643126002923978782) (lf 4094124085) (lf 4094124085)) (node (lf 14765605018) (lf 1022438071759241238) (lf 14765605018) (lf 14765605018)) (node (lf 141304291885280) (lf 7305658333195195957270) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1368199) (lf 3227961) (lf 8117504232420335550502) (lf 1368199)) (node (lf 11611234467) (lf 1026943869403299936) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 7527109350565335220276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 972891875365814352) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113810124972175) (lf 3539303) (lf 7674701321951836094524) (lf 113810124972175)) (node (lf 96218744414351) (lf 11677859886) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1135009369001230394) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 7674512145478718750734) (lf 1957999) (lf 1957999))) (node (node (lf 204821) (lf 13825515598) (lf 204821) (lf 204821)) (node (lf 9002857885867424759972) (lf 138553498501216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449541) (lf 1022435872064864268) (lf 16443449541) (lf 16443449541)) (node (lf 7986798647) (lf 6789194534027151147028) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 918829990421299246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 1035914783767707678) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103322218701) (lf 1022413883442593828) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293449) (lf 8117396137233185439766) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3178821) (lf 7305757426680649449520) (lf 1646727)) (node (lf 33538124849165) (lf 126451354222599) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 9298194940028278063156) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 140753059471464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288473613) (lf 3539315) (lf 936853182406590526) (lf 3288473613)) (node (lf 3288719377) (lf 12482723894) (lf 3288719377) (lf 3288719377)) (node (lf 52232238784583) (lf 1008919573745631310) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040714415) (lf 1153006176531857422) (lf 16040714415) (lf 16040714415))) (node (node (lf 1270046982769172490) (lf 983045) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 3825655849) (lf 139654889193596) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470487) (lf 936826794463068174) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020088513050675347548) (lf 7674692292762348781588) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 1026919680013271092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 810742498443296812) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690051161) (lf 1022425978204897318) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277077) (lf 936831192174034966) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 972862188216320026) (lf 1335429)) (node (lf 3288670247) (lf 927853682350473292) (lf 3288670247) (lf 3288670247)) (node (lf 516153) (lf 810743597954924590) (lf 516153) (lf 516153)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195))) (node (node (lf 11476770955) (lf 3342673) (lf 990888681353740336) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 126454441230366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302231115) (lf 125351842578486) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 7231916387398939181068) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 3408255) (lf 1153035867104346182) (lf 10403111059)) (node (lf 3691405347) (lf 139650460008506) (lf 3691405347) (lf 3691405347)) (node (lf 1071971074416623758) (lf 1035953266137808996) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2007267) (lf 7674728318260832927758) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 1026907585385365534) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124557991190806554) (lf 837756399626174494) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103972048137830297584074776) (lf 124804502634516) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14093884496544902398014) (lf 6936669408524805292054) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 565253) (lf 3522863) (lf 140748494979108) (lf 565253)) (node (lf 12416589993) (lf 113258624122958) (lf 12416589993) (lf 12416589993)) (node (lf 11953940561512800755716) (lf 1035923579860729902) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003056068993060733092) (lf 1022425980218163268) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 774698310208405636) (lf 3408225) (lf 882806688343162936) (lf 774698310208405636)) (node (lf 91277957943850287122169894) (lf 11543707692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140365) (lf 9298086856935755857978) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 1153030365653811212) (lf 8389501029) (lf 8389501029))) (node (node (lf 84023517546408279848181766) (lf 12080021509) (lf 1153049062452035672) (lf 84023517546408279848181766)) (node (lf 93091568025198314593337364) (lf 139651802185806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085573265) (lf 1022398488668962828) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007269) (lf 6789077440436839301140) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 1026915281966759980) (lf 253969) (lf 253969)) (node (lf 68723570860085) (lf 9298086841542593069086) (lf 68723570860085) (lf 68723570860085)) (node (lf 191321466445900) (lf 1022407285701640218) (lf 191321466445900) (lf 191321466445900)) (node (lf 17249059040) (lf 1153012774138593302) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 335879) (lf 3391803) (lf 140748629196838) (lf 335879)) (node (lf 12550791339) (lf 1144037459580928096) (lf 12550791339) (lf 12550791339)) (node (lf 127008023060679) (lf 9371783757939645825076) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 124808529166416) (lf 1908841) (lf 1908841))) (node (node (lf 113811198828687) (lf 3391851) (lf 891816086621175868) (lf 113811198828687)) (node (lf 131403384938639) (lf 12080037940) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 8412643151291691417676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210991) (lf 6493929531958414721038) (lf 7584210991) (lf 7584210991))) (node (node (lf 729113) (lf 14362001415) (lf 729113) (lf 729113)) (node (lf 9002857885867424645268) (lf 15301804132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443285653) (lf 1044959917515800588) (lf 16443285653) (lf 16443285653)) (node (lf 16577781975) (lf 7674638249566820237332) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 1035923580733145134) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 936838889090973732) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 7305757412386998288406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646725) (lf 3293509) (lf 8560136023695180660784) (lf 1646725)) (node (lf 90673421238059478307602444) (lf 1135033558861054054) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973286981) (lf 1144013269855305780) (lf 5973286981) (lf 5973286981)) (node (lf 128108541542600) (lf 6493920523659648335884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 3424633) (lf 1044939574134685758) (lf 5436219409)) (node (lf 7583703085) (lf 15033172022) (lf 7583703085) (lf 7583703085)) (node (lf 52232104501263) (lf 9371981930616901648462) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510992432) (lf 7674593210272011567118) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579275) (lf 16912449541) (lf 10671579275) (lf 10671579275)) (node (lf 8120639541) (lf 9371720695450234617886) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038389123694614) (lf 124804099981326) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852565098911132447113276) (lf 8560145015501272629268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 98964972896308) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 94565516623916) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510338137) (lf 1022438072832983078) (lf 6510338137) (lf 6510338137)) (node (lf 3211543) (lf 1153040261929697302) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3162395) (lf 6936768489915630878746) (lf 90119)) (node (lf 88859811120682653817520134) (lf 1144013270325116980) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 9298077842039919706156) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 1022431476434206768) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1646745) (lf 3260743) (lf 8560145030894435418160) (lf 1646745)) (node (lf 103915460059277) (lf 1144052852743716988) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 1008908577555300406) (lf 13490512069) (lf 13490512069)) (node (lf 128108407095464) (lf 8559955859918876213260) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14026940557) (lf 3187075) (lf 1153030369411907652) (lf 14026940557)) (node (lf 97318524526761) (lf 16912449590) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858300615) (lf 9372081009808703979598) (lf 114912858300615) (lf 114912858300615)) (node (lf 974965) (lf 792711606051405838) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 17046683655) (lf 1302559) (lf 1302559)) (node (lf 12416614552) (lf 8412526032412612132894) (lf 12416614552) (lf 12416614552)) (node (lf 135254427492550) (lf 1022407285298987028) (lf 135254427492550) (lf 135254427492550)) (node (lf 141304224522429) (lf 8117504222524730900500) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1204363) (lf 3227943) (lf 6936768495413189017636) (lf 1204363)) (node (lf 7046766629) (lf 112157702848519) (lf 7046766629) (lf 7046766629)) (node (lf 466993) (lf 8265069182209072152622) (lf 466993) (lf 466993)) (node (lf 64328477483045) (lf 140752723574840) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 11476885643) (lf 3227993) (lf 7010609525898806263864) (lf 11476885643)) (node (lf 1433647) (lf 95669054717996) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 138546787582006) (lf 13893198019) (lf 13893198019)) (node (lf 1958091) (lf 1153018271025725452) (lf 1958091) (lf 1958091))) (node (node (lf 1243006692703223812) (lf 123154228576263) (lf 972891875030270032) (lf 1243006692703223812)) (node (lf 12148170899) (lf 13691125836) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192783) (lf 1144039658134306916) (lf 62128917192783) (lf 62128917192783)) (node (lf 135256306630834) (lf 936826794127523854) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 86441664369572064459407374) (lf 86868935032839) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911211163) (lf 7896125284738862252062) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 1022408384944848918) (lf 15101272265) (lf 15101272265)) (node (lf 141304358887615) (lf 1153006177068728342) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3473717) (lf 8117396146029278461990) (lf 1105927)) (node (lf 3154485291) (lf 1026938371845161046) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 1144009971320422446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3424613) (lf 972878680890736696) (lf 1171471)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082885) (lf 1008908578629353530) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 990868890144440332) (lf 16980484325) (lf 16980484325))) (node (node (lf 963857191877664902) (lf 1089590) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103915996995733) (lf 14362280022) (lf 103915996995733) (lf 103915996995733)) (node (lf 941365585509941392) (lf 1022413881831981068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 6493947549655459119124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1335331) (lf 94566926450732) (lf 1335331) (lf 1335331)) (node (lf 68723570810925) (lf 9298122870339612098590) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305037) (lf 1022425977399590938) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 7674638250666331865110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335897) (lf 3350935) (lf 7674674293757002055728) (lf 335897)) (node (lf 1417261) (lf 125351842578439) (lf 1417261) (lf 1417261)) (node (lf 7896134315035445444742) (lf 927840486801653812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574514024582) (lf 3408241) (lf 1153040264479834172) (lf 7600842271574514024582)) (node (lf 8781505959783715651726) (lf 123157382692916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 9298185946023162839116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 675618015739559950) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 15301910628) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407855654) (lf 138553901154406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184144532) (lf 1022407284896333838) (lf 134155184144532) (lf 134155184144532)) (node (lf 13872496543863466033208) (lf 6936804515414115024916) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692565667) (lf 1135002772535476270) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228309039) (lf 8486285994806401679404) (lf 4228309039) (lf 4228309039)) (node (lf 52232641437727) (lf 1044959919126413348) (lf 52232641437727) (lf 52232641437727)) (node (lf 3211535) (lf 8117423158830949711894) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286731) (lf 3178785) (lf 6936804518712649908250) (lf 286731)) (node (lf 783718705347707014) (lf 7516635143) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 139650796044462) (lf 9371972904725949218860) (lf 139650796044462) (lf 139650796044462)) (node (lf 141302345441489) (lf 140749300326448) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1006739467) (lf 3490125) (lf 7674737344151785357360) (lf 1006739467)) (node (lf 103915728511117) (lf 10603642910) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 1135019264605519926) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 8559964867118130970636) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3416479) (lf 1153040265016705092) (lf 1543675923)) (node (lf 97318457409680) (lf 117660227125306) (lf 97318457409680) (lf 97318457409680)) (node (lf 131405666967695) (lf 1135024762163953750) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 828740403070435342) (lf 974947) (lf 974947))) (node (node (lf 6375596059) (lf 837756401035460638) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 837756396002263070) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1022420479438716948) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256956) (lf 8560280123490093989908) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1597587) (lf 3375405) (lf 828752497698340900) (lf 1597587)) (node (lf 11342766245) (lf 963883575726948357) (lf 11342766245) (lf 11342766245)) (node (lf 13356277955) (lf 963865985285799982) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022435875286089788) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887652990688889487364) (lf 3195229) (lf 1153024871048380472) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 112161729380396) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 918836586081779770) (lf 1663115) (lf 1663115)) (node (lf 1663147) (lf 1153022669072302092) (lf 1663147) (lf 1663147))) (node (node (lf 12147957909) (lf 10604290078) (lf 1153042464845299792) (lf 12147957909)) (node (lf 1482805) (lf 117661569302606) (lf 1482805) (lf 1482805)) (node (lf 53331750395921) (lf 1135033558256975974) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131061) (lf 1153042460416114702) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014031999119) (lf 783720902088310828) (lf 105014031999119) (lf 105014031999119)) (node (lf 846779546229620890) (lf 918821193455861790) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1802442) (lf 1022425977131155478) (lf 1802442) (lf 1802442)) (node (lf 140754603065534) (lf 7674584207470803320854) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 581639) (lf 3473719) (lf 7674701309857208188966) (lf 581639)) (node (lf 3959775243) (lf 117656670634070) (lf 3959775243) (lf 3959775243)) (node (lf 56630687899719) (lf 98963563135028) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 124807858077766) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723237347941498886) (lf 3408231) (lf 140749837156408) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 123156980039726) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793849485) (lf 9298185936127558189114) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484269) (lf 5534689832924518449166) (lf 16980484269) (lf 16980484269))) (node (node (lf 204823) (lf 12483338298) (lf 204823) (lf 204823)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832836805) (lf 1022424876948422668) (lf 14832836805) (lf 14832836805)) (node (lf 8523800663) (lf 7674584206371291693076) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013838499) (lf 810743599364210734) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 1026907583976079390) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353229) (lf 124804905287706) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 1153018271696814102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3473729) (lf 1153022671488221232) (lf 1187975)) (node (lf 33538393350181) (lf 1135032459349426276) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 1026919678603984948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 140752723869788) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3288473615) (lf 3506545) (lf 7674737351848366751806) (lf 3288473615)) (node (lf 3288719405) (lf 12080578612) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 8265105228598277226574) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 7010456380421731205134) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404224882845061103626) (lf 1089648) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1515577) (lf 17046683760) (lf 1515577) (lf 1515577)) (node (lf 52232775721031) (lf 1022420479036063758) (lf 52232775721031) (lf 52232775721031)) (node (lf 1040507) (lf 828743701605318676) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 927840488210939956) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 9371729710346070769708) (lf 8523341871) (lf 8523341871)) (node (lf 12913288357932668993566) (lf 1022420480646676518) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3178773) (lf 882787996645490710) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 1153025968546758682) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 102262098051079) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228358193) (lf 1144008871808729132) (lf 4228358193) (lf 4228358193)) (node (lf 140752589619408) (lf 1022421581366280248) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 5033385995) (lf 3490127) (lf 936845485825196080) (lf 5033385995)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 123152819290166) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 6789194529629104635916) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 3539325) (lf 1153049061109858372) (lf 10134659219)) (node (lf 3691421747) (lf 12483166266) (lf 3691421747) (lf 3691421747)) (node (lf 936862535504150670) (lf 1035951067114553440) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 679987) (lf 855762000834707470) (lf 679987) (lf 679987))) (node (node (lf 4228112399) (lf 963857190602063902) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665754) (lf 7527109338470707314718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 1022431474555158548) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 6051225692985136201750) (lf 2089087) (lf 2089087)))) (node (node (node (lf 106501) (lf 3522861) (lf 936838888755429412) (lf 106501)) (node (lf 11879653541) (lf 113258624057422) (lf 11879653541) (lf 11879653541)) (node (lf 11953832472922519257092) (lf 1026916380605972526) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074085041039229124) (lf 1022431477373730878) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 95117487743115) (lf 3277151) (lf 8560145035292481929272) (lf 95117487743115)) (node (lf 34637770743823) (lf 125355869110316) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458688525) (lf 8265069188806141919290) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 882782499087351820) (lf 8389533805) (lf 8389533805))) (node (node (lf 84022336846697872777953286) (lf 11543830572) (lf 990910671586295896) (lf 84022336846697872777953286)) (node (lf 33538661720085) (lf 13825343566) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901283135817486237712) (lf 1144052852273938544) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549861) (lf 6051207677487115059220) (lf 16980549861) (lf 16980549861))) (node (node (lf 104464276177038) (lf 927836090164428844) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094124077) (lf 8486430102297896402974) (lf 4094124077) (lf 4094124077)) (node (lf 1654938) (lf 124804636852246) (lf 1654938) (lf 1654938)) (node (lf 17249059068) (lf 7674593214670058078230) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1630343) (lf 3277113) (lf 936839988267057190) (lf 1630343)) (node (lf 12550774955) (lf 123154228707424) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 7600896326860307644468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 1022435876628267088) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113811198713999) (lf 3260777) (lf 1153025970828460092) (lf 113811198713999)) (node (lf 105015105904783) (lf 11677925422) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960662733) (lf 1144016568390189114) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 8559955861018387841038) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 13825064967) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 139653010145376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564237461) (lf 1022438071088152588) (lf 14564237461) (lf 14564237461)) (node (lf 7986667575) (lf 6936768486617095995412) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 927837189676056622) (lf 1351717) (lf 1351717)) (node (lf 138551150198964) (lf 1134993975838375966) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 1022418281489170468) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 828744801116946454) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3195205) (lf 7674692308155511570480) (lf 1187973)) (node (lf 90671650296583557193433100) (lf 126451891093509) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286983) (lf 1135006070466281524) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 7674485122781442850828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3252619) (lf 1153035866567475262) (lf 5435957261)) (node (lf 7583703087) (lf 13690830902) (lf 7583703087) (lf 7583703087)) (node (lf 44535523106831) (lf 9371954909019137376334) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144045712428351662) (lf 7674584203072756809742) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 102815008776339) (lf 1089656) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825655833) (lf 6420241643651337650206) (lf 3825655833) (lf 3825655833)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 8560136008302017871892) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526037914533249156) (lf 1026919677798285319) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 810742498980167724) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051153) (lf 936839988602601510) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293461) (lf 8560226081394077073430) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1044919782925385754) (lf 1597573)) (node (lf 3825541159) (lf 963882479369502796) (lf 3825541159) (lf 3825541159)) (node (lf 516145) (lf 9371756733043346669614) (lf 516145) (lf 516145)) (node (lf 1892579) (lf 1022435875017654328) (lf 1892579) (lf 1892579))) (node (node (lf 13624254603) (lf 3424599) (lf 1153042462697816112) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 10604118046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1135032458745249846) (lf 13893214411) (lf 13893214411)) (node (lf 1941731) (lf 7305703363693911605260) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 3441023) (lf 1153040265150922822) (lf 12013723795)) (node (lf 3959840803) (lf 113263388508236) (lf 3959840803) (lf 3959840803)) (node (lf 1071970524325265550) (lf 1035953266674679908) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007219) (lf 882783598598979598) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 1026907585519583262) (lf 52228882915343) (lf 52228882915343)) (node (lf 105016045559987) (lf 837756400163045406) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691900407449987383320) (lf 1044959918052671508) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544365527102) (lf 7010456384819777716246) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1155205) (lf 3309873) (lf 6789194543922755797030) (lf 1155205)) (node (lf 15637815465) (lf 1135020364721520718) (lf 15637815465) (lf 15637815465)) (node (lf 13758931139) (lf 9298194936729743179822) (lf 13758931139) (lf 13758931139)) (node (lf 9003074083391570215076) (lf 1022431477776384068) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 918813498284261508) (lf 3473761) (lf 7969930289725995352120) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132458639373) (lf 8265105217603160948794) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 936825694615896076) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171532435) (lf 12080685108) (lf 1044956066809102428) (lf 118208171532435)) (node (lf 93091568007182266614972436) (lf 123159664394326) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709085556937) (lf 1022399588180606988) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443547829) (lf 6936651393026784149524) (lf 16443547829) (lf 16443547829))) (node (node (lf 794655) (lf 1026915279751708679) (lf 794655) (lf 794655)) (node (lf 68723570860077) (lf 8265105202209998159902) (lf 68723570860077) (lf 68723570860077)) (node (lf 191323345518685) (lf 1022408385213284378) (lf 191323345518685) (lf 191323345518685)) (node (lf 17249042656) (lf 6789194535126662774806) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 598023) (lf 3440955) (lf 1153049059096592422) (lf 598023)) (node (lf 11745452171) (lf 1035953267547095140) (lf 11745452171) (lf 11745452171)) (node (lf 118211393151171) (lf 918833287546896436) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6420178585566483398790) (lf 3457387) (lf 1153030368875036732) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 102266661453876) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 927853681478058060) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 6789077437138304417806) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 15033171973) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 138553766936676) (lf 34638441930791) (lf 34638441930791)) (node (lf 134155184308420) (lf 140752723214348) (lf 134155184308420) (lf 134155184308420)) (node (lf 139654554501334) (lf 8117360107336654782484) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 88255274378863047984037892) (lf 1035923578652311559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341815) (lf 783720896786710572) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701903) (lf 1022431475628900388) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 7969840199041750106134) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253521) (lf 3342661) (lf 1153024870511509552) (lf 1253521)) (node (lf 97318390292645) (lf 138547391594608) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 128108541542568) (lf 6789068428839538032652) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956877) (lf 3449251) (lf 140750239809598) (lf 9731956877)) (node (lf 62125695672337) (lf 15301640246) (lf 62125695672337) (lf 62125695672337)) (node (lf 100949364644900102929465414) (lf 1135020364117442638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225344864161882050265136) (lf 1153012773601722382) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12550660251) (lf 16912523388) (lf 12550660251) (lf 12550660251)) (node (lf 8120639529) (lf 783713204097630238) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415303) (lf 1044959917650018318) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 7674728321559367811092) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 30239724216359) (lf 98963563118599) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216672815) (lf 1135001672419295276) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338129) (lf 1044959919260631078) (lf 6510338129) (lf 6510338129)) (node (lf 3227927) (lf 8560280124589605617686) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p37907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4647b87d100d9205e44e81c510ce205a95fd2bf00d94b1e03692c703b94ba646388ff12214b9e1648210a5cb16040db52e391461fee48387faa3d307148f487fea5c322943f8c9090fe14b7e18c833ca5bb4b2c3e752db821e04e23edc165028105d60ba87daa5b311ac28f52d786320c6c62852d586d2247c426c8ff10994b4e39a88f391fe23cc38c4843921e210a968c7e9114f23dc45352cf901e1f9648387e4a59b229c8f4c8f7102515e63a9857923d21912965c9090fb529565298a5501154b2603681df258f206c3e752c590ba212a961c59f0fa701b43e988a8a57f4afc3e852c1914e4afe47b8898a57b0144175481d91ee2072539ca7114e6022a95dc103011545468a88428a57305ac04542238446077295bc42f0abd4ad636183c50ef54ace1958329243d48c63799230a5631d6437587aaa40b1dc41fb88c0a3bf17348ef489f91fe227a46dc6a122911a6e34d86fb240a236a957d10d0c5240e244bc8c3112d218e4398862a55b213c469c8ed11a5479e3b883f723cd4aae17782bea5531dc418d83f50729246648c885b0f371dbc3cd871107294a9e35085aea54b45dc48552a38ee20f7c8f352a181120c4a94fc78f0e3e0ea294ed2130d614a6e35d91fe9123246c44851eb8c3647aa94cc74d0dbe1e6294bc10101c14a562288644a52719fc948c23d07194a3e249808aa44b4a241d785b506524892403c907100d4a3640a928b8fa601b2944c6af0b6921561c0881311ee2152943c23b0d09216645c8858a50b16842c55283880e1eba940c64d0d051f2e3e5882ea4ff1b643cc48df91be1a6a93ec135200549ee3ad87a8a4f3114489052778eda1d3c3ce52758d5e16da939c3b124e30ca41959221a44216da937c6af0b5d49b6367914c921b128c2d747c58f8a2432935c5250e0149a612e84070de6499e3d887230761499606e851aa4c711142715243a486227a930c71f0ac5497e12e84070de60ea492ec7230f611e7e3b7879ea4b7098c0c183aea4b31b943cf52578946452292ac90d121e21aa929c1351fd123063a8879c8f8f1f1c46052518de61ec2927c11d029149360bf85b0a4971ce42b152338d8648cc3cc524988121ec2187d1dd10710c3618780810619491e063851aa48b1b9c3b7875107fe1e6a921c8ff123d490625584a7006548fe3b78775247b20f491c523b88ca1d7432d851f0a2a0b6408180dea4731dbc3a686df0f35192630d8648a46f187c37684650eba196a91ac5a10c2148ce41e877aa463101c3d5522f846a08bc31c522d8c3e188c108522b8f96236c34d52298d36242c48d88daa44f16a40455225865648862579220a44702a40c09221895a00ca90fc4a5094200ca90ec3cf0d9e0a7290dc17f243317142d8521785920c4290ac2fd0df9484e3108623006548462e385b4a41f128c2db520d8e9e17943cc488d91da2232905c6fd2413243448788e6a40f453c4725205923623928dcc6d12371480e36c92018ede1e6a8ffc2fd0e0147f630e87370d8e18e28fdc1d3042d47e612e82e6a3ef187436591b8a3eb05fc2db483da3ba24623e4c7c9107947ce2108366a3e323fc46851ef849a0af28f6c24705e20af21c3c3870d3547ae2288648a3d3234c47688a0a3cf0c6c1ca439d849a0c6c1ce51e58b9216ba3ccc76f0f31478e2dc85aea3c3174c8efc7390f19477648d890a907723b441d51db907623b449051d9841e1bbc10951d780da215c3e9c8e30fa54756217846886bb010c11781cb03ed0d4e1a9871f06b9474e02a82310592083a05ec03f051e02f28e8c7f102eb2424408417382ea00340b951cf82361c9a8e6c3230751472e244850b0a8d47263918586a38f01040b3808aa38b187c32786b0a387072c0fa51c18e820d5a8dfc0570862127c23351bd8c3a188422351bb846208bc14e51b984ae1ac28dbc16b093246d28d3c253234d46a602a91a8a36b0154119808aa367046409851b1881a1bcc20851af8232059c09851ada31e02fc8d5c2530da2128c35851a9842600c423551a78dde0b928d2c057091a022a8d1c28f0625468601f9198a33f187c3ac8726a33b0a548c7519b86960e0a8ccc119069e04c28cbd18f017e4656368829ca3270e840c251918716021c342518f807e02f240dc9091035463611780550396084a8c5c2c923130154118821480030044003800100da114c3e68881920e220229fc53f0115461e36387370f1d46163b7875108021e828c1c68b0efa460648587cb10b623c41ca86970e311a2e34586910e320e5447988ff10bd23862e2916a911f223c34d87c711c145fe2e685b0a2fb1bd428f517b82f205f40195179895a11a28bbc91b10b545b63b7831b0ea20e748b1879a8a9345b430345438a86020c2a444c58a4612742625175895245228b9c1f1053d457e30c87350d7e457a8b8c32306b518de30e8636a2df1a8c3ca48718f9221c28b6d14f117545ae25485aea2d307c48b3c61d088a18fa8b2c7330d860f1c3bb5163923a2176487885ca2c30c641ca515f83b618ba8aec4930d09456e0bf88dd895216da1c3c90f11b90e161c380850709456639586c10eed455e2c8874922ab1cbc1be8766a2a70bbc37383ef08521e6c8a8c869229f246c48c514d8e721e528a5c43108dd45262e685aea28f176424e845109fd19fe03f8085062519f633e80890cfd) (ReplayFast.packedGroup 6 0x1cdc3c65377921e1d8c9bac8c311f14dce469890ea6e30dbc1aa53438d8e4d0a9b7c0a101bd4db63e288faa6d704749b4c16302814d9e0b585aaa6cb163c9b1c1410b154d861208680a6bf0d2c1c2535d8e5a19843b2535b84821a129acc7cf1056080a9abc5d30ac54d5637982e305d2097c070535384421f429a8c16702614d3e12e83a8a69b0284073534ba39e04c29a4c1f106a946b68d69144a68f1fec3e153458e7a18da9a1c7370c6d4d0639b86c7267f17243c652638d92498a99ec6cd0f194a5e0509296a677028407053398a72127c28a5337846a0b8a99ac4a30b9616ba999c6f324f54cc637987aea65f16ec996c6c10ee94c76364873d088a18da47fc52311fd479625491e4a6331bc493d53118d9a175c3c652f38f8e181a975c6a70f514b9e2e285aea5b7064c77552d9847e1a0295ac11d02814a5611f8684a47704040725233848e231a28bc6a70a2d47b682d8643223d46b686787612275468e217846aa3371bc43d451998dda48ea8cbc03725e546463b69232a3071db48c1505f80a2417a8b6c3092631458630e9310a2a7008496c45798c3615e28a3c03f23591a3601f91968d171a34345491b8ede454a487c7532529242611e9190920f0fdc8b648ff8dc2451a47ec61b263923de3b8916091eb012c96d48f18c364baa476c05525cd088e01d822291d71db495a48e382c60e0a46fc6dd23d90e761f9839c91831dbc46048d982ce466246bc2392335233608291a287331dc41cc462b8c3218aa322c61b0c89077e01d81de83c300ec0f041dd8076077221cc03d087110de01e8436887700f421d40b3806e02ca057c037015d02c601b80b0816b00dc05a413b809604ea09cc04b027104f6025813c826f012c09b4129807204a2065c0490195033e02480ce819b012406640d180920342102c04d0409081e026820684070134101412b807204aa21ec03d0879078e01d81e2824f00e40934455809e115222bc04f08ad114e027845288b3013c22c479d8ede1e72323c61b0c8d20c648788309117243c44548c5921e23123eac91b0fa9230e48d88cc9093246c424401791c6005a43dc8e310f520a64718828903f238c40f47df91c61f7a44dc8e311ad1fae47187ea910f238c44d488591c6221a43cc8f710f1209e47b88268fff23dc3ff47f391ee1fca439c8f7110921464398850906f21cc41b480d91862032463c8ed11bd22e647688ea916b23fc47e484591fe2112459c8ff118d219e43388b290ff219c43f48ad90ce22b244ec867113922264338888915f22e446c483f917220fa415c8b91055208645c882090ef2424457482d921221da3e0c9070f81208e48388b48faf241c411471991ea1c623eac8f10e310946416825080db1f5c03647cf8faa01b23e6c7cf00d91f0e3e6806c802f1f0c00b52598ede49621cac77107290e5e3b8839687371dc41cd47758eda1dd23bec76d0ef91dee3b6877aa2b31db48ac47a18ede1e82316c6190c5918be30c862ea2f3015c8bc531780ae4c5a98ac05126291f6e02987daa52f014494b52838de64a0a8fdc05523f5476602a91d8817b041405e522f8c3a48ba8eac05723a9487612b921ca49f014c927520d8dca48328e1c22f238546be02091aea36701048d951a182ce46828cec09b2339083e02a820e84230154108421380aa084a10bc055042d11ae02b846a88df015c237446980ae11a2233c05708cd11b602b846ca297015c8a5421580aa08520fac04303e9030e01f80c2817f00fc05f41d58c460752219c621086504c6020813081c7014407140e780a2039a32dc61f0cb5050e0298142828b014c0a2414980a605220a3c053028d039602880e481bf014406f40e180a20382060c03f0181031601f80c48283014c0a046398c3a18e231ec61d0c79196630f86588caf187c32b46558c3e1952329c61f0ca507ce02181f283f7010c0fd41f7808607da0fcc04303f1111e0228446a2cb1db48b2463b8c3a18ea31fc61d0c7d4c6e028931a804b010c012522d80aa48b28dec04523794cae7e7819521454ca634290a49d2b09cc1378e948b8f171c2d747c18f82005a993cfd9032a433a82fc0df0146310605286b0982b417c37c905897db305417b82fd17d9305662082ef18294c9623586210e4d4c8e393812326431ab435580ab24254c7e857842720fd4c7636f8646a637040c2849314a633094c081810705ca463414f53178a0e45e298ac0a501c133ce028805505c92f1e67985e50bd62f1a679cbbd0bd233ca989c6bf03b609e2988c6230d5a07dc14f530f893a148c281530d884e433a61fc6e70dbe30fa96cc02b09564b62985c16b07050096039802503ed4c2655181bf16a94c1630d86e30eaa4c12983c24d12330fec48c53058402191a48cc6e710b71db448c47cb8f96216a981c7310d7a1dde3b68776906b23b441a5301909a24428eec24d25451de63b68778a2c309348b049198eee477448c489591da225297fc91710e210a291ec76d247a1dda419c1db10654bf618c833aa5f70cb439348c98676211e46488ed108d4be612483b7254520ce39a86190d7e0bbc12383c10c5a09e446388ff10654bbe17792eea5ef0c5c1b883669073246c41c52f5843637fa96ed2dd00d94bce03692dd01694bc68bb8868a5df091c15e48d191a223fc44952ed91da2322975c6df0c89)) (q (ReplayFast.packedGroup 6 0x4ca646b80b305ee4ccc98c90c929b64ca489954db8bfe17f489494d982d60e2aa6bc38b21914ca62938acaa193109c86285ff2619235e98c85f311ae39e604480810a95235e0598427084a07040df85f32632150c17e830306020bdc176927b0d521a7499988d70a96122424a858928d24c344efc5fd2191235e9d1807f020e277c994808f1d5e3acc55388d7053d277e0838103010612c47998e790bf202d479787dd09a221e479086851e6a11fc8cb800b13be535632f8438a653041c04184b10092032c3f487e7259602d476585f91d92134475c803d0fa211fc3428ecc81674ccc98c8569274617cc0598543299212c485185fd213612542a5808101d2040c0838f0b1d4e06fc0e0808f01621f743ec87ff0fca033406584fd212611a42c080311f9e0844994813c81674ccc98c93a30165534e08e87daa9a3077c0ee865f06e2081aa67c5531ec9482e35b920a816702cca65d0a30bfe4262059c1c3038206fc186826701660c440448219047a08fc11b82310a6617fc862913520724164211803b009a438c14794cb1d86038c015808d08d202bc88e87dd299b11e43e8453384ce070c0e09133219e41742968533084601348cb90eb051e3b2a059c1050202532c8998ecb1e66149c296808f01660332a65c5690bfe17e42fe8ec31e5644bc894808f015e1f743ec87ff0fca033427e911d0b023fe447a85531f194ca617b85f30a8612c4a649043009a07fc2fe909b092a152c04080e90206041c7858ea7038217e404780370162427c3ee84d10fa2423423f9328a99304242a594c781120c42a62c6b70e660f0c3bb54c38d421abc14e54c18d9e1cec3ca54bf8996136c35854bd844a00ec0258151251552ee1209412a973155439354b7894613a2a5ac7d7040952ce0908726a963043c09354af824e511c47a54ad839e07daa55c34902611fde117820e8c6b18d434347e180d2019403581dd10421fdc3f094a98252003405754a78b020512059d49b016522de3f588b6a94b026c05f54a380d201ac0f0949f025552863eb8818a93f20843fb549d811e0334058949ba5961f9aa4cc129288e04e2067c08f019d525e089817102721ffc404549582e2201c3ec5493813203fc070479ba29e45dc3cd54918ee2523c463886112421e6aa47c70f0e2a5236900948ba2c60e52a44c23703ed482e9058774a88b4904a225487847207d2a42c31706e20ceaa41c191029e51dc08987e90ffe04e2947c045251d520645a8764a8ff1d042b252e9a5d218aaa3ec711072951ee0898136a8f3059c1a6838ca8ef024c06654758902397aa39c16706b551c608082cd20bd51be41087cea8db021c044838aa8c70204a31546b8e8e1cac3b2890111f6234c3e286450d121ddaa34c1630715519e391858aa8cb048c019546380fe0e2a91fc72b247d518612682bea8bf021c1c551a3890e468aa2ec74d24724d74a2dc8b5123d51660e481dca8af0a2c0fa54559b3e0cdc6f35453876a0f045565451859a513e080830aa89b0f141dc83c317e5512e3a893f8a89304a4a23c7f10ff9511637686b0a88703fc06254418e760f34191878f0d460ebaa18c3e9286150fe113928aa87b1cac3bc543b8e521de2a1cc7df0fe950de18c83b5072d50d603f8310a85f4a2ca1754338e8a1e72a18c1350eae5092a17c8a90b3550b636783cf0f1d50ae0fe82c0a8531b043bd5427823a050aa12c37128470c5c1b454219972148c657541f8d520ec2a0ec6cf0f1d506e3a293f8a8331d04393541783ae18b2a0ac6ed0eba1194329541389321a1aa08c40111815036201940ca81f0ef447b540d8dce1e7aa05c73b0f1d5026348877ca80f094c173540584a61ac2a01c1db067530163608c04a8031bcc20387b0a7ff0de43b353fd837e2d429fdc3a30e4d4d2639f9348a7f31dd441e879ca7ab1eb43d7872327a94fde30f875d0e4d4fd639f8636a7e7026401953f18d861dd29f7c16102814fb60f88638a60b080415e4c058d863012956c75504024c149568366a4671ba4919426384c60eb29f5c65d0ca945a639e9168a7d309241df92a8a7cf22d43b353e58292493c08f83aaa7c71f443f453e18e564cba9efc6af05414f7618d8396a7b705940a353d9846608529ebc65d0c714f5635483a8a53b060c0c083a725394f4e0418446a7a31e9439353cf823a0504043807f0a8e18429e6c5630ac24f2e39e8446a79301fc2a653c786460d5a9e2c75b0f614e9e2f593a6a787178c3729259032e4c3a9e0c7f10f994efe0f893bd8d9618fa9ddc3cd0f294ee61db824907314ede45a885ea76b0e8420853b384ae0ea295fc3230e4d14de241822d257e14da9d8c6bd0e621dd29d7c0a301cd4eb612b91cca75702748c7539f8e8a4e7a9d4c8db0f19171e25185c6a74f0fc492c53a5a2921a848ef53a38eb21bac3d453a18d860f143bb539f87e21e72921d2430af522f645e88bb0f8a453c3ba86890f314e7632e84490ca54e4e32986590d3a1bbc9179393041d4e6e41e8776a7331bbc3295397839e07ca9cac6d30d614e4e0e58638a72307f4224865aa71f10bc23352f38b764cbc29192f312294e363bb938ba54a0e5a99ec5d526794e2637587590916126432953878dd61d6432d8653270b08d4343538383123fb29c0c235041d4dfe1a18130a6fb1c6c2c3537b886e21fc03653798d8e) (q (ReplayFast.packedGroup 6 0x924553550f8cba0bb437e550d8e562b5aa85c7b323c1542636c874524021e642f185df15162b2c25491f529cd541e120838aaa0b1d2c56251698da245a2a81c4a32a0312b422353719242247c97688b50c5a1d940eb9370a9ff1c8c1aa54fda9de2482a7dc4450d9218fc1a88566a9f307c4365829c918b23144735481a902247aa7bc6b715ae1cac3ba932f0b72243456454f38cd618b4a7987648c5719ac31554f3918a23eaa0bd2ed282d53be45c86fca9d71d4456254e9a29e1e62a73c3e5158d539639983bd0eed537e9038798a9af11142b354d187721dea9f6c6cb27d952d62a1854d0206147aa37c2b904054d9e19a81dca61b0514964c11f0e4d47b604c80ff231e02fca4980df2317127c37a8c14a27b22243f6513982ca16040a1511f821e04a2276c69d0d4e139a272c4ed0d421392887c4e1099e1ac240bc0fb102e14d246bc4730856049c46b8436a197190c10250c98d9618e282ec0fb102622640e28535030e13bca49438982c608cc1c4505b8ff61f5c09b8203030e0a9c06f50598c62134c223503d81e600dc025810f1ffb1f343f881269fe31a8c35784e89d8b04440934bc189321a120ecc82d0fe201ac0338127025600540ec843a97231cfc31f451d9112201228bc5170a3920fe027804b1fe1132637587b0860b1f3c0e0c83f060902ce26481c1010e022405990a307164c32299c605227502ce0e08089010e020c26481bf01660c4418986f329b60e2c3d78147219e0b24801905d06c6087c5c88b950a66164424a913a8383132405993a30be6070489986052276277c2d5914529be021403f816b21460c4418990cf0de608b43d782c90a65070626481c3038239cc05993a30be62f0485194f502124a54258854b228a1bc424f87af231641747628085046e16ac81e913b0c0212148a084d71ffa1ac413382c506193ff6110804d1ce62f14153919729ca3b2a762c311182a0c4a5e2c04d0076072496482050fae20643e1866d03bd2f0626481c3038202cc9d182f706020bf4986842526b643ac8a28385065e0d2c81e803b1782417411991a9042644840e3804f08f251bc1114bc1809a072411192c9296a20625d8c43710fe1f8a4efd4eb0d09132605984c9176217fc2fe8bc50bf2109c0e081bf05fa0c0c18093a30be62f042a5854d13be1bc48cd849f29b61c8460a8a88978b17cc86493672251277e5e085f30a9a3b1404285ab13be4f649ad8bc49d8b17cc10a8685178a16ac0b585cb21952f16258913d20b644e402684d909a23b14887847f232d2f062f9808100fe16ac1c589de97631324043808929ae022404384c9092a0e2c21389de899302cc9d184c90bb2149c2f08bb1010e02247fe94db17222f141c58bc106f2198c862849721a12ec626484ef01664e8c2f9846d1762152c0848103212613f47854bb18992149c27780b30be6426488e81c30bfa17e427e8f2b020253a40718311061a53bc0468219047e08dc118823d04ce3b0c05791352072416486294d10fb9132605985f3099212c42968bb11ffa447c84c85fd225240ec2d5511f8be653d4a794ffd8106022418890990bfa125484d4bb1899214b405994db29ee021c0a38bb1092a125c2448ffd0bfa426a7fec6f30f5e536c9d182c90bfa44f47fe911f037e47b4a734bb1837e17f45d89128a9ef0a9c264852d096202cc2f994f329d253d479581bf0382070c2fe85f901a244a489787e90b56154c3f981651f1a049c0878ff8a9eb04242a654f38be642642fe854d213650d603f85aa899302cc2f984c9037e17fc2fe85f929de1bcc3d487af0e4253d4a7b85ab00fe05aca79807f058a19fc1479435218a108c87154f7a13644a408282c5286953d637987a90e421ebca6d93a31762426c89482c9058a52fc24b8489175a47b489e4bb1a9b6021c0a386f3092a122c84c911d1ff253a42bb851d176153bea7794f50106022424a8311213153d62d5808500fe0c44a79d09f213253c626c854ca9df426c8948e6929c953b604494eb810a16aaa73c57717815396082830d0622532414180890de250d6a5f854c8993070c26494e4a0770214a1a4f2f826e004c10144c9a07602cc2f981bf0bfe17f42fc84c908463cbca75949d1d86539c76254eb9e563cb4a73c49526cd3cbe788949d1d5d1326a73949d1b023cac7968f2f09923c52a73cd5f1d863b147648eb30993042424a854d0a96132426b86f10d6216ac140867ea07717cc08094e9061a0c4411e903b1d5e357c21185ff1d663b0c14882812992142437886b0a9a3207441381c929a140ee08094e90622022405993a30be607042ff85fd2076539aa74c6f3059a1ebaa73d2950a9611b48949135223a16ac027847902d619fc8628267045a465a81dc03702024e8c37887af059a4624186831104ce02240428219047e08dc05a85ab20761f7482d913d0392207402681df0cda1f42a72c0b30be63a9c0df81c10bfe17f42fc90992136427c24a949d1e16040c2a5854d0a1a13442d59093211a154c0b2842b08e63d947e78437021e235c09354e3891a11b2a70c71b0ac5536e379840b0f5d4ca634e86a709d13056368940491af21fc3fc40b381660bf4181830105ee4ccc9d188d7265207048648233048208e460a94db29bf44cca6ec6f92289536e02685ff226a40e40e48ad3259300ec332865f2591) (ReplayFast.packedGroup 6 0x117404545858b0a1c9aab0c04d1dfe55840e9956328d23c42ab1c427083a3c2c8e98f18aac308c4119955f9e16109c788555d9022556e3f88128a353021c04291a8aab308cc1095557822e55560b08144aaa717f4799555182c2058c76c83351e21553e0e581f2a6231ce4988554d820a463a9c9c7230e3e18dc2179392aa970ca413083a8a703196c9c08652aa9318fc11d8636aa8f47d40a04c238a5a149c611554582d246ca315c72d0c5506e60298051037155060bf92712a1154ee93a83aea423128c90853e787d623041bc93e7123d54163a89200a8d716e448653d5837e2b3a9bbc3232831116e22d8ad4a1570e1485553658c3e1d74a0c4fdb879a502a5e2d39b0f31243e30d890e954f1f14a624939a742482490a49038eea4db43b146d5844e2f1222dc45b2a0a2b5a22dcad70daa2b3c22d8acd154e2b6ca868939127616447ed8acb0de212a42d785b70b7205fc54585dd26ca2b4c36b86630ec6240448188d30f8e191430393738892148428a53658eb24e8c264929d0f061efa7edc6d5159e116c5668591154e2b6ca868fdb15a61d64375924926c93f6e36d861b0cc64dda36ac45b159a2a9c56d85c715923f6c2048ac5151604d456b837911c22b2c29285e70daa1e9480190cf1587058c0a346d5954e2b6c5628acd08122b5c1bc8a8b026a1b5456186ab0b8a16c41d2924f0e4e3f5c3a08384958716bc2db860d249e3fd236ac7a923361b545618aca9fb72a9c56d93731fb62b5a9b9c6d50dae1ec43ac8ad29fb7116c5668aa715b61a6456c937327aa2b2c37884a922d61ec42db860d0e461d64562817f0a2a2b4c1bc8fdb0892198c1d9946aa7ab543456187b10eb22b1456983790c36198c3b29375121d2b0e34c8ad90d6e543435386eb0b5e2b4c2dc861b0cc62b0c3ba53738d6e2a9c56d950d27461ebc9ea8ad30de20ecc30d866315962b0c3bb51999186242a561d3731225116e22d8aa715b61d6c49d86d50dae1b6c3d8924915a62b2c30f84a911ba060c8cc445b88b62a9c56d875b158616c42db86af0d4e1aac1d787a90e4e1e04568c5c50f7d2b0e22d8aa715b61d6c49c893b0302060c90987272a761a6456c86b72a822b5c3a0873d15862b44a62866b2a87244c45c86faaa832a9c56d85c7159206040bf875b0a42149456586f1233612a48b5851b0c164dbc2c5953d80fe0502a9dcacf02fe4d960df8a8a88b72a9c56d875b2a1a24e449d832906562b14a9d8acb24e205fc0c183a524462a2c01985af0b7254f456785e10a4e55042a185cf09a22b6421986b70eea116c48a854b0f8e01fc9b28606aa830fa487a553d927624e45538adb24e254ec56585c72a7a1494564553d8d322b641918ac3158a0ca43ad893912760e8c0bf83a524462a2c3d685af0c1a0f0c1f490d4aa771d6c37888dd074a1ec2a75c4650eba161a553d4eb154e2b3ca9d88e1159554ee2f5921b151554268fa817f0d5e0ec2a75caa7159e1a6456c86b70db25434a758799123a1f143ba95090eed54de3358762aa2b0cc43165509923a0f0ca9b8ac2954f53ac5538ad6a9ef173c3ca4aa78db254ec3cc891d0f8a53dc56c891f116a248445c85f30f2e54343de9509079e0f345538ac305fa1aec1be87010c0a1d9aa84c6d9230e2b4433592152a121b3c55355098db21a6456795092a7e2b24a9e9514aa7f175c8a6553d8d66549aa9dc5df0bc62b2c8ad8a8aaa73218c4929200a2cf1cf48b353e587d648027edca8b2a1a0ea412b8aa70d864e841e2890b229e2b141f4953915b61d6c56693e5026a3f6aa9cc3e92a1a48f44608ad30bd21d74566553786461f14a9b893b127216e4912817f0f2e54349d08aa704ae104c1d45537aa1a0f2c9d08aa6aa6b1a6456c55098d322b3c472914f2a1154be3b193750c8954a619391cf06b5549e2e6914c8d331ce434c533da4021a541ca4699aa1a2b5c99e87b315b62b543a286d90b9254bc3ca83b30d322b1c1e683cf15862a9c1be95292a4e197490a95338eca54b645a88e8aa530bf41be952910da10a41f885b102fe2a2aa94d50d108a5214562469987661b643a2950d07ca4804490891f123a20d4422885d2a5219743358ad10c72075c97e8ac307a254b455386990d1e54c617e8278a5fb0df497e5529923e22d449088b92a1a48543b28aa706fa54a2a97c6d90d661b3c363952f154e2b4456382fd04920edc33583e50f36239437e52158d764852a97c6d90e8a543435186b30d9e1b1c3c28aa715a20bf433586fd11d22394459914f0c5a48040ed83dd239a2b0aa96d52d07a25442a96c3b307ca548c1ca86bb06322a9ca94c3d11585549e0eb81db0c722b4299ecad5267a17243c8533da67a2b241d9933f0d9e1b1c3c58aa72a4e2b1c3b8824915ae2b443358619154e1ae4186952d05fa19f484f95290dfa239c4188387096e09eaa96caa7061a0bf4852552ba8b64802a94c6d927462b6aa93c26715ae0f34561830d06fa0bf41c2906eaa4b08ec0fd47d5862e1f52a91c6d907ca5242a8fc451241a1794490889509fd5436a86951f0d8e2b443968ad6aa3f547c56b552181662b522bcc4510af1547e394872f158617343ca83b3079a0f4456a8ac7154e0bf4562951d86f20f7c97c92f1a5e210a2a8dc2fd085154660b685b0aa2f1b6435c95158a5a1beaa89c24907295436a868ad8aa23)))) (q (q (ReplayFast.packedGroup 6 0x57c420e8e28abf30a741518105017d57de2b98db8abeb108c6c655f381e602d2af8c4230832385aaf7ce670bfa39c2af6c0a1242555a6ab48b4ca90703b4a4155eb9b9618146e455cfab9e375c70a83371b1957a60768d76abcf453c3ce4c658c863192af2c33302ae04a2ae4c14d021e04da674c65f19d14bd6ae48e4508f6397a6e9cdd325ea379aaf1c33728b157860ae81551b31577e07f95dd8132037aaedc043007e0a8aaecc4231c61575e07995d5812202baae9d5d31c2a109470055d38846109c70154898c3a188ca4455d188161ec2ae7d5cf1b1e0cc46c355cf86660cd46ec4e2f9c5a1814717545f8c3e1874120945f0d05573626c80be9a2f1b3c68b9526a8e70e14a39838a9ba7089c1108dd2ab9700f401d8ddaab93120c23f8e3ea58f0724963545ba8b648e2ae3c38b02d61592ae2c0f301f6354a68acd1516a552a63f894a8ab871c742b255c1807200f46c955bf82020b3418855bd804201bc05f55bb869e4582adcc23d071556de72f86051ccd56d60248d68ab67026407155b1a376084aad7d52d0df9561e37c95869bd737ac706821d1bfd37ae11582211bd539967328e570bfa3972732c6050bfe3992ad6cd990c0a365aad0c8010271560607980912b01566e99f8e74aaf7020403f838caae3021c044838ca67f187430f957a9a2f345c38e86cf2ae24cfa971c13925c61662abdd57b2b2a566aaa9c1612aa5567e079809103125606057947f82ea07128b0c61d0c4651fa68bd58122c2345c68ac61d0c3e345268bcd172b1e4584ac083d10d9e5684acf8e252b530df4573559f847a51e41c6808702d6567c3c393112b515686356861d0c460a7ca3f956e9a2f563c8b0958107a20a3c1c295a09a2b345468b8d129a2b19843318d14ab5745dc42055a18c3e55bcad086611a2f19ac68b55a18c3a2d32acbc4e32b27009c05f4dbd9b8236f419a8d84a2c3187430f867d22c1559e2868468a2c34584ab39580aaef053c09c5567ab2e55da8b0d5932ace125436783d122c25682ad3c04f009636baad1c4271c09559eac995812ace022424b848f2b51559e36783d12b264584ac0871d2b1e569cad187612b56559c2af95a18bae1532ab3c6ad0d9e46f42eb84d52ace5682ad5d5a30ec21c74ad491bd0bae158ca3c95a0ab531c742af85650f0e51e4ace55a7ab02563cacb8e66ab4b02fc0138130ab47568c3c38e74ab47180473655a18c023882acfc71d0ac5567673a8e690ec2389aac9d5812b26187c30e867d2b2e39d2ac9d5810f0e563cac99597ab2e566e30e861f2b332d8c3308b5aab2f187430f95958cc619ac5ac55939cda180c72f5591837e2a7aac7c61d0c3e19f2ac6c61d0c4608ec0fb558b84760a7a988d3112379458603b8081020e04248b055898c3a187c9b092d92351561e1578304927f24fc4a1808aab0322943c39580ab0b39a43028e62ab0713442478446ab03187430f867d2af639d2abfc5b513ef01044fb557d9bce367c19a8e24aaf7187430f957996ba2dac32f8b64aaef39b42fc8e7090ff1254a1a854a887b01b443f843caaeb187430f8aed15d6197c5745573891e041c26a854caae31e1c4524ef987ca3be2ab7ce25084e3832ab6cdd70c523862ab5ce21084e3822ab4cb4f0cbe2d42a78c10729e1559e11e8239053d558e0838544aaa31f5c3e153ed82fa4fb2a3fc23903ed4fb60bc9212a5030554110903ca353389c2138e109e5b393c73285731b6d3bfe0d6851e9df30fac6434d8182da280e35585b693ef046404d9212914b1aac2d747d38e6e1e522cdc6d90e8a48022aec73f27d90e26246928080bb012c02e8eea80bf1f4c2cc405d9b02013477f804f1e4646a4328855d25920174a538f2c80bb27dc31288a5009a3bfc1c48f111b02013c79191a90ca21574964864d1e6a190402f805d0ec219e444d88a90b3651fc0a249f7914a013477f83891e2236040278f23235219442ae92c90c9a3cd41ae8ef913ee3cb43b08a032aa20cd40988ed8aac3074c19649f7809a3bfc6c0804f1e4646a4328855d2592529a2aec04f1e46013477f91a90c9a3cd432888a51b021c7c39e838906ba3c4477c855d1e5a52e42ac8f2113ee3b62aadc6cb0c6d46a60268eff009e3c8c6c0955b042600b40e995610b0a46a40a25561809e3c8c0268eff2ab6084c01694a71e5a463477c88a50e7a0e24788855d1e6a1234341455d8e7a55a43b08f211406157419a8ed8a94f0594a53555b809a3bfc8c68ef9009e3c8c04480852ab63cb42c0846b005e0512aadc04d1dfe08cc78882351e6a0214452876114060cd476c9553822e04c2495c16d243122966c0804f1e461d0445295610b0922960268eff009e3c8c452892b02c605948d48f111e5a19343b08f34914b0cbc004805b125604bca3f8ed92ab62292495c92b0e82013477f804f1e463604ab3547f80b6017c0b28f2d2aa6167a2cdc04f1e46016c02f85690b02166c796492b9256013c791848b090e51fa495c0870e82013c7918d81022e24ac78883432ac524ae0278f230916022404380830e8224aa940c235250155a63b0862914d921ee43d88a893ef0cd431489f6aacf051401792c90ca211aaab2c4a90a3524ae0268eff009e3c8c6c0892b042600b40e995638b0a0512495cf2d009a3bfc0278f2300a6360432686511e6a4b243b081451256) (q (ReplayFast.packedGroup 6 0x22e431584b90df55c263bb92a525515c1e3359705a902166ab81c2410d0d53f636c86b50b3619aca7e57018db20f0417e94c0a6270f04177824726255bfe1b883df214d5bf61dc824d26064a9495156fb87721ddc485917707ca1d44951869527355b6e48586952db55be62468466adef1cd433596f2aa6754cc37e56f580520954afc529f8d9e095c94f567d878e091c178916529cb4c4c41b8916a7374e6c900540fa9ca4a94a07551386320eeca894017802e59f2b79c3730e961d92a22c61f28895b8e35b96e290f711f443d564b829e592a9bdc47326f54f9e3a293e6abfb0554afe56df8912151a992c0572649479e3a891e6ad5b0ed4b6f56a181d65ab2b4ec6b72d415a2e35b969c8f370edc3cd56578226595a2f8c0930be1596e3a2968aac6b03ccb1a551f8bf2596a81ec14f20794fbe08b93eea9f71b94a8f548f8e7e53ea5e0c2411781277e24c89de8d271a4ca4756eb86365baab74c6eb2dd1541636c9504ad731214b5c56b182ae5ac213ec15704f9587e078961eac4303c4b10445588fe1152af1c21b2bc5567e0a7959eabf70dbcafd56f182aa049aa4ec0eb2939432e11090caa6cf08949b356ef8bc650429aec74726b95b3e0b296cea0b3125c82c450b891a142ab49c3cd2d25590607f9640ac870584b214635847618d2b30c2352cc15bb63ad9400a8b3086ca2c462b8d6a18aa487c6e1121d033e07580cea8af08dca2b4c058d6e301247ec74d11f923d60a688f491e31d3447848ed846223b21cec7710739236602088d8919b08f44664ac788b62b1ab63c0ff2d8d585604c9614abff0404aff405d80920172ad9c0ff2b6513263ac84c8a77f1cfc9df553f8d9a54fa9c7c487271d4c5e2449316a3ab121c8ea51c38086470aa9cc6f501ba0baa8f3c3f72a72479ab75c24907ee0e52b74c75927015b9e1da82f72dbd3c3e0c881951e1d5b961e182f725fe5312b54c3272d515b8e9cd9504adc30de43b252fd8e5e4bf2b6fc3e125e25832b6ec863122e1de2b6dd1770729502e1e8940aadb3094c17156d78d121a44a4652b9847a4ae2b6ac6ef0cad5b4e11f8686ada308cc1c556cf8b060512b66c10701895b2e39e863cad931b343ca55ab876a56aab63c09929261bd406f56c583524cea9fac1f327ea07d2b61c2210c525b060e481de9883040407195ff18815afe12f82dd18815af611e903b07155aee0af87d0ad73057c3b0859ead6f0414b4656b582024dbab59c6a90d5e147ab58c33502555abe08384d929495ab625f949cad574e1c33e464b83163ac2053c0a9014e1ac2285c64b0a1611a2b35c1072cd55aa619280328fef20440e241cb83961fdab53c1030a8956ae18c960d2b560cf2b52c5b7030200ca962c31b06da4b141ca487b90f610da3d5c6f308161eaab51c3c306fa4c0c9b6935caa3b0edca8e5241864a0c9c92044c1893a1302b50c2fd27425a7e9048700ad3b0bdc37e569b8c42187c39085872d33122423456978de61ea439086b0a86b1f943fd80cd001a04da174c08328690b8617486a905c15a5636e82be8fa71b1c3e95693a39a1cec8b75691924a1e7ab47c91d10ba4f72b44d68909c55a3604d918ead171cac5e256898da2463c272568783b6409ab42c171100e1fbab22c47b085613d4b2254b1829a52c2b41d3650261167694588a90b395a0638d8564acff099c0fc567d901605c2b3cc08f2cf159ee33e91678d92459ab3cc0eb016159dea5f80beaceb00f423d928aa8ff51fc05856738916022ab0fc0932c3d59b6083966cace312242868466acdf598c094566d804e59ae26a80beacd34a2c40a81c4ab9b041cae642a582d658da14dc29b0d460a92b33c04f1ff9599628e8456acc70cbc1c2487b90f61662b30c64d04255576aae81c4acbf123423545f789ba02fa2f8c0f109f617dc06688b70be1597604880b0acb705540ca964aacb31d6cb075657829e06248f48138acab09040455653811e594607580ccac9f05ac8da564d8916119ab25c10f2bf9592608e8144ac8f026407f80beac8b15dc2295643822e06bc0a15641a9261014ad9563fa66a5292b1ec117294d58d6965882d2c6958ee08b8144ac731bc43d756018aee5802b1bc241071958d625f8437002202c2b19c09b0d1958c602794ccac5f006c011808a839f073c196562d80320084045562b88ea13d429a54a9a59652a25d8c015001a12fc5d880b0ac5312fc0585627801a02c29bdc04f08564deab12c1952aed4d461a693509d8b05547625623869a46ba04ec09d013e1ac2b10c4fb03320332aa7c2b9019508be117954eac3f13dc0664ffd80723ff222ac42b0c861152b0ec1ad26dd586e148830cac331ce43c8561782ca509ab0ac0ff231d584e284850f0d61584624a860f0a99583e37887b0abbb145c24f851526521bd4aee560d876a0f8447b560b8816083ab04c72b0eed1e6e1f282490f3553063a883eb06e245449004eff87a25302288c6f11dfe1eba168c5110a261ac2163c2c705a21ac213ec111066a04a213bc2770d2209f2a1fc48d0c9a45e231ac4930c694b360e292cd0b314b8601d815300961214a1f415982b2049c9708598ac0f00ac0715605843607240f05603848208e431c5601829a043c0ce94aeabff028c16380e2abfb07148e881269d63024c0654eab9d56108c20e8eb09d573aa420c8eaaabf7) (ReplayFast.packedGroup 6 0x611635784ad095e576c019584381865cc404f85b4b0831d6c393583fb02246c493d57af8eb616bc2d886ab095e5ebac1ec79b105d60ee3c385b0b0730df43a28718b06f0d1439358358f7e1eb2982c24705de4c12c19c58b0356488691085b6b063010c020835ab05f0994358582da54e1e52b91c1612e4560ae1f58afcb05311943ae86ed2701608e1f7981c98db608c55a47c181ba0b8218fc321063e1f0440c81dc98b331b462c83c319916036c068c58b04f42e43c390b2b017602c5aa5825916a5ee2c11c3c516a960860bf9732a9ef1b3439d83cd29ed1a4e3b78692b03f5b5cb7d55e7abce23e2c0ec6e724014cf68a7859a91e71b6435b939a8e330f0448d469790be1a5a349c6930e3223cc4318697923e4cf2349c6970d25606e0db81b30142038a636c3b9076a31b2c0cc1991e29605ead981b0b02b08c4185581387ae42bac08c75b0f59531e04194c6a3571bcc8d5580f86fa5b92c06c3b515cd602e1e18ae6b01343ac78a81a31fc55fa6bf483b0aa131024a8456dd849a5b749515449821e0534a24580795226016205960eafe70f34bf956ad85de5ab2388c37d0e21600e203934e8fab1d2c3ea58018dd6194aa02c6cf1a2e5012bb3c2f72ecd223e44784c0afff1d6cae8573d8dae198c3a3973caffb1b1c31f57f785ee5fdabfdc9010ec55fe61be96e6afef1b7438057f5808a010c31f471187821c42bf9c4072e4d574637995d0a7ff1d2c9ff57f186f22c22bf7c3c315e55f9632e97e4afdb0ee43b683df06361d5c34591810eed488691097eb8d561c9abf4c25707b548861929220afcf5aa439357e58aba2d82bf1c6970e2a0e52bf0c52521e95f7ea42842903ae5f76176829e875b0ec41d6832307b541a6be29068afb718a421c57d9890659a2bebc65d086a18dabeac3232e655f4e95293a0afa3127446351d7a3ae0e02bdad47702b65ed2be7c05500ae196abe6c6af053d20a6101882910015f2e17b86dd2f56062ca304d358dae34d2be4c1d703a95f1e044821096ff2dec1778b7ea57f30741778bf48e7f1cfc95f57c5883a420a46fc20111bd5f0e1f492548c8f1b5c33187470c8d546e3ad8586a4ab4e8492a951aaf831b2c31d55518de64f1218ec36906d60c74026955104095efe06697bda59e0712a3fc09101e651fabddc11102515126a248136aabb04440aa955ca3a347440e2542b8dd61d64264865507ba50aabdcc6630e8e1d92bdbc6c90c75546e1e2951aaf6b120c9f157b3895216ca97dc02f00624beabd8c52509815ebea598184af5b12a493257ab87c209341cc57a987be4f72bd3d64703615e96370922aae7b5cf490a57a38db65e8297ec6f509521ac2465c3b525f920de33586bb0c5a232c459883711d209e4464c6950df91c4635d81db0cd653cc316871111915e8629286fa918b18ac46286faa5e30edc9789512af3f19fcadc579d876a2bca246c655091a196ab7fc3b52dfd5d0e36e883b1172237c9f59214adef1b5c3319742ab5f1ad433595af2ded5e6e41d88b9057a1bf49f5c1fd27d515061928540af331bac3ac8654af2f1f4482e57958eb2583a2a0c2550a815e4e35086af05455e4617e951caf1f010c01f829aaf1b07f432a578b89661c02bc4c3b7157d5e1e015802f0309339e35c86b519cd5e1629c9783893e13a2bc0d77103ca488c94e577d820a0302ba3c6c5118d3c4e11e830a9e1f07941514ee188463c3c7f081991dc13c3e0ca81911e253b7e7878fd703323b7aba0c25706460f2c1d753ad87964eb2935c6db24d53f2684e81951f9149d610097469a6b198c37e4c7b9a6a31ec1b88ca69a6b0de4ba04d2fa4ea5df2692cd351a4a1984697577f8cd634c226fc4cd09be1ac2bbed271075d5dee2e48efea9e71ad4a795779813a02fabbbd0a7084a418abbac84911f15dce5b9874b16115dc6afc809b05455dbe46286fcaedb0414062576b8d3a1a9c271576989261a1a8b7d16f075d5d9e36e86fcaecb1014b93576395e60f04560576180da227429a57518cba075c31c4c4398865d4460b4c5398a631f41b88ca8aebf015c2318032ad0f0f04b43575d8e461ec4badc6a70b6d5d668e182e305d65d5e11b97369187230c4724313847e0c4a621c2fd05de310a691c6631a455496377820d03aa549432a4c5386fa0de4629575580a601440db575382120c4aba8c2f717dd5d3e35385aeae9b4724ba5c7db0b195d26aa486850c6d5d1e3a386d70cc6191c9ba8764ae8b1aec13d5743a42a54b4b70574186fa3142b9fc6cb051218e431f849325295cf6a968762ae770e2c1ac573985d65cde0808312a4e749d4939527787e217a493b52658dea4992b9ac3eb2a095cce12e840507615cc604d80c2ae5f48ac47256c98baa5b22b96c66b0d6a4bb441a88b90c5609ec25d8704a82f19ac39686b529fa166c1768921282e0a72246c48d0d0d5cae1b382bd1076213aa7fc71b29fd5ca60b18142ae4f09748e6572585ee53f2a9dc17f2a755c8e08b8142ae431cc4b8f952d2e315c7e335968aae3b1d448a7917724021a54951571b8d7a1cc431657198cd65b82910c32724415c5e48f884d06ee053c1b45715826606c2b45c6dd2d155c4e2578032ae2312b42d756e18e965b828dcc4a323715c3e021807b008201e41c58352ae1b51cc1aa454183ca075229fc5410a7d5c2e35a866b25da))) (q (ReplayFast.packedGroup 6 0x62ce39593ff11f6614e42e87c525461a443bb583f8c3a614abedc725307d5e2623f97daae4b0ee4bc445f187de5c920cfc19f0be11cfe30e873e8c931d343244ce78d6e339a94fc3cf253d4bae3d992eaa6e31cb49b858b182aa3ff2c57d81b020206dac32c31b30ca4772975c5c9254e1e342d7871b25d562b624a8544aa230934a8858018eb26002c55c52109d14fa636193e8b15304d47fd58a78f5246c43d65893810e624ac52c1d1042d628e36397f4b14319acc48589f81ba45f2447c49d111d627629184c0b137178497958998d6a19ac902952d3121625e3ae86110b0e162c22e8141312701fc2a358918db6149c37d587f8dae1beac16c1652eeb4b240a05499821e5262a33c3df28ce2174a8c93dcac3309341ca526b8d7249aaa33c8fb2c324ffa9c5c3b927161de29a4c3b916e930fe3ae987e88875dd41b340058886001461f85c9244f4524350914c987f110c00287970f7a30fa633c48500bd110e633844307ee166c5b64443a44e1734221522788860014c1687390887110c633c3b918cd110e48e885d25f22afcc49872d16be247c42683f706361d2c1bc98910e820da409988b5000a15749df86cb0886197402287690b1e2604a338b4926921644a31960316aa471c2e29226a8cf4efc02286cb03e21d044c093492c06519ca395893923e624445a96e10cba1574c495895ae2245ec2d85893923e22d45af971916d9611612a820ea69307c49df86cb22d211049a496f506a60c9cb54855b308a0964bb885b4b12300143cb838506f26234c47c7b7215d62361da8af0b11710bc22358898e7a556ac43c5270e01621629686b90e015f5e36c86fa980f1ae460357478dca5d1a971c15325c50db6026804b06d9543e37d97d70985489e39e85670ac6110c91354f98aba543ca7c58838ac6159c2d38446afa31b04be85829888e159ab8bc16d241d5bce3b886e7049a231a39dc73b0f2158662c78612aa6f1cbcb79548d83fa0a34606540b8c56481421a858f0abd48163969536a34f22d434b4cdd8a4e14b466e4c3f8b9a5862616c4910acd290621a8566849f1b3ca054005800a29042f983b318ce4c2412784a907660fdc18d874b1482319c002838f07ae23740b6839710c624942cd9201240a48e42ed8d0f187e03748be846516c5093e0c38c2d07660fdc18d874b14821a5c4268c67291a0014c1486e50bbe479c900824f12422474492889510ba21c49ee816d241e2b6459583792e2e4c3c1b483670852525c06381fd05da23fc8d38b66b0530ecc6338005167530fe61f9829064a4d92520c0050766319c5208b5499f712143e84a4191c22902616c00531052f1e1bc836894831d2c1d9800518ce17141fb831b071e0f5c1ec87410b6229040b685a1072e158c431812d025e0d1c4929683240248e43728cfa94830fdc18d85b102da0e5c43189252402481491c86e5185a2f1c67d8a3f148205e4b89820d0a81609e2c596eb8eba47529a3d1d50ac9319e3a5872b303d1a4e3de93a4800b45d41fb83b30e9600141e893470d26319a9aec663121d319e2cd92010dca3022002d175000a1cbc1d983f70e961a4c6335347a2ea0ecc12491e7126b1b9436c8b368d27247442e93dd0ad705b48bf400587660fdc18d874b0d2e22d44268845291a1e5c1c78739000a0cbc1b996f3067a0cecc4283850ece0da41b38221024a043c0a681c90b22163c2b185b9304e0f4c2088267030e4d7409c400587661d2c1fb831b0d261a5c45a884d291a15ac1bc971d27fe5b841b4836710d21214110804b022a15b40a9842901f2621c1e88005037e04e449a9346800b166402f88ab000a5bac4e0588787ee0c6c1bc83b32e3a21a421480f90e961a5c4268367116a4ffc1b481530d2615b402596e104421214a468797070a621c2f985fd0f7a433ac43c59900be22ac00289fb2dd720acbdc82048ad70eccb758863124a48141d983f706361d2c34b88b5310e48141d9874b07ee0c6c3498697116a21341bc93ff2dc20da4242856b029e065408a92e2b10f17f49ff535d900620ac410820526ba077ac42c3b30e960fdc18d86930d2e22d4426884506e65bcc19e876706d2043c242856d02b1620e1c783d8b1030e3c1e9587f88ca1632633c59b24021b946334c2d8dce30b2c0fc31b07ee607ac3ec25305c90a363ae86ef0ca909fe13f828d0d6130b63728c2cb0f71794586542386e6508abadd75b24f561e6b6b939ab0ef0934c3858758a4a13fa5e4c663179161ce08f8148b0e361c41ca53e9877e4fa4c38d2a50ef9231633588c4a7d74fac1b356e38db25b8abc6c6eb0eb25e32c37d75f0cb561ae34e986ab0db1adc3ba586ba65213ac247854ab0d3117c21958678492479ac32c20110be21341b35863805a0612c30c6630e9647c445a864706be1d929cec49d0df64e7427f54eba9d62372a04c85d0f8a50241ca585f849a48aac2ed18d05c5616e12994f8ae8f1274ba354eb8eba1194a7594d30b1961660b6938cb0af198c32258558e8a49fac29c61f0cfa39d2a89c4a30b9e16d21fec3fd2a2552361fd86e7049a5232c28d74f278948ae374849d2455613e35482a0b09b56cc0da5713ae225c4c2d757a58c365e92324c6df0c9124661df82490d862462c25c66b1a2560fe38e861d23860d523d5c75b0f5660fac24d7f9159d611e2d786a724f5) (q (ReplayFast.packedGroup 6 0x6c2baed15b2a1328dc2ef85c514ad4ff6697927307660f7491c891d0f8a1de43bd87330d8230141e58c5e8a0f16842e395532366519c2c4807f0a0d4df62d085b10b8e5404043848723664df42b14789aa121e242048b168f131e245ce93fd198e17742f08cc1197264d498c53fd8f122e744708cb90bce33043ad85c7319e17142d092850b620474c4b47898f1212a49fe959125ce2f2a9fec8e127f91e26a848b372eba60d42f085e7328a650c3ad99390b621e242e28d188f134bac52c8788b287343c9758d08b273060c0c083a50eb664e4ca1873916d9651652b92eb14fd650e02b872727ee1884909807d08d160d65eb92eb2b222f2a3c4cd2f24e21e24914575daeba2a7abdfd21328315d7659b85e70ee65d74bdf875b0b6e16c43538ad10f515efebdf8b36aebb4ff45a281810b8e633c2e285a1312d5426a84975d2cb260d454f85e1166d60d6bae9851306a17145e55835aeba4ff42e29850aebb5d7454f97bf8bce2d12baed8352eba2ee42ee8cf0aebb5d74bdf59418f0e1efac1ad75d19ea5efe378916b0f5e17343df575d91c22cdab39c7b10d4e16bc2e69834aa1347ac58b51f38f6247be35392e6a3d705fcbae9508a397023cbdf48d5884a107c86b45078912472c2a385070d61214602b96728f931ba418d83df0eae08048f588cf11aa21743e4885123ba47cc8f7593f893e10fcc34593d8d9e1e52c9dc5f309de17642918543224d64e63ad9937aa361634c81c1ab29a553ae254990329d564d68ba87be858347542c442bb85821a5415d59338dce216ac98c385217164be1e69726a46b171491a4f1783163c5ac96c6f10a3d64ae36791deb0e31224235586586321cccc3857eb8e9e17a43d051eb8ea647aabf3c7410d5612bcbf35229afd616da910c7410eb648828c1c75530c912ae25580db0a3d1c5608083108e27186435e922926051c2638987090e1e1c548c158f5849a63d2c94c61f0c3a1a0ab7dc7312df5522e1f2885b90b664a4386948ab2534804383885aaa0b0fdca8256f98d6e1ddaa3ec3e528f9195632d865508625be2c93c23b03e9098619482610761649604e80bcb24708cca3959218882159a8f5c6e123d54f5e3c293d70df961e62568432af030f9cb7254f9917253e2b6dc09b006519261e597808a0b19244688504adaf0f94b6b98792db61ddac8fc1b3014206dac8ed349163960c63a0804300820d62b9dc74100f6010c02080792e755e063a0832330625e025bbc2fd16ed0e660b68398b2374a94b0c59198f7e4e8a8cac25707964652c8bc7470e96328ac8acf1103223f62c89c04d258d62ce1dc98b2b2235ea4c86c3e30e960c6cc86590f8f7e02cac86c189178d642e3a484510dc254babc0d7812e8164260378310af431b6cbd058ff8dc61912c2fc61931fd4e063b8985e861f1b749c08049061d5e06bc093acb20f4234314902cb20b04041659814b2071bb42328c3f0352147ac80c3b907ca4e6aa97c6612a5d516e1f5945b2dc1106e36c87451226244448588b9116a453c37e87650836166abd0c66b2f4163fe35f9232b1fb0fc41f58a8e8807100c1ff8a8eb1f7001458358f987d62302c7bc3b9163163d61fc8398b1e7091c1c3547d8f3e1e7434a947ca81b2484a06574b8e365d2c2c34bd58cbe2f522bed3910af90c3e12683b905ee4c0c18782beb1e3197c48758ef87724f72c76c1090a8d518632f987ea7030bdc36e876d0d6a18641dc83e1049a4c0c489890b122e20ec45c88c722ee21c48f794612fee5d9cbd58429044203c4279866d28ee056c9f1446188c24e02c75c751303d12360bf974083d7072c0f5848caf030e9cbc058e9809e013432458e78e8e1adc3318902b1cb1adc32391990ee9638ec1191632f55638620487aca9031d14a409854b1bf244c45c968ab1bb1c6c2d786a70f6134a6331865f1a51636ec2a852d0a9163663788514b1af1454c6ac48b08d5634e17b926ab1a350e4a5858cf8b8a16bc2d0951b262e184229fc73d088a1394aa4853eacab125cb2a58cd9e66064480158cb86fa1cbc3b2589f8952627a46dc8db23c1632617e926ab18f176c3a7927eb18b1d143cc58c38e7a18e29f2c75127c963061b896e4a2fb0374254917b08be45f2c5ec3f116394b1e10d92c69e5f1ffc4138f2eb11f023c0655813851e5adabf2c04d25155d46248804500a2040495c54858e5e211445a94852ea254dabcec3cf24d92e361f48b8ca8cf171430852dd883e42e245fc8bf0c0d1b561c7837925ba1b5400293490f72519cbf298bca8cf0e14c0952ddb17a1b543678d2d8f7a477a683c5cd1dfd33b696e95d68dab0de4002838f19da0e14bce86d507ae623a36ad8bd000a33b436a872f15e51b5613385d3000a33b4bce83df06362bcc5b797f931820de43a5885f22ee211442688b510d20cec19e83672dc210a40aa83030da933b600298c319da341c3958b749a0f001456097d316e933b62e298c3000a4d241ef831b28ce1cb43958d371a5a23848b4855d1a0e16c4676865d0db605b435c8525072e1bec45c8860a8cf630c00293490f6e519abf2c00516de2dd4395985311f65b84b8c97e4b187174c77f98bcb1835464bd458bfa5c6000c02f58bd800a2dbcbc88ac0b1770edc56056d5a71e5b52c5cc10f1ff962de32e9536b0a70ee4c2957d3afa64be2c5ac65d0ed1) (ReplayFast.packedGroup 6 0x32a430f871d30620d541ab975d231a385a313cd230c4e36ac6058e151952187430f86230822061c0d581af1b86574cca7809311da03b46f780cb0fd220745fc8c7118fe3174a4487311bb25f4ca2c4bf98e4a1874311871d30620d541ab9457312d189e6918c0b1c2a1ab4392861d0d3e187c311871d06c637bc109918d046a46ec1aa8dd91c622fe46388c7f18ba189cbe94d2398160dc470a4ca980a601546544cd999b2348c68b97629a475fbc5ba4cd993121c946918c430d5a47841d78cd90ee6647266cc7250d5a310c69191e1075e1c74605835528be336468b9311af92574a8f0d1e12622517ec5d8d1726914c46605872530621ab49888c2107525d74209531198161c94c18871d06ae046490980a10c3e0d548c686a50d5a0b94be48d1716e94786605872530621c741ab81192426028430f8355231a075c35286ad0c3a2b6c5b082e50d7a0bb45b795c70dae5dbcb8d4e17a7de32a2691c61f16d1310e30f8623054e085c691840f1be2302c70b83791885076e1b881db1bad348e501861f0c460a9c10b8c0b1a4637b46f883a1084637ba691c61f04022da2654cdab06c637ba621cd33195208046234c0ba8be651460587b6982f36746ad903d1b6d302e69195852ab2517c35286ad0c3a345c1c291e12f3e571c6f38e0d18860b94b0a8d5d04e2303c6058c16a3c31a7c8f04d23a8da348ccb487bd262165be5b9996d96121b5458e596b89de4752cb4d45f0f726516ae38e74a8eb51d424284831cad51d6a3a8e66ab0718743109582ab0b561411c94d8ab0b651430e82392b76348c310871d0716021c22395850ac617445ab5945ab7608e4691861d0c421c74a6c99690716021cca259698472188c30e81f51a2e1ee2cb3c47f090a3902cb2cddb2c0a37caaacc61f0c465562cb1c16b2b716586bae9732ab8f33f45b74d239a4608e48b0834f0e3a571a691cd230d3e6584a9387b71a456586cb087870f6d658638e856732bf0d341c24d279cea391c3148de89a47517c30e8e751c8e37a43148d231a4d5d760bb817b242531e6693975d18f1657673485fd1ce5561630e86210e3a021c0b395850ac615942688446b2b71264cac537d84824df2cacc23f32515f2630e86232f91655e96595f28d07187430f824109261a0acaacd5d1b72567c6e8595383ea0d2c15056a38e8e5a8aca8ce011bae09c46a4594f9ada108c6b7594d9bda190c70d594b89aa111a724ce4d0c063922ca4c61f0c42160423559478b1e1592ca2c5633287174422352ffa5fe4c0ac9cc0db0a3564b6aa9858a98171a7c2e9914d1a2e1aac30e86210e3a0d342b198830b1e183c27496151815389e6f48e27066a3682c79c61d0c3e020c0408680b1cf1b5c49c573d8dae1cc49054cfd8c3e63ca605c6a50d56146c30f98e71cbe39c46bf84fb19fa302c682872d2e7963ce69198e78cd6197c6994d238c3a187c6918d2ab18b1be47085897822e4c82bf4c61d0c460a24be4c23703e95d760ed8c16ae9b12442b14ced9a9e3714079815519d95bd600696f0abdb0474af65509892a152aa77c1bf15494df624b9928a6af1ce49ab52bb892a4aea955c6c32c11450689785ff2281479684c903904e23b0a8add7e907550f1e1e3893e9a6f0bbc17e89e091ff23fc468890e9a371b0439586632a864cb268cc18500525c4a688cf2b09fa4472680c72b31cd33fe899912109ee3cca67cc07100ea16aa67ac4a9325933c6378849f0a3d324e3ad943a97b31b94c62441b8dd61d64be744178916125428a44158e561adc36c874508362f6420a84172a652f6620d872b0d6e1b643a2859b2e0a248421094ee88371adc395841b2c112f0e36198f29773122ca538581005e119a52cc24725551e263a883eb25ed0b063c48b1714b20b045dc8bc31a1e17a42f28bd722b633fa5e1cbd917962f0a5ecc5c90b6205fc54f85e916892ee61608d371a222f2c6498bd885830b0469b8bb9179705fc8bf4bb98e722ee48f28cf897732f6468d85e122ea3402160c2c1177205fc46e917f1a32177c67f4bb9977212a48a48bd70bc634625dcccf11796177c5dc4cf18bc617ac67a42c1a432171447085a102fe141c3a082c0992f1b2c0f396f494b32c5c3c48a5919e24df464b543b80a6015c2c64a3b947628dc019537da5ce4df42548cf8a6fb1c6c3a085c525ce1684942873d26fa4fbc2b04c97953e325c2f18b509a1307f4be44cf18f122c5c52c8c9719e22f0ea1d8bc30bc63422a1dc5db0bd22f2a678ca590f122c5c64b88e119e217a42f28bb899e32f0c2f58cf0a7fb1c8cba64cf98b8a168428382c18ac6157c19193650581325e5ec8c931a2233e43a0832326ca325c2e288e10b42158c2af82c1a7de0b0264bcc9717b133e65ec8c931a22141c64bc1bf1a35141e90c85c525ce168493786a10d56141c2b185610e7a4df2649c5dd0bce346c4708d0094b31e245b78b1702fe29642d881b92a822374a844a59962e486c52c4c2b8e8a2daa52cc40527fa05fc5b18c2b123a1f1464b8a5714b2324a64bc17f0bbe456c51d8a37192749c469783b319f130ae64b85df1926491446e8c2a992723746494c979862491464b4cf982fe33e48ad8cf50bca342492693f70b7250ea67cd3030bb6177c67c88dd19e133e646e93f70e7a33e29fec17f0b6216dc2dc84a32eba4ff4c1ac05300a2))))) (q (q (q (ReplayFast.packedGroup 6 0x55646f98c21009a336401c861d0c46515c0828ddb043633cc147981306163714153809302aa062c3e887e9019533ce311861d28ae376c11e95591be631e440d87f1024a1c9438e8e2b06b60cdcaf182672a9a026c6e28111025205344718dac97a704445e9431398f2206caac8df318421fc40288cf31bb60554189803f0132484c0868c131c56335e19b8128862755646f98c79103630846798cd902aa1fc49658d4f0626099c057800d024d0c4e6ed821b020208f41859451054e38d4189836519ae36b2679c051047a31e4965861d0c46010c8b081f528ae0cbc1338d4f295257540a68dc52bda36b2610ce3f0c3a188c07e80f101ee38146b88d4f1826515c6108e2b1bb6099caf14cd988e2336263cd5591be633cc6d6814d18f200e402687fd1a0a1f3467e810f029a23d409d83651c6a307c07c8e049a0b36b430f862108e233649be8e4508f238f4234846b0a1a15a47218d71034623d266cc61d0c3e336267ecc711c8533ce6798cd71c0933ce07c8df3043a37cc02680390c3a187c0aa87cd08e231749b08e4499b34d8497a4cd7847a51a2668c61d0c3e1be4654c67d1c8931fe07d81c498f30884ac78e4498e315a430f86210ae215dc72098d51c79307e60f8d7102020b34b0e81891b89307e0d18e42904b013411087cc8b3f364c6218df30e4a187c38e836f01560d5c1008ddb06b20cd457540ab82b6307c0558825043e013430e862306265f24a2b82671a9e00dc3e687c325961f5c101800f015d0c4e0268ddb2b9607249ac40ab904a0c4c020821f009a1aac356861d0c460d8c1af8dad1c6a014c08b93ef2426061c0d781ab015635c46e2945702b6167c75895cb27c5209610f861d0c3e11c47238c711b5a0d8c96c8c711b5a01a403284711c8a4bd4cb384790212183c71e854b09de14347218d710346034479787e88b3f03b40798d711a9e06bc166809901d2037a2cec6611c890c4e1b78357104a0d8c6d68d931bb60cd40e481572b82087c0268c1f06f231c43e1806d258e1f5c4568267040a0c4c72286431c7a1674244848b1c7e3904302859e8b3b187c310846b329215a47208e430bfa1672638c61d0c3e11c462e92d91c893176238996708f2214eca48e3c86af1c9438e97e906ae5222412cd9302ae570410f81fd009a376c0e48335040620943eb881b10a665941c08c1f2b1e1f0c3388e44988f11c4cac92f4983f03e460f8e0498730a3c1864c218132553260fc42301da03cc7158d711a9e304e04c80bc981756ec8b08d93065e2f4e0aa8128971b5f2413380ae889f35c407580ad0092061c0098b8d182606ac6d68e43021e053c6c9881d0fd2209c2278bd31be52076047861f0c425884b288e3f09de13f4b4c8e3c889f00dc40e844f18163862227c7ff0e421c9430f871d043e0d8c10387d1027a11c42b4844f264a38f2609c10d1b8a04440898d931b5a010402993209817588c71588d9235e376c197827528b1300e10f836304052f4eaac8c431747568c70c4b8d8d4a1ab45c682eb18860b9a5c6cd711c6a2e3404780eb030e2e8c3f488270026187c31182171be62f4c6d68113021e0d946e28d930406087c10d8e1911b2376a5e9cd711c6a2e3408680ad00a62f4c6e29321022201046c94bd380a638d439086a50f62076c5e983eb13a12f4ebae94e6971b187c31182a705722e325d1c61f0c46032caa782a7171b085c6f943319c4a379c1988e3096fb03b407c8d6a940f57c4afd8e14939b198432f8b6a939706446b246bf8312062c6b141db83b61edc62346278dfa4824b7c41db9a2e2c2431383dd18161c9430e861f18e231e40ed9831079a2c546688c0307d20f9c5d18c210d7e272cbf48c1293971ab430f89cb18860c4ca9c8e25329a4754ab649cb8d4a1ab461c82e68d7f31c468b8c7903b60f34584837919ad076e68b81db1612189c1f386be83b731c4584862718161c940ed8a0718ba307c5c641db8c46345c30e81f918e231fc35687250c4e0f741d88b0918160fa45e981db139a2df44e5975c97a718745388c1f17a531fe5848c0b0c3a33440ed8c0298f32c2431383dd18161ab4392861d0c460ea46688c0307ce308463c81f903b6317263cc6a50d5a1c9438e97db06aa5f241714c718c4e0f7c5844c5393ee280a313cb090c4e311e30e861f0cfa6512621c61f0c4608c41094c1f983e015435286ad080a4af460f46278c4e1eda61cd61532a1307e3929960983353bc5ab4a07b062281a609c6ad0d4a33cc392861f0c4618848c6835105ca0b8c20880d9035e06b4a324c0f8082188c31080a1023200ca5f7c3a107ad1bfe39987768d7f2fbc30e8c391816188c0fc81db183d189e6098627181e0f3468b8c430d4a1aac30e861f0cfa571c1bc8e3b188e34ac66b8c191a662dac35f92f90eaa1b5c17e88611c1a234c45c82cd0c8a1bfc6bf844909ee148428c8d049827302cac795c71c49303e6298c711a2e1874607861f1826302c31181f91bae31e432f867d1c4931c66298c7098fb06bc0914c718c3a345c605862303f2375c63c82fd1c020c4c6058cfd1c490c4ec79831298a70dc41bc8c7c97f3187c31182350425189e6218c0b19b2385471486270e3a345c605872518a64c441aa462798163854313837118162fe439286ad075e385465486a50d561a7c503929c97f31c9435683af1c2a) (ReplayFast.packedGroup 6 0x2ac2f987210266162c51785990092187c31188a311521f943fd928b027a04e410c800d0426032c0ff8df28b3f1834723414b8012052c6c9459d80a24fca259c169092a16aa227cb151986114465d430b822e484a182c6031645088e1c8836515e9078626c96cc81571aac05585ae825317e40a781c48157390c0048d930156154c2fe8e408157390c05581291c82088c0048d930e421c9438e92292d5e353c15881e11ae10ac60288c0e844715a42b781571c790786721861f0c420784b4d8cef08de13f471e41e19c8613bc0cc881d116e17b20abc61f0c4261c2094c0090aa6364a055c7210e4a1c7491481291c7e390c0048d93008204642a98e4102ba009405588a30fca1fec0ab80532bda484c6b8808d2c41055e72180130012364c08c87211b5a162c0ab9576825338fc72180091b2617ec094415794862efc4298c0f089e353a0a5c15d0253154c72040ab9c7e390c0048d93090216646388025022e36b2012ce430012364c02086a50d56187c310856918e215bc6d68e3d00a65c8c23799392425004e0048d93008206540cc8dad1ae2014caf640098012052c70c81250452089470283571bb500260128e3f029638640ab80091b5a043c0558d4f03c204a43fa8013103e1f820f0c14b1c321874311832f066a0ccc6ed8e2b052a07e2055c0091b5a043c02580251c7e052c70c8157024a00e469c861d0c4603dc0098129065e0cd41998ddb06ae0d74ac681f91c0a37cc72292f504ce345c1b186f9232e32741828ca509660ac415487128027043c0258e3f029638640ab80390c3e18843f787f50ff64a2c23892f508ea38f4235856902760d8c5fc8df28013009471f814b1c32055c09280390e4a187c38e805301560c2c42b87f501f600246b880490f9a206c1118ddb06b20cd413e81291b8a043400981dd03c2214c6a782711c0a2bac2cf83812b1e1672429c6230c4200fcb6d4223804a38fc07d80390156052c70c8157001235c402487cd25960c2c3fa8053024a1a94356861d0c46188402183571c0a088c1978129021a003408880331b8a026c6a780af04ce649c8e18e451be60b9437c82af15a9088e0a5812506ae38140248e1902ae00e430e862306ba56340fc8df31c8a099cac34009804a38fc07d830b0fea02ac029814b1c32055c01c861d0c46214c70280091bb6010caf68dc5022204a4197833306ba56340fc8e2b1be639141338295104a353c965822280130c2c3fa88531c0a009471f80fb0156014c0a58e1902ae00e419a827d0252371400480132bda1f3401f881b1a9e09c40ee485380a6052c70c8157024a0d5c6ed833504fa04a46e2810d19a257b2185c0251c7e207c18587e181fa03c46108e051ae237cc189c231059648b2185c039004a38fc055814b1c32055c945804d1be6052c70c861d06160d746ed833512810c2e09287250c3e1c748c68358815711c4240847510a63902012c14b024a1c9438e802506b20d5c5d1402582963864ad180ab1b8a04440a58e1902ae009409487f5103e04941ab8ddb062635c4049830a8627187c311841d1c6a23b4166830d1be6099ca2c430b81563714088814b1c32055c01281290fde1f94076864b03160a9caae80cd0be613bca644223812203d40574025815637140a58e190446055c09280390e421c9430e861f0c46188438e83350666376c715804306ae07dcac6802503f20d7414a8e05011239141338df31a9e03d402695d50fba1f44b188c5d1c7a559c99140ab829638640ab8125015603e407980ed1c0a353c6b88357007e604c02895ed2b9e390c6d68c71032a5262055c14b1c32055c01c861f0c46108c20e84271c5638d470297e9302623b46ed8d4f1be60cd40e480ab054e0c3413387e13225088e30e861f043208b472284970d01052e63c92cb0616052c70280f919da055460f881b0fe2107c2128e351c560e84189968d233a099c68b8ddb07ae0cbc111801302510c4e60f814b1c0a1094715841f1c6a0e8407c815518f21fc496586ad0d3e353c18980af295200341978c0b053e0f4a679c22b2c6133b608381031a9e35c41898c7d811e02ba0a5cc1f18f21fc430e86230296353c01f809b28ae604c6ed8e2b066e0554094810d021e484c0298dac82970c2c63c92cb01e6052c6b8808f18fa02ba0a5c14b183e31e43f8805101420554094810d021e484c6d68cd180f206a40a0414b81e60cbc63c92cb19a202bc006814b25213366166961c829731e43f8814b024d33461858c7d84ce08f4ba94c1f9b8a044463c87f102aa59ba185cc791036049401c87250c461884aac8df3009a30841858e05043a055420f8e35183e0a9c1578d7100a2334466c803f01fe02640198c7d01bd336666895591be60c2c702821d009a336401c8d4f062633b2668c30b1c0a55646f98039009a31e440d8c21043a055420f8e35183e0abc6b88051054e1fc431186212c3a028403b8033021a5bc260fce3f19a233643e887e90d561a7c182842504ce0c4c7238e2b1a9e58546b8864b1b8a5cc41d084e30f0e0f625c6c4bd01690c4e30e862304ce09c4a438dda86170c4c6b8830b1a9e023c63c881b2ab237cc610804d19b238fc965803902aa2e346ed967904361f4440987e919e6065c60f8e3499e7033429181c4983f061c60f818b1b5a4dac6e2430b862635c411e8c791036)) (q (ReplayFast.packedGroup 6 0x38b46bb8db1066e0644a4c89f908a227c2691c00900ce153c30184751bca36d46fe821b17f123b600480670a9e23b46918da78c0635562ff8e6a9a5711d49454d238012019c476881d18bb153c72c8a698bf23972503c479251523b6004881d11da03ec53648ed8012019c2cf81550c461874a2b85572b9e04ac3f887f3103a124430f8a0711da29b496c8a6894db38742118e2c94d329a400480670aae33f42a788b70962120c4128d2b20ba56d2534d5d91c49167e00480670aae041424880451b1e167c02992b92be9167e00480670aae363c6c195f5029e00240338557103a365c2a78d9b0c06041445b84b109220114ba892b91ac2015c0c88d9508ea348a033c009114a187431080670926172c223406794d2167c0338e67044255646fd40678b3e29a46aa859f14da088462e8a6900122294ac18da71bf218140334da7aab229a26b5c6ad0c3a1a7c3118dd532a64582033cd6b00ce018c10c861d0c4636246f58d451ba6369c8b081f5065e099ca54959f102236fc0e28191032635a46cc8df09ad7019c03182190c3a188caac8d891a8a374c8b081f5065e099c6f594a910220714471d5591ba65fa46f784191be2061c10c86ad0e4a187c31188ed11c64dac6e9834b075e36fc206818b059a35a2536cc5d0b3e019c031821914d2002445295830d5a187434f86232b6e367c536916103ea0cbc1a582671c6235ac6ae82a1295220440e284191c7651a46dc9955032235fc6ccc10119b135ae534859f1aab29b430e862328ae55646f54c5d8b3e29a4add8a6daab2374a2cfc009114a156c5368d992bc229a462e8a7b00122294ac18e5701f651d463c8dcb1ad6167c6aa4d6b94da0024452958328ea57846cc8e5701f629a462e8a7b00721f343f88e671c9658c44098e05207a5bc40e28db3021a061c9b44c5d9c0a0024452958314da395c07d8a6906de51d430e861f0c42475424384ef088e156c2e884b109ba578429a8c5d113225843e84d4f8f9a4b2cb2e4a6da67e29b2676d6f50161317601c803b006e371469e4a7baab235aa536c15d00122294ac1861d0c3e188472f95b701f629b48ea8487234613bc2238569096236b2536c15d00122294ac195b714da357472f80fb28ea394402780370fa2204c0e281870f9a1fc4534855b00be367c2b48ced2de2058c086814294db39440278009114a560c72f80fb2b6e0574a3a855b1b3e00e45364a6980122294ac194750c3a18846a78dd718ba29a47338e5f1aba56dc07d855b09ba367c2238039090e39440278a6d80be1f3467687f102963b146e84a69801222946eb8c5d1a9e560ca3a861d0c42156c5348e1f1c3a35246c6860501f6137401c8447090e386c027805f0f9a15cc3f88da91d8a052c6e04a6980122294ac1855b14d2375c62e8d4f28ea29b445280090ab6560c53d8e571b32355407d859f1bc61f34af58ded8fe23b1253dc8a50012156cac1876114f61814ad68d5309ba167cb2395eb1a6631e60888ffc94f72294004855b2b06378c5a980fb1a661744b238d5294d3187430f80391b321d845344a6d801222946eb8c5d0c3a187c0248c790ec229b44e68a7a98f3355463c8d789bc7229400487cd00da1fc445696b91b323554762859f1b95375e356861d0d3e187c31182191bc608ac1168227044238046eb8ded03ea5fa4ad84de38432187c3118e25043e084c6ff4c5d9c0a03cc01b8d4f00122294ac194750c3e188c62e8e671c4a156c70b8d9f083a55bc1be8e3b025623b43fa97e51bfd317600488a52b06317470f8e0501e600dc6a794751c2a386c027805f0ade388a62ece051a9e0024452958328ea378c62e855b1b313176079803700121874310876116a631742ad92c3009e36526f1ce0501e600dc6a78009114a560ca3a8e151bc61d8470bc9792585378e6f18e4a9c2b18743108487088e174468a4e0580122294ac18e649bc708b407980370c3a188c02796310f9a1f743f896f102565ac4006832f1bc659fc0574a778222599a534ca77139a29a26fac4271a9137ce30e869f0c3e5e14ab44ddb84824a3a6e2cd432b763522682c18b1a090c2e029830a9b5b120429a92c10b31364e0c5961e9b0303e40798d469ae315cc02f4d6b809e01346fa4d4f82ba056c70f4d39843248b46e94d3381f657a2695c61f0c461f346e98a0711da574a691cd611b2a365c682c4f7102d33f601c803b1b0d33be35286ab0a2a56ca676ce672bee3942668cdb908f236ba654cafb000a2c3a64ec11325c531e626e964698e314348ea4c5d890e650a462c6b51189308656e800515bd307e4a8897b000a252a0edc3f703b5303e0a6949898171a94355851a97f30534c5c4bbf8aee525a5d1c4772d7528be1df877c916f1874310871d2e9a111a429c0c710a522a673a98c51cc5214e35286ab0c3e146c8ea481d8c3a1884247994a8fc30fec0ed45f79e5a17dc2b785711b5d17de72585771b65167e30e8621013613749e985f68297014c08e885281571aac8f140098d5600242d74025a93602ba009c48b329100260048d930c3a187c2a98e410026121465440138156004c2cf8e3e802700246c98d811b8a154c72082b11ae204640a580ab0be61484721802500261f846d6805313ee353c2cc92d110391f860048d93056235c472184fb00261a9429086ab0a36390408c802501da) (q (ReplayFast.packedGroup 6 0x19f42e180072add170e00480670aae153c2cf881d000e360410d8155116e12c4248872102d64df46ae85c30d7e11246e887ed102207140c38e750c1e4dac2c685aa8fdb4b2c3f88cec8d0708640048067092208a4c948e248b3f1a7cac785190012019c2a78557116e1aac274859f0fda4cfc2e1804f08ea1a0a3f6c0070c3e188c10c82131bd51a0e10d815518f22fe46e8814b1b71170e10d800900ce153c2488e6d1ca265243fc459fab1e4cfc72f4519800e03ec07c8e06843700240338557000e362c2138d8d0d064cfc6cf40078012019c2a78557116e124402286ab0d3e086c274810932b2001c6cf859f1b2a146411682211b1a593c6c4459f843600240338557000e34f434f854f116e1aac27484b10c3e4754638859f09de35840c8949c8a33001c00480670aae14646c6815b043634f4079803709221a7c2a788b70d5613a4cac8d9f021212c4b1887dd083a59e4b2e8d911ac233646c24519843600240338557000e34f4079803709221a7c2a788b70d5613a4cac8d9f021212c4022975125723584029804700ae59e46c18d950fba053ca6640078012019c248855704366564392871d000e03cc0768d5d1a765d441ab83591a92350c19a9574800f0554004806709221a7c2a78557116e1aac10d84e932b2042402280070fba1fcc09594b1065e522428c957d1b72014c95c4519800e1f743f981550256146419794890d3e0024033854f0aae22dc355821b09d20424248854b0c1e16a49488e268a33002403385190a9e155c45b821b1be5167e28c800900ce124434f854f0aae22dc355821b09d2656430f91d5329214e468a8db8800f146400480670a9e155c45b821b0c3e214c3f680071aa237cc8ea400790a61fb42e181550b3e002403384910d3e153c2ab88b70d56086c27499590962011435f967901620234003800d1ffa238ca8f88ed00a66524909811d1b8d23b630f8cd118e2358a471c0091afa187c6388e4e90a7167c00480670922153c2ab88b70436656425880451aba1afcb3c8dd11afe0144af687f99ce2547c6dc47ed809e055401c869f0012019c2a78557116e1aac10d84e9021212c4248804508f2170c5fc87cd1ffa1fc4006812b01620cbc69f948900a6350c95c96b11a91170e34f800900ce153c2ab88b70d56086c27481090922011411682270442170c6a4964f1a89170e00480670922153c2ab88b732b212c4b3c95f304ce5f246e983131acd167e00480670922153c2ab88b7043665642588d9b1aae39b43fc815501e6393402784790b3e59e405895f31af6003413383131ffa5f246e9459f8012019c2a784910aae086ccac8e6d0ff2393423c8d5701e6366c0aa80390a321f7496587f32c62204441294b1045a07146da88e31c41146610d800900ce153c2ab88b7096214642cf8d5701e61fe472687ed0b8637323fcc00900ce153c10d8d570d3e155c45b86ab09d212c4248861f23aa31c4ca484ef1af639ac6da81a329391fb600480670a9e086c2cf8d5701e612442ab88b732b239b428c8155007212c423c87ed1af659e43ee92cb2c6220941168dfd2ab238823f6c00900ce153c248821b32b2167c7368d570a32011402883132bda37f49408db48b3f002403384910d3e153c2ab88b70d56086c2749959008a187c2fc859f00a231c4189975106ae374c3f695ed1ce2393c23c8c168fdb002403384910d3e153c2ab88b70d56086c27499590b3e0c4cba883571ba6187c63885f90a3205547388dcf1ab6393c079847914ed1afe07985c39d8a50e4b2e459f8bf214642f9869f0012019c2a78557116e1aac10d84e9021212c424886a51afa356cb3c854b0fba147c3f99949296236da28cc00900ce153c2ab8d9b0bf2367210dc21b0012019c2a78da70012207410d8c5d00cd086e2cf981300122074033854f0aae22dc258821b01f639646cb8dc91d8a1fe443385bc8437167cc098009103a019c2a78557116e12c428c8d971b0a086c6b0818b0b861fb43f2889d101e0714034853510a613dc6ca45c38316002403385570c3e364ca3b996b1b29086e311861d28ae002403385570a32361c40e8d970b3e604c67e854f116e12c424880450e4a014404c83132ea2484c6c48d8d0246013410d815b3292365423a97968a33167cc0981050012207403384910aae011435286ab0e4a146402880992426043409195fd3292061c28a80e08a33167cc0981050c461874a2b8009103a019c24880450b864ae435f88ed1396368c311861d28ae00240338557020a011424892b90b3e604c6de881d1b921c9438e83590d4a1aac30f81653292022c28c823f046236fc6e38dd109ee31924e5c111031657f2476c1550012019c2488d6d1aca35dc6b38d63044a65246b9804f08ea31e235fc1330d7d170e0aa805300ae36a42e186bf821e57f435f89ca8b870024033854f0aae22dc2588daf1ac6368c23a8d048b3f0414311861d28ae002440e80670922155c02286a50d561c9438e835b0b3e23b4ba892b91a66014c02a80570a3227e46d485c31b5e358c6d28dab09ee0cdc4f845c38012019c2a78557116e12c408794b12bfa1fd43fc8191103e219c6bd8d671ad235bcaf183c50b8536a66998d771b62348e0c8964a93f31aac35280570a32015402380531a66055400480670aae1c74392835b0a9e187c7248d231bbe) (ReplayFast.packedGroup 6 0x188c310859c802f001c21a95c28013019400380f301da002403095c51a7614641898d5d1a8a1f7c6a8842b0c86005c69f80591a82044c0c480d908ae1474abb40d98fbe35442bb8d5a80b3001c3ef8d5108560ac469e8d5b032a15dcb3288f4802f03cc03080092b8a14646ae80ed1a760c4c6a287df1aa2190c02c80512bda005a02cc0070c3a187c02180d914bd005e03080f3001203b469d83131a8a571428c8d5d0fbe35443218051000e1c8435687250c3a187c6a080170082058402c8d4b075e2c541c88d4d035e590c2c38d5b2576063c11b8bcd01b318a46a14059802e0104185806101e600240768d3b06263514ae285191aba1f7c6a88643000e187430f97e91a8618a402c81af037a2f3202ccd410e421a9435687250c3a187c6a683b1031a2c545e680d90f621f84619401781e601846a0800901da34ec1898d452b8a14646ae87df1aa2190c07480070e421a9435687250c3a187c06d97e91a8618a400b859f1a9a0ec458a87b103b6326a00bc06101e600240768d3b062635146a181c9000e571469e81110fbe35442158059007a009c04681571a9a063400b4157800e14646ae8d430c5234f4392861d0e3a06bc9b48d5b1a920d640c78335170d036e6a083131a8a14646ae86ad0e4a1c746a583af02ae009c06d8d4d035e4da46ad835706aa573c0c78a8c81b7187c1c8818d162a2a4432180db0b8635420abc3131a8a14646ae80510c3e167c6a68391031a253c58a8a912426190c09f81571aa1018600480fb01d21a0c6998c1300a202641898e2d1bf2018411181df0b3e106471b42238c461874a2b8ddf13ee365caf182672d6d077e07d86831b62002400386230c3a515c6ef81df0c52397c69983131bf2014401f80992426304c71680e90d5a1c946e483af02461d841118e368ec308fc01f87210c3e18841668cef2cbe46940b4858a80c303ec34180070c46002430e94571bbe077c3148e5f1a660c4c6fc81c900a200fc04c9213021a304c030806301d2187c40c881f0fea1d846d8905b06c6242470e47619c5a00fc40e41df81f6188c004861d28ae1a0c6ef8d33062637e40e48051007e0264909810d182638b403087611c6e077c40c881f0fea1fe46d8881d8616335c6cb47f980c2018c074836520b5077e0e4806303be099caa6476180121d8411e80fb0c461874a2b86831bbe34cc1898df90392014401f809924260434030806301d21c94166859f28a2587406f8cef1b62048c1338187238e077c72e848b1032395c3fd857102711d8634180fb001234cc6098a6c8d07002462180ed0d0620743fc8d73000e002428c8d7f0c461874a2b8d670c5235a43218761047a188c30e94570e4a1c7446694728ec335e46bf861d0c3e35b43b08d1e903b03b434187f91ae6001c00485191afe188c30e94571ace18a401f80e90c3e125440e8d63188635a43218a61257235b41b18c9a903b125440e800701da1a0c3fc8d730856002428c8d7f0c461874a2b8d670c5200fc074805302ca4ae40458d6d046235a4321882110fa5e2425885469043072403280631056208445782072c0a0dcc33c481d8d061fe435286ab0a3d019e030806500cd1fe639081570912170c8b587f90b161824a7847f981da002434180070a3235fc311861d28ae359c31481570912170c8b584d91afa15a4030806500c610d438e99491af217f42b2859902c2045c09888ab2d9a0cbc410826703c51f7e28685c28d071a0cb5788a48d07026435595cd0b69170e30f86212d31167e0d782cd01bd146624b995880cf019c09c421b8856114a0a5c829026d019e400888508a5002607c80fb16fa360470380990012573470440099b022df402885b9000e10d4355871d2afe159a003c009000e019c6c0881d0a31019e2cf85f30436055401c80070012019c2a7849102961ff43fc958f1cda170cab5816b2ab216ac6fe8569104a23d423c8db5329239322e1c7f90012019c2a78557116e12c410d85c31aae1afc6e680450d0636d402995ed1cd606646bd46838012019c2a787f92b1e39b434185c31aae086c81e819508f21f7a341c00900ce153c00387f91c121a7c2ab88b70d56170c27488e30d064df473647f98b86167c00385f90fbe1fe442988e3843208ac11682271ad638023efc00900ce155c2a785c302961ff434f88b70d5613a410d84b10c3e238c476810f296206443fa95770fbe15a4b3c91a31aa123b600480670922393cca48db68ff3167c2fc814b0436055401c804f0f9a11e43fc48538b3e17e43fcd58f1ce1170e004881d0b3e019c2a785c3001220742cf860314d1170e6aa8e5882970024033821b0fe23b142cf854f0aae22dc25887ed2962170c40e87f9029636c43018db48ff3167c00480670a9e37243018dcc8b87167c00480670a9e355c2fc8d5a8b3f086c0aa8039000e0024033854f0aae22dc258859f103a36042e188ed0ff2204440987ed1a8e33cc6a847f98012019c2ab854f0b3e20740038d810436055445b84b1038a061c42987f10fda049ca5887f9021a4da469f48538436055400480670b3e20740038d8111da170c32e80390c3a187c42995591bd629ec3e684791ca6183c5a986710cce344a476c5c30b3e0024033854f0aae22dc30f91d50a723452429c59f00ce001c8d4860f1a2a170a3fcc0071bea351a2e1c61d0c3e)))) (q (q (ReplayFast.packedGroup 6 0xbe45a98a6b1452028c39e863f0f6a1acc3658b6b0a9a09b44e342f9907e2074289879700ee00fc01a8043008a01f43a28853124e294c51080a30e7a18fc3da8a5b0ec21a843658a570a9a1cac2dc89bb0db2482c9f882ed05f20bfc488890b23ca22d48a785250a561d8c3b298551466057c02f85e924ca266a429c5130e8a20fc40e879700ee00fc021804500fa259c051873d0c7e1ed43b086b30d9615342dc8853145626cc512872b27e21b64905891112160bb445a914f23ca1d8c2fd985490a71dbc01f8043008a214c4558a7f04db1b642968ec32072443473086fb096a09b4b9748ab8e8a0104022872b27c2244445a99470ec5214e4e489c327c21b642969542907f197402280432d96259a414c3eb06f210a2410c5df17b1207e32e866b0cc2292ca0a8b62903b01f403b803f008a172c3f0c4e522d6152a3b0c041008a159a289c51313091d5e30c92d28a271d5c28987e10ec260144d48041008a20742b085b90fc21d5c2898761300a266c2b287290e821cf439c898b133a26b435e8775122222d440f9157132d207ec02807900364d8a40ec5130fc21d84c02875700f2006c03e858f0b565bb44c78141131a62cc61f858d0e9626b44d08449014626744d2872d0dae54ba3b0c0790082011403e871b0ec11f8647085138eae010402287e1103a26a4289898f0b8a15842c792eb135a62cc4c6481d80820114a6d95d10e3618c430585648ff30f64b8747e190321fe43ab8041008a20742b087e10aca16e42e589a91326266c394873d13224cb44ce86c1122622e4c5089a4903b01e403e858f0b565ffcaa889a9080e2634c59898e9033010402287390b9a159a3fcc75700f201f44d697ff0b561f8602080452d0257423efc6b30d7a1adcbfa8a648f571adc3bd47618eb616ac2b247578fbe1d843a087570a26010402285650de65cec39187ab0c161ea23d5c07d00f216ac3df87aa8fbf17343ab4761928e144c3ab89770b721d844f687df0b9a28123efc31b07d20ee4395940927161e86425990c8ec3061c289875712ee1c5400d8079028201ec1c685b90e5e17340c3803f003600640c283d7037e253c4bf83b527d23f44754959f201d1c5638a8a0106e228423abc1870a26006c00c81850b611c561bc837d13d51a0e02080450ca31d042b3464f87726232289c513280218c602080450b871c6c2b3451380f20104022807d2506500438d875b0aca182c2d544878a5a426222ec0dd2d6654e21fbc75b0b150e2635e86c313790b7604780eb004a623a16cd36d0ed50b4653985e514690b0e2f485eb1462171406bc041008a16842b040a38e6e628a02dc05500a21abc35382ea80170134024883f1f763b9c00580d700b63a3416882c30d92470c1c48fb120020b647e58271138a26fc05186291fea134c7f742d982026052161c0491dce20fc1618ff505ab040c3b042c385864004051897085870b0c168805b1d1a035c00580491dce01347dd82350c6218cc7f78fb1097626d4138944f1f950b0e168805b1d1a01347dd883f23860e247d890010146299c51386290586622c7f742d180b63a34005804d1f7620fc36886cb07124004168848905863fd40518a2685a3002c36586d100923b9c41f988b1fde0b447fa81030d050b4641f804d1f76002c365838920021b4402d8e8d014612ec513405b81ae002c0248ee7009a3eec41f95b30a1a3fd416886d1052e1b2c7d883892002028c02d8a6685a30124b0a8ee6858712242438ff509763fba06bc0491dce01347dd82d91fd20b2c20f8fca80b718a47f78047890e622a005c0491dce01347dd883f1b6e002c04181031fea011c16a82d905ba034c06b8fe90d6250fc8bc90010992028c5818a830802269a023c0491dce002c0818ff501fe3a340808fcb010201347dd883f041e08540e581d10c9a3ec414f900104e2028c4e2400b80923b9c0268fbb107e36dc005804705a2074402d820e81471c5437c8fca80b720fc0268fbb00b6193480080491dce002c02384650ca236dc16882450a26417c2868ff5046208cc7e58fd70df2278c5268a0f0eae028c54192492c1e285c1ee84232589028e024804d07fe1b9c16191db0f41016e41f804d1f76002c0248ee7008e36dcc5282d0808f038c0158029014602948e297c708d1002e0248ee7009a3eec41f8db705aa0b2c16c82dd2d7e0b447e58fe90d620384a1f9001001620fc218849b008e24a451c805b08ba452c10684c9141e00cc54183f7142e14160bb832b2e651176024804d009e1174bff8a7515061b84282405b925210c48bc8467041a1324baf8a0f15060fdc0d98177142d002e0248ee7009a3eec41f800b00b636dc37c8ff52006122428685470a9612c42f9860f1ff6170c16a82dd0d6246fc263856910f63fba2e1c50d0b86038c32784a501461ac238ac04d1f76012477382cb04621c523b0c4890d0714342a345c382061224286960708d1167e9b3949f04f916768ec9407041d14668cd93a308d90e46078967486af1564393431385064eaa185d3351615088e38d81df8b8a076eba787a882af19ac36c86bd0e8a49fc490965b29024bb4a8a40db8cd61052032c06516310366b9a8af480cb019439e8b1280cb2c5c3a08adf0cd61ad439c8b1b0786582448888b52a6e2bd2030c061221213dc881406189fa13ec8804059807e) (q (ReplayFast.packedGroup 6 0x1c544f2837d2f7210a44ee83dd2f291c5645794c5122622e435b807b00f20e3400d8077062213bc40c8041007e0114b4597f709061c54b72906f1eaa419474b83ed0f7e12ec0aa85f3102d22be40c801b0086011450289cf13fa1adc36e82f713d60f9c500892f0e2a1d2cb9092552a6627d44d8865d2f8122ae1eb978e903f0f74958481d8146006c4f4865d0cc25e644ee47e1a0fe3a9c13a902c8fbf0f7c8c147b5803634dc17b89ae8ec3083cbcc47358f1a1b3c1e943898e6a500a13dc01b049a09244d7406180c23c7478f84f51e35035e1db9866814725bc3b0827b0be2035c051896684f71d8413d9245142109ee06b80a314d6006c03b807b06221d840218921106a09ec50c921d138e4c4c50083cd2e1d09ee5b5876105ee035c0518a6b003601dc03d83110086011435a892111725d9cc83891d10ba20d430c824d2c1a5bcc50087b52e1e271c1d98785071209ea25bc74122e10e2624d803f008a1e1c2758953096e12d41c440d781ae25fa3dac01b00ee01ec1e883112f1d1d8600d80d71032279a161c043008a5eda155c6d10d6e00fc021804505365e4c17684eb09ce16e4290969f30d9055e00d8077007e010c03d86d104ae0c4414f40db87f6246206bc01b01ae036c485914f02ae27549228a0882af172c0ab40db81ae055c2dc80db30da4ec439580431452459c53540d782ae16e406b80db0d6e1dcc3cb8077007e010c022807d09621534161852d0f6a40e476182ab12264f84997826d0ef624bc5358275277e271a155c07700fa035c06d84b10a9a00fc161852d0ee61e5c3da8ec3008a443425a80432072398436c81570b721d8435b876f003622e446386fb0e02197431496cb14d6276c155859a8ec314b435b801b00860114490891d11721f1437d870104da1dec32e82ed07665b2cbc789db05e226f2161c0d716a6035c00d89d902ae16e406d872b30da242c8a792451415055e06b80db0ee61e5c03c807700f601f40ab84b10a9a1ed43b0873d0d0e22bc1ff82c316a50ffe2dd852d225d055e06b81571442010402285610b1e036c3b08a290e7a1d14511989922d62872161c66b14a9055e03b807d01ae011401f87e081af036c03c807700f601f416188cd0e521d0439e986d0b72035c470893f12aa256c4b389770bca055a161c90b229e010402288cd0e7a1714470856101ae163c1618a4f241a28f2161c90b229e244445a80db0f2e01e403b807b00fa1d14c2a92050585036e3ef89fd0e660ffc06d8a57265e242c8a7801b103e278206dc01b13c2207452580db01ae1cf42dc8a652762242c8a7881fa48a283240ec01b13c20ffc3b7874f119a238439e8a3714ca207424e920d1386617c49047df8e8223345b5872b0e8a1d0400d89e10dce0ffc021804514ae4cbc455890b0cba453cb658799104229942ed881f146d0ffe3ef88ed008628944fe89c322ce1b4453286bd07fe30ac4a343ff803627841ff8a0c928f1ccc00d89e10dce503c9cd8a150766095caed4919849a64ca3efc8ed003601dc03d8a2513860c44021916714ca1cc43a087df0036278401f829b232a0ecc9838a1491db006c0208043128e1d044f08a2522ce29943988919142a45c419183b330620bbc1f788ec90b70efc42d49478036010c4f08a2513fa091c8b383c322ca0bbca728a64925f1cac3998a00925308043c44757862e1d5a493d27f121320f4c364679b1d219e2476c36f25fd1e761f582fd22a25cd2318c7510772607a289d1510f3d0f1e36c86fc871300fc021804520523a7484582750f0e41ca17cc6d924290b460258bf885870b44522426d8e624cba00dc01b006b20644bf401b8586144c31882f90e821ca401a801b0d8a099c3a2826d00820114a2687771222242c45a914f11c217142b080d70b1e45544f9920d13dd0b0e289863105f21d04394871f003620643a2803504da238403b98210d8a099c289807900f601f41e383db0eee4d3c48583dd229e1e74161892e85f3233413640db808201142d08564803709b447688190c6200d413685130f2e006c00c801d003e01ec03e83890f6e1a1c17c88e1146a28ec06d8a3e85f31d14258807700fa13bc2a388af0b8a035c17c881d148a19ac52542f985f229ba40ed20d124222e42f288cd0e521b943608bc507665e3c176926b12dd0e263a289c907121cac47085c5119a26dc06b87410dca26e44d885e507862f12318c26d0b8a0104022863114d61cf42b346318c4a09b406b8a4f0c6200d4289801f00f601f45b5868711c228f4233849d0a4a53ec9cc8a78806b00d499a8a28806b09b4289881d006a288c476c73d119b17143b040358f2e01e403b8041007e00d400f8043008a01ec03e91670ba2158427280d70c1e14e43438a65148a119c1688ecb228a3e4c88a912102aa03cc33b937a903b09b499a85130e8a20742c785a1119a23e49028a24919b287c289914f241a238450e481d808201142e2856084db20741368952916f0dcc18b833a85f319ac53f426d84da0be445b866b12dd22de1368625103a144c3cb807700f601f4343854d0f7a22be01f80451d9a445c25d913490a70c8cb9d483fa9d6237217fc7390ac90be62898797103a09b45a988191452189403b8043008a01ec03e8b6b0d0e15343da852d255e44d2136c83f103a144c3cb876f00ee00fc021804500fa) (ReplayFast.packedGroup 6 0x4a607981289377013c5d14305897a0c124dcc3bd30c926de3b68bc28e271db438949b58d6a5e824d9c72d321526c63a58bc6872301241c849af8d7a5bea4d6c6c3145d1956353865493531cacc72496f8e5a25ba4d3c14d223d269608895e488d3040c234421b88e6086a030c32300c100763a0801c93430f14955401b8916006a325c0ed0c952676075988e93371d049e343558e820d521adc74106b5002e025800a87f30fe4be549978e824dc218fc319063d264e353986a9323096ca9248378e5a20da4c7c76d2fa126363b797468e231cbc388498b8d7654c23eac72f0fa9261639694f292ff109cbe249778e8a5c124b7c7452e0d259e396971892b70facb8e4955807a4dea4a9c7412a51253e35c97b0928f03ec695445383460534087857708a6568249cc93921fe065c79949398336066478c492f883a42ba48cc74f2dad23be3ae97ce91a30f343e948af82ba056c3b348ab823a54f49b7459f8392167a44bc3d907b60e8c1acc74106b12216049818f2d09214e0ae8601038920ce44b88ee903b0064b2a48198aee595a3fcc0371a9d1fae0c481388f6b03b44e5477d87860f1455444538fd62214066801108a510ee21584730875059e0b3937e8ec306640e24715806e03ac3e14683acd657342b044698a1a03821c6d6cd017e0a4c04e42c386464d92159c08301021a12156c7490db6114433182ab8c8a234427f42a981e6597213dc47b09064412108c7490b2248120abc6db11722254292939c814722d4426874b06e654dc1b3865d2f1901f65ba85bb16ad01ee35d824705e209e203cc31706e60e22030c74107960d52022c42725b9010e0d5936a80831d04193835a807f054c09c40358a5a149465b401d879a45c200dc581294e00bc2354019803601e400e89db0032279200ec0790036279401a8731003601e44e8807b003a083c02089d3103a614c47d96e0803300d403e8041003601e44e983b90032010c0228b91277e1acc01f827b00c2582203ec041003601e44e983df13a101e603c8041129d01e601a801907720f8403c872b2e760c54b0c8863122e1de42dc868280f301e40228019277e29ac01a96fd142101e6020801910321fe203bc9172c11018600c890b122e45dc438839508520c541b798308083214c00c403f803634dc3da89c28033206400d801d00f6028c00c80410cba00fc53f8a2b058629bc32f876114f900fe020865d0032010c022803f00c25b2c5114061803200fc51280410cd628a201fc0410cba0b0c03c803f138626f433589c6807f010432e82c3003600fc4f089db0cd6279201fc0410cba0b0c45780610dba1ccc38a803f008a5a74b3e8521146a139429385d114a5018603c80410cba0b0c00d807700f60c4445788190086299469b83db2d0d010600c88af008601040308a2500f2270c419916714c901860208019115e20640218061145601e44e4883322ce29ba03cc01b00ee01ec188881902ae22aa030d8df2989010600d80190e2a22bc40c89e713c2275c4ea87330db624e44d7815707ae0aaa00fc733077a61da00cc715003600644eb8a370dba206451f86c1115e010c02294c505ee244c45c86fd0cba28f4b8f96cb1469006600d82a913c2149403b807d0e2a12c42a388af00f20104021804500f6006481a8f7f066a0e0c85d40198146006400d82a913c2149436d881913ce1b0403b807d0e2a12c42a388af003a01ec00f891311721bec32e8760803f1b0439987770eea12fc48c401980360aa44f085250db620644f386c1115e1ccc03b807d0e2a12c42a3801901c6010401f801d003e010c022807b042211a44ee806105660ab427e8ebf1f1240dc82b84bf07190ab600d82a913c2149436d881913ce1b04457873300ee01f438a84b10a8e0064071804100863bdc76a82ad1dfa0e3619b877d0c86550a159c8190036279c01f8ebb097e346c4f242a992de01dc03e87150962151c05180190036038c40c801d008601ec29282a9071a37746f08ef7019226b415990332c16409418882af20550ace35c82b3056e49ac91588e4871b0e3400d8077008201ec18882f71eb90e36457801b00ee01ec19a838d06220bdc833438d80f201ec1c642a98a4a1ae403b807d0e2a12c42a388af0082010c022876d0e660aa43bb8775123212fc81a83371efd2466020803f00863a1419b8e92855b00fc0228f1d097e39da154c5250d721ba424e807700fa1c5425885470146006400d80e3003a01ec489890b112a22e438086fb0cba0ab42808d75089248acc0082a904223bf2156c5250d72006c00e807b055a0abc915820f1bed233635784e68147028c4c247158e2a028c5408819150e006c4f488af298a244c45c968b0d6e5fdc46688e114b9233632e80a31502206400d89e905ee01dc03d8311008601142f9852d0f7628b4c8382c314e11c5600d8715119a279238ac71505ee25ba476c40923d52336457872f12de1c5440c801b003a01ec17b837d13ce531448888b52f72277410789d1316e5e6238ac8af1032006c03c807700f60c4438a89e714fe23341c18a1306e20f9c83184092dce286a466c8190e2a006c03b807b062222bc03c801901be26b41c68a8506fa41ac0cc8f008e2b22bc00d807700f60c4440c8079071a1c545b5837d20de23843df4715915e0f0c399801b298a244448b88b510e2))) (q (ReplayFast.packedGroup 6 0x13de78584f7212534ae67f84fb09ea3c8a4e3c225045240b23f0c7e11d2a271a68cc00516dd230668388c112e60c9419385c913e123061008723118132de36a8b0891832c0c55d8b5116d600145b7951d037e0bbc54f95d115a91f2e12483b725f21f2c4c54791868a1c7c46085cd0f2123064608783254d326e58486d516e508061918201162d23061a2952684030c8c1008b1b0b9a0c8c4608b0b15ea2c646828b110e96080458d8cd90e463bfc5568c9b0a5a1ae448088f91172453cc6497f7240606fc5868ac7300e2c7264dc32315ea2c641bc874b04022c6c38f896716261f4c1a383450ac647f42c798b491830c8c57a8b1906f2080458d8cd90e3e1b342e78eff0f2a2ab41d982fd085221b445a8967291e2c4a3bac3790f3908061918af504022c743a88cd90eea242c8a79203162d1dd619188c11622171c1918b0b16320c8c3608951064a0c9c3958d190ee927e621f803291bf02ec04548c186460c9466c8af504022c74460891d0f8a247c45a83271a5623ac9d88aad1626157432e8b190e565b82460c751303a2304b778ac70bb62a444fc8b0e84030c9419383230402341458888df161a34ac64d840b158e2c5c35b85272fee239c44587c511d64ec45568b13277e45a421a84c11615326e1918d051a5e2c4246fc323162e0c8c19383251a0a2c4469586f115ea33643918c9b155a23ac489883b037e2a44c028ac72e86237c58a4c9b8de20c8c4a889e919361cc458993bf196e110412c89e699370c8c19383251a0a2c441008d2b12a227a457a8c9b158e102c697c1bf152134ae4a88d198b7227c264dc2f70dba1adc378920b30da1974489855d1076234c45c8b1319365fdc58a8521248e50aa682c32312a20c941938cec99fb0a9c20642018e464944563832315ea25441928327099227c458a85b904022c5c4d48b1899e708044d44ced8b8a27c24fcd7ff163a25442ef8b0d13f2237266cc32319da2bd466c872307ce0fac56395d1163933b666c872319da5744677c3df07c22b122bcc6e10af10996b7482650056119a676c3df07ca2c224c6c5df0dca1b041df824923221dec387898d1225336666c83e307be2a3a66cc32315220fa457a4cd7b0f200ca668c343235d331e1298cb78c3a1b2c3584c9b8dae1d5432f86fb26e6191242dc24910b5321e3a09836990309241df91e698e3014400c4c6581d6114a0e6c1cd03e531762408c9c988705749664c3f888e30c625886be903b040c028816b103930b644487e29857042424b854698530474b944c2781f6065425e8129101e20443fd92cb2c4e589260bc10f2c49246618c83b50e6624625fcc74127752f1e0a7815d0af52f0e77681911f312a1e0148a8697471a7c3c64b87810e04c451d4a618b9a29848ef4b7d8202022a543c02706592a1602a823501152a0e36c86e717d114f636e86db0dae30a229dc53d0a76022a299c53322652a066188525184d29fe2968523166d211e5a88b230a4a2cc21c4c389108e457a53ec27514f718a455b4a79806a50846634035806a32b42938caa94ef403480d86f9204529d66428c83190e23fc6404a738bfe17f48944a719f4606447784a6f85ae4c6c3584a6d8e820c8c1e6916e94d70e848bf4a698e72157a0fac32503e91de639583b90ef1299607380e5005202041074a618d4216d252fc319076a0e5252ec4ad1411296e3ad94012ffe1ce42e697ae94af08ac02f4a558e4e157c21a800694a75a3ca824a4fa2aa4edca1b43ab865605dc1d5462d8e5a22cc45a862d0eca075c1b7835486e70dcc3a58766949b48bc1074a4b8db2092417e83e5076e1e6c514949111ca5e2a522c3c50492522a520c087279128fe11d824106b128f635c852d30fd0fce36291fe803f0fcc00f49099212631a51dcc2d0ac528e61f2920122c650da51bc253308928d611e8239053528ce39e856290f70274b3b45378c02057443d414b81f61d9c3b188af0a6d003e0928562801b087479787e901960034007814a9463044c2b887ea81a313ec0684a2f81d65ef44ce4a2d846e0d52515c4890a1a5a9a514c2490db20bf4c1e9744944f075c4c24a25849a0ee436e82f70d6e5e6c43089132c32288e38696f88e131c24126876d0d6e1b7417b877b1226242c48b883b1172231c8bb88712d2a0af4bfb97672f560fe421480f109e60884bda4a21888204b4019462f807600f435e862e943f00dc01d82fd04ed287608385469437026c0c24a19891e151a50bc037007a127435c8525098528562f48135248617a48c24a138d8e549a508c6cb04ae0f2cba081f122d25dc2317c7310c5d283e1b194488033006495d4a0d80324882505c0192f7d282600c97e690a300644284a05803249ca500c0191a3127f600c98948a7f006429f49f9803245f24fbc01930dd27d600c8d2e93e700648bd49f180325c4a4f7c019306527b600c975e93d70064aa049e9803249024f3c0192d51279600c96a493c7006495c49e180324fb24eec01924e1276e00c944493b3006499149d780324aca4eac0192449274e00c922293a3006490f49cf803246d24e5c019236d00ce00c80328117006404549c982a635c24e3ceb304e240c24e2ca41000d1f56a9b87d511f1270e1749610937f065c96d49bd896264ea187c3e1061d0c7e01d831e928f013c4a347ed81e61fb200fc319003d) (q (ReplayFast.packedGroup 6 0x17fc301913e9bab145c2458b849a8f001c14d8d471c06383453e8dd49c87390c20f83d5083a10648304e4387aa5ddc5e88c7b289a41c2720cd9d083e367472081931b79390640b8e211b7936765f08beb81f22f9c37c90f51ef643cca8f8fe497cf43f47be90fb2a3e3faa5f0cd9d21052f56ad48b5297a30bf417b8bdd17ce2fac5f08747149d2f365ea8bd10cc62f3213dc47504f5347e33686750cca347a19bc337102138fe38e89c49c7b38f48588fe506c6413a71ece3d1fa60d7c7db4e3d86c20d948224e3b86c20d948234bd58cd62f526dbc71f0acd36266c48dab1b6e06440cc8ff49c0f12540838e070a9538de0a7815b1fa50cde3f883369c6b188497d4e2d933e34f45e186f91c5735c47794dff81fe02646bc9492935726ac0c4818f1fe937de07f80992926038c20596d89b8f03fc04c949301c6371cae843918df20e4476b4337a9620cda5dacd7b277a5aaa2cfc59f2d552ebe0cc8eda975b37fc5d5d0a9084a419a5bbc2f716ed267e4cc8525133d2e9e342867d04765ff25c2c6f10a36145c253846a928f03ec0e28813102a1f444a3827a935740640ca8fa09347012c6fb499f975e2eb45d589b3174d26665de8bb717762e14b518bb4932b268c4cc89ab132a26cc4cf4d3f9ea63d547a68d3f1e7536ae07c8daa9c533e640c78fca9c4706240c981952029167e3128db51c46167c07c81c510221fc440d8e291e725b0479b4e299d8a35f47cd83351f2d167e7cc8fbf1e763ea42cf8fb29c47388c07c81c510221fc4a5884271e923dbc40c8f6a9c4738847a38f611eb63d7407d88189c4352c408787ef2bfa1fec07d88f5211e15dc84b4e1f884e107c7b44dc19eaa108c7ab4337866e04aa6dac1551b6929ce5398dc103323f2a70ecd551f8d386e08895fc9c3310d4003829505320a1c31c95010d61385e3d28e15873e1c9a704c7a32971381eb2c85aa825306540944715811e00dc3e887150fba0bc40574e0581d215346e64e019eaa1be47b84da59b6236926ffc423084e41da6fec427084641f26fdc43108cd37e60038e59097e10f601d862908fe10f202dc3070816016c0454a0f866a283a38ac7150fca033a6fbc04f009a3ed2670c4b919c137d602a823101150cde6fa8fab066e3f426fac333066a3eb26f9cee11dbd37c6b2994771d2137be78581911f9d37ae0c48fce94e7370476e49bf937e3c640c88fec8a6729cc2994de58d46096c12993f499bb33746b6cd6d16a5378e0b596d096fb01445be4de181d2372c028808a9bbb39fc2118e809a7f072460142af855e34fc0cb81931db52efe5df913508f244725dfc48308ea448a0cec19d177d375e11b823d06a5281e01c815502561fbc3fa87fb1ba603cc6be8fc91bae547c7e68a071f89375e8508a072121374e7458ea31d3e15dc60b4dcf8336064c7e54dcd81e603ec7504ba58a5a149c5d24dcb81e603ec0768e769b93419c20e90809b8f1edc3d281b29b8b419c1b090809b8306440ca8f069b7f41b420e90869b7b3efc20e8fc2902f3d8c7af8f5d1cfa3d8479d8483184e12f40a781950aee205c7ad84ef1af536e679581911ff136de7728f252a3e3c9a6dac15b029e3cf26d9c40b036d36c66d8909d0bfe42526d8c6030bf2425a6d7c05101fe022a5e1cd3d178536b67a38f5f1eba3b440cf8f609b5703b407d8f049adb198cc254cdd99be19ac66e4d659ada359476747058e0a40b26d4c237047a0d626d3cf55083a3d626d2cf631e121ed48054705ac0a410a381c4990b551a2638286890e05368e30190989b3b3a6c8428f591f86420407b951e8c4f1adc39586269b37424c7b2900d1f9e580485149ed864a0c9c4f389ed0865365e981873125d1365617b8bea9b231a74ba44be385fa0bdc5f14d8b8e8228fc8cf86849b133d0c0c88ed49ae73db47568f0d1ae63f4a6c3c2ed084a4c7a612d01b03123fe2611c4272189124e39184932f9e279c2178441270a196a540cc23150230926c2c6850836022a138c1450f4a4b220f1c22b0df203e47428f871e863e247a780370096053c0ca827102522044409881b03c61f425c6ce8f171a3ffa05ac0f91f1e3d147438f511f2212f40ca80b502ea04a26c1cf8b225a44c4a8f8ff69b03536411c835a9aff107c7be40b584e202d253dc27114f5009601296528277043c09d4d7d82aa47440954d7ba71e159a6bcd5d101c5272602589c89aef058cb244d75a00a064479a4d73811e34ca6b8c199032240026b6c191032e3d026b5ced7011e3a1a6b4cf951aaa40126b3c6230d3e1c949fa8358940f013c50341e38cda078a6b2c1931da5358e083854c9ac305940a24d5b8356493a6abc1951aab16ac2b48d5191ea511ca584d4f891616046a6c1650b55352634f86ab09cd148e07b87c30fa21f943ee96530a4602c26a2c1ab27dd0a2e145977c9a87350c6a2822b043a41226a2cd43207e08848364d43843e08b4114904084c7098c0194a158e9e285266fcb6b0a5a149c66f437b86f60da40a9876685b31cac1e1837d05b258223e5caaf16161f2c57b4d41a8a62b7c1db8aa89a7f3e7c0c88eee855f06340c581891dc50036157800c9a7b062c0c4818f1dcd114e27e84529a772a640598a9e9a6f2a340df8ae69a6763440574c6589fa3192697cd2f1a663b2425c8eb89a6712ec25e91129a5f443476184bf225d) (ReplayFast.packedGroup 6 0x3ff440a8f6307223e025dac0a7171b0414b1f40a7806a029c5c3d2e70a7f1a849ef427f8d3a613a053c5a70b5238fc01a827f0eb2106c37584410e7a1b2ca5980a71d1614fc64b4441a70e5c44233427f806a169c30785a90be638fc1339295170e157439e86cb2e924c7431c92910882325c11b8b7d1bc247bcb24827f014e36d45c2880f10221f9496587f119be2ed46c18b8d29623e446b596211dad2ed69488db516fa2fac0c2810d296658bc09387a5061235945da8aa099bf497cc8489d297d7486c4f98db312f62ed63318b1515a65fe45754b93b1ee2dc25c3d3350c1e169c2d48b87046e37845be805b252a17cc71f803504ce237c8f7964904fe540413d8dbd0e824a446da8b851b06204496587f1171a52c46ee8f8f2c6a3e025c3c035163f5e4c9734a81881206da526c66b0cc6338a50dc4a3017d267e9c48dfa933305949864995908e29fc2938b1e91bf5654abc44df8df2137a02dc48b08d90166a5c84e4806b016439c8d171dfe1ecc01a828f052a016c2ab81690262554c9de85ab236600b48e7808927121e8c3d28213036637dc46f405b806a0a54143828f00b21ecc17486cf1a2e1ce402d87a7013a1ac405f84cd0acd237e3d982e92a12277c0d2cbc31a3e0692138c16504e1016e3d982e92a121324b1f805b13be06cc8fe94931cae369420f8bea850b05a49a541a59c062a6201ac0350b61050e0b28a3b0b5502de81d94c70b5500d602c8eff016e551401a40b78d9e1ecc77f8d172f3a1ce43d387a5014e52cc5c381850e4e16ac2059149039e40ec741403580b23bfc3d98e1f05d2542436787390992277c05b8143050a090cc0d934d229252dc51d85672a0216ac0f38a4d02d634dc01a81a51c0634a201ad79d006a362426fce3d1542198c5c9403599be00d4bfc8a8084871324379985c82873a0c8a440b789921ce4b9f91491476540c2b3405980b21efa02dc2e902ca16ac70384910b8637fc3d881b50d4e565c0a140598b1e16a430785a7016e15642ab805b051e0a6414a93bd04860d3409683470796467c33e859f09be01640a281b117862f34ab744dfa33e1c9c3d296cf1b8e137a2cfc12d14364b9c2e395550d56591c9e881b6848704c48d983d72aa600bc08d8dc722b6119c8cf81b11c2e5aac35584e31331016e05b824300b6486226fc67d1cae124e7288dbe80b70d447488559068e0f2c09685a70b520a44140805b064f1aac973405b8e4e1e8c3d296cf0d62029c02d8184848716a48d99218816f169c24980b7070a0d046c583410e8238fc2d386511c12137a05bc493052a0a641478e3f0b4e183c2d485f304ce090c46f874106b235ec5da8723064e5aac6ff814522ce1104ade89e7016e027404d8a851b0a1e9c10c82af0b3d237e1218493052a0a1c14c8e3f0b4e0f5c46f87590dd61324358839f0caa52e411a8bb50e7a1a1a46fc67d0566459ca5292188487392c2d3849305320a1c6fd8295051e38fc30785a90b1e0f5c74985550c72385c26f87a30de652e46ff83a323f60cac0da8243028a0abc6d5899511be267a26fc28709be38626fdd799300237ec8e24e93a432170c6db8e3f1d2647ca74ac6f9084e107c85844939c7e169c2498e95054a2f04b8183410eb252e49df4e9589260e14725c7411c951dae36884e88ed335f405a47078ed21c1c3b54493a432124c747c6a125cd34a66ce8dcd1a51124e71f84931b6e170c7478e9397de321c1ac4e8f8926170c8f9499f979a267c6c144939c7e169c9c78e8f0c6a5aac7468e9317de1e9c6c580a70926279c039915c9d27132494a8e919d064b9a747c5551d1e392c5f74e8fa71e60042aa860f0b525924747973f1b79016e0db98af0202016a747d38f0be63902725c55d1b7934a620f8d289ba7109c20e90849b7b171cb8898829a5336f4b258d289a7f268c5f38dcd1b6a0714407881110261fec3eb87f10fa234fc725852b0fda374a6cac2fd1b293a3639e99209d171cf4c9080329d0f1cf48644e858de60b925fbd02720c20cd47ab4bf185fa2fdc1bc8bf097bb0bf417b8bdc9b8b37147e34e838d425f320cfd07920f6401c0cf8f029c6b38d42234cdf99be2d4a740c433006539fe23f8479220138060aa8e009cb339648588419215138060ad8e009cfb41a437c8e509b5b1e5c07d8dad0df257f47c78f4b1f22067c76b4dad81f657f46d64e1f82ca5922694ce1f1b4d301e35b86bb180d3486694977f1a4131e60aa8c789cf71cccb7c4e77809e01340248efa9cd708dcb9c830c9ccf0a241864e6589324a1a716d34309322e9a4ccce2d17862662730c039007a00dc7414dcf9b9e3672710cf631c423f324e1c60f1385347e6b681bf179909ee68f827b1cbb446c239910a9cb3107421190d497532e945d44e4b9eba392c8334e5783620abc5e64e51883e109c85b4e498cfe3922727cd711e62066c0ca8fea9b9f069437c8dce9c9b10d40039501272911ae0808b7d060e037c072802b014a11acc6c4b859be607124ccc1b1170a2f342368f292262446c27e89989c9752c4b588fae9b9b03e46e64bd1883e2f425f3c039007600dc73d41a5834a03e45f3819b032640020d2d0a11f9a06948434e4985d24a842d54e039c0644c42fc912c9c8f5e64ab0919e9c5738ac0c4818f200138ae7d28195203d2f0e69e8bc31c56391637c89aa9c07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x497c22d93db0a7a0bdc19bcbb3033f41ec0ca8fc0823f41e483d8e9920ea3f042bb8c2681cb034c3d287a704c2182c00187b307b638fc2d385a90be6270c3cb81870812102c6a08bad086203940d58271028a06bc0cf873d021a1be4b55811e81cb0f6c6e6833701c910c671f8d7b2c9a1cf4015803108621b4cc1743379b6a196c11781c5066e235a072cdb507b635046e6858f00b62eb43f6822f1cca235c0538d43134600e4bec40d3870a09843d9860b00060f6c264805b0b4e270c72c80d3061a4a5492f8d4101ca4f6c1f687f7252e37ca3fbc0fb1be638ac7119737320a120c7ce8f3f0432268c63c43ed952a149454940e5861a1bcc3d885c30e46132402d85a70b5217cc3fb9755030e36d40db991f2e6e6414aff8219046e268c72681d517ce03ec7459669021a120cafe8f7681a709844e180030f660f6c30585a70b5217cc06993db1b9a13242c783ed1a8225fc73282b3150a4d543f680e51be525fe72c8dcf09bd0fb692f845b05ee2f841f683e7151d034e13085a901a61fdeb2492188fdb235c6be95fd17ee04445e844df9b9a39644bf88d71d56380425e87ed0fed034e1309755030e270c6e680030f660f6c2c7860b0992396402d85a70b5217cc6da81b709be350453582a72ba2034c38d808b1c8208647328a8517ce34fc4d19669083e11d48694a6b836605b42648e4289bf647cbaa84c924be552c1d5981b1d160acc266c8df0925098626f82611386000c724839084c3650400187bf09be0f4c6768a6b27b6000c72482e929da270c26489df0992098499d89951b121332130d26904c2265407282af19c533b600188ed07a5339e6b68e951b61338e1078e3d151d138e34f86ab09c507d60fa91c097671df455f83c115e127e64e889f91d0127164e2805884c7552c1d5826283eb07d41a94a8787420f6212fd4b30e4e061412f80a1150e3a148c6835297535c44b264ba5974a2ea42928bb2801b0d8c00644cd899a124a66fc9471cfe59a260ac1951e612fae37987a70de2606a5dac8ed13fa2ed41eb8bc3864a0d625dac8ed13fa07941eb4b8d9c5639145c64a1b813a286a5c6ce29032a0624804497f92fe39f48604003971a000c3c1c60b0f052e360018b878c1665023c1c7bf0f06549a4ebc9e713ae0f5a142c28506ad2c7e36597488b3b187c3ac919f050b0d1c1424003800623842ce48d79b82109c2128f668dfb468c2e1459f847e2df2187cb4d16aa0c3c56743bd96e22c641de8aee8b3b64d4001455595ce6124588453d95462a34c608a8e89bf05acab885aa88832a4c2968a98872326545d642b19d0616ba01ac9950069085634f86ad05450186b889335305100d672f80091aa6377c71b8df88007000c2ac8557006a187436598892a9218fc24c86850eb20a5a01ac03500061564c9e87bf0b4e110403040a79bfa42b4212906c80c3018401a80030ab205a410a80a724310a5e0b491cf29560d5a053d1b30562029c12b91cd0f4a4dda053c0a7170d085633e860f00c2000c0b4963b0ab200d42c7821503622f0c13d4215a36604645c3809b014e095c8e687a508120e42053c59f25ce0d24a614061806a000c2ac993d0f7e000c2ac85a72da60184264919f2f32074c8e940618f66000c0b4963b00c22e346e3800302d201842d38b8d2da658ec2c780a680c3169c0018169006a01845be8237163d01862d396d30c1e000c0b4963b0aae163c10a8061014f06c446f8e2b04f501860b485a71bea46cc08c8541052e029c3d28391004258b44f18a01046e01821c8c18525ce1aac9bb40a7a75a029c1aec02103090a5e6d9831100e627c210ac7b309ca339c176963b010201bc184853d042a06c446f86fd1c5623a454d8a9d152e2a548f898f0842b46cc08c82150a8233b2053c1b7275a2802001c0350006029c3e987be814f000c1749509006a15540539389270e16ac6bd938f08ce02143a0802b006210c40fb83910535029e2aa800305d2542401a89df014e059426f835d052d137e14b8bb503490a5e29f8dcd0ed6237c4ca8d82814f016c00189df0aaa0ba4a8485ab08e21244053835d09ca373446f89951d823e2c896911b221605545d884bf11ad029e00185ab0922016c4ef855505d2542401a84df05d22ed44ef8e3f014e06960d881a4814f0ba405382970b392ed65c294a489bf542426f45558aaa16c25c2d53f0f7d15562aa93890881155600182e92a1200d44ef805b170a1554c9e87be970b170c5c284df014235e494b4b85852616768a687be89bf372c272899511be44c47608f8b22363ca47018155033213f48e5400380064862266ca9d0cc62a821c8d689017d0d7671f96471bfe56cc3d185c3099a305208fcda501f236b4afe8f8a814f530c0a280a7004e047c3d280bf29725a2213dca9d15362a5c54a89b31541029e0da81468007169c2d48e3f006a029c04d8bb52c92000c39e8d7b04f61d6420d98010cf652cc0458e8b0176325a13dc6cb0e7a026c2d3860f0be638fcba484452b7a5294b238c971d160204074946305660434a598db50f4a06dc2ce8b8510221fc40938da71aca137c6bf40038b5200d40539649176a169c30785f32e224b9c99a8dbd08ce111ca6194a52c8e1d049c396ab04f603a4a31835d1b6a39dc6a1839100064a345c243919b6a016c33e827b1cee237c6d58b851b06) (ReplayFast.packedGroup 6 0x2d635188cc8083180cbec4003a66a000a01ace652cf5000e020860b0006610c01a4041806a010400182e9018a463c015964d170a000c17480c5231e1294013968d2c2a02d45c394ed24c6504cc0094ed2826000c9ed8e49034902d66b081b080ef1b5c36d8b348083183c43f4035a66a02d401a804101a604b42a9827101ca0d0c193835729b21e9403980772a9627c2072c041006a034c096855301ca187c3ac841b26ee01da072c041016a09c42d38557006a034c00180e5061a4a54379811f0f4a53fc8c682371bca39aa08fc30d0de6169c94a97230e82163c1c887b104f60b346f940e5808202d413885a7006a034c096855301ca1a14732867d00e653fc39f807681cb010405a82710b4e155c06980e50f4a13343a08e8f2e91039602080b501a61d041c88348816b010406987410b3a155c1a8834d006a5c8c001858f016a169c3d983d901ca1e9408f830d252a49a431e929704f6237c727411f823e1a1433e8e8f2a91047e31e84cc81cb02d402080d30e820c9c14240b58082034c01a812d02d2154c2d587bf00ea0f3403bca010b61010603b804101a61e0c37587590e8235ecc00865b03c6518c4e5407780821bac3ac80d30e82000c2648b871af601dc32d82c9061901de02080d3006a132437587592712270c3a080031af660049c3865b0cf601dc2d487b31b0a0f64085840714c901de02087590dd64e2406987411af6196c9c380350992106c3df8785079a187c20682d300ee1ac2053d791151d01de7468a088083270c01a80d30006163c02d80770c1616a43d993db014e02d4adc8bc10c161ecc2c794d900e608e402084b714022e340cf40b59c7e1d048e0899b03c61c8c0cf87cb016a375cb9b8df2816b097c5c640a780ee16a405395b9006a270c0538bc1000601dc3d983d901a61d043058e3f27b617cc02d832f1c2e53646ce8219083e281c40b40a781a601dc3a0860b0ace034c00180770f660f6419183591cca1d0401a860b1c7e4f6c2f9805b138652e470b87a3231a3904186825d1cd501dea7694d9014e01dca7680d30e82000c0fa8e2d0f7d029eca080770ca2034a03bc4910b5605ac2a794ed01a6000c3df80770fa607d203bc0031c9212442d5816b01a61d0401a93db0a9e277c4e180610f7e12448de854f05b21e946ce8995083e372201ac03500ee155c2a9826109c901de01a8077271203941f6860b0c1e139203bc035030e034c197800300b601dc2f9860b0b52183c2d387b309ca1114b5580b511be029ca6c979f0472373402081451c421da46c140a783ea375c05340b580b6139422296ab1fe20f641918409075a5d540bb817b2c9227e454080b50696378c0ea40b58e820d64bab8e4080ef00d4069800313be4c74174950929da1d043df85d70d9a13944c98ff109d2124421f84a50b565364038816513ce27141ac87a52eb2606a01ac0d30e82000c01a87b3180e099432e80770eb213248cf95d107ba0c5410095112e4a0e54430885f117222d4bb38ad72a1a5b84562407784ca000c01a87b3180e034c05a81692c76169c09685530aae270c3a0805b17821a1473282b30cfa4a54039823517d65d2435086a308660a5ca7f835505c6574418a83dd04022eb4a889725072a047c4318bed00ee365214bc34707b20754204991f0065099606980b5006a05a4b1d87b3025a155c3a0800304ca016c14b834d069e0d0ca318de32f3e14f45f582e30f4a1c9c6a3842511be38c2171d81b05c6096c26f42658b4e1d0430f87592f32467c9bb95d10722074c3698265133d0a5e24980d3016a05a4b1d800300b614f414b94ff2ba20c341a4c8df014d0a5e05a849301a605a4b1d805b0a7a1d0400183490e061e9414b95d30e4d1c0e0db9757099914f609685570e825b2c1c881e90f4a137ebaa991f19ad124e001853d006b00d41384297af920a5a1c8c5570c3a0a5cb654271a9da270c0018e4929b20e4201ac0d30e8202d40b4870306a20d34174834729da21440968553138609c43d2840b028a1c9c69c95a7006909c60018e4901a61d0405a81690e06155c1a8863d069a0ba4a7688513002154c4e18ce7092502d60c380d30e820fb43058e3f0fda137c204840b04e202d40f18353848253620f1c353238218d46db40b59386000c1868dcd0c16034c3a08d7b0f6617cc19787cb29b208e41ad8d7d1a0a205cb9281e3016a3dd23e5c30d06a647045d681d71a0a1f2cb92852517c6047a26fc7ed01a6132426f8bc11cca0d4a26fc3ed0c161fb44e180d30006137c3fb87231b011fde8f983ec89bf17cc0c391c10e46574418684de8fdb0fb4001853d8f66486c1ec43ed8a7a034ca7680030f7e17343e983ec8a7b53b4a6c87bf0f0e53b406987410a7a277c6bd87590dd6132432d95d12c16072c5e1453d8f7e1e1c71f80d30e8214f43d282d91476018229ec0d3000639243df878705d21d04264853d0e461e8c1ac8a3b231a16ac0b2981b05c61abc8a4453d8f0e38fc3a087b113322faa1f6d4d903e90b6664391fc81a7034c0b48553236616c2130c60f096503969c78445270d034e99a838501a6098400187b307b6163c072830d059a497c20593db1be6067e5518aa1151e62cc54840e581ca4f6c13080030f660f6c06983dd01ca10c46a08c071386163c5d683ed033e0bf437c8abd15520b6455f443187b6)) (q (ReplayFast.packedGroup 6 0x21fa530ca6109ab13542e14a618dfa577251dc4d902851fb62e9839187aa0e4228cc5190fd9272e732867d0aa24ef228cc5c50a311fb617480031a75146600193a30fda12544e586fd0a31272e001801904f60ba49d187ed092a272c8cd86f10e4247b46788a07a2a602fa4e5c7ed128f1254001801904f6151c40bc4cb0b5d1fb617480030c2a34ea31cc4d9137d10c69d1846b2c710f566958d1119fd0ba699a80192c8e0f5400c81b1294a171417443d58032591c001801904f652940d8427b85d2041c30a411f8d9e542a06ac8df023e09ea00cd33500324f6c00193a300320354218963907aa11ae6ea82cd061a531c81d846a8aab1254c76451f89be4cc491d44318a3e1714218451f8862153c0a180032746035400c89df0a2b02dc7249331059a1446c4488d6886303540018431095718542d398ec8863035400c80030a8602dc724928326620b34c5387ed0e36205a07bca6f20bd035607b80d507ab050c8b5430f874213320f3c49507a9035607b8143092a006400185430a8e4e8c15985b103ce4a0c9989463274a088c6de80d50999079e9739463099a1a9c3d783a1081903de00c93db003203dc18785c500064e8c17489df03ce4cec9b786f1250610c4bc398d4886316b428a41e784be079a187c0030c2a0ba407b80190b6245ac99d40f780324f6c18780032746006407b849913be1a1433e82350ba6153c2a89549163e1a7435187a90f5e3a1439183dd081a362c2184391977a2eec6808bb681ef000c18793a31baa016c00c85c501ed0c3e00193a31baa016c00c861513be4f6c30a80f790fe2e944e540f581ea03dc84c412394ca1eb200cc12300064e8c00c85c513bd0066091800329b62f440918143000600646e683ad030e02cc26696631af9079e05981db9b9a0eb470d8a768247006400193a30b62048c24c929517821332091c003024606b470f916b0006536c05981db092a151cc7694630999076e0018615016e251a091d4db0f5a58e438d81da810715545a9401980064e8c04196390032048c0d681779baa050e24a860907a9048e46e80828033000c04196390812466c391871b2746170c51d91a300321444350878d02464a547328d8b0721048e001808323361c6c9d185c32346006428886a10f1a28eca8096390812035639a855d150d0066001808302464e8c8cd85c323461c6c51d963908121c8c37887351b1600640298165028a050c0d7853b005e147c22386a103de18e200cd19b0e461c6c51d963908121cd46c5832f29b6061c9d181b100a2035419385f30b52006410c8da902ee4de434c88df05ee281c7b14177865e4e8c1ec855d1b36237c1819023138e3e52091c6f12746466c2e191a309561c6c51d96390e4618546ea851519f2277c0a181ad0d42540425381230f1a079c0bb41db9476076c70f981b171a06da0edc1b3036a2f240a140838006536c0c393a303b626fc535832f0106174c4ef80b71b9a0eb40598d7c810729ac53081db0aa2000c70f8a811cc2536c0c3808311da1714059830f16212f462e280b68107536c9d193bf150e606c3d780831b2129ae00193a511da0f5a0edc0031502170c0ed4a619502000c9d18a6b0b6226fc5308bd107b24efc33e85c507d929860018a6097a3000c53583d6979318545dac1030a8d1cd639a873907ad2a06001854f175a4e9470f84911792151c081806f28c62a045da83d89793000c70f94db0c2a0ba467c85ab303605ac5da8a86975b153c2d84b8d820618541744b85ae9e1eba39ac73507ad29ae20498e114cb1ebc391941e93972efc7fc8ec31f1a44748998c651e55271e059955c938b1adcb4f96f8938706b49a649bf8c12150a4d1c47f08f2441a4cfcfa7032a40824ccc99504e1264eac5808a92ff08f498549479b560eb443f964b0d01235e46b8bcd19ba36e246bcd75174a44d20f3ce8703ce3a2a132d33b1b9626fc5d28264919b271c868487f9aea37bc37c8db8902f1b3c3c647f7865200ca3f6c3ff132a36e23e5c74117dd09967958ec3011e09923d1c995225d1e0e4a3966919be39723b5d725155a0f1458d47699d9a3e5461f90228e7f1b4414386b08c87190c852409d813a463a381c41d20dd1396259855709c9139e368876b0a9e139a369c6d1054103f686890a5226a448c88b900502a203f44aa4681a00a3f3c37c8ff88c87410c32190928cf701cc4fc400da12a00340778f248ca30d941b190b88b3b3fb47de835f1fb114f65e48b5289bf0b3491d44cd9b0e4c7c211906e801b003484a43ff95462a4c1ff8a9884bf29dc0c48c2504be1be480244b78ab20a12249cea71d9a1be47614487890e405c0c98fa6890f06349c143ed932a237c89a43ad875a3d921eaca410b550eb67ca86f91f190e4674183d4869344bc84f86f922850d16147976c852f0a5c77a81911f4d0d0ec8390a4864f12542a642e38de6501216cc2f72d290b4e08886bf090e57f214bc18b03123baa0fac3db07b21cfc9bb83230c3e07d2138cc23213109967fc8f8d1a663b0a130c4271ee5097e6f5900c83eb22a451f868083c70eb41ec405980b215442a78d490e4d016671f8058834b0d149cb400380062384c9a419f8aa645aa0bbc6f107b60f643a0840924ce467c35798d6823f35c460a8ee8801b3fcc86090551e4a054400640e58356585a069c09b0181) (q (ReplayFast.packedGroup 6 0x59e35c8a4a8237046c0b347eb829e1faa09dc14d027522ae0d488aa91af324c50644a7894e61a2466c6b92a1d21fe36e979a903b0e949e848178e6e4f5a0f5c1f103d51b860a998be85571b8415547f981e61fe23f6c6d71a351f2e3a089ee8f5f1d744fb41a1a11240340d090a284e32e9413841798a2e05e428d805713d11da621390968a13022c4f38a3e813b0f8cc5e400d801a657c00687ed013a1ebc2d1805102d6061c1c287cb0e8203a46e68567139e0264b0a96471bb6150421f83ad006603e407d813f1c3902763d781cf02060c9c259881d282a64fc28785090b4605ac0c383850e82159c04e88df1ad206a43b447af9c7e1eba3f6c78f1b56003471f87af0f97168c0068187070a0cbc3a083410f964fdc9ad47cb86920eb427585f91af91ebe2d587bd30820d041c2478fa2d624342a147838b0606c2130c187008a09840d78d550e7f109c7ec400d801a16c2381ce5f060a357235fc71d1745151e46f8d6889ab3a9c7b286bf20190fb655e8aad000a2aaa06ac5170b0206c2016cf871aaa3fca006c00d005a2434b23400d801a16942d1916b0b5e243435086ab0a8600b4a5297312b7a020414a84d501aa155c8d98559050a2e443ae941307d91356b88924d0b5e160c504873481ab4e940db87cb0a8d00b68b5890d0a8600342d786ab0d425c442d284d50aae46cc2ac82851a5e0d44381875d0b062e44016867d01a9135600693a5249a168c39a874109a91c0e02b857f1411075619281d48dfb557c21382dd1d5d19ee8448fcf06c241ba31cc1ab0ba301143819088839f040ca84400d801a06b42e8417998161c9a006c00d02d246cc3a083470f7a16bc3559840801b061c0bc817d22d616bc926890d2e221aac2d185d1035616ac3de80613082102c6498e8b13ce073c0e98543132a0d3c00685f901051746c2887bc8b67160c0db45ab8f021efa2aad1331f1a547c7fc4547a66a4e94b88817d17de13541ac95bd13cd0d7e1b0835f1f71147e53b8ec5075914563018c7e8a235ecc98a85b289d744cca6e90a2813b38fc39f809c89cb459c542941303aa19ea26ac5af02fe018435086af0e6a45cc1ec44b38e7a535a255c983128a00144a6449f85d244ac76384bb222111ae60f898888632c2cbfc8ae0882f374c835841f21690d7639c816b0d8e580c1c5434fa186415c7c49037141e3fd2016ca4d00590c269019207078d0c1e0ad814f1fad0ba61748eb709723afa174c4bd097e4422162c0fb01f2425a0f6c1ed1d0d0ac68708423218509ee17b82fd17c9079e085899282ef0c24183808a828703ec0768f26813b38fc26d809c825b604ca5b40fda9be1c02069c6b50d762ada05bc10326dd00664cf8189031e400a001c003033e0062016cce919c9000e99a80b700060064aab802d020a034ca4985530aae4e8c1c68555095603f2069d63f01a502de00c8553000600b40b4963b016e4cd425540b78032154c2ab8003274600b41c684b309ca02dc28a40fd8a22392205bd4db016d034ea6d9816805b4cd400180190aa600b413d80d281ab233407e40d3a94a16c201ac35d140100b699a80d3003200b4b9185530ab2155c00193a30b1e03049a280e5006a0352072c61507d9034e00c8553254d00b600c8553254e00642a9974f0006536c00c85530aae4e8c3d48723005a0e14a3194d927b204b41a7808900e653b406985470c29034e27586af03aa2742016c0030f5e102401684cc81831264ba4867c805b0064001802c806b12545da402d8aa615643c683d707b20d44158401980064e8c0698143003258e49ed801b035e33c40bb40198286000c069843102ca00640a28027005a04140f380be805b034c9ed80030032050c06993a302ca0514013802d006a0302016c0030032034c1628187028618e421895b31b56039453b83ad005a598c4e340c18566251c060402d8006034c21880192b664e8c02d8165028a00b410b8e77030e050c31c8dab0a9e0eb46a1803902aa02cc3c141438006034c0b293a302860ba48cd86f1093e1bf420b93390b5510c6a6d93da85d3006400180d3058a03942d842c5a6624f6c70f984c8287006416281050286034a162c2c50032205c069801900060b1424a8a1d23365b3cb3685c2858b034c162818727b50b1606981650032000c9d1861513be16ac1d684910b86466c6ff81451b56043405995fc82870594ac9814481a7006400184d501a6050c27084cf058a079e2e880b68287034c26a82e900064e8c0f39639028611aa0f3c01909aa0414a5282e90006147c14b81e6871b126494a41e780320ba426a80d303ce18e4001851f2746016c2dc858f0fd9079e31c80030a3e4e8c02d85b90b1e1544724839105260a3c3c740d38032135408282e900064e8c069919b14c2006426a81050006034c8cd87210de20ba40f3838d0c29079e0f3843081a74cd406942c5a6620b14b4b40d380060ba426a851f003204149d185550c2a277c2d8809b01a60a2c74388d68a3306640ca8eea89ab0ba400c851909aa28ec00193a310fe524cb6380ff2bbe466cb1c82d70e42443ca52944304be251e2a789ca90ff000c9d1829710fe026c01a82b3017d135600c800314ca251c8cd84d5128e000c8cd87210de2299424a801904f60ba49d191ed140d251e4a38a658006006428c82e9274618544ef8e3f23da) (ReplayFast.packedGroup 6 0x16402881011bea167caff87bf014a60440d981e30b06160414881770cb21bdc62040a582020b3407180a50b6d02d608082cd061a30e408580e280b31efc00980b5027e1d0402c981125ca16cc1ea93fb04c1016600987bf000202d4c099335027e1d046e581ab00b203940228557050a34bc2bf83d519b5016600080b5150e0a240d583a10f7e04fc3a081870b4a168c2a9854f00b24ef41c68546827f05fc1eb410b894a139a05ac0010f7e16942d181b10f0606d402980b526ee0f640bb975b081d02d600081b50f061efc00982ed07660f5c06184090aa2011405a40c39c2a0f5a05ac1b10b020f5405a40c1a47605dc0f140bb8de630e499440b9a18a107487b40b599ee324463186d9298101b66e585a50b4613bc2a9854f0aa220fcab2838d12721a7431b8456808b450430185f92265004e0008495266a53d2006c6b72d3e1eaa000c00d170e00340008045115212542a994f1000e00f430e861f0ad2004c0048e751b763684471847f0096053c3e195690ff606fc47a401380020114454800d092a53c4003803d0a9e1a9435585690026154ca5a84b11c2239d46d08e5301f2238c4d1815500d9011600084992b1100060068b87001a000402280b50aa2153c2e594a52e62020414c82950c7e504a05ac00d008a00042a985510a9e02e43ae80b527f6076c2e685cb107e0f6405093a3137e099c08594d30822099205cc499174e2f0433e8e65163e225a05ac00d0aa2153c022875d27f6173402cc75d07ae50ec2d6817d13da4fda022c00d170e003402280590aa2169420f9647016a00340008059083e153c2a8849929e2011405d80b90f162e9c31f875d034a1c9a05cc00d2c8e1264a7885530b72163c05c88dd0afe1d741c840bba976267c13840b989320034a7881f511ba0a6414a82710c7e52ea05ac3ad052d016605c800d0002011405d855300b223742b48019018501662a785a50aa212642eb80b509da0304477875d03ea139c36881e7014a12844eb805881872e941a440c18cfa1b2406040bb8002003405c80bb11ba26fa05dc9c70b4a15a48b380c3069658da05cc5a5001a15441d68045800212640068553008a53c409f97a70a9e16942a884990bae1384060875d03ea0a5405d80b922ce272c34380730eba06cc0d8858d2c82118c28483d6827f00042c1800d008a0a9409f8d4f00a6169424c94f10aa60a1cb23851713310a1e2a784990bae133c0fa8433052a02ec14380b909ca14244fc832907ad098659e8b39161a001457c4045801a011400083530932154c2d281b104c20b4a022c0010b060034152849905a60d040d78044868300042c1800d054a1264169818709250b4e2a9818709aa40348518ea71eca38140888ec505a62214275955e854b0a941a0941889ab12c426a451987ae1c9c19289f289d7040c19341a584760a540d240c389d63f3c75380c3201913ae39f84271d5e030c808449385fa0bdc37e43499d863fe484c83492035111e69e8a71032a2eba0edd4b327f60612000c00d03b6111c275841f0926153c2a1941509de0c9c08180e9030e169424a855329e215a400085810a8d13ae006844703b6148420f83270a86040c24985cd09d5115e5e6856908ae16046b444eba82a16e468f8f35228a066454e8a9315461fb455044938a9e154424a93452d9613ac34e86a10926321a275c543282a0c9c0408495268a5b2c58f869d0d424e5c39384938afe52d220fc5cb00190eb62c1977483b7003499a85510a9e154c28c85550b06353c22384eb027e014c0ed96470a2e0eb49fd809b0b5a3a042e68727064a0f5a1d6c3ad14ee147c0888885132a3caa0edc4eb030e15a46e681db03520f5400041db9b9a124c1d68155007229dc0ed82d30bfe107a2aac519030e00342a985a50b46111c1d68d550d01146600685190b061544c164519801a2e1c34085530b4a168c28c84ea883f107c89a45199aae0eb2223cb87001901b602787cd00da20b444484468003115c0008ea72126423428c8f0a88af3b3489191170a323cd2000ce61134608ac22b800102aa3a247c18ed90a33086c047913d0199000602e87d100021f0c3f48881019a086c790445780ba3e1475e8f2302aa1c52223c42b29aa115a04fd4a5017e027c2db441f84561be488e96310fba0bf420f8c232bae43dc0218a7687ff203c40887fb2596589c09c40c38692044c3f587fd25960aa425883270a86040c27780c28693044c3f587fd25960bf4aeb430582261faa12fd2e50a2d02ae18a820119b20e5a006c8a5001a02ac73740e58f4626542aa40318a326332006c03102ca003495a85b08187520c7854031914a1e3c0188169121a155c2ac80c32a8a04641a3968322d616bc3508993268a0392061c031001a22943c7890d0186156412f85b50d42264a12fc25f07fd030e45293a480631e3c4868031001a22941ff916b132a3fe40ca9132806324343c788a526f2168c39c878d0ace1a743678447008e00ac0178031018637343d78349075a1a045df8493060a012c08798b1213208ac89a47afa82619f411a87ae933f504c4cf867c939703045429236938f19f4a098e79133f08d491b48a5914a00343de85ab2f5e385cc2849938aae0a143ae80c0929b2a845528a91000a2a3a3b0c0ed0ec1251e118921681e31af46cb40d181e203424a2c15d1461)))) (q (q (ReplayFast.packedGroup 6 0x152a31bc37916d518d612b86cf04fe14fc3584573a1ca15cc7f04313820a0c4c88743fb84921dc4bd240a587f60294b0c456780b6159a1b9c72f06e5189e3a2872b124d16ce2b785771fbd16ae1778c0c8b4b174c93644638cc60de41f384628aff0de42bf459f87de60748ed92ee8aff0f9c2144567a56e11ba2aac65d1d0d151e1f386e3260914f60bf89dd2a7514a637382ef25de342413c451fa6ea5ee228cd5230e0202b424d98aa84b7251c11f9798841b096c10645179a42349216cc24d07c20b620e9c3df03a51426395876288bb1b5c33186470c8a07f4224845c83a71cac0e944ed97b220f4a1e44e98146217a0e9c31b03a662ca273c6b70e56198c3a396f90c4e244c48888d3117222d432386450df65ee43b1821d089a14a40af805e87330e6490844e5a1ba436c2b88fdc834b24acbd4413f827e2cfc0d284e511da2c42272d17515fa0c6c5aa8b5331661cac1ef81d3afda614c2b6884b1361069609f88ed16622cfc5a886db03a62d3c3a981a516a64d7433191f111a623a4480921531962ad46838ae6834b2d445aa86b703a62d3c5888b31167e06945a9935d233258220e9cb51162204fc375875909ca102c56784e703a604fa273c4e316a91396264813e89c70f8451244e18e5e5bda26ac8c31a69118e956870d24e9074e20d87590e7217348a4919f13fa074c32a40a3862e028a007c00f0679115e1b8978083b71fb458a417d87c21c2209fc0dd02fa04fc1e683232a7505f609f8b5701ba05f40ed8ab482fb05fc4b184d4827f04fc06e832316aa2d5c4b1817f30425d042318acf156a1b9c361845716a504fe5aa8ae709c205f4231813f15fa1ccc5ab96e316a113860bf817d82fa2d5226ac3cf13e9133e21a84b38e7217342af44a786e21c62252c405037305fc0dc89ea8927439c7f1857121d5055e35c815688d3198c3134465aa320e5a085cef90215115e395874508ae4e6a231d80b2e8231b222fc3cf3279115e1ee89ea813f4cd404f443f8b9a489a20fc6a10d4e286a208c7692185062e0c5949c845300e49e089a4843f087c114904287ab0df41b88b94875b1c94be4835a873f021c03f854a831b063487c43918ac2123c9e6438d88d200acb384197832e063478b4197a02a065c778435d82225a14bdd435391aa41fc20c9088832743fc0c99002804b023c012434f823200d21a4c91f116a2484976940a868b19ac4cb4341a59e51da06ec0dd16a50b969e994a485a72af42c88ab2855f08bc0e6953881cb265407242a599522d1a14cc74f05231d4457d428f894612a42a142898dea331a143c1072949083610682e482032c6c0808b70850b1caca0d41db96a22b9cb808afc83ab07540ed4281ae022a3a138c17f13a909963de879284bf108c20c95e70ecd07d63618a4483b7076c2fe85ff224907562fc81d483cf095401941dba256181489b41d58c02180c89341a587722d520cfc3b9162105f659f8ae7162224645ab4179820662b205cc0b9286d05de68a983e825b04b45b5413fb0562d5a096cb171a322c0a085cccb0daa3262080d8fb16e9039653f8b2681bb2d5c06acafd000a2c42061c74507ca0c648d391548183040c2a540bb9fea064c87a40b990be211446540b58d5627842db40a590c65a42041c185055d01b6204981080b306dc1d081b080270f84b0c400d8052618a000c001001a187c003843500260e3402c806d01061e1c2718345000e10d4271861d0c3e237c3818e6c8107345c18697e90e421c9435f92310aa60f4cbcf835880db1a943df927a80b31ef4016d33f307d0036006805922d5003600680010e720164036875b005a0c34a0097ff2f5d00b6016800101060034036875b096e016439c98411b6e168c1e883cf05123a1c71a402d801a1ce402c806d0002020c1a2875b096e61046db943b0b4a168c009823f28260e342cf86351bc20d74264839f229245fcbd78a5d2966061c0d583d32ac2099c4ca802d1ae60d3c2fc8bd481070034036875b096e016439c98411b6e50ec00085a50b46004c21f86cd017612cc09699250f625b4c274839f016a12944f383d302ee10340d885813002237c701808280db1a4c00640598b9a0032022d67929362672006c0010b4a168c0228b7d046e014408089e300b2003406096b502ee067c44b4045814a00343df85a50b46000402c80131272145c2c0857f08ca0e3402284b71ad10116000851708ca0e3449c8bcd0a7a4c74022834500d9029602c800d0026000405287bb0f4e03543dd875b0b5602e406140a5801a016405288dc81ab51c4166961a80b30034009800100b2097cbaa810101ba0c44733830d04620a04060916b0a9e129c4f589f303aa0f5a060c8dd00190166000800d030e004c02c80c1020203740d795bf128e40eca63830d2c3608fc91b81ed0f7e151c2a985572f0601146978b228183003400980d517de0e843a0800d0026145c22f857f00ae146406a40b98e821eec3d3817880b30a3c61c840507b100362d285a300020164006805109be57fc94b80c0801b016400087bf0b4a004c00680a512724cd45d295b9017102961d091b124f61042006c05900020bb41d993350b621efc2dc85512eb602940188ba52612306436c800c814b160cc164059800216942d1805900a204040528d992d8a62bc0bb817f07b1029600085a50b46) (q (ReplayFast.packedGroup 6 0x9644e68c3b0cd630f212ccc370d0230d20f3c25903cd131e26984c70d5926a60a9810f295d240e395890291df23bc00c48c78e825c32457c8af2cd109ae13588c6934b1d2ca1146558caa2c2a4d1cb6b157a267e582970115dd266656e83eb2865264e36a8bfc931b45442cd451386fa0bf4289497fa8622c224b1cb65160a2c6459c87c9168d254e56c8ad7159a2b1c0e98ac4928f2d9c583846316d924e65508a971233074c54745b395462a745478a9f154233cc54544e589ca15ce2d9857291df4dbc01848e3af0e12b246ac1990a01229645c86a4910b02dc018441f82064cea003c007083d0c4e0038312820b001c08244b7800e12da43dc00727f503de00380f690b7001c986481d800e29ba3f5c00730810d5e00383568f77001c8d547b9800e462a3dac00725f91ec600391b88f57001c9bb47a3800e584a163c007058d1e3e00394b28b0b001c2c24727800e5062392c00725911c8600389528e3b001c8f64709800e52fa358c007228d1ab600386b08d57001c39346a58d6e5f5a31bc63716051a7e4d88b028d1b1e6494c874f1685196635b86c1164d195657b8005165119163a2875116090a7ea14829e8c531324b2c86588c47001c40e44ad895a16da310c6e50c3f63f4900417baa9605ea30ec76514ae1d9a1bfc74706fe19a43b245f7936232749ff4531a8da4d6a291c72b30da244445a891311721adc68089a90fda34d4bdc804d043a14c4291457d8e920de409a857d06d5167e1f489b089ab1d1c33184d531fd147e28f874706f5159638f87230caa1592291c15f0c8910de918845a875b22e4bd1437b8dae615a1adc3e515e90a4690197eb05210d46c3d8b0e86632a341e18aa2832f0cc40cd81968663065c0c781991ddd027604e82a187ca2a4214fc7ab164d09be2f585e9165d096e149976c8453020412d40a58dce029210ac6e70b3d03ae1f39304804b03ac01240c3876a030a106c3b7145107e6377820c83c7012429141e18646282a0bec74b06f505de1dc817c813711dc4e4405788e210da016c5bb1319005e361885a801303545a940078d5616bc00385c50e12015c02987210c3a187ca1d8cf90bee29445218a4714921984af740078b9a2b44004958f002e001c2e28177013e085401640098012001c43d958f002e171404d87870059026e3df802dab3a65745a940178aa6001a004c5cd0012005cac780070f1e1ab434f82a10c3a1e8a00bc0070b8a1a94ac780170e421c9438e87b90f6200b41a88228805b1c8435287b100121a7c35687250e3a0a7c3f54017800e17142a98e731cea39a42fe8d148013314c003c02d001207e400380171a2e5f241d6809b2b9e187430f8ae915d62bbc55486290cc2229204dcd17075a026a00bc5c5005a1efc0fc959a800f00b4003800903f2005c3c3959a802f07e40f1862107b1001e01697e90e4a005c1ac8d170b8a001c21a861d03f21efc6938e2715d1005e01681e10212005a0f0cd170b8a09ba04dc97f002d0026016861d0c46515c04d81f90e4a0d6c00384350c3e0cc4b5b81e12c2a311c34695cf15d22bac57789410cc20022346c6ad0e4a0ebc11e930b1a821ed2198c02d0c3a188ca2b809b03f21c941ad85b91a2e0e14198426f8f7e05da0fcd95b002d026e442802d8d5a187434f958f0f7600b415081f90f4500b6ac787bb013607e468b8ad10059026eac7809b0e4a1eec8e095cf0d5a1a7c14e85c503c255d47068e711c62397c6f3826f0bfe2ad204dc7bb2b1e00b42e2809b03f2345c3df409b8f76563c2e286ad0e4a1a7c14e835b03c2026c1d7933f1ce238c472f85ff28aa603204dc09b0d191fae54392288f7700b43c38ad0813f041c04f422997de48a20bbc1771ce617fc73140099c6238946f38d9f1ba200243dd822504510cc6a4482ed0e4a0d5499f83310fd522966f382751ab90426084849513c5078e00384350d5a1c941ed81e31b5222946b348a98cc2265a3c9cb1515720efc5b341f98e4a1874311879303f11ed671787b4842b56ec10a48a5847a1c84392871d28d251444ec47938f2647023dacd8f1b861ed46b7489787ca2c62444caa307722a42346c6ad22c255ec3464885b026280a43dc23d28f118a60038dd90c5238c23f5c61d0c3e2ba45758af12aea5cf45764215842a001c30e8e331cea357c53e8de88f7705540ad8d8c8f471e8c6a347af96be0ee458947a3884a001c30e8d4b1bb229ec7184793800e10d434f862304724fd23c7d5bb2ba51e2e3e6882d0875188635586230c42060c4f2470980ea01ccc94459da7de0d62107c1cb1786083a1b0cb7716fd042e0858b52853716741b0870883ef09fc14d853f23ee07da1eac3d517020de45c54651a0a619447f6478389b2558a3b4c081010a5692131c001000505ee131817b00651cfe3a2952b0ecd1c661d083d28e2b00e401e8f828e130d94825470381f659d237ec5a10df317143094105820a0c4cbbc443d844e10f237bca550abe5bac2c4435f9c760d7c7ea46f58c02319a20fc10710f502d62db80b5083d1bc638d858a8dc3012c37046c98d9e1b34b98454b820614342a546bf87d61d4496a93e48c6b345c31a46878c0a317228dc4a9229245acb2c88dd035a1bc4254851b0c1a1efa340c6630cd630ca32cd3472a351956aa985530b151916240805e8c7f2f7495f454b8912) (ReplayFast.packedGroup 6 0xb5e0818510842f156c84641dd8b8a04620d9c4b12c8d046604d85b0820f06cc0d895b305ae0b7c38440d1ac8e3c2a065c0f5012212f4a4a80b08137427c1ae808d020e05ac068830f01362a343a080cb1eca588c46c8cd10aae0b6c187809b01a22a3404680cb1eca588c39d8aa320fe236411f909f0a2a071484c83c501e622245448ea7232a0a1a065c08d01a2041c04d80cb00863f3c187823f151a427c4d387f11022145484c82172145032e11f830f151a05ac84483532c463d940ee8d771f9e51244d383650fe2410c40882330396071204dc30f011a0344083811902d6427c85180cb1eca1564b1188d919a2155c2d08d771f9e053c1a981ad1e16026c16dc81110360e2cc91824106861c12065c30f011a034408381190c2a428c065821782aa0494083808d01a2427c187874103ba35dc7e78c0f134e15dc3f890931022026c785850d1af507763a0856903b90466573813f0e8215a408c8f6503bb303c7e780430b06422466c86aa823305ac08c88d919a25a0c2ab8bc12d960d0c5a6410781a2023484f830f213618040838fcf03ba428c309857115ce04fc4d487411eca33448b586f683bb427c84d8601061e0b6a083d09f21361804068808d061e010c08390890ad207743a08cd90b0a424c23b821705b7184c54c4217a13e426c300830f03523c2c0768c4283bb184c57341cb81f603b484c8c711e15041e6148613027d034619780cb870a02362e8808d065e13341d08734811b0c3c046906f151e0de4550408d8ba213341d0906f02b6427c18781ad03563c2c7e790a301da026c2fc880f10221fec40d808d2746032c57e9435027a184c27784fd0ad2169c236909281974e8ca6d81ab1f9e0dd41b190430396085c81681c703ba4e941338a86811b1f94851876906c6103c82182a705b6267406880cb1d4e426404681070d611da63fd90a3286a04f427784fd0ad215c48498ba921350c3e9958187214606640c7819b1e164034844811d26d202841878184847f053c0aa8fcf27de3d9211ac71d1e15026e2fc876080bf12c40b6823f048241bc0ad823b205a00ec11a9043009a086404080c701da026c3b480c500bd1da611f824120de056c11d902d046a410c0e482670fb60864ac081c51d4e20443b4881b065e07723edc23f06bb17e4851409b9e1640340498f65066a0d7202fcea7097e42342ab909b0c02214c02f880f21261f946f884ef2dbd017e23b809b2cd2017c7e781870ad25c8a3e5c605218d1f062ff85fd217d1de61e0877d15e11bd625e947e83c720443f894b0826f044c1b281368093023c02480f3006e078cb34469b9fea430c1b190568b6716e42d946998e4a1f6a34bd31906251a061cf81468627000c37c425b8cc6197c6664105820a0c4c12d417d83a605f2318c7250291183e39c87ea8baf140c44a940c8b7f05b446b40c382ce030a2d4d4c106e20c0c35f965714a5146e41a88b90d01144e1f2800e884f109c1b442af91a2461c2e287bc844b0df45f840c38db21aec1db8249041a0bf49dc898b08521c04112848302b61fe2007c0c30b1e0c641da8697108a1cbc1be800e846f0abc11782370f810d161f480a285eb1cac3a288f285e70d142cd401390ba1f14511801282fb0ee412692a322ee21a4431891710be22d4426831b07c215fc39598b30ef25b840be82f505e61bd2269c6190cd61a6a1cccac5158e0d4456d800515ad0d4656b8399159a0d44567859112a62b54001933522ea2b244de8aca87330e64269851b15aa0d4456787bf266a10fc2e6854304c60752269c3512a422b3a22dc75b2a7e175c1e88263325a492a1ccca8b06a24f52111d219044617141a7c34f0ac50d4628983512a6a17cc22d8ac72a1a134c3a08ac50c622b6c2e297ae86a354d42f98ac72a1a16a456685c706a22b2456986c109a60ee41cc874115b61fac67788d7062a61621a8c5a9159a1d742f9893b06a22b6c26484d30b421f2a1ccd535158e0f941dc950d247a48e434886c1123a2b2442e83988b5315a4289c69912a5134e2838ace86a32b1ca9a950d0c622b12190c6c30eed09461f58b78806b174c39c93a9006a0ecc21f40358ba6546401a409d86fa1cfa04ac29916961d245b94035812a1ecc30787390ba616a42d0858f0be64cd42d8843f11c2134ca1380352f3a0f34b98887b07421d0c04e835106422d1454b8b210bd614941284351926a2cdc54a8b3915622b8c13783f10a250c8690685e5123e22d412883210a4a2dac8aa8aec86432b848aa8b2884a33e247fa90f51d7e0fc4079964a813b2d2c5b78b2d167a2a9429285e7017500d639c80350f1e65bc3a1809d126a480448f891d116a217419085bf04a22d1c587915527720d422dfcb39161a45549dc85be86432dac58b915527722bb477f8aba84a3179404e93b52fc2195204ac7b30c1e174c2d0858f0be6486c99a85b10b5e10fc8b5816d09360ecc0c38773012a326c3b98299126a0f9451c9201123e247444f885d27724f741cb871706420d4412885e50b7f2b8c77f8ab086a32b9477f8ab284a32f1c2bd81370ffa1fec43b880f0b7e31fc8954095962e2c744a88b0f16162c341a886d90ede27f435c920d0a4a071c490891d2256396c44a88b9070e16fc28198c931a6025443382508d03262c0eb881689a716bc35085b12a8a04645fc803484b3))) (q (ReplayFast.packedGroup 6 0x6e0a7947a8023034401e8f650036004484d815f005640340c381ab035a3f3c8518f0b0ae217f407691e9182d00f6008909b0056403410c818701a206ac0d68fcf2146026c78585710bfa156c076908d08fa1b82008c02b201a006c1b780850112061c0ee808d0aa63d940d0802b201a004408e94a6806f136426e90990e064232015d7170022006c0408089030e077401b805d1e16056c01585451ac613bc753965321460b6c3f385f90bfa427c84d855300bd00ae076815b02da086404080892132019c024802b09de51dc3f487e50fa2203c01c803d08fe085c7b2404980923a9a015d09902b6024c06280bf0056119c2b480b51f9e1604851909b0a6658849688598816b03b408995771002108ca5e907f052a40b2033c47b090242345d6909a806f00440ee8a2b2132006c10c818708b2591c0ad81dd14563a9c07a8037213251fc4b096690a562d4202fcded1ec900ee2bb90a28023061c04480810432006c84980110076403405a8ea700be019c78580f3006e013c8518107214a08ec816823901e600dc0ad9669251617f43fa909b04fa533a083c01b009e0dbc10c818708f2081484d85d10aa606bc15c406781e600dc0ad810700ce4262083c4750091019e02781dd0a8a13bca3b87e90fa226ec0a8405f816a3a9c07980370076006c0ad900d0022424c10c80810112061c0ee909f00ce3c2c08390990a8a13bc0c594770fd258c402f90a480cf02d4753803b201a024400d815b2126019c7e7819d2145019e00d836f00cd041e23f92cf2c3d02d601d808100e602d201dc09b007600448498081294a041a11cc47702a311cc84d81378a9e4232083cea7214603cc01b8fcf003608640c3857701a206b478584fd2ca61fa43ff89bb182e1432068c01b06de174201dc01b06de18e2008d09300360dbc01d801101a218e480640d18036056c84f84b106de0864068835d030e51fc0e28ea7102a221c083908d064e4264b1590a2820f013c01e84732cd103460768f0b00cf06bc2e840118076427c25890930036061c7e781510136403408990a30bf215dc0ce947f1032004475380fb00ce42642778106807700ec75384b12126006c10c815b01e6034484c84d112aa4232068c0f3006e424c027847501a21164bb0403b8962424c00d84d909ba4264846815b01f600ea068d09309ea428a01dc21912a9006e10c8085010202240c3906f139e08e41209043205a42940e4801b026e0dd484c83e721260344258803b09ba42341a1842b087221f443a882b1102432c22a82a709de56cc27b403b8c86426407d902d0076410c02681dd213e368cb34815d02aa426c7b285570ab20d0cbb5863d0cae344a068d09901f6090409b8239205a00ec0408089010a273c821804d04320774068909f1b4659a40ae815521363d942ab8559211a0d0c31e8ce081a3086404094a5201a03440ae81550a1b533c84d40d181f600ec02687c30fca364c068447f8a2a427a1f3d06f0482006c09b8239205a00ec0408089010a273c821804d06ea426407d821907ce061cb3484598bfe428a1f3c14f02ba05547e7909b2c7a3d921bad06f0482006c1938239011202040ee854d09b618eca78909f0686428c2fc8b4c864f0774ab94137a14a0774241847f213255cc846401ba14641bc75380f3047240b401d8081011202144e79043009a09048528219030e081484d813708fe42345d681dd0aae3d9400d80850112061c0d581a19aaa3f3a09bc187043241bc12090a50102022404289cf2086013411c902d00763a9c07982052136006c09b83dd25161f34b3487f510164b2c2fc909f034240340d5855305733f3c1688f6483433a9c04895d70aa63d940888bd325e205ba09bc069029e05740aa8fcf21363d9402181af022e155c851900d2aae529c785908d0ad2424c321832709fa30b422c401b9d4e03cc11c902d007602040448085139e410c0e4804d0482429410c818721120ae4785801b026e3f3c0d490a3201a0244102909b07ce0dd40aa8f650aae423419387d9100e154c84f8bb103410f9e241847f08f2426484690930a1a10bc2c0964c86eb0ae478580f3208601340ee87c30ff259a43eb84b10bfe0f9c10390991456190a102c15d090a17f4b344137830e02040448085139e090411c902d20863a9c84480f3214a053c1b2813721364b84400813d827a080e2b890a2826f053c8448ea701e609048528081011202144e79043047208640ee81371aaa3d9209bd02d007601342ab908d08fe4a2c3e68801103604dcb61900d2c461f8200dd0891d4e03cc11c902d007602040448085139e410c0e4804d0482429410c818700363f3c0a7836504061f5c41587c31006121423f95c9213642342ab8f648037061c10c8081011202144e78241047240b482181c900763a9c84482b91e1606a4806801b02ba055484d8f650aae045c84683270fba209c10294a70c850c9e753809101e658a42a9909e8037061c10c8081011202144e78241047240b482181c90076422415c8f0b0352403485180f3214a077400d88130fba071415485fd0bfe12c484d83272131006e02688270fa258c410284852126190400d909a857303cc821804d214a023c15c954f0fd2209ca37820506ca19043218fcf0036426c1a0c15d19f5068680681a102e10b7e57385e315e50b6e07683410ec1) (q (ReplayFast.packedGroup 6 0xec09f8569030e1e041d983cd079e0e8c57e8ae7156a0c5c1b8860f16ae0fac5a9872f0d561d745a786df28b6530435f873f0cd2199c17d86e080af1d14289404d8c1e0d1c2b140498d32160c9ed403b953201242e6979d1a0e1ce45a98ae716220f8c01d8b5700971d14007403b80921734bce926d16a2098c01d40498b9a1ce49d293350b5e16c421f84a9156a01245a8828f108e098c17e803b0ac60f3431193ef2c4646cc57e867f1b89012655a8a99266a2c8c36285cd0b5e12a4598843f0766126cc2185b116a62d5c3b785eb17b21b94490891d124a2174438804915ce0ff458883a107e20df471c842904d63ad2024c43f079a0372022d91b0eed00f6001803b8e7217341a7917e806f1734bce402b8db20f940619214805304fc54c40258e36157a00ac04d26a5004600a909900220c3c0ee802a802b00a480680152136004401294d31f9d009601e8015213604642a98f65006e3a9c0798011047e0c3c01d907f03c6071485180450ad215dc2ec9093293a0092022c10f0272303c3fe83c132ad00ee00a909b0232154c7b28495061e07746aa8119007a00441878029201a2a4c26b80152136125401b8ea703ba01fc0b585d1074200ec78580a10182143c40e80de807b005484d81dd096200f42758f0a807b046401b8ea70052403400a909b00220c3c01e8fcf2c2e047489c90a30ad2424c27e96530fd221cc10d8136807b00dc753808f002a426c08c85531eca16e429080f3061e384c707854f1a4652c46a88d33211a1fbc36284b50fca03344ce85d9246622fa01dccfd008900de014900d013600a4806830f00220774b5790990057116454c402980220c3c0ee8a9900520d7484f4029802a426c2a98f6502223b143f78807002200a40488093046a3a9a014c30f02e100961c68f0a802b428c2fe81dd061e2a64008c1dd004a3c2c01590990a9600a484d80151f9e428c2b885fd00223a9c0798187212611dc621402b8052426c240860500223a9c07980151f9e061c85185711885004601e80251e16591c0088805115a00a484d80151f9e053c0c3802b201a1a1c84c832709b2423484f847d0c021662015c011100a22b44008029213600547e7814f0096026c85180370bfa01ac2cc4011804a3c2c07f8029213600547e78011030e00ac01d803f11ea0c14844867b06ca04347b2900d20864d448d09633146e585201ec0151f9e00a4101909a807700a484d80151f9e053c0c3813c805700a484d80151f9e009478581ad201a251485140298076532c01d80251e160044638816902d641bc2e88f65004a3c2c0ee81ad201a428c2fc909f005228ac25884d91d4e0aa401587dc805300947858103002a3f3c0088187212615dc47a8c0f10061ff41978333066a20ac965907f205a00f411781fb03e60734821821f0052071c1b182071806190c15386330f46038a01dc0151f9e00947858011030e0774024909918e205a40b58f6500ae152c47a803b2125015e7b287fd0fe2015c762900c80af009478581ad0ba1012600a8fcf00923d9408780fb030e57f2024d0a3009240342a9809a809305a400a8fcf029e061c0248ea728fe12ec2ab908c809300547e780251e16004407f8daf10a21244849908d0aee591428e8304802b00947858011214601247b2816100b2072c63890990bfe154c84f801501fe36bc42884710922424c84684f5085612e429a889910f2015a00ac0251e16428c0d4900d035e01247b2805902c2004463890990bfe154c84f81cb2112061c75386f5097a032c03482a9002a1f743ec87e30aae21e4403889d10ce42340b985350b82106421c839309f213c4389405980923d940128f0b214606a48068187213605742fe80592132017475386f528fe427c25d821680bb426c0128f0b214617f40248f65035e42240ee81af035204fcb0a955330225d04085405980b2009478590a30bfa01247b2816100a200440c38103011611c424490930ade310a02cc0251e16428c0248f6502c2014400880e901f603cc04590991d4e122424780992b9a424c846909f0ade10ac0d98536809300947858125009203ec07990991d4e0264341801102ca072a024c049004a3c2c0aa90a3035e00440c381c50ba217f42ff8163213631c484c4049804a3c2c0d4900d1bda2042012c049201a009402c8fcf03560d4a02cd0a3004a0124806805d0136154c7b280ed030e0774266816b1aaa11c424584532125009601285690092403402e809b0aa63d940aa80ed018e061c85180591f9e06dc47a8c0f0ffa1fec19792cb101e07142ff87192132099cb578c7d1d4d016602e8049201a00440d594d90ba1009602e8049201a009470f8fce804b428c09981dd027e0124806805d0136154c7b280c7030e17fc02c90992d5e3a9c01284ef09fa17642ef909316964e8c02d4025aca600943f482670fe60f4c19789a680bb428c84d815d03ba17f43b08813114e017c240805c80bf426c0ae85fd0ec2204c45388112596203c3f28049201a026c2dc80ed030e07747098e0f21325abc753808f016202bc51796530d8a091c374888f08fa01762cc8569027d0126063816d036201240b680ed0b62428c08b8161030e154c2ad909b211a05142fe847d0ad2310a024cf650222024c0c3802b101205c2015c02b1ec900f613382952bae3a9a015c7f31d89) (ReplayFast.packedGroup 6 0x582448988b91a6a2a743ac891710e215fca00839881c7008c551815101c6079e19183cb1422600c5478a9b07322a7cb908aa081c72a840118aa3151a1ccc0f380e3062e2a3a0f3c02315465be454f40e3951a0df40118aa30e66244442288b50676075c54f80e30cba19ac7438a9a82a32a440a8839903ce2a840118aa3151a1ccc54881eb151e0f7c3a581d33166614c54b858f1096162c099942283d7008c551875b1271079e3dd8a9303ce2a82055c7410155079e3a0802315464564485917703ce2a5c3ad80ab91ae1aac0b680aa83cf008c48c8aa282a32a440118aa3125a24c4550817d151d050617b801081c75b8454740cba746008c0658a97266616ccc2340cb953e15a400180b30df22a62011ca9f25d62a6455080cb0b222a5c307875b0b1e1ce40f3815108b6162c8e4844127de1c9422492610c520bfc3c3802326d2011c64b8a8d07aa0cb40a0872f0a3e101c03f8a41153a038c5d540cb81961d640f58a9c81971ce454c8aa103ce1aac18a81eb153a13241ee8023151a0f540f9865d2f3207f4547874b0195008e36783231dfe0f443c88023081907ce0f58a9d09920f745508a8d07aa1c1c48088fb1172217499a844115261a2435c82f70df60e6434a940114be2a420f5ca991542198c0f58901117228f499a8a9283d71c1c1bc8a8e83cf2a8454481e7014f029c54841e795420e3c0f38a8d0e820804bf9919f07322a3c2318a9c83cf0bf435d8aa10e5e0f043888a9b0e6e1b1c54796f7290a2a7443688e9233e15fc0b8832906560e6454a825d01f90546550992b15120bf4008830d151e5e4454897f324622a343ac872f2dee2a72010c02102a1078e01081e682f700840bd4109804204220f0c0210a7907760108270839b008474541cb804214ea0e3c021144106de01081e08367008452e41b1804228120d0c02113f906760108648831700844f8418580422792082c02113b903f601089da817f00844e94033804200ca041c7c10f96430a03acb4706f22bea039c357238101c636c80fc80df1b3404040558a921e62007c739001d014e1dc872b05ee2712028c79b11ca0be2011c253053a0a8c16781048043008402a843f13010086010802312a20ecc02a898100e201bc03980751296014c49b83d1127e0dc402880830836102c4b587df0731014e4a580210046254404192f910c220ec028841b081625ac2a3839880a300842358023810601544c0807100de01cc03a8409080a0f3c1e68989073224dc49f983912f5008604180230042464c029893300a2111a041c0bf0046008402880532eaa020c49940bf817e06e449940bf80e201bc028805300e601d405f893f12960e0c1b88ede817f01544c096930b92017a02ac055017e24cc3b9805100a61edc01840bfb06a06144a5897300aa2624b9a891d0f8a53144a1885d124222e436c86b700de00840fa83b9135e24dc9518969048a1b2c2ae81f122d2197405f97dd078d06160bf895080ab25cc4bd841b12d601541cc8463129501564bd872b083625ac33198e7126e1b5c02a80510de6094cc3e82eb05da101c23483b912a105ce9ff98ef173d05c636d988682c753842b185610b0e1cf40234161a232016c893415182421fdc0c2413d87322a6c54f85f11541023e064808e82730de41b88aee826f0bbc55d411d8b5630ba08cc2f70731045e5598b472f222c3a089d17501a1042e0f583d10e41034606888ed02165ffc5b58b0316da2c5c0e98b44821703445b680d111da2c5c1dc810b022647744318917266a45ac2dc829e8227042c1dc80d1266a45ac46e8c8d0b7205b4a1492a52f55042e0688ad4820f0c6c1dc86b70e56074cc29938d109623ecb7086750bed03d64a38b7081c708a418840d181a217ccc8740df84021c9a068c8e10f7e4c6409f40cda98a028c48840cb88860dca062c60d0c16519a061c5c5016902e6256846e816b02d44709219266a16bc0b686a109361a9c05c8d0319d633545b585250d721b6c5778319194e31ec1ef97a92dce218442f8c45111a22e4422884d24d65e8c180865d0186145c698873d31861d5433288cd03ae509481e833881871ae445c97a30cba225429286db0eb260040ab95d1089223545ed40b9a66a486447080b918b6334c65e8cb319161d2c060865d0cd6198c6678b150e7a1d643c78e4681735c442d786a7243205b499a88e1016a4b5c63d80c50eb213241ee839710c2217c45c884d0196030c05c8c95191e32940eb86db136a1ae429283f32f46327c2aa8bfe819731dc6348c6118a21ae4bd1874b27d5031696b80c518ee31a46308c5118ea1ae4bd48663075a2182062d917018a32546478ca51946198c06040c58e5e0f7cbd48a4f10be163c4228611067a04941c840c3863213241ee84e9072d030635c98cb2a5a5e8a05ac64f015f2c6c04dc3c307722b7a047d8d31066023636d849d0a4a140a045c5eb0dca03242eb40898d821b943b685bb0bbe4cbc489890b111a22548a784c5261e49649e1879905ba0adc387922a81031b6435d82fd04921e6c1db820d11ca1462035c5890de2609c2af40698bba49f2033d011031e433a02fc1bf000101764d18b7280b30fa41ef8b9c809b04fc01d4009861a0042000d3a5087e1e1c3c0803b027e016458880092ffe0e645a98b512ff200040268ae680132d5c0048059b076))))) (q (q (q (ReplayFast.packedGroup 6 0x96e45c88d301722d0c57d826511e211241358ab304b6627c597426b91a62d0c47e81fd1172545c590889501721b643dc8b2f0a4e177cc4886890d1a1a4434786b505da24742818b4110ba031c17083dd080a2c3c9518a5f0766616c57242659686197432f8b41011a4c74590425b8db2149c94d42458d9a1b6437784a30b9e1ab42da824504ba05b4587890715f5023645c86d90a5a4a6c55986cf04a6023437780b90f6a2cbc2ef81570e466084152408d95661b3c45c95170cba14b435c8895111a0a9c05c81870db22d0ca308b410e6e556c8d1989f165e177c24e808d05ba233212ac5cf04c908fe2dd86270a5a1ae436c88bb11ca181c38086fb090a057407c822b285d058e05c8b450be62d1c05987bf02c61d6437595d124920d4457d8b0f2ff2045c6838ae482c717cc5a28527168e02cc3df86b9093a1b6c5a187470cc61bec06088e515ca058c2dc8eff156623b41fd8b0e82c72d0c5a286db168e198c29386b90df6239c44585f301661efc00184cf129d03c6035955302c500f62d0875d007a157a04bd303121645dcbd58911116a244c976873107c21af4022824d0dc619841bf871301e25c6c04b842d063d08ee5b78b730e222b0211cc3df06e25f7a09cc139160a04e41be8adc846b1d442534217a8820314536420d879a0aba0c2c66b05fa1ad441b81d706aa0dbc214886f11722324b964173879a0c8c3164161808e5da49cc403d808e194a01bc03702e600ec01e8161030a3314106859119a9083666980030a5a331464584b1137a449c65e8a4101a2051cc548ba0830b00f40b997ff174206fc01d4161807a00ec0b98161198a5ffc0df8ba082c317742ec8ba101a232f201ec03b02c20b042968b19007a296c01d81610582000c35c80370962102cae884c90e862c5436b86630df623a447391f1116a222c22e8a7506f21c1c2c885f5196a627421a85cd004900f652d8161007a0b020b0c03b14b612c401b917514f2150c0b0875901bf574406f4161962a05845b58cc31976113c47f91190cba096c9c7934282c32c540b08cc1190a0de433190c30a6244c20b0cb150b22449c0b0800308a232e206fc7390309013606f8ade807700dc0b98cc9009a5ffc01d41738ee600dc3df805a817306fc0074037817200dc58c40b980b61ecc05c8cd48197031411a40b980b61ecc01b8b1a810f0fa409a859f0e2e15f201bc8e100b612c40628235161e2c5c5868065006e2c543ac95d1004101a60668911304a2c5202dc05b274a2c6a02dc05b010e01a465d8c890ad21bcca6d87a9173e1d6409a85e7089e400c890924f017101a664487730ad2034446e88e1173e493c0348b5280b7016c06588e11619032e588933107ba4e8c58a94db0e56021c3a486c10ad216442dd93e1041a240c488890b122a45ac46e86670cd222d48bb87c702da493c06585dd02e62e3a065c6072276400c297855305a23e4a02dc087019613bc2b486f30f521d6458a8451224211b402d94e328da46b2065c0870bce536c06541498e56164410b4087a6662c3a017d72327b605240a385630ac200bc04393ca846b5ffc10f42298a861efc899421f8b42058c9f783f6841b1cac2c8820d042f1764979420d837e2e62103c83d273d06162e6802080130bf4004418383060612102caef14722c62101c03526ad07ee12a8f0e81fb07ec0f180fc83f71bb423041f3815a0a8a0f5c6a90f4e473207bc10301ed054620493ac827b18c4c5440518db20142071c74107a264f4071941c80271adc0bb801311ce180cbfb40138772004a054c3c328624c048ac40a5a75a64c201bc6b70e564d7422888cf23e2147c3e288e92df2108469a400f801e2a8c054890b229e008c5528037001e2a8c054890b229e008c552813d014a2a740118aa5107e2a5c2ed88e1153104f654a86e515421d1430f40a5801e2a8c054890b229e008c55298fd247100dec7c8a8e801f008c552813d151a003c54c81e7073207ac54a85df014a2a440a880371511029618c83b5014907ae5508023154a079c1cc86e703e6003c54c84030f3e247c45a813d151a1d14c6591570cba2a5ca0a81ea83e7003c54c8023154a176c54b883f03d7008c5528a9d03ce0e6409e8a8d080648e448f884d12522a3a0f3c1e7004625320f3c00f0046054454483cf03ce1ef48c341e795362a7c0a88a89079e008c55298fd0d9e0974a0b8aa082a304f45468023154a2a3cb808a9e801f2a7c0118aa5027a2a3400782811511003e2e48aa124da008c5528745027a2a341e78a910542003a09ec13d1a0e2a2209ec1f303ce2a4c0f58023154a2a7c17e816715220f340a8813d154105461e688d1018a461a09eca9f00462a9454d813d02a253f20f9ca9900462a940f38a93153e1b6417e988511ca453cb9a8a8e83d7008c55288c104021b6406b8a8e83cf008ca7b894c82a30f749a740e38ba61ef2054c15101c602a20a8d33515261b043b98a8d06621bfa071d33515261dcc071888922b22a82071c74100462a9499a8a9314224eb41918a9b07ba09b454c88e1152a1aac37287432402247c45a8a8f1542259c54f40a995120f14071832080435c442d885af0d5602a401040a78e820d22011c0a700462a8c1e283311112079c54440e38e562a82053c0e315122a7c55080a7151e008c55180e315121b0c54f82fd1542) (q (ReplayFast.packedGroup 6 0xa649008921117225e441a891d10ba00ac58c81670d760bf45a385e900e2120c48f884d030e099c3cb80eb11be2d74337807b07822bbc0d382a700121ef406284132d25069e3208975160a04d421181bb019f06f418e407b82ce01440758b5d0cde0fc436c805d0532480449088b912f220d448e885d00562c6435d82fd168e17a40388483124620344ba81bf085200040dd81bd06de1f0c3e787e510b205c41978323079a0d5410b83812d92075c0b68135165201ec13b81a70a4a033a0b8c051133d03ae02883f10db2017414c9201124222e44bc8835123a21740158b1904ce1e5c106405d82ce0144133879700ba003c1f880eb0c8248e4490891d124a20d446988b910ba21c4c74802b02e22dc446f8b19041b08344d1417180ba003c1f880eb247224743e2817100a223ac2dc916b167103ae0b881670cba0144075405d82e2059c32e805100ba03ae59c941516c9017636c812f124222e44928871123a2174469883b106a0144133879731d200ac58c8b0500ba03ac1919821073105c602882670db21dbc0b88399061a0fbc1178921046b5cd4582422f848e1aec17e883b11720afc94d84f309f6382c919417180a21aec17e822f001e4e9c49088b924d605c459485c716a508be25280d780a21b6458c80d7160906161ee83f1001e05ee0dc8af482cf1aec17e83c711ca453c097d73500a22c12037c00116a9014635d82fd0e8a01bc028830907d60fbc097839880df19ac0b3818507660edc037918702f62c4a0c2c7750cd62bfc3ba81670cba1d1435d82fd0db247f40eb817b06b64804490883504f2092457a417b82ce198c335865d0e8a0bf4133879702f61dd457f8b01041a47f49a18139045e263448d83dd31fa0e6411b828d2da905ee0b386630cd6197413383b3078201bc004817b030901be0b3866b0f2e01bc3de417b880a1414bb2934f02f62ba457586c7272506161d981670cd6003c0df8001030a01be06287d300dd06161d981670cd6461c2e4806e82cf198c32e82fd04ce1e5c3db8009002206140b383eb06f21e74bcf90b907660f143bc840505920b345b3899b001e0a34aab9914830b099c3b5877506b60bd4583416785fa1e5c3db801104ce06140b3877907b64a4c09c90ae830b0f7458383c505e9059e19182670f2e1edc004972707662c1c17a982131f904be20a8b0715ea1aec17e874506120f74c9786bb05fa1d141e388e9116a632c56e406f825e2c4c0b3806f164904be17e812f15d25c0457f412f8e8a1b645fc96930d9a0f745929201124222e493588e1166500763d980c516de04bc56082fd2ee600743d997f116e504be5b985a5079e65b200ecb7316de65bc1c7979d046a08045608bf9042e0f34b49820d0d9a1b241ee8b61165a19ac4c2818503ae09d400e8355118e04bcadc82411d4908d65b98af306fa1ce45b7979d158208ec17e83c116c21b1c584948510da10a42bf83e9073207ae252800e808303ec020419da66a2cb208bcb5303a62bf2011cb4500460a945878b49077209ac12a8afa8047008c5a282a516962bec08f811680470a945a58b45167e2bec08b802305c612a459f8b45165e0a945a58afb022e008c3dd81631641020636c8b0f033a02040468b491566320457d419d8db22c3c572823506320f941da85a915f503f639783e506fa25da011c3990f2e2d1c03a802315ca0f4407e953f164103f61cc879700ea008c572810b161e0f84126877105ee1b7435c988501fa23945a188390c36135416c922b0892031c67a8b2e82170f4412786cf03d61ec40ce40238f2e01d417b86dd2ff22c3c1e78afb08c656bc5a18b410dd6042c8fb88b9310a06fc590802309420992135c6b711ca242ca6294d126062b945a08271156615748b4865d164216ecbd1826a84e3242c9818b410d6e5344472882f05fa092413c81d722ce2c842dd98c904d72cfc4708b2e84ab45dc97c8ab3168e01d65a48b4b0e5609ac488884d116a09545878afb00ea5b8418d83df0e965ee432e83672f1a2d0a12acb4904d6244445a872b15f601d44b397b916822d0c508875915ca115c1a88255086d09ae35b94c52c122b941d983b9161e0804508980316822becb90839884cb10241d5817a82170bdc437857f1202259c5a0891302162d241dc94c5161e2844572410b90de0bdc2bf83b31202259c5098b4081fb1bac3ac839905ee1b74bfc824d09c62b9443f8b4912020f443678afb00ea042c3a5831b12ce5caca9f8b4103fa325c9df865b01fa4e3a12ac7bf04ca2d2412a8ab3168e1ecc20397f325622b945a184e115f5099612a8ab305fa1aec5a389a10e56244c45c8d35168609945a587592ba2003c57d80752f8509961e2877515f509565a382551692096e12d8b4b011a2b941e182f507d62bea12dc72b080e4eb457294c506fa244445a97b916861d64ae8800f068a2bea12ac3cf0b4906de92d81b6811b02345088b410d6a4eb41ee83cb06461e5c5a3809505e502360408b49161e0f941dc82f5168d020658786d901022cfc122825b123a2bec45c808d10ba0e6497c82f71566621477f85cf16410206bbd8ab302ce2c8436685d5010108d65728afb048a24841328b49011a0e6445c86d90f2e17cc17b82352982621455983b316421b3c12a4265848a2a9c48e425b92420916b9a8afa811b096c122808d1641) (ReplayFast.packedGroup 6 0x2baa043c08f0bce633c5a140538eb21bac264940124920f741cc800f0192127436d82f731a6239441c889105764e4428040218be61ae425880af00a60d4437980c10eb24e8cae880c50196003c01185e702ae213c4508913010e0ee4010408796e2021c5834021adf21ca401040c196ca2d9c580872b07720f7c18d9853271a1e8408340538db603045b2805316cd03063ac86eb09920f7417b824d0ee2127436d86b924d621fc47388e510c2222c1c388390c325f8c15e87af0766193c3b581fd0d964efc0f8865b086a10bc39084c303c607ca057c5f30db62c6c58c803b162a1cac1cc875905ee271405781b325cd02c6bff835080b7016c21f407780562af202dc7390b9a017c36d807b0962016c2a180cd016203043de878d26f21b3c5b08ac1118a0bf421a807681831e5c015805d0f7a2484897970b0181033602d80cd16e61ef4015878d0d9e2af2066c05b0962150c058c2630ee60754037405b8766016c05892eb16e502c63cb802b00ba2af448e80e308be21745778b1906320f94232405b8766017c36d807b0d72016c1c780b10f2e01740028921123e22e4422926b0df60c041818675129203340718add0e8a1cbc1be8319147231e419e40cd80560fb2060c78d26f21b3c55b40b1893a1b6c35c801d0f1a4de436780b1156e26d447488b512ce2aaa058c7712f220924058405b80be036400e878d0d9e030458e8aad00b60022060c01d26f20f3406098c911d222d406692eb16c10336388896715b903063c686cf26f20334554866b15561d2c06040d987661e5c015805d1242247c45c89b5019a1b1c06c8aad079a2aa4a428aaa81b31b1c071845f15be521457a40cd9626117c55b40b189a62bfa03bc4b11a5e5db484c405f9672017c59e80b100be033459d86cf167a038c57180eb1a59017e0668b3b00f61ae4258805f15f201dc0858ae3070a03641ee840707325fdc23188e901462cd206cc3cf0f2e4a7c00e85431cb102e6ae8835080ef033459d8af900be01dc03d8ab107e623a445a896716661b1c06c8b31017223b402f40d98f2e00747ed80d880bf033459d879700f61ae458680df07325fdcbfc88e711ca2b8c42e8839023e003c1fc83b71562093c00e805e823f037c1cc8b0d00f61ae4bfb88e510720b6406388e710ba23a44268af907c20c6c1ce89b102da5c5206fcb0d019a2cec03d84b1023e150c59880df001e5ffc2058b2f0006164487883df15f1047e5868af92f22047c55840df837e2cc203bc0cd16761b6459e80770eb21b7406f8350819b1ae459c872b025e2cf406686950dba01dc1a887592ba2500457c800f161a0ee4b8440cd9672059c33580cd1665059e03d8b390e561ae437d88e9116a5b8457c40cd80f62ce4395969d15621ae40978b3d0cba198c2ae8b3515c613241ee80cd15f104be39586d90e8a1054015805d020a64043358ab112422b8c5868b330796095ca7c407b8a4a01ec59e84b1132a1484097800328cd035e06285b080f7035c292807b165e04be25889950a4248d2082c0632989035e2928b390a4a035c59d40eb8e8a00ac02e8ab1123e211445a98cb0cba19ac59987372192075c4658b0d285a031422f40d995c62ac438893411665035e29284b1132a4bac59e85c90e72080c09280d715c61cbc015805d06fa2ac448f845f327a211458683b325bd035e59e89952ef602c60288ab080f71d3c29284b1132a018c02e8921123e4bb445a94c515c600ac55885c50f2e2ce43a0940b04c2284459940639216453c02ec05d07321914c11405dae6a01741c7806300f61d3458084a5001e4e9c41f8af880f71b6490083dd037263f2031c6d905320614900405d81b20f942cd823480832d4c2ef8b38805700ac48e812e8057059c03d80d700ba1d3c07586d903ea003c0bd82fd0d7601440b3807b01ae0f1402e874f01d620c43e294c511d6287c49288710db2248445c929b020a0fbc1cc894900820f74290891f113e4e84385885d001e05740a7857b0bca06e401540418082018c113827904ee092c25e80b102ea1452082c429045a056c42a851481d70f1436c83eb27ca5b8c3ce8921123e2474386822d06ee20d445c884d0f8a0db450f81052535017606b83c500f601740b386d912ba2564075929b15f64f943ce891d045a0ddc3e28105808223aa075c05d11ca453c12240d780ba03ac02e807b01ae00a4c63891d10ba248445c88350d760bf43a785db00e2149c2908171001e04141cc802b2f5a05fc4ca9513167500ae03d800f2f5a255c0158b0c820b099c3cb82a70f7a002206bc74f00f6003c35d826701ae07ac1cc800907de091cc1180c5124220d441d817f020a4a240ee81a1076614a20f5c0d700f607aa0b8c07b001e1b64434914f0f365cd40b8874f02f748041ee817a82e321a48a7973500ba2bea03dc05d0db20fc403d8869229e0a4203dc05d00f603ae0288b4680f705c4b80807b037e03aa03dc07b00a22dc20b8c07b02ce014458383f10db25fac48e87c51242234c41a86bb05fa1d3c2f4807109060f14a6293030852287c0dd81bd045a0e0442b889b0cf24a2a075c3f10db25fac490883502ce1aec17e874f0bd201c42418051078a23cc2148a1f0e161c340dd81bd045a03ac4a491d681d75fac48f884d0e9e28541b692c280f701ec3a0817080f701441f886d900ba))) (q (ReplayFast.packedGroup 6 0x24588801f07322b9c18c806f0e66000462c8b510d6e0f84022401f803e2ad4004800118b22b9c5888b5100de00ec0148e7b121645dc1f1943702da1eec59188dd002d00ee0378ae70e6600240008c59162200ec5ab402995325ffc014401f80122c44573806f0e66000462c8b510d6e092400f800f2e122bf200fc03d16ae007c2dc800116a2034400b890d164500f60048b1100de2b9c399800118b200eec758afc803f0024588824915ce01bc399800118b22d4435b89b9135a242c00f8b5712b62bf200fcae715fa0024588806f16a21adc1fa801f153202c4014400995fa2d44000806f16a61cac3df837900762ad40048ae708ae5314082839912222d5c45a84072f724ac45a7403b86f201bc3958b5100565bdc92a8b57103e2d3a004c00907322d4c57e837916a24eb450883dd080e2d344b78b5680132d4c57e8b5100de0a9cb90800914222d32004cb51156a00043df80088067081c4d0402d916a22cc3a0940a802f016c010805f0db601ec35c801716ea2dc43a2802b00ba2afc490891f1172211442689b50df61c045af865d0cee19d41818e870aba075c5788b0718f61cbc18b83eb284a0b4419f401780ea016c010805f0db601ec35c801700662af401d802d15de1ccc0448b530b8a141c04a8b470f3201c45e2891f07660ef442681dd001e2c142008317026a109a016c075002e00cc55e803b12f225d402f849d0db601ec35c84b10e820104ba093ad14221eac0bf83dd16ba1d0c00792590e6200b4038808b1242247c5e293f916a6225445c884d0b725d3c27f86a508f2197446f822b007a069c5a3404180ea005c4bc897500be01ec0208645005a2d4a020c5c51632016c2d88b05112e05b45c98a528077017c25880410bd6014c97392190b8a003c28386a10d5e12bc0b6817f03422c1444b8b1903ca294c1d995f8806700ac03a402d8db6177c01d94e9047d005e02f8075005a005c03180330a0e014455a403380ea018c00b8081123a1f143be9158805b177c2dd8626802f018c03a802100be1b6c03d80330ad2005c016808700a22ae2043c7450d72198c3f697d70b722394926914f0c4100b639586b909560fb40168af5162a198cbeb88e911ca618499e402d8db6001401683bf1602252427340178e820cbc3ae93f70586013466c801707d900ce03180750e56016c010805f093a1b6c03d86b909620204490891d112a22e43e286a50e024564996866305da0ecc2dc9843010e02a44da803300a22ada054cca907da179413982691ab2263a019c32303ba16c492d800f0302022c2f5839909fe140c22480c703f202fc01981cd038e10ca043c75f0f561e4a040c05f17b220849068053167d018e03a805f00f6020403187450d72021c04685e5084a01c2043c06307661d043958267011212c40438bd91242247445c87c5136a1a94996865d0b72157446f8b4d23de00f2043c7410bd6003c0f080d50b8a168497392192e2206842af86a1192e0b940fd406380c64562040c07500be1b6c35c80870a0e0204029965a810f017c03a872b04ce02240828ae681030ecc03a874500be127436d807b0d72141c0298bd900e22484176888d117226d4352865d020a12c456e8ae9000a1cf436581ed192e2b7c46680ad03ed01d60108b730e56017c36d807b0d7201d4bd188e9116a5b84584407596e61cacb4e8ac10cba19ac5b0873d0d96157457994c507862444a428b0880ab17ac2f38b4a80a7017c2f285eb243202040bf800e80771ae42f2874f00e2483449088b90d4a08ac24e86db112a140c07784ff0896013c4468a17123a1f142dd805504da253c2c9878a8043016c01099190076016c010807b00be12c42a18053321e2d4a029c75b0ad201d4037895f169e148c02985b9089216c4c9b985080eb1d6c35c80750b1e168c043861b0cc61d1c02997a3089223a4472858d116a14243b187290e5e1fac3928af104024ff49c080b8810f1b6c35c8b670e5616ec9f0989b1226003c44688b92ba213044da8701073210d45ac82f10e7a2c7c55c4075893a1b6c35c951b0892014c5b393e11226225427f8b6727c2242c3ad85e1001e57441cc88ed0bfa2c5472a938080a71d1c029403b896200842a1805b00be127403d80030076646403a8163167d01d603a85d90bce00a203ac2ad224e16445a7403b8962008402d805f00f62d1c5a985d90451008602d805f00f6008401d8b710e8e014c224845116921684a8d403b807601ec02f805b0042190403a8087319e2d1a043c641093a1b6c2f3875308a20aac27f865d11be2c14449889107d204d442688e5284a0fcc577855d157901d63cb86db0d72198c3a3872b00a65e8c224845111d222d4284858f2d3a546c03a8ab28077003c03d805f00b6008432085f300760e6407a86b90c36634c47293811122239c3e288e9116a47c417b800f0f2e127436d876d136e53141c380870cc61d1c395837b26ba191ca998509089a0ad40af85030b3217bc41188a2810f2c6455e815115dd00ee03d805f00b6008432085f309621bcca6d95d12ffe102c062871b0e86000c2b3855f0ac6555c476803b004611440298b93160a13941ef92e707b243bc350916d1431014e35c866306f6230cbd140218db600840298b6516ce1cacb4e8ab9010e023e476800e810f021c1a896ed080e096c9d68b010152) (q (ReplayFast.packedGroup 6 0x40640b495530262154c7fa8557004e44ac00d80bd0ffa3afc17492cb0551033607980cd058900e60aa803901aa20943f88385065e04aa06ad35f206e598c0e494a30cda19c45b540cd8286304c75f40bb93563fd405d81911b323c9a057c0e50001010e02180af0259032e2ed859131b5031e11e8a2c8087010c09640c387d62aaa060c3eb160502e61ec801e815f005c59640a9884a0042004c0a90c6a1edc00484cc815b237cacc8b6a8013095c36980a9146a18d43db94d907161be45208533001102a612b80ab04fe02a439183af0eb6356c3d2840924be1b4c2668a3528c653641c586f9148214cc4778a98815709fc31a853f0f524b9c3df40a9a4ba4eca01dce3d0c0600ea04fc423003d02660cb81b5001d02462e286148117017441e94d0810f022c8b5808701320004577809f0e5602445798745011613bc49e89410b7202a457285910bb622f430389990e56247c48e88b50f8a4f840a540a9811620fc57580990002027c57784a901222bcc2e58ae127c2242c8a7929905be003c8fa8c20810f02640008aef013e1cac0488af30e8a022c043916b107e16e4575892730da340433189130bf62292043c09900022bbc04f872b01222bcc57289090b76021a04fcaf122ea022a04cc8e101150256200800e8117022c576409195da024400088e1011502462f98d370226022e00b808681130e148634087a66a2b82040cb2b002e2db203dc017165501d6c4991b280e30c34008806f8732046409b406b872a4aa418c8adc80c70a5c007405f84f6047202dd2eb0185014639788b6809f02fc0c1401b8312006a022c29b0ca100ee1af803a8087005c32a403d8b4201aa01dd05106be3f9c1b190b2803f00ec873801f0bfa43aa00fc04f0076439c01e8fe300863de4087814d02b2049c6a8848108fa121423b80450fde061c87190d921da437c82c87fb0a1604ec00f904d06ca435c07b9808809f00ec01e8492807700f47f180431ef2043c01d85f3009e0144afe403ba1d600ec87180431ef200f47f1805b030e043c07d85ff2bf9016e875803b21c600f47f181950bfe2a62029c1bf000100ee01d9013092a014ca788eb3012200f47f180431ef2043c0a6818900c5014e87480010bf243aa01dc03b0ad2010c7bc803d1fc63544028c03d1fc60654875403b80a200ecb578eb321d600f47f180431ef2043c0a6805300b6065486f85d9024e1fbc3f296531e2a172c515405b807a3f8c0ca80431aa23de2029c03d1fc606540218f790aee3542028d0eb21d217e401d4043a1d601bc00080430b4243ac02180530aa618542ab90d9007a3f8c0ca97112ce2593478a84ef00a243a4b508eb280a7010c2a9855721b2013c875803d1fc6437c2bb805121d200f47f18195029e3acc09484bf07fd014604f861480871be4000403d807a1be40298043007500f60298043007a43ac0b2805127b6555c70f81451ef2404c086815505b657f478a80fb01f206bc871907f21ae04244974053a1d617f487385ff21c6125402185f31a99014602190eb030e063cb0b9012809f03ec02990e2808743ac02190e70bfa013a021d0eb0086438c2ff804f8dfa0002021c04f008603e407980ed20fe0144759404f8b06056c0aa90af1ef2156408d86aa8087017c2c090df009e160c2b4803d21d6010c2fc90e90aa6153c2a88f7921b21c54355821b110622043f8882d0f8604ac21d821903b20cbc31294ad2061010e37e85690086016a02fc58121be1bf4875847321b2153c87485f90001016e8758a99031e534c809405381f203cc076807520fe3acc78a853900a5010e0c3803d21d6071440788230bd900f602185f3007a017c03d805a80bf1be4021405b80b600f402184ef21d6160430490df09fa3c5420f82d6807b010c37c805f21d6585c01e901280bf010c27790eb00be06a478a84fb09fa438c86f848908ce1be4304971080bf061c02185f300e23de427790130222016c03a95fc80b7010c27790eb21c6185c27a805a8087010c040813f00be020602190eb010217840074081a1d62a640c7924f2025010e27790eb0102021c87385fd153260640cd818f21ae404c26f80430999021e27790eb0b02437c27a84fd21c6073c78a40818002017e0388f7909de43ac2ff85f90bfa438c87490e7092a1e0c02f8eb31e2a06a40bc8c31202501ee0c380711ef213bc875858100be437c78a84f50352438c80980751c3501c69f780710aa6017c78a81a90b6101d607c80f301da41fc7598f152c8e56cc26584db058d01c637c800121d601be2fc85fd21d2154c8734063ad0a049a02fd0eb09de13f402dcbb921bd014ea218267013203fc1458283052640c43d195b318560a9c16590ed14320b5482690d921be0724b6194a12195014678a96472c2a1b4426582830f460b1cad9404588ee11f486f842f21b101063ad9284807b063c007401f885e142c82c96610c9a074498b86ac800325844af806f00022d440048b11005201141cc801f01a2005c591946b02ed007e0048041001e00f4022839900122c44c7a8863122e00ec014801f0e8201bc5a886b700a50116014803b2ffe2d4400f8741001201bc35b804500a2242c029c77b0b725eba028c02900761d6c00f9177015501160048041833e01ba01ec03b005216fc00f403b967e0024588811700dd00a600480dc803f) (ReplayFast.packedGroup 6 0x3143e9808f00561d142f983850182011c012867d01260df41e09839214e42b412c840516060c5c01a8a6714c62f3c68e86df2472199ca6080430d7e247c17d8153026a22d430e4035862e0f041be80c5071210d401a8a688127313c6378c7306f25172023c72d0e5e31ba012c02b070a002c2f98025008e60e41cc404784ce0c343a28c4f183a27fc31f89fb06f2608c373821520c6248448f804303fe104c41d88b5030e2964b7080ed090a22ba012c0c50fa6023c133825d0dde009438d871f0efe26441d780bf0d590096015808f16065b2403580c5006a1e54351869d0fa60094259804702c2082c32d402586f21d14391875d004a0ea40238405058250cc48f884d116a5b8432e865703fa1e241b58c6b026a2e22047c02b001604b203fd48500f7247c0394075a29e01ce16098f880d7031400586d507ca092403986d905fa166ca7e892115fe01ac3e9407380160e3c096406f96b602b40b9406b8d760ecc28d405380a6003a034c78f0b6d017e3db800b0f7d016e01c831280b31dac05c403d96da2dbc32c8284807300e437e80c522d600f2021c3eb06f21cfa01cc0430b8a00e2021c5c70b8a16bc8b585b1249a1a9c0d593c5008500e62e3916b0b62534c9e7402fa9a61be2013d77b010d002e3d9800b004e00bc01c404187721cac3b8868b2302582201ccb6d16d600e40c385f316060ee4395831b07be0de43a581d33166614c425886b11f60da421496e101f208ac24286e080732c0c02c831b06f21d2c5b6872b03a6614c4258369168a04cc020402f804e002c06287b3009e00e402f802f0be6009c01c805b00de01a202dc7b3018a002c013803900be016c039806a80b71ecc062800b004e00e402f805a80d7013c32783d718a22e0435b960907c6244c485889522ee48642d7933511c2141c035924f093631246258c4d0d2a15cc2f3987480e7013c1da872f06fa0c6405a86b72c12244c48892ed108a0cf40928561086a18ac5198afe80bf03440c385f3004201cc02f933500f501ce99a8af680731ecc01c80d100424cd459440398f66009c5b883b900721ca4b7c890b22ee2c140d2802680730314005804f007101be1dc872b2df2242c8bb8911109a644402f406980161ecc06280b480b7013c017402780161ecc0138b1701a2008418540278016009c58c402f8e8200e2013c00b15ea002c062805b173a016499a82c1195e087c01b8cc1005e009a02dc04f00b61d04062800b0071016e00587b300b61cac3978c5a80b7002c3d9805b266a238404d806f2df20fa448980691172315c62a98d300c101a61bc8069298901be5d08b83172e115c030c0370731017e1ef810680a30c942a081e506aa08cc463404f8b42000a01cc34f2431009e2069252801723b401381b10016009c06280390c6e013cc2898dd0006519c2b1933500e9013e062916a807303148b58027275a0184005836f071e0314c288039009e0c340288417001e0c34539805f0bce2f8a028c2c11ba5013e01c8027018a5c44027926f30a24eb400586f305d6014410497530c22000c31b4039818a009c005836f071e00e2030c027018a018401381b080a31bcc8fc400b80a2009c005806f018a023c0c38edf00c3614492740518016009c04c400b804e06c400580c511da45ac9a6400b804e097437984c900e65004934800b018a0144a338103004a131c8b58a1880a3497c1d994010e861c6c01384c92dda03143d9858f000655145b585a70b8601fc581872f22aa23ec3e2884300a2075c0308d0d1a1e5a8c1908d0b1d0e303203fcc770e561d9c47d87c522b24c0c62f844518dd01861b988fb11f21f14421884900a250c40eb806111da2f5a030c72f0eee1accc61806080e701cc94a93370d0901ce24c849728cd01be1c2800b91da002c0074039b0a245ac94b841f082e184400182c08017009c264806f11da00e419193ad071e0314039809301420d6403f985122d64cec20f80e9056618440018557058242f424f800b060e40bc21e90cc81430284a31916b01c1024e9b583230b3901ce03788ed00720c8c013807326d61672039d3ad1dbe024c12e86f32f3e0b9a037c02711da01cc062926f275a0c348e6834b001e01bc831819b20d501fe38e968d1dbe01fc95a4073804e4eb412e86f32eb207a40f784c90de6090c1098e6a80730c8c01380c525120ec2013c4090f4a1e9c3d980d7001e0e941d08409080e009caef96b526de22ac05b800928c6519c0378073066d009e1d083a70812101c055802726d6534c95a899b28ce40ec09c8049001200e2013c3a1080e024c05d87b1004d02ee76f899b027102ae1d283a1074e1024203835727de519c02480930f62009c0048edf298e40ecc768139018e072a049c30d00de29ca024c709050d00e60378bb320c1009e203838528c65af41e59741294a02aa00dc01b1f12009c066816b2a0e536489882330072415a013c027065e006c7c490c30822107487a913300923fd405d94490d360b24118820e80931d04197990302ca012480c8187035e04445e98f2702861fbc049955d0fca201c2f9864b02de0a9c1c7840f0f4a098c42d87eb11821efa013c3850272430a00dc01b004e0ac48619133096e107487a87a50f7a00d43db4027804e43841a68086804f1094cb1909680370cbc1c2832f21860ac420883712a8a)))) (q (q (ReplayFast.packedGroup 6 0x10240304041880e018201fd8b30e961cac1dc83df0636614cbe98041109621ac4d883670852045401f81c30c02087440196dd038101862e2800b1709011604c800b008a1be403084090eb64f6c203800f110a0062030c09900160242022c09900164a0c0308045070a518c9d68f12808b1d640309189013223b4005875b024600bc37c804500062c0a030c0990016174404c800b00221c8c03d88ed00c21d6c1c28ac3275a00c41b0409991da014a049c75b001e177409a913b1ff61e94927818d203901ee005963880c302c49a683b0809f015c1e180870766024c10080c701320f145608a1116c22dcc5b78b09118e1d2c1bc8a26806f197c51e920904d9006e00d800b009e088a00dc4a909461a9c007803700c232ac00d805f24f500de00084a9094600dc655828f0952128c53c803700f632d400185dd0952449c2c88cba80f712a403d85bb0d4e4f143ad83dd036632ec62b93e10fda320c48880a3162900de25484af054e039c14784a314f203242f08f2680370a3c25484a314f212bc00d8cbf16422e6c01b8061019217840738f268037000c14784a9094629e405b801b00c217646588591224d02de14784a9094629e400784a9095e0a9c07385e701923c9a05ac059164e2d140a48b36816309749d740af814e0f0c03740ad864606da01ec02b00ed001e003803c8157001c5d94081800e0202053c0070c9d02860038100813b001c636409b800e2fba03ec00700f90266003991c8127001c9a4408f800e4c22044c00712f9017e003805e80ff001c3df407b800e32f203cc00716e101de0038abe80eb001c5834073800e2d22037c007163501ae0038b6680b7001c59d4059800e2db202bc00716e901560038b5e8097001c1eb404780aa23841378b3c8087002c02d403b800e0f6a019caab007200cc57d85e511c22be2019c3c5160a2684019890b229e45dca3e8af52436003a016c00700b1007699a8aae803701846564007803a001c3cb8692800f011c003819d000e45d400b8b6e800f001c8ba801d266a150a003c04b11da45d400e8739266a173421f80af03aa006c0108263000e2cdc04385d911821fac0114021805a2daa003c04b00ae23b41be800700ae0cbc0238b170042008c001859122ea2c342ec80888043001c197804b162e015c010811316190086bff839909de495c02140078042011c1c7800722ae008a003c0070776092418c88fb10ba15ac1cd402186fa001cb56804b0162015a003c01d00020ed41be831900ae0cbc025872f00421b3c03780730e92455c47d88f9120a2174421884910e258341cc840b0de6094c1c28b0307be01ac97b82392dfe42e409981fd000e1e1c01d407386fa0c641c780570096061c39780232ffe0e641f095ab2c1a354442f884d0d3d01be02b804b02260df4197804b071e015cbfc83992ffe008c2c8800305c6128c00e8543132a0e1485f402182264cd45578021157501ae1ef89b080af012c5e5804732da17348ba8739065e1d1402b8b0d0bbe2f6448f88b522ae4554152858f24ae03c2025c01d00a5011e00e8000808700b400b8430806b00e4011401d803a236a013c8e1002d00961868140803b00740128b6b004e01da016c0171651009e01280c51dfe2dac01383cf00720a6436c892b0409009e062926c804b0314013926d005a03140138025001600d46008043008e2fd4b4981dd0825011e3a28025005a0314013803500862fa4c11891f07de2a0c3e98ab70e5a027442683ef0e8a1dbc5fe8757134a15b401c8c0c80871f4c55b86190e8a1dbc5fe837907d65174608804317ea0c5c023865d31961f5447c914f109263e490089b10f121b942ba81fd181248dc606404780f60c5c1f5837928ba304439687450ede213445a875713621e249ff856d2919010e6008bfd07d61f4c55b837928ba3044153872d13821d145fc83232eca0b0c3598b7b181a0b04039813527ce247c4cb815d037a16544268673063900d6012802d0016264a016c0c5004e1f4c0128035008e0f942cd8ab7123e1d140168042808f00d400586d5018a009c3e98eff0d9e0f9457f85f10cd6505c07e8253183500d6062802724da031401387d3004a2adc0698035008e01ac0258bfa80d70de41f5896e809719ac2f8874502e65d9448f973517bd011e06280270fa6009455b80c3008500d606280270fa6009455b8047006a010a023c0c5004e1f4c0128ab70e8a00d4053859a804f009c062878517f25dec01283ec804f1e04062804707ca01ac025802680d76204023c781004a03140238b1708be2aea023c7850f020ecc01280c5008e117c5548aab027201741f5891f12de521455b40478f0a1e041d9802515ea011c0138bf2808f5cd448f83eb06fa25bca428b12808753f4112896e806b0fc4128402580d600ac047802507661e043c283cd160600d403f8086806b021c5ad807900ea2102012c08f005601ac062800b004a00d416181dd2d26010c39683dd17f21acc19187451606104c160943327ce265c242867303ce5a4c1ee9433123e21341538b0306f219043a28b4512da04d42cb80ce80871f4c5ad4035806a031404780252d260f745fc86b3064600ac3a2804306f2328445492388087031404780252d260f74015945d16c500d6062808f004a5a4c1ee8bf90d661f4c01587451a3a48e4037891e804b) (q (ReplayFast.packedGroup 6 0xe64003805f00621b7401c872f0e7e163c0254001801e000401183850272017c0334001800206b401440018046026c0f0800100be00ba000c00f0046026c1c2813904ae000476f94d301060084004807f008100be0078023070a04e401d8029005e3c440d18fd88077017c01183850272433a01cc10500f100c65b9980f00ad00a61d0871d007d008e02f83cb000e00e40088257239a5d0408c84050012003c38e8031004600a201cc3cb0646095c8e69741018e36640bf8029801e00c4a348d451335009e02f81390149009600b80048047021495a402180925abcba7401b8156009a00cd21b0f7a00941cc40178032101c00b83988033011400d401780be23b400b8023007200a4153800f000e000c02287ad0042006434085328043493c4e18030802f008401c8029002e2a641c28bd5264e493c0334021800e009402287412e821e3c01040398086001a014c03900da4c6415380452eb6611cc088181074a270c2d680010d56003cba580310b02551c1cf8532804b0a9c0124021879602b200bc07b027d002e0059332800f4cd40028029000e005c1c782c1004201645b5872b16062dbc59385bb012a512a003c01701222dac00380b4802f005c000402980a20012010c059266a196200bc00500760e3c160921b11c217cc5b58b0300b2003c59b896d12e22dbca08892510e224743e2891f116a10043a5800d06f220a40de8028800f00e400b800711da56440004007802e1d6c01c805f2ce6629c0039846802f005c010805183724934003c3dd000d013e0dc8004809b01cc09a807480971be42fe80008083433c03381991b323c4201fcd99001100de006801e806b002c37c402d800a5f540a3806280531b94395873f0eca13b48ac822b068222c42de401d801e00b40df8029007200d41f8800d157a50cc48e87c522b2007201ac5e9156500b60168ac0805300a401a802d805a00fc2068036807f014c01dc0450016077a01bc06100a500b6029800b008200b201ac8ed0009009e01d801e804701148cd400d800a0f0c043800d2e820ee410083b327660f74246800f004e008c2f492770376284449092ed006a247c45a884d030202b402280210e8600dc5ae872b0ebe104c57f8641054e04d4b7093e706f20dac0de859504420c7201bc0050786021c006848d001e009c0119277123a1f149d885b907665d040c08051031500d63178964804f0eccba08181015a011402f804f0151008e002800d0786021c2468021011a2d12010c03900a5003600283b3001a00840ee800f037e0272010c00d013a0f1400283c3010e008456085b90f561d0c01183c51566176c55e82d30e56097a011c3c5266a301400283c3010e0ee4100802115821d0455593f707d62ae491f8abc801b0f140064021808a1eaa00dc0612ce5004e35b86b500a9003655d80270039001600b80130016001400d805b001a00e401193a300d6114401094db00ea1f241cc40218046003c47185e708de4482009c0050036016c00b8079001a000401080870096029c1be80350046004c04797ff00ea0e6447b87df10be028c0354035814e17648554021800a006c00b802100461d6c3a086ab11ae0484192818b0b960202010c001002e001403c801b00b600fc2c885d9004201ac02f93a280431d244d980550aba1974487857911a61c2cbfd401b802e006c089800e8037005c002801b00161a5c02c401b830e00140474017800a0282009c3dd07c202c2002c00d0036001400d800d00be32dc009801b002e003499994db0046003c0e98af90bce238c9d1846f24f22c02009c01b002e004c000800d0042017ccb693330046074c34b8b028043006c006800587720f9417a800d000a2c0a00dc03f002e094c00683b900362dcc04c8b6b00ba24743e2930316ba1b2c8b487b50041006e00b80130002002c01f8b6b0d2e1eec01040178026000401c801b0026000400b800b274601841cc840d0226258a00dc0130002005c00593a300360e6401f800d0772007c02580390046074c3a0973f00220bdc581401b8026000401a80130002005c0058061073200fc133800d077215a420681132746258c0e98aff1292025c5804017801a326c00683990772036c00b874531c605b4360920f0ca9005e00683b90732003412686e723ce2c12009c01b0026017c05940138d6e00fc00683b900260e6499a801707ca0bd404585bb1651005e2f98b2d00fa005ca1484a9051224445b088b5006e2da441f802304222dca009c6b70772036c4c189870025006e0df800d16d6006c581403f80be00b200dc37903a600fa006c01b001a2384000401b80362c2c00b8b16803700342e38000801b2c5c0578b1d009a0194089801b00de008c3ad88dd0d5601a40068201065901be0578b1d009a2c64089800f00ca15a42c885dd00062bd4049813c803701340578b1d0226006a026cb19161a02bc58e806500de1cac99a8b0b0d824f842dd814912262444011888d116a1d6cc4e843515ea4ffc026858f0fd60cbc2b2855e815f2c5c58c830b00de02bc29685bb03b502be00b80af107e0a92057c01711c200042dd80ca8133021c02f804b015e007a003c00711da017c04c40b1aaa20e62003cb0316d616e45b7812d000a05fc160920f000d0266581896d12e2016458b8b6b025a536c0be83988123011402f919a80f7) (ReplayFast.packedGroup 3 0x240028017001e014c023805f275a01c400d825d05fa0ec4008867f284e064a00cc009000a005c5a5800d80be0082004c009004a015c01e80010009002602f80090f2e001401b800d0002129400c400980be001400b800916e60004161872b15822c24b7b8b688043003401b401d810e50c403a400980120012001c003001e2c2493b8afa801b00140158105010e0f2c00e400b80a6000c007807500162c2400683f105ea3224000803280170e3c002400380a6005c030840d00a6001c00580030069006e00e80768013006c000c009000206e2004c03b001e066c011802700030f7401181390076021c00088ed080a))) (q (ReplayFast.packedGroup 2 0x248445c874f0112002c02681bd084a027c1e3836b0cda0052001c009000a017c01b8003074200341e5807100360bf4008867f059a00b2006c005002e003400c800f010e5314488884d12fd000e02f8009000a00dc007800330e60e8c2434003801200640078021010e5314488890b109a453ca1880028043) (q (ReplayFast.packedGroup 1 0xc02b805d123e21340078073003a0024002838f002e000c02b802b065e017c01e83cb003e0f24432800f00e601741f881bb14220154009891f109a) (ReplayFast.packedGroup 0 0x7000a017c0018009080a00040384009809e000e0048005002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37907 : (runProg 6 (evenMask 217) (s37907,get4 s37907 0) p37907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h64 h78 h91 h96 h106 h109 h111 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s37907 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R Z7290 u111 111),(R u1 Z4 1)⟩,⟨Z935,(R Z4302 u124 124),Z935,Z935⟩,⟨Z1572,(R Z5111 u120 120),Z1572,Z1572⟩,⟨(R u16 Z2467 16),Z6450,(R u16 Z2467 16),(R u16 Z2467 16)⟩⟩,⟨⟨(R u68 Z169 68),Z3642,Z7654,(R u68 Z169 68)⟩,⟨Z1104,(R Z4718 u120 120),Z1104,Z1104⟩,⟨(R u4 Z1836 4),(R Z5419 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2715 u120 120),Z6738,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3862,Z7797,(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2000,(R Z5749 u120 120),Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z6971,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4044 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1418,(R Z4937 u91 91),Z1418,Z1418⟩,⟨Z2224,(R Z6098 u64 64),Z2224,Z2224⟩,⟨Z3197,Z7150,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3495,(R (R Z7396 u64 64) u111 111),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4486,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1617 32),Z5234,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6518,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3721,(R Z7685 u111 111),(R u65 Z212 65)⟩,⟨Z1126,(R (R (R Z4748 u14 14) u78 78) u124 124),Z1126,Z1126⟩,⟨(R u117 Z1903 117),(R (R Z5499 u91 91) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6823,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R (R Z7831 u64 64) u111 111),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R (R Z4840 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R Z7015 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z721,Z4102,Z721,Z721⟩,⟨Z1476,Z4977,Z1476,Z1476⟩,⟨(R u106 Z2269 106),(R Z6166 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3237,Z7182,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,Z7576,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4548,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z1746 106),(R Z5308 u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2613,Z6610,Z2613,Z2613⟩⟩,⟨⟨Z277,Z3762,Z7719,Z277⟩,⟨Z1154,(R (R Z4767 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1945,(R Z5555 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2761 53),Z6872,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z3987 u14 14) u78 78),(R (R Z7850 u64 64) u111 111),(R Z540 u91 91)⟩,⟨Z1315,(R (R Z4870 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2071,Z5966,Z2071,Z2071⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7044,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4173 u120 120),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u32 Z1511 32),Z5024,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2372 u14 14) u45 45),Z6250,(R (R Z2372 u14 14) u45 45),(R (R Z2372 u14 14) u45 45)⟩,⟨Z3317,Z7228,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,Z7633,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1803,Z5361,Z1803,Z1803⟩,⟨Z2668,(R Z6669 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z329,Z3808,(R Z7756 u111 111),Z329⟩,⟨Z1176,(R (R Z4787 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1970,Z5687,Z1970,Z1970⟩,⟨(R u53 Z2818 53),Z6907,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4023 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,(R (R Z4893 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u106 (R Z2184 u105 105) 106),Z6030,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3072,(R Z7115 u111 111),Z3072,Z3072⟩⟩,⟨⟨Z888,(R Z4238 u120 120),Z888,Z888⟩,⟨(R u32 Z1555 32),Z5059,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2410,Z6379,Z2410,Z2410⟩,⟨Z3378,(R Z7254 u111 111),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R Z7340 u111 111),(R u1 Z9 1)⟩,⟨Z944,(R Z4322 u91 91),Z944,Z944⟩,⟨Z1595,(R Z5144 u120 120),Z1595,Z1595⟩,⟨Z2491,Z6478,Z2491,Z2491⟩⟩,⟨⟨(R u68 Z173 68),Z3651,(R Z7659 u64 64),(R u68 Z173 68)⟩,⟨Z1113,(R (R Z4733 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u68 Z1851 68),(R (R Z5428 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z6747 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3868,(R Z7805 u111 111),(R u68 Z379 68)⟩,⟨Z1211,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1211,Z1211⟩,⟨Z2007,(R Z5798 u120 120),Z2007,Z2007⟩,⟨(R u57 Z2916 57),Z6980,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z706 16),(R (R Z4048 u14 14) u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z4948 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6118,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3203,(R Z7160 u111 111),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3503,Z7504,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4502 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5263,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,Z6534,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z219 65),Z3729,Z7691,(R u65 Z219 65)⟩,⟨Z1130,(R (R Z4752 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z5507 u91 91) u124 124),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2745 117),Z6829,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3959 u120 120),(R Z7836 u64 64),(R Z464 u42 42)⟩,⟨(R u121 Z1279 121),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2040,(R Z5860 u124 124),Z2040,Z2040⟩,⟨Z2946,Z7025,Z2946,Z2946⟩⟩,⟨⟨Z742,(R Z4110 u124 124),Z742,Z742⟩,⟨(R Z1495 u125 125),Z4995,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u106 Z2281 106),Z6190,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7203,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3572,Z7586,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4604,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1765,(R Z5315 u91 91),Z1765,Z1765⟩,⟨Z2639,Z6630,Z2639,Z2639⟩⟩,⟨⟨Z301,Z3780,(R Z7726 u64 64),Z301⟩,⟨Z1160,(R (R Z4772 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1952,Z5570,Z1952,Z1952⟩,⟨(R u117 Z2785 117),(R Z6880 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z3991 u14 14) u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1322,(R (R Z4874 u14 14) u78 78),Z1322,Z1322⟩,⟨(R Z2080 u120 120),Z5986,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3002 57),Z7057,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4182,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1525 u14 14),Z5037,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u109 Z2377 109),Z6270,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3339,Z7234,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3614,Z7639,(R u4 Z156 4)⟩,⟨Z1078,(R Z4681 u124 124),Z1078,Z1078⟩,⟨Z1814,Z5371,Z1814,Z1814⟩,⟨Z2675,(R Z6686 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z334,Z3828,(R Z7765 u64 64),Z334⟩,⟨Z1180,(R (R Z4793 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1974,(R Z5699 u124 124),Z1974,Z1974⟩,⟨(R u53 Z2822 53),Z6915,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4028 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1364,(R (R Z4897 u14 14) u78 78),Z1364,Z1364⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨(R Z3077 u64 64),Z7119,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z899,Z4250,Z899,Z899⟩,⟨(R u32 Z1559 32),(R Z5069 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2420,(R Z6398 u64 64),Z2420,Z2420⟩,⟨Z3385,(R Z7262 u111 111),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,(R Z7352 u64 64),(R u1 Z14 1)⟩,⟨Z966,(R (R Z4358 u91 91) u124 124),Z966,Z966⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5183 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2502 u80 80) u111 111),(R Z6490 u64 64),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3680,(R Z7670 u111 111),(R u1 Z180 1)⟩,⟨Z1117,(R (R Z4737 u14 14) u78 78),Z1117,Z1117⟩,⟨(R u68 Z1859 68),(R Z5457 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6767,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R Z7812 u111 111),(R u1 Z392 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4819 u14 14) u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2016,(R Z5813 u120 120),Z2016,Z2016⟩,⟨(R u57 Z2922 57),(R Z6991 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u16 Z710 16),Z4074,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1450,(R Z4957 u91 91),Z1450,Z1450⟩,⟨Z2248,Z6134,Z2248,Z2248⟩,⟨(R Z3207 u125 125),(R Z7170 u111 111),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3528,(R Z7530 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4518,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1698 65),(R Z5294 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6562,Z2598,Z2598⟩⟩,⟨⟨(R Z250 u14 14),Z3745,Z7699,(R Z250 u14 14)⟩,⟨Z1136,(R (R Z4757 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1924,(R Z5529 u124 124),Z1924,Z1924⟩,⟨(R (R u117 Z2752 117) u125 125),Z6839,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z3975 u14 14) u78 78),(R Z7840 u111 111),(R Z487 u78 78)⟩,⟨Z1299,(R (R Z4852 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2046,(R Z5866 u124 124),Z2046,Z2046⟩,⟨(R u57 Z2951 57),(R Z7034 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4126,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R Z1499 u125 125),Z5003,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6210,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7212 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3579,Z7601,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1044,(R Z4612 u124 124),Z1044,Z1044⟩,⟨Z1782,(R Z5325 u91 91),Z1782,Z1782⟩,⟨Z2659,Z6646,Z2659,Z2659⟩⟩,⟨⟨Z306,Z3787,(R Z7732 u64 64),Z306⟩,⟨Z1165,(R (R Z4778 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1961,Z5576,Z1961,Z1961⟩,⟨(R u117 Z2789 117),Z6889,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3996 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1331,Z1331⟩,⟨(R u106 Z2174 106),Z6002,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3012 57),Z7093,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4194 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,(R Z5044 u124 124),Z1544,Z1544⟩,⟨(R u106 Z2385 106),Z6286,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3353,Z7238,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3619,Z7643,(R u68 Z161 68)⟩,⟨Z1088,Z4690,Z1088,Z1088⟩,⟨Z1818,Z5407,Z1818,Z1818⟩,⟨Z2680,(R Z6702 u111 111),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z341 4),Z3833,Z7782,(R u4 Z341 4)⟩,⟨Z1186,(R (R Z4797 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1979,(R Z5721 u120 120),Z1979,Z1979⟩,⟨(R u117 Z2846 117),(R Z6929 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z4035 u14 14) u78 78) u120 120),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u32 Z1395 32),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2196,Z6070,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7126,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z908,Z4272,Z908,Z908⟩,⟨(R u32 Z1563 32),(R Z5073 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2425 u45 45),Z6414,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3413,(R Z7275 u111 111),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7385 u111 111),(R u65 Z20 65)⟩,⟨Z970,(R Z4410 u124 124),Z970,Z970⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5191 u124 124),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6502,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3691,(R Z7677 u64 64),(R u65 Z202 65)⟩,⟨Z1122,(R (R Z4744 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u68 Z1864 68),(R Z5493 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6819,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3880,(R Z7820 u111 111),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,(R Z5848 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2929 57),(R Z7008 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z714 16),Z4088,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1471,Z4968,Z1471,Z1471⟩,⟨(R Z2264 u42 42),Z6150,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3232 u64 64),Z7176,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3536,(R Z7556 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4539 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨Z2608,(R Z6589 u111 111),Z2608,Z2608⟩⟩,⟨⟨Z264,Z3756,(R Z7704 u64 64),Z264⟩,⟨Z1146,(R (R Z4763 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1935,(R Z5538 u120 120),Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R Z6862 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z515,(R (R Z3982 u14 14) u78 78),(R Z7845 u64 64),Z515⟩,⟨Z1309,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1309,Z1309⟩,⟨Z2058,Z5923,Z2058,Z2058⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7040,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z757 u111 111),Z4154,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1504 32),(R Z5008 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2348,Z6226,Z2348,Z2348⟩,⟨(R (R Z3313 u96 96) u124 124),Z7223,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3586,(R Z7622 u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z4660 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,Z5333,Z1790,Z1790⟩,⟨Z2663,Z6658,Z2663,Z2663⟩⟩,⟨⟨Z321,Z3799,(R Z7747 u64 64),Z321⟩,⟨Z1172,(R (R Z4782 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1965,Z5586,Z1965,Z1965⟩,⟨(R u53 Z2808 53),(R Z6900 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4013 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R (R Z4889 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u106 Z2178 106),(R Z6017 u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3036 121),Z7109,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z879,Z4226,Z879,Z879⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5053 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2406,Z6362,Z2406,Z2406⟩,⟨Z3372,(R Z7247 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3635,Z7648,(R u68 Z165 68)⟩,⟨Z1098,(R Z4698 u124 124),Z1098,Z1098⟩,⟨(R u4 Z1828 4),(R Z5414 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2690,(R Z6730 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3858,(R Z7788 u111 111),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1195,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1195,Z1195⟩,⟨Z1985,(R Z5739 u120 120),Z1985,Z1985⟩,⟨Z2878,(R Z6958 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u32 Z1401 32),(R Z4906 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2210,Z6082,Z2210,Z2210⟩,⟨(R Z3181 u64 64),(R Z7136 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z915,Z4296,Z915,Z915⟩,⟨Z1567,Z5087,Z1567,Z1567⟩,⟨(R u16 Z2458 16),Z6426,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3420,(R Z7282 u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,(R (R Z7291 u64 64) u111 111),(R u1 Z5 1)⟩,⟨Z938,(R Z4303 u124 124),Z938,Z938⟩,⟨Z1573,Z5114,Z1573,Z1573⟩,⟨(R u16 Z2469 16),Z6454,(R u16 Z2469 16),(R u16 Z2469 16)⟩⟩,⟨⟨(R u68 Z170 68),Z3644,Z7656,(R u68 Z170 68)⟩,⟨Z1105,(R Z4719 u120 120),Z1105,Z1105⟩,⟨(R u4 Z1837 4),(R Z5420 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u124 124),Z6740,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3863,(R Z7800 u111 111),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2001,(R Z5750 u124 124),Z2001,Z2001⟩,⟨(R Z2884 u64 64),Z6972,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4045 u14 14) u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R (R Z1441 u91 91) u96 96),Z4938,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2225,Z6102,Z2225,Z2225⟩,⟨Z3198,(R Z7151 u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7397 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4490,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5247,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6522 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R (R Z7686 u64 64) u111 111),(R u65 Z213 65)⟩,⟨Z1127,(R (R Z4749 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5501 u91 91),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2741 117),(R Z6826 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z436 u105 105),Z3885,(R Z7832 u64 64),(R Z436 u105 105)⟩,⟨(R u121 Z1268 121),(R (R Z4842 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2032,Z5856,Z2032,Z2032⟩,⟨(R u121 Z2938 121),(R Z7021 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z723,Z4104,Z723,Z723⟩,⟨Z1479,Z4978,Z1479,Z1479⟩,⟨(R u106 Z2270 106),Z6170,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3242,(R Z7185 u111 111),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3564,(R Z7577 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨(R u106 Z1752 106),(R Z5309 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2623,(R Z6618 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R Z279 u78 78),Z3763,(R Z7720 u111 111),(R Z279 u78 78)⟩,⟨Z1155,(R (R Z4768 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1947,(R Z5556 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2762 53),(R Z6873 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z541,(R (R Z3988 u14 14) u78 78),(R Z7851 u64 64),Z541⟩,⟨Z1317,(R (R Z4871 u14 14) u78 78),Z1317,Z1317⟩,⟨(R Z2077 u120 120),Z5974,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2999,Z7047,Z2999,Z2999⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R Z4174 u120 120),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨(R u32 Z1513 32),(R Z5025 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2374 u14 14) u42 42),Z6254,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3323,Z7229,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3596,Z7634,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4677 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1805,Z5366,Z1805,Z1805⟩,⟨Z2671,(R Z6670 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z330,Z3823,(R Z7758 u64 64),Z330⟩,⟨Z1177,(R (R Z4788 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1971,Z5693,Z1971,Z1971⟩,⟨(R u53 Z2819 53),Z6908,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4024 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1349,Z1349⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6034,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨(R Z3073 u64 64),Z7116,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z890,(R Z4239 u120 120),Z890,Z890⟩,⟨(R u32 Z1556 32),Z5062,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2411,Z6382,Z2411,Z2411⟩,⟨Z3380,(R Z7256 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3446,Z7341,(R u1 Z11 1)⟩,⟨Z950,(R Z4342 u91 91),Z950,Z950⟩,⟨Z1599,Z5147,Z1599,Z1599⟩,⟨Z2492,(R Z6481 u111 111),Z2492,Z2492⟩⟩,⟨⟨(R u68 Z174 68),Z3672,Z7663,(R u68 Z174 68)⟩,⟨Z1114,(R (R Z4734 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u68 Z1853 68),(R Z5429 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6752,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3873,Z7806,(R Z384 u80 80)⟩,⟨(R Z1229 u96 96),(R (R Z4814 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2009,(R Z5803 u120 120),Z2009,Z2009⟩,⟨(R u57 Z2917 57),(R Z6981 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z707 16),Z4058,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z4949 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2238 u105 105) u111 111),Z6122,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3204,Z7161,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z7506,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4506,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1663 1),(R Z5264 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6538,Z2581,Z2581⟩⟩,⟨⟨Z225,Z3730,(R Z7694 u111 111),Z225⟩,⟨Z1131,(R (R (R Z4753 u14 14) u78 78) u91 91),Z1131,Z1131⟩,⟨(R u117 Z1913 117),Z5521,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2747 117),Z6830,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z3963 u124 124),(R Z7837 u111 111),(R (R Z466 u14 14) u42 42)⟩,⟨(R u121 Z1280 121),(R (R Z4847 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,(R Z5861 u124 124),Z2042,Z2042⟩,⟨(R u57 Z2947 57),(R Z7026 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z743,(R Z4112 u124 124),Z743,Z743⟩,⟨(R Z1496 u125 125),Z4996,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2293 u124 124),Z6194,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3259 u125 125),Z7204,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3574,(R Z7587 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),(R Z4606 u120 120),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1770,(R Z5316 u91 91),Z1770,Z1770⟩,⟨Z2645,Z6634,Z2645,Z2645⟩⟩,⟨⟨Z302,Z3783,(R Z7729 u64 64),Z302⟩,⟨Z1161,(R (R Z4773 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1954,Z5571,Z1954,Z1954⟩,⟨(R u117 Z2786 117),(R (R Z6882 u64 64) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z546,(R (R (R Z3992 u14 14) u78 78) u91 91),Z546,Z546⟩,⟨Z1325,(R (R Z4875 u14 14) u78 78),Z1325,Z1325⟩,⟨(R Z2081 u120 120),Z5990,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3003 57),Z7066,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4186,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,(R Z5038 u120 120),Z1531,Z1531⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6274,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3341,(R Z7235 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3615,(R Z7640 u111 111),(R u4 Z157 4)⟩,⟨Z1079,(R Z4682 u124 124),Z1079,Z1079⟩,⟨Z1815,(R Z5386 u120 120),Z1815,Z1815⟩,⟨Z2677,(R Z6690 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z335 4),Z3829,(R (R Z7767 u64 64) u111 111),(R u4 Z335 4)⟩,⟨Z1181,(R (R Z4794 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1975,(R Z5705 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z6916 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4032 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1366,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1366,Z1366⟩,⟨Z2190,Z6054,Z2190,Z2190⟩,⟨(R Z3078 u64 64),Z7121,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z901,(R Z4254 u91 91),Z901,Z901⟩,⟨(R u32 Z1560 32),(R Z5070 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2421,Z6402,Z2421,Z2421⟩,⟨Z3386,Z7263,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R Z7361 u64 64),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z4362 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5186,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2503 u80 80) u111 111),(R Z6491 u64 64),(R (R Z2503 u80 80) u111 111),(R (R Z2503 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3683,(R Z7672 u64 64),(R u1 Z186 1)⟩,⟨Z1118,(R (R Z4739 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u68 Z1860 68),(R (R Z5460 u91 91) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z6800,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R Z7814 u64 64),(R u1 Z398 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4820 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2022,Z5838,Z2022,Z2022⟩,⟨(R u57 Z2926 57),(R Z6998 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 Z711 16),Z4078,(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1461,(R Z4961 u91 91),Z1461,Z1461⟩,⟨Z2249,Z6138,Z2249,Z2249⟩,⟨(R Z3208 u125 125),(R (R Z7171 u64 64) u111 111),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,Z7533,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4526,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1706 u105 105),Z5298,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2599,(R Z6566 u64 64),Z2599,Z2599⟩⟩,⟨⟨Z251,Z3749,Z7701,Z251⟩,⟨Z1137,(R (R Z4759 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1928,Z5530,Z1928,Z1928⟩,⟨Z2753,(R Z6847 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z493,(R (R Z3976 u14 14) u78 78),(R (R Z7841 u64 64) u111 111),Z493⟩,⟨Z1300,(R (R Z4853 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2047,(R Z5867 u124 124),Z2047,Z2047⟩,⟨(R u57 Z2953 57),(R (R Z7035 u64 64) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4142,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1500,Z5005,Z1500,Z1500⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6214,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3293,Z7215,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3581,(R Z7604 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),Z4650,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,(R Z5326 u91 91),Z1787,Z1787⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z315,Z3789,Z7734,Z315⟩,⟨Z1166,(R (R Z4779 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1962,(R Z5582 u120 120),Z1962,Z1962⟩,⟨(R Z2805 u120 120),Z6892,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4002 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1335,Z1335⟩,⟨(R u106 Z2175 106),Z6006,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3013 57),Z7095,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4198,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5046,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u106 Z2386 106),Z6350,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3355,Z7242,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3620,Z7644,(R u68 Z162 68)⟩,⟨Z1090,Z4692,Z1090,Z1090⟩,⟨(R u4 Z1822 4),(R Z5408 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,(R (R Z6706 u64 64) u111 111),Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3837,Z7783,(R u16 (R u4 Z345 4) 16)⟩,⟨(R u32 Z1187 32),(R (R Z4798 u14 14) u78 78),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1981,Z5723,Z1981,Z1981⟩,⟨(R u117 Z2847 117),Z6930,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u45 45),(R (R (R Z4036 u14 14) u78 78) u120 120),(R (R Z622 u14 14) u45 45),(R (R Z622 u14 14) u45 45)⟩,⟨Z1398,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1398,Z1398⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨Z3158,(R Z7127 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z911,Z4278,Z911,Z911⟩,⟨Z1564,Z5074,Z1564,Z1564⟩,⟨Z2454,Z6418,Z2454,Z2454⟩,⟨Z3415,Z7279,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7387 u64 64),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4414,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1611 32),(R Z5193 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6506,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3692,(R Z7681 u64 64),(R u65 Z206 65)⟩,⟨Z1123,(R (R Z4745 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1871,(R Z5494 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2736 53),Z6820,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3881,Z7821,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R (R Z4824 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2027 u111 111),(R Z5849 u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2930 121),Z7009,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z715 16),Z4094,(R u16 Z715 16),(R u16 Z715 16)⟩,⟨Z1472,Z4970,Z1472,Z1472⟩,⟨(R Z2266 u42 42),Z6154,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3233 u64 64),Z7177,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3540,(R Z7560 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4540 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1736 u42 42),(R Z5303 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2609,Z6594,Z2609,Z2609⟩⟩,⟨⟨Z270,Z3758,Z7706,Z270⟩,⟨Z1150,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1150,Z1150⟩,⟨Z1937,(R Z5539 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z6863,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,(R (R Z3984 u14 14) u78 78),(R (R Z7847 u64 64) u111 111),Z517⟩,⟨Z1310,(R (R Z4857 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2061,Z5954,Z2061,Z2061⟩,⟨(R u121 Z2979 121),Z7041,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),Z4162,(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1505,(R Z5009 u124 124),Z1505,Z1505⟩,⟨Z2362,(R Z6230 u64 64),Z2362,Z2362⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7224 u111 111),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R Z7626 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),Z4666,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1793,Z5338,Z1793,Z1793⟩,⟨Z2665,(R Z6661 u111 111),Z2665,Z2665⟩⟩,⟨⟨Z322,Z3801,Z7749,Z322⟩,⟨Z1173,(R (R Z4783 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨(R u53 Z2809 53),Z6901,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z4014 u14 14) u78 78),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1339,(R (R (R Z4890 u14 14) u78 78) u120 120),Z1339,Z1339⟩,⟨(R u106 Z2180 106),(R Z6018 u111 111),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z3037 121),Z7111,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z882,Z4230,Z882,Z882⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5054 u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2407,Z6370,Z2407,Z2407⟩,⟨Z3373,Z7248,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3637,(R Z7649 u111 111),(R u68 Z166 68)⟩,⟨Z1100,(R Z4699 u124 124),Z1100,Z1100⟩,⟨(R u4 Z1831 4),(R Z5415 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,Z6734,Z2696,Z2696⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3859,Z7792,(R u16 (R u4 Z352 4) 16)⟩,⟨(R u32 Z1196 32),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1986,Z5745,Z1986,Z1986⟩,⟨(R Z2880 u64 64),Z6964,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z639,(R (R (R Z4040 u14 14) u78 78) u124 124),Z639,Z639⟩,⟨Z1404,(R Z4917 u120 120),Z1404,Z1404⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨(R Z3182 u64 64),Z7139,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z916,(R Z4297 u120 120),Z916,Z916⟩,⟨Z1568,(R Z5088 u91 91),Z1568,Z1568⟩,⟨Z2459,Z6430,Z2459,Z2459⟩,⟨Z3422,(R Z7284 u111 111),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,(R Z7292 u64 64),(R u1 Z6 1)⟩,⟨Z940,Z4306,Z940,Z940⟩,⟨Z1593,(R Z5134 u120 120),Z1593,Z1593⟩,⟨(R u16 Z2472 16),Z6462,(R u16 Z2472 16),(R u16 Z2472 16)⟩⟩,⟨⟨(R u68 Z171 68),Z3645,(R Z7657 u111 111),(R u68 Z171 68)⟩,⟨Z1107,(R Z4722 u124 124),Z1107,Z1107⟩,⟨(R u4 Z1838 4),(R Z5422 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6742,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3864,Z7801,(R u68 Z372 68)⟩,⟨Z1205,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1205,Z1205⟩,⟨Z2003,(R Z5751 u124 124),Z2003,Z2003⟩,⟨(R Z2885 u64 64),Z6976,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4046 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z4941,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨Z3199,(R Z7157 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3500,Z7495,(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z4498 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5251,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2560,Z6526,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3726,(R Z7687 u64 64),(R u65 Z214 65)⟩,⟨Z1128,(R (R Z4750 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u117 Z1907 117),(R (R Z5504 u91 91) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),Z6827,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,Z3886,Z7833,Z440⟩,⟨(R u121 Z1270 121),(R (R Z4843 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,(R Z5858 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z7023,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z724,(R Z4106 u120 120),Z724,Z724⟩,⟨Z1485,Z4991,Z1485,Z1485⟩,⟨(R u106 Z2272 106),Z6178,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3244,Z7186,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3566,Z7582,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4598,Z1023,Z1023⟩,⟨(R u106 Z1755 106),(R Z5310 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2634,Z6622,Z2634,Z2634⟩⟩,⟨⟨(R Z280 u78 78),Z3776,(R Z7722 u64 64),(R Z280 u78 78)⟩,⟨Z1157,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1157,Z1157⟩,⟨Z1948,Z5557,Z1948,Z1948⟩,⟨(R u53 Z2763 53),(R Z6877 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z3989 u14 14) u78 78) u91 91),(R (R Z7852 u64 64) u111 111),(R Z543 u91 91)⟩,⟨Z1319,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1319,Z1319⟩,⟨Z2078,Z5978,Z2078,Z2078⟩,⟨(R u57 Z3000 57),Z7051,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R Z4175 u120 120),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨(R u32 Z1515 32),(R Z5026 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6262,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3331,Z7231,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3601,Z7635,(R u4 Z154 4)⟩,⟨Z1070,(R Z4678 u120 120),Z1070,Z1070⟩,⟨Z1808,Z5368,Z1808,Z1808⟩,⟨Z2672,(R Z6678 u111 111),Z2672,Z2672⟩⟩,⟨⟨Z332,Z3826,(R Z7760 u111 111),Z332⟩,⟨Z1178,(R (R Z4790 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1972,(R Z5695 u124 124),Z1972,Z1972⟩,⟨(R u53 Z2820 53),Z6911,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4025 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1358,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1358,Z1358⟩,⟨(R u106 (R Z2186 u105 105) 106),Z6038,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R Z3074 u64 64),(R Z7117 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z895,(R Z4242 u124 124),Z895,Z895⟩,⟨(R u32 Z1557 32),Z5064,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2418,Z6386,Z2418,Z2418⟩,⟨Z3382,Z7259,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R Z7342 u64 64),(R u1 Z12 1)⟩,⟨Z956,(R (R Z4354 u91 91) u120 120),Z956,Z956⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5161 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2494,Z6486,Z2494,Z2494⟩⟩,⟨⟨Z175,Z3675,(R Z7666 u64 64),Z175⟩,⟨Z1115,(R (R Z4735 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u68 Z1854 68),(R (R Z5450 u91 91) u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),(R Z6761 u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z3874,(R Z7807 u64 64),Z387⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4815 u14 14) u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2010,(R Z5807 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z6986,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z708 16),(R Z4062 u91 91),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R (R Z1446 u96 96) u124 124),Z4951,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2241 u105 105) u111 111),Z6126,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R Z3205 u125 125),(R Z7162 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R Z7511 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4510,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u1 Z1666 1),Z5266,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2582,Z6546,Z2582,Z2582⟩⟩,⟨⟨Z228,Z3732,Z7695,Z228⟩,⟨Z1132,(R (R Z4754 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5525,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2748 117),Z6833,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z3973 u14 14) u78 78),Z7838,(R u106 Z476 106)⟩,⟨(R Z1282 u91 91),(R (R Z4848 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2044,Z5862,Z2044,Z2044⟩,⟨(R u57 Z2948 57),(R Z7030 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z745,Z4114,Z745,Z745⟩,⟨(R Z1497 u125 125),Z4997,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2330 109),Z6202,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7205,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3575,(R Z7596 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4607 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1771,(R Z5318 u91 91),Z1771,Z1771⟩,⟨Z2649,Z6638,Z2649,Z2649⟩⟩,⟨⟨Z303,Z3784,(R Z7730 u111 111),Z303⟩,⟨Z1163,(R (R Z4775 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1957,(R Z5574 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2787 117),(R Z6883 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3993 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,(R (R Z4883 u14 14) u78 78),Z1326,Z1326⟩,⟨(R Z2082 u120 120),Z5994,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3010 57),Z7083,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4188,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1533,Z5042,Z1533,Z1533⟩,⟨(R u109 (R u106 Z2380 106) 109),Z6278,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3351,Z7236,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3616,Z7641,(R u4 Z158 4)⟩,⟨Z1082,(R Z4683 u124 124),Z1082,Z1082⟩,⟨Z1816,Z5401,Z1816,Z1816⟩,⟨Z2678,Z6694,Z2678,Z2678⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3830,(R Z7768 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1182,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1182,Z1182⟩,⟨Z1976,Z5707,Z1976,Z1976⟩,⟨(R u117 Z2844 117),Z6920,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z599,(R (R (R Z4033 u14 14) u78 78) u120 120),Z599,Z599⟩,⟨Z1367,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1367,Z1367⟩,⟨Z2193,Z6058,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7122,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z903,Z4258,Z903,Z903⟩,⟨(R u32 Z1561 32),Z5071,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2423 u45 45),Z6406,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3390,(R Z7264 u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R Z7367 u111 111),(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R Z4406 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u32 Z1607 32),(R Z5188 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2504 u80 80) u111 111),Z6494,(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z187 1),Z3684,Z7674,(R u1 Z187 1)⟩,⟨Z1119,(R (R Z4740 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u68 Z1862 68),(R Z5462 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R Z6805 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z402 1),Z3878,(R (R Z7816 u64 64) u111 111),(R u1 Z402 1)⟩,⟨Z1235,(R (R Z4821 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2024 u111 111),(R Z5839 u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2927 57),(R Z7000 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 Z712 16),Z4080,(R u16 Z712 16),(R u16 Z712 16)⟩,⟨Z1469,(R (R Z4963 u91 91) u124 124),Z1469,Z1469⟩,⟨Z2250,Z6142,Z2250,Z2250⟩,⟨(R Z3209 u125 125),(R Z7172 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3531,Z7540,Z35⟩,⟨(R u68 Z1006 68),Z4530,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1712,(R Z5299 u120 120),Z1712,Z1712⟩,⟨Z2602,Z6570,Z2602,Z2602⟩⟩,⟨⟨(R Z254 u14 14),Z3750,(R Z7702 u111 111),(R Z254 u14 14)⟩,⟨Z1141,(R (R Z4761 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1931,Z5533,Z1931,Z1931⟩,⟨(R u53 Z2754 53),(R Z6853 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z512,(R (R Z3977 u14 14) u78 78),(R Z7842 u64 64),Z512⟩,⟨Z1302,(R (R Z4854 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2052,(R (R Z5869 u120 120) u124 124),Z2052,Z2052⟩,⟨(R u57 Z2955 57),(R Z7036 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4143,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 Z1501 32),Z5006,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z6218,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7220,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3583,Z7619,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z4652,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,Z5328,Z1788,Z1788⟩,⟨Z2661,Z6653,Z2661,Z2661⟩⟩,⟨⟨Z316,Z3792,Z7735,Z316⟩,⟨Z1167,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1167,Z1167⟩,⟨Z1963,(R Z5584 u124 124),Z1963,Z1963⟩,⟨Z2806,Z6895,Z2806,Z2806⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4006 u14 14) u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1336,(R (R Z4887 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u106 Z2176 106),Z6010,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3014 57),Z7107,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z859,Z4206,Z859,Z859⟩,⟨(R Z1548 u96 96),(R Z5048 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2388,Z6354,Z2388,Z2388⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3632,Z7645,(R u68 Z163 68)⟩,⟨Z1093,(R Z4695 u120 120),Z1093,Z1093⟩,⟨(R u4 Z1825 4),Z5410,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R Z6710 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z346 4),Z3841,(R Z7784 u111 111),(R u4 Z346 4)⟩,⟨(R u32 Z1190 32),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1982,(R Z5734 u120 120),Z1982,Z1982⟩,⟨(R u117 Z2848 117),(R Z6931 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R (R Z4037 u14 14) u78 78) u124 124),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R u32 Z1399 32),(R (R Z4903 u14 14) u78 78),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2202,Z6077,Z2202,Z2202⟩,⟨(R Z3179 u64 64),Z7131,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z913,Z4290,Z913,Z913⟩,⟨Z1565,(R Z5084 u120 120),Z1565,Z1565⟩,⟨Z2455,Z6422,Z2455,Z2455⟩,⟨Z3417,(R Z7280 u111 111),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7389 u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4470,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z5204 u120 120),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3696,(R Z7682 u111 111),(R u65 Z207 65)⟩,⟨Z1124,(R (R Z4746 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u53 Z1874 53),(R (R Z5495 u91 91) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),Z6821,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R Z7822 u64 64),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R (R Z4825 u14 14) u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2028 u111 111),(R Z5853 u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2932 121),Z7010,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z718,Z4098,Z718,Z718⟩,⟨Z1473,(R Z4975 u120 120),Z1473,Z1473⟩,⟨Z2267,(R Z6158 u111 111),Z2267,Z2267⟩,⟨(R Z3234 u64 64),Z7178,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3543,(R (R Z7565 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4542 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1738 u42 42),(R Z5304 u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2610,Z6602,Z2610,Z2610⟩⟩,⟨⟨(R Z275 u78 78),Z3759,(R Z7709 u111 111),(R Z275 u78 78)⟩,⟨Z1151,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1151,Z1151⟩,⟨Z1939,Z5540,Z1939,Z1939⟩,⟨(R u53 Z2758 53),(R Z6868 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z518,(R (R Z3985 u14 14) u78 78),(R Z7848 u64 64),Z518⟩,⟨Z1311,(R (R Z4858 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2065,Z5958,Z2065,Z2065⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7042,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),Z4166,(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1507,Z5010,Z1507,Z1507⟩,⟨(R (R (R Z2370 u14 14) u42 42) u45 45),Z6238,(R (R (R Z2370 u14 14) u42 42) u45 45),(R (R (R Z2370 u14 14) u42 42) u45 45)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7226 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3591,(R (R Z7631 u64 64) u111 111),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),Z4670,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1799,Z5339,Z1799,Z1799⟩,⟨Z2666,(R Z6662 u111 111),Z2666,Z2666⟩⟩,⟨⟨Z327,Z3803,(R Z7751 u111 111),Z327⟩,⟨Z1174,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1174,Z1174⟩,⟨Z1968,Z5657,Z1968,Z1968⟩,⟨(R u53 Z2810 53),Z6905,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z4015 u14 14) u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1340,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1340,Z1340⟩,⟨(R u106 Z2182 106),Z6022,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3039 121),Z7112,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z885,Z4234,Z885,Z885⟩,⟨Z1553,Z5057,Z1553,Z1553⟩,⟨Z2408,Z6377,Z2408,Z2408⟩,⟨Z3375,Z7250,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3639,Z7650,(R u68 Z167 68)⟩,⟨Z1102,Z4702,Z1102,Z1102⟩,⟨(R u4 Z1833 4),(R Z5416 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6736,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3860,(R Z7794 u111 111),(R u4 Z353 4)⟩,⟨(R u32 Z1197 32),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1995,Z5746,Z1995,Z1995⟩,⟨(R Z2881 u64 64),Z6965,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4041 u14 14) u78 78),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 Z1407 32),Z4920,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2215,(R Z6090 u111 111),Z2215,Z2215⟩,⟨Z3183,Z7143,Z3183,Z3183⟩⟩,⟨⟨Z917,(R Z4298 u120 120),Z917,Z917⟩,⟨Z1569,(R (R Z5098 u91 91) u120 120),Z1569,Z1569⟩,⟨(R u16 Z2461 16),Z6434,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3424,(R Z7286 u64 64),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3441,Z7333,(R u1 Z8 1)⟩,⟨Z941,Z4310,Z941,Z941⟩,⟨Z1594,Z5136,Z1594,Z1594⟩,⟨(R Z2475 u64 64),Z6470,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u68 Z172 68),Z3647,Z7658,(R u68 Z172 68)⟩,⟨Z1110,Z4730,Z1110,Z1110⟩,⟨(R u68 Z1848 68),(R Z5424 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6746,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3866,(R Z7802 u64 64),(R u68 Z373 68)⟩,⟨Z1209,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1209,Z1209⟩,⟨Z2004,Z5752,Z2004,Z2004⟩,⟨(R u57 Z2914 57),(R Z6979 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z705,(R (R Z4047 u14 14) u78 78),Z705,Z705⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z4946,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2236 u105 105) u111 111),Z6114,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3200,Z7159,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3501,Z7502,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4499 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5261,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2575,(R Z6530 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z218 65),Z3727,Z7688,(R u65 Z218 65)⟩,⟨Z1129,(R (R Z4751 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u117 Z1909 117),(R (R Z5506 u91 91) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2744 117),(R Z6828 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3947,(R Z7834 u111 111),(R (R Z462 u14 14) u42 42)⟩,⟨(R u121 Z1271 121),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2038,(R Z5859 u120 120),Z2038,Z2038⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z7024 u111 111),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z731,(R Z4107 u120 120),Z731,Z731⟩,⟨Z1487,Z4993,Z1487,Z1487⟩,⟨(R u106 Z2279 106),Z6182,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3246,(R Z7187 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z7584,Z88⟩,⟨(R u53 Z1027 53),Z4600,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1761,(R Z5311 u124 124),Z1761,Z1761⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z281,Z3778,(R Z7724 u111 111),Z281⟩,⟨Z1158,(R (R Z4770 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1951,(R Z5568 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2784 117),(R Z6878 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z3990 u14 14) u78 78) u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1320,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1320,Z1320⟩,⟨(R Z2079 u120 120),Z5982,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3001 57),Z7056,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z811,(R Z4178 u124 124),Z811,Z811⟩,⟨Z1518,Z5027,Z1518,Z1518⟩,⟨(R u109 Z2376 109),Z6266,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3337,Z7232,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7637,(R u4 Z155 4)⟩,⟨Z1076,(R Z4679 u120 120),Z1076,Z1076⟩,⟨Z1813,(R Z5369 u120 120),Z1813,Z1813⟩,⟨Z2674,Z6682,Z2674,Z2674⟩⟩,⟨⟨Z333,Z3827,(R Z7762 u64 64),Z333⟩,⟨Z1179,(R (R Z4792 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1973,Z5696,Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R Z6914 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4026 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1363,(R (R Z4896 u14 14) u78 78),Z1363,Z1363⟩,⟨(R u106 (R Z2187 u105 105) 106),Z6046,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨(R Z3075 u64 64),Z7118,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z897,Z4246,Z897,Z897⟩,⟨(R u32 Z1558 32),Z5068,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2419,Z6394,Z2419,Z2419⟩,⟨Z3384,Z7261,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,Z7343,(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R (R Z4355 u91 91) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5182,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2497,(R Z6489 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u1 Z176 1),Z3677,Z7667,(R u1 Z176 1)⟩,⟨Z1116,(R (R (R Z4736 u14 14) u78 78) u91 91),Z1116,Z1116⟩,⟨(R u68 Z1857 68),(R Z5452 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6762,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R Z7811 u64 64),(R u1 Z389 1)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z4817 u14 14) u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2013,(R Z5812 u120 120),Z2013,Z2013⟩,⟨(R u57 Z2920 57),(R Z6989 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 Z709 16),Z4066,(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1447,(R Z4952 u91 91),Z1447,Z1447⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R Z3206 u125 125),Z7168,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,(R Z7519 u111 111),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4517,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1689 65),(R Z5281 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6550,Z2585,Z2585⟩⟩,⟨⟨(R Z249 u14 14),Z3743,(R Z7696 u64 64),(R Z249 u14 14)⟩,⟨Z1135,(R (R Z4756 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5528 u120 120),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2751 117),(R Z6838 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z3974 u14 14) u78 78),(R Z7839 u64 64),(R u106 Z482 106)⟩,⟨Z1288,(R (R Z4850 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2045,(R Z5864 u120 120),Z2045,Z2045⟩,⟨(R u57 Z2950 57),(R Z7033 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z748,Z4122,Z748,Z748⟩,⟨(R Z1498 u125 125),(R Z4999 u124 124),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6206,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7209,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3577,Z7599,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4610 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1773,(R (R Z5323 u91 91) u120 120),Z1773,Z1773⟩,⟨Z2658,(R Z6642 u111 111),Z2658,Z2658⟩⟩,⟨⟨Z304,Z3786,(R (R Z7731 u64 64) u111 111),Z304⟩,⟨Z1164,(R (R Z4777 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨(R u117 Z2788 117),Z6884,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z3994 u14 14) u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1328,(R (R Z4884 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u106 Z2173 106),Z5998,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3011 57),Z7089,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4190,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,(R Z5043 u120 120),Z1535,Z1535⟩,⟨(R u109 Z2382 109),(R Z6282 u111 111),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3352,(R Z7237 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3617,(R Z7642 u64 64),(R u68 Z160 68)⟩,⟨Z1087,Z4686,Z1087,Z1087⟩,⟨Z1817,(R Z5404 u120 120),Z1817,Z1817⟩,⟨Z2679,(R Z6698 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z340 4),Z3831,Z7776,(R u4 Z340 4)⟩,⟨(R u32 Z1184 32),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1977,Z5718,Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z6923,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4034 u14 14) u78 78) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1394,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1394,Z1394⟩,⟨Z2194,Z6062,Z2194,Z2194⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7125 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z905,Z4270,Z905,Z905⟩,⟨(R u32 Z1562 32),Z5072,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2424 u45 45),Z6410,(R Z2424 u45 45),(R Z2424 u45 45)⟩,⟨Z3412,(R Z7269 u111 111),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,(R Z7369 u64 64),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z4407 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u32 Z1608 32),(R Z5189 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2505 u80 80) u111 111),Z6498,(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩⟩,⟨⟨(R u1 Z193 1),Z3686,(R Z7675 u111 111),(R u1 Z193 1)⟩,⟨Z1121,(R (R Z4742 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u68 Z1863 68),(R (R Z5490 u91 91) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),Z6818,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R Z7817 u64 64),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2025 u111 111),(R Z5843 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2928 57),(R Z7006 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u16 Z713 16),Z4086,(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1470,Z4967,Z1470,Z1470⟩,⟨Z2252,Z6146,Z2252,Z2252⟩,⟨Z3211,Z7174,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3534,(R Z7554 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4538 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1734 u42 42),(R Z5300 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2607,Z6578,Z2607,Z2607⟩⟩,⟨⟨Z257,Z3754,Z7703,Z257⟩,⟨Z1143,(R (R Z4762 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1933,Z5535,Z1933,Z1933⟩,⟨(R u53 Z2755 53),(R Z6860 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z514,(R (R Z3980 u14 14) u78 78),(R Z7843 u111 111),Z514⟩,⟨Z1305,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1305,Z1305⟩,⟨Z2053,(R Z5871 u120 120),Z2053,Z2053⟩,⟨(R u121 Z2977 121),Z7039,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4146,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 Z1502 32),Z5007,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z6222 u111 111),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7221,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3585,(R Z7620 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4658 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,Z5329,Z1789,Z1789⟩,⟨Z2662,Z6654,Z2662,Z2662⟩⟩,⟨⟨Z317,Z3797,(R Z7740 u64 64),Z317⟩,⟨Z1169,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1169,Z1169⟩,⟨Z1964,(R Z5585 u124 124),Z1964,Z1964⟩,⟨(R u53 Z2807 53),Z6899,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4007 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R (R Z4888 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u106 Z2177 106),Z6014,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3015 57),Z7108,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z864,Z4210,Z864,Z864⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5052 u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),Z6358,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3359,(R Z7245 u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3633,Z7646,(R u68 Z164 68)⟩,⟨Z1097,(R Z4697 u124 124),Z1097,Z1097⟩,⟨(R u4 Z1827 4),(R Z5413 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,Z6725,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z347 4),Z3854,(R Z7786 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1191 32),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1984,Z5737,Z1984,Z1984⟩,⟨(R Z2857 u120 120),Z6953,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z637,(R (R (R Z4038 u14 14) u78 78) u124 124),Z637,Z637⟩,⟨(R u32 Z1400 32),Z4904,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨(R Z3180 u64 64),Z7135,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z914,Z4291,Z914,Z914⟩,⟨Z1566,(R Z5085 u124 124),Z1566,Z1566⟩,⟨Z2456,Z6425,Z2456,Z2456⟩,⟨Z3418,Z7281,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R Z7395 u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4478,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5207,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6514,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3719,(R Z7684 u64 64),(R u65 Z208 65)⟩,⟨Z1125,(R (R (R Z4747 u14 14) u78 78) u120 120),Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R Z5497 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2738 117),Z6822,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R Z7826 u64 64),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R (R Z4838 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2029 u111 111),(R Z5854 u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2934 121),(R Z7013 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z720,Z4100,Z720,Z720⟩,⟨Z1474,(R Z4976 u124 124),Z1474,Z1474⟩,⟨(R Z2268 u42 42),Z6162,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3235 u64 64),Z7179,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,Z7567,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4546,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1743 106),Z5305,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2611,Z6606,Z2611,Z2611⟩⟩,⟨⟨(R Z276 u78 78),Z3761,Z7718,(R Z276 u78 78)⟩,⟨Z1153,(R (R Z4766 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1942,Z5552,Z1942,Z1942⟩,⟨(R u53 Z2760 53),(R Z6871 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z532,(R (R Z3986 u14 14) u78 78),(R Z7849 u111 111),Z532⟩,⟨Z1312,(R (R Z4869 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2067,Z5962,Z2067,Z2067⟩,⟨(R u121 Z2981 121),Z7043,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),Z4167,(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1509,Z5022,Z1509,Z1509⟩,⟨(R (R (R Z2371 u14 14) u42 42) u45 45),Z6242,(R (R (R Z2371 u14 14) u42 42) u45 45),(R (R (R Z2371 u14 14) u42 42) u45 45)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7227,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3593,(R Z7632 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),Z4674,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1802,(R Z5359 u120 120),Z1802,Z1802⟩,⟨Z2667,Z6666,Z2667,Z2667⟩⟩,⟨⟨Z328,Z3806,(R Z7753 u64 64),Z328⟩,⟨Z1175,(R (R Z4785 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1969,(R Z5660 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2817 53),Z6906,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4021 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,(R (R Z4892 u14 14) u78 78),Z1346,Z1346⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z6026 u64 64),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7114,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z887,Z4235,Z887,Z887⟩,⟨(R u32 Z1554 32),(R Z5058 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2409,Z6378,Z2409,Z2409⟩,⟨Z3376,Z7252,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3641,(R Z7651 u64 64),(R u68 Z168 68)⟩,⟨Z1103,(R Z4714 u120 120),Z1103,Z1103⟩,⟨(R u4 Z1834 4),Z5417,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6737,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3861,(R (R Z7795 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1198,(R (R (R Z4807 u14 14) u78 78) u91 91),Z1198,Z1198⟩,⟨Z1998,(R Z5748 u120 120),Z1998,Z1998⟩,⟨Z2882,(R Z6970 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4042 u14 14) u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 Z1412 32),(R Z4933 u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2223,Z6094,Z2223,Z2223⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩,⟨⟨Z922,(R Z4299 u120 120),Z922,Z922⟩,⟨Z1571,(R Z5100 u91 91),Z1571,Z1571⟩,⟨(R u16 Z2463 16),Z6442,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3425,Z7288,Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37907 ok37907)
