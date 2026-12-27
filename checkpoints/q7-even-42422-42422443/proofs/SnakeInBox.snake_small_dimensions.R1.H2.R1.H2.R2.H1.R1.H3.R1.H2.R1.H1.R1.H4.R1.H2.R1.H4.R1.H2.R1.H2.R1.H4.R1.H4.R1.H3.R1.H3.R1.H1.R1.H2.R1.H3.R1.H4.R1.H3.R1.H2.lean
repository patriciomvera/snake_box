import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s25527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886982408585274) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 981902372551442484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065127054) (lf 1130525562998865952) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577798361) (lf 999902482510102566) (lf 16577798361) (lf 16577798361))) (node (node (lf 11476885643) (lf 95665833492508) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 918836586081779770) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 1130531062570352702) (lf 1777753) (lf 1777753)) (lf 3473693)) (node (node (lf 46732801187861) (lf 126452293746716) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 116556554960980) (lf 103916399648923) (lf 103916399648923)) (node (lf 15906676901) (lf 7969714093854136991758) (lf 15906676901) (lf 15906676901)) (lf 3178841)) (node (node (lf 12819112079) (lf 963865983540707374) (lf 12819112079) (lf 12819112079)) (node (lf 5436416071) (lf 138003474382860) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 1044956069896192022) (lf 15906480301) (lf 15906480301)) (lf 102258473926661))) (node (node (node (lf 1597579) (lf 117656804786262) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 125352647884852) (lf 11879653543) (lf 11879653543)) (node (lf 14430150867) (lf 1022425978204897318) (lf 14430150867) (lf 14430150867)) (node (lf 1711436586065756268) (lf 8191291214212866113584) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 112161729937549) (lf 116553870131228) (lf 112161729937549) (lf 112161729937549)) (node (lf 8781505959783715651726) (lf 8486484160886587736122) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12765696389844703002650) (lf 1022439175700070488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309863)) (node (node (lf 14429642899) (lf 963864884029079596) (lf 14429642899) (lf 14429642899)) (node (lf 12819325103) (lf 117656066588758) (lf 12819325103) (lf 12819325103)) (node (lf 1908841) (lf 5903633724897170210836) (lf 1908841) (lf 1908841)) (lf 3375461)) (node (node (lf 999903581619568782) (lf 918829989817319470) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 990910675612794906) (lf 974965) (lf 974965)) (lf 9060614172))) (node (node (node (lf 139269) (lf 8456503303) (lf 139269) (lf 139269)) (node (lf 12550774955) (lf 981896874993221686) (lf 12550774955) (lf 12550774955)) (node (lf 14564368595) (lf 124807187726392) (lf 14564368595) (lf 14564368595)) (node (lf 3547567) (lf 120959031279678) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 102262903357468) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 102263038115898) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 846761401736445964) (lf 1826911) (lf 1826911)) (lf 3178809)) (node (node (lf 14563877015) (lf 954857687324721196) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 125352782102624) (lf 1597507) (lf 1597507)) (node (lf 811083) (lf 6789194534027151147028) (lf 811083) (lf 811083)) (lf 3457393)) (node (node (lf 11476967587) (lf 95665833902126) (lf 11476967587) (lf 11476967587)) (node (lf 1495254455284244492) (lf 1022431474689376278) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 2023651) (lf 8191147090228696973344) (lf 2023651) (lf 2023651)) (lf 918829986595848197))) (node (node (node (lf 1646737) (lf 94561624227868) (lf 1646737) (lf 1646737)) (node (lf 95119232770189) (lf 119855089664054) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748167) (lf 14765490275) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 990906279982137406) (lf 3293455) (lf 3293455))) (node (node (lf 7674638256168252850316) (lf 119853210615836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 112158508449868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1585320401457250336) (lf 936852085981970444) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511)) (node (node (lf 14698111115) (lf 94566322274348) (lf 14698111115) (lf 14698111115)) (node (lf 125358554317000) (lf 124805710831654) (lf 125358554317000) (lf 125358554317000)) (node (lf 2056363) (lf 8191291198819703324692) (lf 2056363) (lf 2056363)) (lf 3473789)) (node (node (lf 125905692598437) (lf 102261024309300) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027415751) (lf 138003474497562) (lf 14027415751) (lf 14027415751)) (node (lf 7852433461) (lf 999920074293493792) (lf 7852433461) (lf 7852433461)) (lf 126450682724357)))) (node (node (node (node (lf 155655) (lf 1035930177937129530) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 117656200593460) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 1022418281489170468) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443580633) (lf 990906278371524646) (lf 16443580633) (lf 16443580633))) (node (node (lf 24740957888523) (lf 112155286732828) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637904994319) (lf 8486457139288823463994) (lf 34637904994319) (lf 34637904994319)) (node (lf 103971162662587912732344344) (lf 138003474858054) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211553)) (node (node (lf 83418980840616371656237060) (lf 783720896786710572) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029082) (lf 8412697199984778100822) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563847118798886) (lf 7674638246268285353998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067)) (node (node (lf 12819062935) (lf 95665028251694) (lf 12819062935) (lf 12819062935)) (node (lf 7047094345) (lf 1022408384407977998) (lf 7047094345) (lf 7047094345)) (node (lf 8523751535) (lf 8191075029336124031002) (lf 8523751535) (lf 8523751535)) (lf 116553869918213))) (node (node (node (lf 873787397950750854) (lf 119855827910746) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416524453) (lf 126452293746740) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 1022439172344627238) (lf 14698602707) (lf 14698602707)) (node (lf 1711436586065756268) (lf 972880885953790008) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1215997189231337478) (lf 125351036895260) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 62125695688749) (lf 1026922976333529146) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610379350171) (lf 138003609256030) (lf 122610379350171) (lf 122610379350171)) (lf 3522861)) (node (node (lf 2214797335) (lf 94566456148012) (lf 2214797335) (lf 2214797335)) (node (lf 1564861) (lf 119854284406874) (lf 1564861) (lf 1564861)) (node (lf 15638257865) (lf 846761402273316884) (lf 15638257865) (lf 15638257865)) (lf 3424615)) (node (node (lf 53328528777233) (lf 954858786970566702) (lf 53328528777233) (lf 53328528777233)) (node (lf 13758980291) (lf 1022435872601735188) (lf 13758980291) (lf 13758980291)) (node (lf 974947) (lf 6789140497428692369440) (lf 974947) (lf 974947)) (lf 9060728860))) (node (node (node (lf 204817) (lf 125353386279012) (lf 204817) (lf 204817)) (node (lf 11745452171) (lf 116554675683382) (lf 11745452171) (lf 11745452171)) (node (lf 14564368533) (lf 124809335210040) (lf 14564368533) (lf 14564368533)) (node (lf 3227913) (lf 120959568150598) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 112158508154908) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 963882476886474828) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451415) (lf 6493974566855176880140) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 14563942553) (lf 8412679162496524402732) (lf 14563942553) (lf 14563942553)) (node (lf 14161600707) (lf 8322416736) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 7969822183543728963604) (lf 1958125) (lf 1958125)) (lf 3391859)) (node (node (lf 12013887651) (lf 1035923579323858990) (lf 12013887651) (lf 12013887651)) (node (lf 121509793849485) (lf 1022439171270885398) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 855787294031331360) (lf 2056403) (lf 2056403)) (lf 1026916379263352837))) (node (node (node (lf 900812294652559494) (lf 981879282806915100) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 103915728511117) (lf 7516979254) (lf 103915728511117) (lf 103915728511117)) (node (lf 135804250415303) (lf 122058407960670) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 999920076306759742) (lf 3227925) (lf 3227925))) (node (node (lf 1812127763) (lf 119855089664028) (lf 1812127763) (lf 1812127763)) (node (lf 1405154423445192728) (lf 963886876946251860) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 811043) (lf 990896381021896716) (lf 811043) (lf 811043)) (lf 3178833)) (node (node (lf 18143888236565) (lf 1026915281496997932) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821732469624815622) (lf 1022401787203895308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194661) (lf 990876590483390486) (lf 7584194661) (lf 7584194661)) (lf 3383707)) (node (node (lf 125355869642914) (lf 102263037575220) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730823) (lf 1022418281220735008) (lf 16040730823) (lf 16040730823)) (node (lf 8523800679) (lf 120958896865316) (lf 8523800679) (lf 8523800679)) (lf 8456142853)))) (node (node (node (node (lf 286739) (lf 102263642095674) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 119854284357684) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461164236816) (lf 1022425978070679588) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15638143161) (lf 8560118009296671146032) (lf 15638143161) (lf 15638143161))) (node (node (lf 81000834017453136398098436) (lf 6442876956) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91277957943849737030778894) (lf 8043744288718243676218) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564384981) (lf 1130522267685158992) (lf 14564384981) (lf 14564384981)) (lf 3178789)) (node (node (lf 14228324501) (lf 783720901484331052) (lf 14228324501) (lf 14228324501)) (node (lf 12685107373) (lf 1026938369496318038) (lf 12685107373) (lf 12685107373)) (node (lf 135805324288167) (lf 990896381156114446) (lf 135805324288167) (lf 135805324288167)) (lf 3539291)) (node (node (lf 14966841499) (lf 8043618181331607306286) (lf 14966841499) (lf 14966841499)) (node (lf 14564270279) (lf 124807187382286) (lf 14564270279) (lf 14564270279)) (node (lf 8523735087) (lf 855787293628678170) (lf 8523735087) (lf 8523735087)) (lf 6442680325))) (node (node (node (lf 122887) (lf 119855089664005) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 963872580610506806) (lf 15637881001) (lf 15637881001)) (node (lf 14698569875) (lf 1130507971886301232) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902398014) (lf 990896383974686776) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1171595) (lf 8456159260) (lf 1171595) (lf 1171595)) (node (lf 11879702697) (lf 102263037886522) (lf 11879702697) (lf 11879702697)) (node (lf 9224371956933029609626) (lf 990869992742436876) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244337)) (node (node (lf 3825410069) (lf 837764097012875308) (lf 3825410069) (lf 3825410069)) (node (lf 1548473) (lf 1026940570264436826) (lf 1548473) (lf 1548473)) (node (lf 1049465172316979368) (lf 6789122476433113088020) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309929)) (node (node (lf 1297089471455658000) (lf 963865986091106350) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1794251) (lf 1022405086409916438) (lf 1794251) (lf 1794251)) (node (lf 679987) (lf 7969741125347505913888) (lf 679987) (lf 679987)) (lf 954857684640038917))) (node (node (node (lf 598057) (lf 126452293746693) (lf 598057) (lf 598057)) (node (lf 1417261) (lf 117654187327542) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 124807321976894) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 999913479102775376) (lf 3178765) (lf 3178765))) (node (node (lf 11879456911) (lf 116556554731548) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530132) (lf 981896875395989580) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827031) (lf 990879888347234316) (lf 1827031) (lf 1827031)) (lf 3506491)) (node (node (lf 50029725442067) (lf 963864886713696300) (lf 50029725442067) (lf 50029725442067)) (node (lf 14295867593) (lf 1035953267077333092) (lf 14295867593) (lf 14295867593)) (node (lf 1941675) (lf 936852086518841364) (lf 1941675) (lf 1941675)) (lf 3252619)) (node (node (lf 55528357404707) (lf 95665968349230) (lf 55528357404707) (lf 55528357404707)) (node (lf 130306960662733) (lf 1022408385213284378) (lf 130306960662733) (lf 130306960662733)) (node (lf 1728691) (lf 999902482107449376) (lf 1728691) (lf 1728691)) (lf 3624304645))) (node (node (node (lf 1812062219) (lf 94566456066076) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 125352782102582) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 1022431477373730878) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211543) (lf 990910679236673616) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 7516979228) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1026937269984690260) (lf 1531963) (lf 1531963)) (node (lf 1859747) (lf 999920072951316492) (lf 1859747) (lf 1859747)) (lf 3375445)) (node (node (lf 1279038238836817932) (lf 94566456721452) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503794375) (lf 1022413881831981068) (lf 15503794375) (lf 15503794375)) (node (lf 8389501029) (lf 990888685111476246) (lf 8389501029) (lf 8389501029)) (lf 3506559)) (node (node (lf 88858040197222780681601030) (lf 112158508154932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730767) (lf 1022425977802244128) (lf 16040730767) (lf 16040730767)) (node (lf 7986798647) (lf 6789194543922755797030) (lf 7986798647) (lf 7986798647)) (lf 126450682740741)))) (node (node (node (node (lf 1204359) (lf 1035940071326973957) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 7516979252) (lf 3825606697) (lf 3825606697)) (node (lf 1728595) (lf 1022418281623388198) (lf 1728595) (lf 1728595)) (node (lf 1007707) (lf 990896383437815856) (lf 1007707) (lf 1007707))) (node (node (lf 94567664820362) (lf 8321925148) (lf 94567664820362) (lf 94567664820362)) (node (lf 131403384938639) (lf 963872582355566650) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564368537) (lf 1130525566220091472) (lf 14564368537) (lf 14564368537)) (lf 3162407)) (node (node (lf 84023517546404981246148614) (lf 1026915279751774252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 1026938371241181270) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394278) (lf 990906276760911886) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993)) (node (node (lf 14966841487) (lf 837765196524503086) (lf 14966841487) (lf 14966841487)) (node (lf 1908937) (lf 124809334865934) (lf 1908937) (lf 1908937)) (node (lf 62129454063665) (lf 999902481704796186) (lf 62129454063665) (lf 62129454063665)) (lf 125351036682247))) (node (node (node (lf 1171591) (lf 7516979207) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 102262098051126) (lf 3959791659) (lf 3959791659)) (node (lf 12544308436063486623764) (lf 124809335144496) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195139) (lf 999920075904106552) (lf 3195139) (lf 3195139))) (node (node (lf 1140973581) (lf 981886979388424220) (lf 1140973581) (lf 1140973581)) (node (lf 797232803100295312) (lf 1035930177198932026) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510666338508) (lf 7010429357724455305228) (lf 121510666338508) (lf 121510666338508)) (lf 3473717)) (node (node (lf 5973155865) (lf 918828889500385324) (lf 5973155865) (lf 5973155865)) (node (lf 1515697) (lf 119855224062042) (lf 1515697) (lf 1515697)) (node (lf 892971) (lf 7969714097152671875092) (lf 892971) (lf 892971)) (lf 3539307)) (node (node (lf 1319057) (lf 981880384600621102) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 103364160151574) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 846773497706709024) (lf 2007267) (lf 2007267)) (lf 1035922479140667397))) (node (node (node (lf 1384583) (lf 8456634373) (lf 1384583) (lf 1384583)) (node (lf 11068532857727317475340) (lf 117656066375734) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 114361826566224) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 127558114312296) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 1026938369496236060) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 112157703012428) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287299617) (lf 7674638245168773726220) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 10404369013426299748362) (lf 981879285088993324) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 116561924391106) (lf 126452159610982) (lf 116561924391106) (lf 116561924391106)) (node (lf 1958059) (lf 1044938477575929876) (lf 1958059) (lf 1958059)) (lf 3375485)) (node (node (lf 88255274378863047984037892) (lf 7516635188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832738445) (lf 138001327013914) (lf 14832738445) (lf 14832738445)) (node (lf 8389566549) (lf 990900780410650656) (lf 8389566549) (lf 8389566549)) (lf 117653515960325))) (node (node (node (lf 13624254603) (lf 963865983540641820) (lf 13624254603) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 8456634422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798002144061571222) (lf 138003474792510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326231) (lf 1044957174105440350) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 125352647884828) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1026937271595335764) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13134604257418382426148) (lf 990874390923231246) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3490133)) (node (node (lf 14966595739) (lf 95663954493486) (lf 14966595739) (lf 14966595739)) (node (lf 127008023044291) (lf 1022425976460066828) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389500973) (lf 972880883672088598) (lf 8389500973) (lf 8389500973)) (lf 94560953008135)) (node (node (lf 127004935774371) (lf 1026937269984591924) (lf 127004935774371) (lf 127004935774371)) (node (lf 1071978771065159878) (lf 1130522264463933472) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577781975) (lf 990893084231794726) (lf 16577781975) (lf 16577781975)) (lf 918836583665713157))))) (node (node (node (node (node (lf 155653) (lf 102261024309253) (lf 155653) (lf 155653)) (node (lf 1035920284480454790) (lf 117654187327540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1071978770662473870) (lf 1044959918857977888) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007273) (lf 1044938478783889446) (lf 2007273) (lf 2007273))) (node (node (lf 13624369291) (lf 95665967710236) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994347) (lf 918836586887086138) (lf 34637904994347) (lf 34637904994347)) (node (lf 53332287348821) (lf 1022431477910601798) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 83417800140907063963435012) (lf 8322416668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 116556689178708) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041039229092) (lf 990879888481452046) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227993)) (node (node (lf 14966595727) (lf 981880382318624814) (lf 14966595727) (lf 14966595727)) (node (lf 5973286983) (lf 1044959917515800588) (lf 5973286983) (lf 5973286983)) (node (lf 130307430383788) (lf 846764701210902554) (lf 130307430383788) (lf 130307430383788)) (lf 102258473926663))) (node (node (node (lf 1335443) (lf 117656066375685) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 125352782102580) (lf 12416524455) (lf 12416524455)) (node (lf 14698586323) (lf 1022431475763118118) (lf 14698586323) (lf 14698586323)) (node (lf 1711436586065756268) (lf 8191327243009885143088) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1171471) (lf 117653515976732) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 981886980865081402) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12765696389844702937114) (lf 1130525566756962392) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3375405)) (node (node (lf 963853893275631750) (lf 94564442882092) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1564859) (lf 117656200806486) (lf 1564859) (lf 1564859)) (node (lf 62129454243941) (lf 6789077440436839301140) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)) (node (node (lf 999903581619536014) (lf 918829989951537198) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 6107521091) (lf 103364025933844) (lf 6107521091) (lf 6107521091)) (node (lf 958563) (lf 999920073890840602) (lf 958563) (lf 958563)) (lf 8321728517))) (node (node (node (lf 204805) (lf 9060728928) (lf 204805) (lf 204805)) (node (lf 11611234443) (lf 112158508154934) (lf 11611234443) (lf 11611234443)) (node (lf 119311307530389) (lf 138001327259704) (lf 119311307530389) (lf 119311307530389)) (node (lf 3383707) (lf 999903583498125374) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 102263037575196) (lf 3288473613) (lf 3288473613)) (node (lf 3959840803) (lf 954875278705459276) (lf 3959840803) (lf 3959840803)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775)) (lf 3211577)) (node (node (lf 10805780629) (lf 954857687458938924) (lf 10805780629) (lf 10805780629)) (node (lf 1630403) (lf 126451354222688) (lf 1630403) (lf 1630403)) (node (lf 811051) (lf 846773496901402644) (lf 811051) (lf 811051)) (lf 3482023)) (node (node (lf 12013838499) (lf 95665968119854) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 1022435872735952918) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 7674674284960909033504) (lf 2023635) (lf 2023635)) (lf 954858784151683077))) (node (node (node (lf 1384601) (lf 837764092583575580) (lf 1384601) (lf 1384601)) (node (lf 103915460059277) (lf 119855223881782) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311441748119) (lf 15235514556) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 8191291221909447508030) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 1026940568519524380) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 112158642667596) (lf 1515577) (lf 1515577)) (node (lf 827491) (lf 972880883000999948) (lf 827491) (lf 827491)) (lf 3342663)) (node (node (lf 14698373275) (lf 94566456492076) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 16845865059) (lf 1630279) (lf 1630279)) (node (lf 1663147) (lf 990910675210141716) (lf 1663147) (lf 1663147)) (lf 3506557)) (node (node (lf 94569275629730) (lf 1035930175722176564) (lf 94569275629730) (lf 94569275629730)) (node (lf 14966989003) (lf 1022407286104293408) (lf 14966989003) (lf 14966989003)) (node (lf 2007269) (lf 1044956070567280672) (lf 2007269) (lf 2007269)) (lf 7516618757)))) (node (node (node (node (lf 155659) (lf 102262098051077) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 119853210615860) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192777) (lf 103365099675684) (lf 62128917192777) (lf 62128917192777)) (node (lf 1908953) (lf 8191291208715307974694) (lf 1908953) (lf 1908953))) (node (node (lf 42334217805837) (lf 116553870114844) (lf 42334217805837) (lf 42334217805837)) (node (lf 61027123601455) (lf 954865383100809274) (lf 61027123601455) (lf 61027123601455)) (node (lf 12691760790363645214744) (lf 1022439174492110918) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244321)) (node (node (lf 10201768082) (lf 6862972516317008347180) (lf 10201768082) (lf 10201768082)) (node (lf 9224227824150619963546) (lf 981902374027870294) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563297027211302) (lf 990888684574605326) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391835)) (node (node (lf 14966546583) (lf 95665833558062) (lf 14966546583) (lf 14966546583)) (node (lf 7047159881) (lf 1022413881966198798) (lf 7047159881) (lf 7047159881)) (node (lf 7584210991) (lf 7010510430214329516058) (lf 7584210991) (lf 7584210991)) (lf 117653515763717))) (node (node (node (lf 106501) (lf 1026940570868416602) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 8322416692) (lf 15637749925) (lf 15637749925)) (node (lf 14430134467) (lf 1044959919260631078) (lf 14430134467) (lf 14430134467)) (node (lf 208915598835820) (lf 120958897029176) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 11745239183) (lf 126450682740764) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 1035930175722487866) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121510733439131) (lf 127558584336488) (lf 121510733439131) (lf 121510733439131)) (lf 3457327)) (node (node (lf 3825410071) (lf 7896044227642150830124) (lf 3825410071) (lf 3825410071)) (node (lf 1564857) (lf 119855089713242) (lf 1564857) (lf 1564857)) (node (lf 15638257833) (lf 7010456383720266088468) (lf 15638257833) (lf 15638257833)) (lf 3457383)) (node (node (lf 1297054836503805968) (lf 8043744282121173909550) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 14698520779) (lf 124809334915092) (lf 14698520779) (lf 14698520779)) (node (lf 974931) (lf 846766900636844064) (lf 974931) (lf 974931)) (lf 94561490010117))) (node (node (node (lf 335889) (lf 126451354222597) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 116555749425206) (lf 12550758563) (lf 12550758563)) (node (lf 134704738771093) (lf 138003474743352) (lf 134704738771093) (lf 134704738771093)) (node (lf 3260681) (lf 999907981544636486) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 112158642372636) (lf 5436219409) (lf 5436219409)) (node (lf 102266595197074) (lf 963882477960216652) (lf 102266595197074) (lf 102266595197074)) (node (lf 14967070935) (lf 846764700271378444) (lf 14967070935) (lf 14967070935)) (lf 3359035)) (node (node (lf 14564139161) (lf 8486466138791496826924) (lf 14564139161) (lf 14564139161)) (node (lf 14295867587) (lf 8456634464) (lf 14295867587) (lf 14295867587)) (node (lf 1941731) (lf 990893083023835156) (lf 1941731) (lf 1941731)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 1035923580263383086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832771277) (lf 1044959918186889238) (lf 14832771277) (lf 14832771277)) (node (lf 2056371) (lf 936852087324147744) (lf 2056371) (lf 2056371)) (lf 1035923578652311557))) (node (node (node (lf 1138699) (lf 94564442800156) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 8322285622) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441649815) (lf 138003608993886) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277077) (lf 1044956072580546622) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 119855223881756) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423310975000) (lf 981901273442500692) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1876195) (lf 990900779068473356) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 18143888236557) (lf 1035922480751755308) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504451858438) (lf 1022405085738827788) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8389533805) (lf 6789122477532624715798) (lf 8389533805) (lf 8389533805)) (lf 3408255)) (node (node (lf 125355869667493) (lf 963882476215304244) (lf 125355869667493) (lf 125355869667493)) (node (lf 14027382927) (lf 103364831240224) (lf 14027382927) (lf 14027382927)) (node (lf 8523800663) (lf 999902482375884836) (lf 8523800663) (lf 8523800663)) (lf 8456142855)))) (node (node (node (node (lf 548883) (lf 102263642112058) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 119855089664052) (lf 3288670245) (lf 3288670245)) (node (lf 14027432137) (lf 124809335046180) (lf 14027432137) (lf 14027432137)) (node (lf 1108019664322756792) (lf 855787295105073200) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 95117487743115) (lf 125351036878876) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510375) (lf 963872581281824826) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384969) (lf 124809335406672) (lf 14564384969) (lf 14564384969)) (lf 3195173)) (node (node (lf 1237015) (lf 783720901618548780) (lf 1237015) (lf 1237015)) (node (lf 12685099180) (lf 117655261151318) (lf 12685099180) (lf 12685099180)) (node (lf 128108608413863) (lf 8191210130727875624974) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 12819030159) (lf 837765194645454894) (lf 12819030159) (lf 12819030159)) (node (lf 15638012103) (lf 1022421578547707918) (lf 15638012103) (lf 15638012103)) (node (lf 1958119) (lf 936852086921494554) (lf 1958119) (lf 1958119)) (lf 6442680327))) (node (node (node (lf 188423) (lf 119855828140122) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 981886979388424246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1744981) (lf 1022425978875985968) (lf 1744981) (lf 1744981)) (node (lf 14093884496544365527102) (lf 990906279579484216) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11745222795) (lf 918836583665713180) (lf 11745222795) (lf 11745222795)) (node (lf 11879702673) (lf 1026922977944174650) (lf 11879702673) (lf 11879702673)) (node (lf 9224362949183415074970) (lf 5903624713299868942348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260721)) (node (node (lf 5972893717) (lf 837764097147093036) (lf 5972893717) (lf 5972893717)) (node (lf 1548465) (lf 1035947768579670106) (lf 1548465) (lf 1548465)) (node (lf 909421) (lf 846764700808249364) (lf 909421) (lf 909421)) (lf 3342697)) (node (node (lf 1297089471455625232) (lf 963865986225324078) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1663115) (lf 1022408384944848918) (lf 1663115) (lf 1663115)) (node (lf 111830139851395718072385586) (lf 990883188224344096) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94564442800133))) (node (node (node (lf 79791760605869320014184452) (lf 126452897923174) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1026938369496236086) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721043) (lf 138001461510206) (lf 52232775721043) (lf 52232775721043)) (node (lf 3195149) (lf 120960776110168) (lf 3195149) (lf 3195149))) (node (node (lf 14026940559) (lf 116556688949276) (lf 14026940559) (lf 14026940559)) (node (lf 11363716796102272647188) (lf 981896876469731404) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 8191075021639542636556) (lf 53332690018385) (lf 53332690018385)) (lf 3522875)) (node (node (lf 50029725442059) (lf 981879283209945132) (lf 50029725442059) (lf 50029725442059)) (node (lf 15369609417) (lf 125352647983204) (lf 15369609417) (lf 15369609417)) (node (lf 1958115) (lf 972880883537870868) (lf 1958115) (lf 1958115)) (lf 3449251)) (node (node (lf 29140078370853) (lf 117653515976756) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301325) (lf 1022413882771505178) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 1044938478381236256) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102258474123269))) (node (node (node (lf 9597722763) (lf 95661001654300) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 126451354222646) (lf 130304812884109) (lf 130304812884109)) (node (lf 135804116066455) (lf 1130517868430622782) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 999920077514719312) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 8322285596) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 116555749523540) (lf 34638576115739) (lf 34638576115739)) (node (lf 1876069) (lf 1044956069225103372) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 1279039888305586188) (lf 837765192095268910) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127008023060679) (lf 1022418279878557708) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 990893083158052886) (lf 7315693645) (lf 7315693645)) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 112158642372660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729743) (lf 1022431475360464928) (lf 13624729743) (lf 13624729743)) (node (lf 7986667575) (lf 990888686185218086) (lf 7986667575) (lf 7986667575)) (lf 9060614198)))) (node (node (node (node (lf 1335431) (lf 112158508154885) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 8322285620) (lf 7046832169) (lf 7046832169)) (node (lf 5839167571) (lf 103365233893414) (lf 5839167571) (lf 5839167571)) (node (lf 1007675) (lf 8191210149419573297200) (lf 1007675) (lf 1007675))) (node (node (lf 112159850864778) (lf 8456142876) (lf 112159850864778) (lf 112159850864778)) (node (lf 7010555477762724118670) (lf 963872583160873018) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 977398781112287384) (lf 1044959922079203408) (lf 977398781112287384) (lf 977398781112287384)) (lf 3211559)) (node (node (lf 10256777044238889312262) (lf 94566321913900) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 69823216705583) (lf 1035945569556414550) (lf 69823216705583) (lf 69823216705583)) (node (lf 8781695141208057757862) (lf 990910674807488526) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473761)) (node (node (lf 855771900466610318) (lf 837765196658720814) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14564335817) (lf 1044959917650018318) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 990896381961420826) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 126450682527751))) (node (node (node (lf 1237127) (lf 9060614240) (lf 1237127) (lf 1237127)) (node (lf 3959808043) (lf 102262903357494) (lf 3959808043) (lf 3959808043)) (node (lf 1531287650685304852) (lf 138003474677808) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293443) (lf 1044956072177893432) (lf 3293443) (lf 3293443))) (node (node (lf 2214731791) (lf 102261024309276) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 1035930177333149754) (lf 1466419) (lf 1466419)) (node (lf 14832845012) (lf 990873291277369356) (lf 14832845012) (lf 14832845012)) (lf 3522869)) (node (node (lf 10268893333) (lf 918828890305691692) (lf 10268893333) (lf 10268893333)) (node (lf 1515681) (lf 119855224160346) (lf 1515681) (lf 1515681)) (node (lf 909411) (lf 990879888884105236) (lf 909411) (lf 909411)) (lf 3285391)) (node (node (lf 1335331) (lf 981880384734838830) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 124807187447830) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251)) (lf 94565516541957))) (node (node (node (lf 1646727) (lf 9060728944) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 117656200593462) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232641470535) (lf 124808529936464) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 1044957171957956702) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 117655261069340) (lf 11879587985) (lf 11879587985)) (node (lf 65425170178103) (lf 112158508318796) (lf 65425170178103) (lf 65425170178103)) (node (lf 1585320401457315920) (lf 990888684440387596) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439)) (node (node (lf 12550627475) (lf 981879285223211052) (lf 12550627475) (lf 12550627475)) (node (lf 125358017413314) (lf 126452293828710) (lf 125358017413314) (lf 125358017413314)) (node (lf 1859787) (lf 990896381558767636) (lf 1859787) (lf 1859787)) (lf 3391869)) (node (node (lf 88255274414891845003001860) (lf 8321941556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906480269) (lf 1022431474957811738) (lf 15906480269) (lf 15906480269)) (node (lf 8389566517) (lf 990906277968871456) (lf 8389566517) (lf 8389566517)) (lf 119852807651333))) (node (node (node (lf 10403045515) (lf 981880382318559260) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 8456732726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9076770979996205891734) (lf 1022439173955239998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162395)) (node (node (lf 14161240211) (lf 125352782102556) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1026937271729553492) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15906709733) (lf 990876589946519566) (lf 15906709733) (lf 15906709733)) (lf 3359063)) (node (node (lf 10805764239) (lf 95665028235310) (lf 10805764239) (lf 10805764239)) (node (lf 15503909063) (lf 1022431474018287628) (lf 15503909063) (lf 15503909063)) (node (lf 7315497005) (lf 120958896750614) (lf 7315497005) (lf 7315497005)) (lf 3489890309)) (node (node (lf 127005338443943) (lf 116555749425204) (lf 127005338443943) (lf 127005338443943)) (node (lf 999913480043151502) (lf 124809335013408) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023657) (lf 8560118003799113007142) (lf 2023657) (lf 2023657)) (lf 918836587625283642))))) (node (node (node (node (node (lf 548869) (lf 102263641866298) (lf 548869) (lf 548869)) (node (lf 1035923583082487942) (lf 117655261069364) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 2007257) (lf 990896382766727206) (lf 2007257) (lf 2007257))) (node (node (lf 7453250302387237781643) (lf 3624304668) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 918836587021303866) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332287348809) (lf 1022435875957178438) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 83418980732527781374738436) (lf 8456634396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 116556689277012) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273252903) (lf 8191075022739054264334) (lf 57731273252903) (lf 57731273252903)) (lf 3277145)) (node (node (lf 14966841505) (lf 95663954509870) (lf 14966841505) (lf 14966841505)) (node (lf 7047028807) (lf 1022405085873045518) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 7010483408616565243930) (lf 1957999) (lf 1957999)) (lf 102263641554972))) (node (node (node (lf 1597587) (lf 117656804884566) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 126451354222644) (lf 15637749927) (lf 15637749927)) (node (lf 14295916739) (lf 1022435873809694758) (lf 14295916739) (lf 14295916739)) (node (lf 208915598884980) (lf 999920075367235632) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1215980696489771014) (lf 119852807667740) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8781505959233624260750) (lf 981886981670387770) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12765696388194831515674) (lf 1044959922616074328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440941)) (node (node (lf 1253401) (lf 1026915279751790636) (lf 1253401) (lf 1253401)) (node (lf 1564847) (lf 117656200904790) (lf 1564847) (lf 1564847)) (node (lf 13282128667113555558440) (lf 7969669061156398088212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457381)) (node (node (lf 999903581216882830) (lf 954858786031042606) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 6107521035) (lf 124807187431444) (lf 6107521035) (lf 6107521035)) (node (lf 958547) (lf 1044956070164627482) (lf 958547) (lf 958547)) (lf 8321728519))) (node (node (node (lf 335877) (lf 1035953265466703877) (lf 335877) (lf 335877)) (node (lf 11745452195) (lf 112158642372662) (lf 11745452195) (lf 11745452195)) (node (lf 14832836821) (lf 1022431476971077688) (lf 14832836821) (lf 14832836821)) (node (lf 3178761) (lf 1044939579771912254) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 112156629106716) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 954875279510765644) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701915) (lf 990876589812301836) (lf 69825498701915) (lf 69825498701915)) (lf 3227961)) (node (node (lf 12416393365) (lf 8043744281021662281772) (lf 12416393365) (lf 12416393365)) (node (lf 1663171) (lf 126452159529056) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 990888684977258516) (lf 614443) (lf 614443)) (lf 3539313)) (node (node (lf 11476983971) (lf 1026916380874407982) (lf 11476983971) (lf 11476983971)) (node (lf 14832738507) (lf 124809334931478) (lf 14832738507) (lf 14832738507)) (node (lf 2023603) (lf 7969822190140798730272) (lf 2023603) (lf 2023603)) (lf 981880385338818606))) (node (node (node (lf 1646745) (lf 918828887084204060) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 125351037239350) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 14765490299) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178773) (lf 990910678028714046) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 1035947767908483100) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 112158642765900) (lf 31339772813337) (lf 31339772813337)) (node (lf 843875) (lf 120958896668684) (lf 843875) (lf 843875)) (lf 3375437)) (node (node (lf 120409073868939) (lf 1026915280557473836) (lf 120409073868939) (lf 120409073868939)) (node (lf 12027664485213765386246) (lf 1022398488668962828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9224444023323630321834) (lf 999920073488187412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539325)) (node (node (lf 1026915284316102818) (lf 102262098051124) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027415695) (lf 1022408385615937568) (lf 14027415695) (lf 14027415695)) (node (lf 2007253) (lf 8560081973902582349860) (lf 2007253) (lf 2007253)) (lf 9060614196)))) (node (node (node (node (lf 286731) (lf 102263641997370) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 1026940568519524404) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632368042000) (lf 124807187562532) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1908921) (lf 8191327237512327004198) (lf 1908921) (lf 1908921))) (node (node (lf 81000833945388945089052676) (lf 117653515960348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637770711055) (lf 954865383906115642) (lf 34637770711055) (lf 34637770711055)) (node (lf 12691792317210438467608) (lf 1044959921408114758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3277089)) (node (node (lf 116558434312338) (lf 7895990184446622285868) (lf 116558434312338) (lf 116558434312338)) (node (lf 9224218816401005428890) (lf 981902374833176662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407277777095) (lf 120958896685070) (lf 131407277777095) (lf 131407277777095)) (lf 3440987)) (node (node (lf 12819062927) (lf 95665967775790) (lf 12819062927) (lf 12819062927)) (node (lf 1646791) (lf 1022418280012775438) (lf 1646791) (lf 1646791)) (node (lf 8523735143) (lf 990888685379911706) (lf 8523735143) (lf 8523735143)) (lf 117656804573212))) (node (node (node (lf 172037) (lf 1035947770123173978) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 8456634420) (lf 12416589993) (lf 12416589993)) (node (lf 14430134419) (lf 1022418282294476848) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544902529118) (lf 999902483718062136) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187983) (lf 7516635164) (lf 1187983) (lf 1187983)) (node (lf 11216124826914660876304) (lf 102262098362426) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9224371956933029675210) (lf 138004280344680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522863)) (node (node (lf 5972893719) (lf 837764095133827116) (lf 5972893719) (lf 5972893719)) (node (lf 1564849) (lf 119855223930970) (lf 1564849) (lf 1564849)) (node (lf 15638241481) (lf 990876590349172756) (lf 15638241481) (lf 15638241481)) (lf 3178857)) (node (node (lf 10625756950164750401552) (lf 963865984212058158) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980235) (lf 138003474448404) (lf 13758980235) (lf 13758980235)) (node (lf 974899) (lf 7674584212968361459744) (lf 974899) (lf 974899)) (lf 94561624227845))) (node (node (node (lf 598033) (lf 126452897808486) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 116556688949302) (lf 12550758539) (lf 12550758539)) (node (lf 14832803989) (lf 1044959920468590648) (lf 14832803989) (lf 14832803989)) (node (lf 3293449) (lf 972891881338503248) (lf 3293449) (lf 3293449))) (node (node (lf 9731956877) (lf 116554675683356) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 963882478765523020) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070935) (lf 7010483400919983849484) (lf 14967070935) (lf 14967070935)) (lf 3391803)) (node (node (lf 7969822190145161576596) (lf 963864885774172204) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15369609411) (lf 8456732768) (lf 15369609411) (lf 15369609411)) (node (lf 2056429) (lf 8560117993903508357140) (lf 2056429) (lf 2056429)) (lf 3506547)) (node (node (lf 1351717) (lf 95665834033198) (lf 1351717) (lf 1351717)) (node (lf 15906513101) (lf 1022405086678351898) (lf 15906513101) (lf 15906513101)) (node (lf 1859795) (lf 972880884343177248) (lf 1859795) (lf 1859795)) (lf 95665833492485))) (node (node (node (lf 1006739467) (lf 94565516541980) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 8456503350) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804250415255) (lf 127555966140515) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293461) (lf 990906280519008326) (lf 3293461) (lf 3293461))) (node (node (lf 10403094675) (lf 125351037239324) (lf 10403094675) (lf 10403094675)) (node (lf 1515689) (lf 981901275321548884) (lf 1515689) (lf 1515689)) (node (lf 1892579) (lf 990906276626694156) (lf 1892579) (lf 1892579)) (lf 3260753)) (node (node (lf 15944730714125) (lf 94566322405420) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736550504384708614) (lf 1022407284762116108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194637) (lf 990879889018322966) (lf 7584194637) (lf 7584194637)) (lf 3441023)) (node (node (lf 1368103) (lf 981896874993221684) (lf 1368103) (lf 1368103)) (node (lf 16040845521) (lf 124807187529760) (lf 16040845521) (lf 16040845521)) (node (lf 8523800631) (lf 8191291207615796346916) (lf 8523800631) (lf 8523800631)) (lf 9060728884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882476215304197) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 119855223881780) (lf 3825541157) (lf 3825541157)) (node (lf 14027432081) (lf 1044959919126413348) (lf 14027432081) (lf 14027432081)) (node (lf 1024123) (lf 120958896963632) (lf 1024123) (lf 1024123))) (node (node (lf 112711552835723) (lf 126450682724380) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524477583) (lf 8412679170193105797178) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384921) (lf 138003474939984) (lf 14564384921) (lf 14564384921)) (lf 3227941)) (node (node (lf 10256632912558071889926) (lf 963864884029063212) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 117656066457686) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 990900779202691086) (lf 131407143297191) (lf 131407143297191)) (lf 3375457)) (node (node (lf 14966513807) (lf 8486340039101441851438) (lf 14966513807) (lf 14966513807)) (node (lf 1712329) (lf 1022431474152505358) (lf 1712329) (lf 1712329)) (node (lf 16040911023) (lf 972880883940524058) (lf 16040911023) (lf 16040911023)) (lf 9060483100))) (node (node (node (lf 319495) (lf 126450683084805) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 102261024309302) (lf 1400875) (lf 1400875)) (node (lf 1531287650886656082) (lf 1022431476434206768) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 115457101795695841518534718) (lf 8191291218610912624696) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1433743) (lf 954865381221548060) (lf 1433743) (lf 1433743)) (node (lf 11879686313) (lf 1026922978078392378) (lf 11879686313) (lf 11879686313)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873)) (node (node (lf 3825475609) (lf 7896125292435443646508) (lf 3825475609) (lf 3825475609)) (node (lf 1548449) (lf 1035947769519194202) (lf 1548449) (lf 1548449)) (node (lf 893027) (lf 7010483405318030360596) (lf 893027) (lf 893027)) (lf 3359083)) (node (node (lf 10625756950164750401552) (lf 981880382721572910) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14698504387) (lf 1022413882503069718) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 8191102054232423186464) (lf 2023669) (lf 2023669)) (lf 1026915279751708677))) (node (node (node (lf 1187975) (lf 8322416645) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 1035945568885194806) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775721031) (lf 108864268427334) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 999917877149286488) (lf 3244301) (lf 3244301))) (node (node (lf 10805715085) (lf 981902372551442460) (lf 10805715085) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 981896877275037772) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332690018337) (lf 990883186882166796) (lf 53332690018337) (lf 53332690018337)) (lf 3277119)) (node (node (lf 50031738724379) (lf 8412697176895033917484) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369674953) (lf 125352782200932) (lf 15369674953) (lf 15369674953)) (node (lf 2056431) (lf 120958896734228) (lf 2056431) (lf 2056431)) (lf 3187075)) (node (node (lf 55528894341157) (lf 119852807667764) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 103364428587034) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 7969849211738563002400) (lf 2007157) (lf 2007157)) (lf 112155286732805))) (node (node (node (lf 10403029131) (lf 95661135872028) (lf 10403029131) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 126452293746742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002144061571270) (lf 1022435875420307518) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 1044956073788506192) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 8456503324) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 116556554829908) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13134604257418583777378) (lf 990873291411587086) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3424597)) (node (node (lf 10805797015) (lf 963865983540690990) (lf 10805797015) (lf 10805797015)) (node (lf 14430036163) (lf 103363489062924) (lf 14430036163) (lf 14430036163)) (node (lf 7315693613) (lf 855787293360242710) (lf 7315693613) (lf 7315693613)) (lf 9060712453)) (node (node (lf 88859811120682653817520134) (lf 981901273039798324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966907023) (lf 1130517866417356832) (lf 14966907023) (lf 14966907023)) (node (lf 2023655) (lf 8560081975002093977638) (lf 2023655) (lf 2023655)) (lf 8321941509)))) (node (node (node (node (lf 1204363) (lf 116556554731525) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 8456503348) (lf 7046897705) (lf 7046897705)) (node (lf 6107603027) (lf 124807187578918) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 7969930285327948841008) (lf 2056411) (lf 2056411))) (node (node (lf 918828891648401546) (lf 102258474139676) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 963872583295090746) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909840411) (lf 124809335472216) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 118207768879251) (lf 94566456131628) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672815) (lf 1035945570361720918) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076843046387410583718) (lf 8191327224318187470862) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145)) (node (node (lf 999887088542466190) (lf 7896125293534955274286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15638077641) (lf 1022401787740766228) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 990900780007997466) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 7516422149))) (node (node (node (lf 1368199) (lf 8322285573) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 102263037575222) (lf 11745468587) (lf 11745468587)) (node (lf 1531287650886656020) (lf 1044959919931719728) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 3416479) (lf 891817192441036862) (lf 3416479) (lf 3416479))) (node (node (lf 3288473615) (lf 1026922976333217820) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 102262903799866) (lf 3691421747) (lf 3691421747)) (node (lf 14832845004) (lf 8191020978444014092300) (lf 14832845004) (lf 14832845004)) (lf 3424567)) (node (node (lf 10805780631) (lf 918828890439909420) (lf 10805780631) (lf 10805780631)) (node (lf 1450145) (lf 125351842578528) (lf 1450145) (lf 1450145)) (node (lf 909387) (lf 8191075026037589147668) (lf 909387) (lf 909387)) (lf 3375473)) (node (node (lf 2617548835) (lf 1026916379263762478) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386380) (lf 138001326981142) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007219) (lf 7969786161343779700768) (lf 2007219) (lf 2007219)) (lf 94565516541959))) (node (node (node (lf 1253521) (lf 8456732677) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 119853210615862) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 118759873077336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 990900782423916606) (lf 3244303) (lf 3244303))) (node (node (lf 14027071633) (lf 117656066375708) (lf 14027071633) (lf 14027071633)) (node (lf 31339772698647) (lf 112158642536524) (lf 31339772698647) (lf 31339772698647)) (node (lf 12986944728738332016672) (lf 990893082486964236) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227975)) (node (node (lf 14698111123) (lf 1026915279752134700) (lf 14698111123) (lf 14698111123)) (node (lf 125358554284226) (lf 126452293927014) (lf 125358554284226) (lf 125358554284226)) (node (lf 1859755) (lf 990900779605344276) (lf 1859755) (lf 1859755)) (lf 3416479)) (node (node (lf 125905424130211) (lf 8456159284) (lf 125905424130211) (lf 125905424130211)) (node (lf 130306960629901) (lf 1022435873004388378) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564565) (lf 8560226086891635212320) (lf 7852564565) (lf 7852564565)) (lf 6442876933))) (node (node (node (lf 11476787339) (lf 95663954444316) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 7896125300132025040954) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9076798002144061472918) (lf 1130525565012131902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375389)) (node (node (lf 7748434236364146507923) (lf 126451354222620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 1035944470044786772) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 6493974567954688507918) (lf 134705812644005) (lf 134705812644005)) (lf 3424599)) (node (node (lf 12819112087) (lf 95665833541678) (lf 12819112087) (lf 12819112087)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 999902481436360726) (lf 15906676941) (lf 15906676941)) (lf 9060122652)) (node (node (lf 127005338427555) (lf 116556554731572) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071971074081079438) (lf 138003474546720) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023641) (lf 855787294433984550) (lf 2023641) (lf 2023641)) (lf 954865384644313146))))) (node (node (node (node (node (lf 90119) (lf 1026922978682372154) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 117656066375732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843418185) (lf 1022413883442593828) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007225) (lf 8191210143922015158310) (lf 2007225) (lf 2007225))) (node (node (lf 1155085) (lf 102258474123292) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 954865382027067450) (lf 26941189316623) (lf 26941189316623)) (node (lf 53332287348761) (lf 124809335324742) (lf 53332287348761) (lf 53332287348761)) (lf 3178785)) (node (node (lf 83418980840614172431630340) (lf 8456732700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029098) (lf 981902372954128470) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798918) (lf 990883187016384526) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681)) (node (node (lf 10403111055) (lf 1026916379263418414) (lf 10403111055) (lf 10403111055)) (node (lf 5973352521) (lf 1022407284896333838) (lf 5973352521) (lf 5973352521)) (node (lf 7584211047) (lf 990879889286758426) (lf 7584211047) (lf 7584211047)) (lf 112155286536197))) (node (node (node (lf 1597603) (lf 117656804900950) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 126452159529012) (lf 11879653541) (lf 11879653541)) (node (lf 14295916691) (lf 124809335062566) (lf 14295916691) (lf 14295916691)) (node (lf 208915598884972) (lf 855787295641944120) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 9961448974183116652550) (lf 6442893340) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1450033) (lf 981886981804605498) (lf 1450033) (lf 1450033)) (node (lf 104576584825607806998102042) (lf 124809469722718) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457325)) (node (node (lf 1677910037) (lf 94566321930284) (lf 1677910037) (lf 1677910037)) (node (lf 12819325103) (lf 1026940568519573594) (lf 12819325103) (lf 12819325103)) (node (lf 15638257893) (lf 990874391325884436) (lf 15638257893) (lf 15638257893)) (lf 3359079)) (node (node (lf 1318945) (lf 954858786836348974) (lf 1318945) (lf 1318945)) (node (lf 1679563) (lf 1022431474555158548) (lf 1679563) (lf 1679563)) (node (lf 958515) (lf 6493992592248802672672) (lf 958515) (lf 958515)) (lf 9060712476))) (node (node (node (lf 598021) (lf 125352647884805) (lf 598021) (lf 598021)) (node (lf 12550791339) (lf 963886874261880886) (lf 12550791339) (lf 12550791339)) (node (lf 121510599237781) (lf 1022435875017654328) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211529) (lf 972886383780364358) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 112157702848540) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8043744298613848326220) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701911) (lf 8191048000041778364428) (lf 69825498701911) (lf 69825498701911)) (lf 3277113)) (node (node (lf 14563877013) (lf 963864884700430380) (lf 14563877013) (lf 14563877013)) (node (lf 1728707) (lf 126452293746784) (lf 1728707) (lf 1728707)) (node (lf 109412288176133264657432618) (lf 7674674278363839266836) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359091)) (node (node (lf 12013854883) (lf 1026916381008625710) (lf 12013854883) (lf 12013854883)) (node (lf 13758980237) (lf 138003474464790) (lf 13758980237) (lf 13758980237)) (node (lf 2056419) (lf 990893083829141536) (lf 2056419) (lf 2056419)) (lf 95663954444293))) (node (node (node (lf 1646761) (lf 954857684640038940) (lf 1646761) (lf 1646761)) (node (lf 130304007577765) (lf 126450683084854) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881943) (lf 16846127292) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 8191327250706466537534) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 119854284357660) (lf 1812111379) (lf 1812111379)) (node (lf 11511025036863824265240) (lf 963886874932985940) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 811075) (lf 999902480765272076) (lf 811075) (lf 811075)) (lf 3457357)) (node (node (lf 981886983751221386) (lf 1026915281362780204) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12027736542807803314182) (lf 1022399588180606988) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941613) (lf 1044956069761974292) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 125355601207458) (lf 102262903357492) (lf 125355601207458) (lf 125355601207458)) (node (lf 14966988999) (lf 1022413883174158368) (lf 14966988999) (lf 14966988999)) (node (lf 16443547861) (lf 855787294299766820) (lf 16443547861) (lf 16443547861)) (lf 8321925125)))) (node (node (node (node (lf 548875) (lf 102262903357445) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 1035947767908483124) (lf 3825541159) (lf 3825541159)) (node (lf 12396716473473078722576) (lf 1022421580024102948) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1777849) (lf 990893084902883376) (lf 1777849) (lf 1777849))) (node (node (lf 81000834017446539126980612) (lf 119852807651356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169894) (lf 954865384040333370) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12691792317210304249880) (lf 1022435876628267088) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326241)) (node (node (lf 14228299922) (lf 8412499018511429255212) (lf 14228299922) (lf 14228299922)) (node (lf 9224227823600260169882) (lf 981902374967394390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805324288199) (lf 999902480899489806) (lf 135805324288199) (lf 135805324288199)) (lf 3490139)) (node (node (lf 14966546575) (lf 7896044228741662457902) (lf 14966546575) (lf 14966546575)) (node (lf 14027399367) (lf 103363623280654) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 990893083426488346) (lf 7449927727) (lf 7449927727)) (lf 119855827861532))) (node (node (node (lf 303109) (lf 119855828041818) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 8456732724) (lf 15637815465) (lf 15637815465)) (node (lf 14698569923) (lf 103365904982064) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902529086) (lf 1044938479991849016) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745222795) (lf 8321941532) (lf 11745222795) (lf 11745222795)) (node (lf 11879702701) (lf 102262903668794) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675162) (lf 846754804666581004) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211569)) (node (node (lf 2214797333) (lf 8412553061706957799468) (lf 2214797333) (lf 2214797333)) (node (lf 1564833) (lf 1026940570130219098) (lf 1564833) (lf 1564833)) (node (lf 15638241449) (lf 8191048004439824875540) (lf 15638241449) (lf 15638241449)) (lf 3228009)) (node (node (lf 1297089471455658008) (lf 963865985285799982) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1663171) (lf 1044959918052671508) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 990882088712699936) (lf 811059) (lf 811059)) (lf 918828887084204037))) (node (node (node (lf 598041) (lf 126452159528965) (lf 598041) (lf 598041)) (node (lf 6862972516324592599178) (lf 981902372551442486) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9003002018649834406036) (lf 104466221916222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 120960239239248) (lf 3326217) (lf 3326217))) (node (node (lf 10805715087) (lf 116555749425180) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 963882478899740748) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827035) (lf 7674566187574735667212) (lf 1827035) (lf 1827035)) (lf 3440955)) (node (node (lf 1269787) (lf 963864886579478572) (lf 1269787) (lf 1269787)) (node (lf 15369674947) (lf 1035953266943115364) (lf 15369674947) (lf 15369674947)) (node (lf 1941707) (lf 855787293226024980) (lf 1941707) (lf 1941707)) (lf 3539315)) (node (node (lf 29140078338083) (lf 95665968250926) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027432077) (lf 1022407285701640218) (lf 14027432077) (lf 14027432077)) (node (lf 1859763) (lf 120958896832544) (lf 1859763) (lf 1859763)) (lf 95666572345390))) (node (node (node (lf 1812045835) (lf 94566321848348) (lf 1812045835) (lf 1812045835)) (node (lf 130304812884133) (lf 125352647884854) (lf 130304812884133) (lf 130304812884133)) (node (lf 118211661586583) (lf 127558584074344) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 990910678565584966) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 126450683084828) (lf 12013707411) (lf 12013707411)) (node (lf 1515673) (lf 981901275455766612) (lf 1515673) (lf 1515673)) (node (lf 1859779) (lf 990910674673270796) (lf 1859779) (lf 1859779)) (lf 3342673)) (node (node (lf 18143888187405) (lf 94566456623148) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430052551) (lf 1022408384273760268) (lf 14430052551) (lf 14430052551)) (node (lf 7584194605) (lf 990883187553255446) (lf 7584194605) (lf 7584194605)) (lf 3473791)) (node (node (lf 56628540203047) (lf 112157702848564) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966988943) (lf 1022421579755667488) (lf 14966988943) (lf 14966988943)) (node (lf 7986798679) (lf 999920074561929252) (lf 7986798679) (lf 7986798679)) (lf 102258474139653)))) (node (node (node (node (lf 1138823) (lf 963882476215304199) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 126450683084852) (lf 7046766629) (lf 7046766629)) (node (lf 114912656949392) (lf 1022413883576811558) (lf 114912656949392) (lf 114912656949392)) (node (lf 1040507) (lf 999902483181191216) (lf 1040507) (lf 1040507))) (node (node (lf 112711552868493) (lf 7516618780) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221927) (lf 8486466146488078221370) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564368585) (lf 1022439175163199568) (lf 14564368585) (lf 14564368585)) (lf 3309861)) (node (node (lf 10256777027746147745798) (lf 981879282806980652) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576148527) (lf 117656200675414) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870068535266394310) (lf 7969930266636251168782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225)) (node (node (lf 14966841495) (lf 837765195719196718) (lf 14966841495) (lf 14966841495)) (node (lf 1777865) (lf 1022435872199081998) (lf 1777865) (lf 1777865)) (node (lf 1958063) (lf 120958896783386) (lf 1958063) (lf 1958063)) (lf 125351036682245))) (node (node (node (lf 581639) (lf 7516979205) (lf 581639) (lf 581639)) (node (lf 3154485291) (lf 1035930175722176566) (lf 3154485291) (lf 3154485291)) (node (lf 1531272257522515988) (lf 1022435874480783408) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 990910677626060856) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 963872580610506780) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 1035930176393625658) (lf 11879686289) (lf 11879686289)) (node (lf 121510733455565) (lf 846758103201513484) (lf 121510733455565) (lf 121510733455565)) (lf 3424565)) (node (node (lf 5972959257) (lf 918828888426643500) (lf 5972959257) (lf 5972959257)) (node (lf 12416589985) (lf 119855089844314) (lf 12416589985) (lf 12416589985)) (node (lf 893003) (lf 7674566191972782178324) (lf 893003) (lf 893003)) (lf 3457387)) (node (node (lf 1319065) (lf 981880383795314734) (lf 1319065) (lf 1319065)) (node (lf 14698504331) (lf 1022418280549646358) (lf 14698504331) (lf 14698504331)) (node (lf 2056437) (lf 6789194540624220913696) (lf 2056437) (lf 2056437)) (lf 1026915282100977708))) (node (node (node (lf 1253511) (lf 9060712560) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292748) (lf 117655261069366) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 124807858847814) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 122060556173406) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 117654187327516) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 981896877409255500) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332689952801) (lf 846773496364531724) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 10404224881745549475850) (lf 981879284283686956) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15369674957) (lf 125352782299236) (lf 15369674957) (lf 15369674957)) (node (lf 1958091) (lf 999902481302142996) (lf 1958091) (lf 1958091)) (lf 3219847)) (node (node (lf 88253503491431971867082756) (lf 6442893364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15906611405) (lf 124807187480602) (lf 15906611405) (lf 15906611405)) (node (lf 8389566565) (lf 990896382364074016) (lf 8389566565) (lf 8389566565)) (lf 116553870114821))) (node (node (node (lf 11476770955) (lf 837765192095219740) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 8322416694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191327264458147414166) (lf 124809335259198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293463) (lf 999920078051590232) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 125351842578460) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 116556689047636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 5903633721598635327502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473749)) (node (node (lf 10805797007) (lf 981880382318608430) (lf 10805797007) (lf 10805797007)) (node (lf 15503777987) (lf 124807187365900) (lf 15503777987) (lf 15503777987)) (node (lf 8389501005) (lf 891816090379272214) (lf 8389501005) (lf 8389501005)) (lf 94560953008133)) (node (node (lf 96218610196643) (lf 116554675683380) (lf 96218610196643) (lf 96218610196643)) (node (lf 16040648847) (lf 1022435873407041568) (lf 16040648847) (lf 16040648847)) (node (lf 2023639) (lf 7674674288259443916838) (lf 2023639) (lf 2023639)) (lf 9060728886)))) (node (node (node (node (lf 1335435) (lf 117656804655190) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 125351842578484) (lf 11342766245) (lf 11342766245)) (node (lf 6107619411) (lf 1022421580158320678) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 990906279042613296) (lf 2056379) (lf 2056379))) (node (node (lf 112161729912970) (lf 112155286749212) (lf 112161729912970) (lf 112161729912970)) (node (lf 8781442908838841073806) (lf 981886979791339578) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696389844703002698) (lf 138003475005528) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3260711)) (node (node (lf 14429659287) (lf 837764092583657516) (lf 14429659287) (lf 14429659287)) (node (lf 1432179320012849198) (lf 1035945570495938646) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9076870067985174806694) (lf 999920073085534222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 999903581619568790) (lf 8043699246124900122670) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 15638143177) (lf 1022405086275698708) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 990906277566218266) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 7516422151))) (node (node (node (lf 1630343) (lf 9060712544) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 963882476215304246) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237843) (lf 103366441852984) (lf 121510599237843) (lf 121510599237843)) (node (lf 3514795) (lf 936853188714823742) (lf 3514795) (lf 3514795))) (node (node (lf 5435957263) (lf 102262098051100) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 102263038017594) (lf 3959857203) (lf 3959857203)) (node (lf 14832795852) (lf 990874390789013516) (lf 14832795852) (lf 14832795852)) (lf 3522871)) (node (node (lf 12416393367) (lf 954857686519414828) (lf 12416393367) (lf 12416393367)) (node (lf 855787295642878112) (lf 125352647884896) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 909355) (lf 990883187419037716) (lf 909355) (lf 909355)) (lf 3408241)) (node (node (lf 11208532131) (lf 95665028595758) (lf 11208532131) (lf 11208532131)) (node (lf 1495254455082893324) (lf 1022425977131155478) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2056439) (lf 990888685782564896) (lf 2056439) (lf 2056439)) (lf 94566321848325))) (node (node (node (lf 1384593) (lf 9060728956) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 119854284357686) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151126) (lf 124809066807384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 7969930293024530235454) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 117656200593436) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 1026932873548824652) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315872) (lf 855787292689154060) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260743)) (node (node (lf 12550627467) (lf 94565516967980) (lf 12550627467) (lf 12550627467)) (node (lf 125358554316994) (lf 8456732784) (lf 125358554316994) (lf 125358554316994)) (node (lf 2056395) (lf 990906277163565076) (lf 2056395) (lf 2056395)) (lf 3441021)) (node (node (lf 125905692565667) (lf 963872580610506804) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132620) (lf 124809334964250) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564533) (lf 990910676015448096) (lf 7852564533) (lf 7852564533)) (lf 125351036878853))) (node (node (node (lf 13624270987) (lf 95665028186140) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 8486421110491804434490) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798001593970114710) (lf 1044959920871243838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 1220629) (lf 126452159528988) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1035944470984310868) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638241445) (lf 7674566188674247294990) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 14966595735) (lf 95665967759406) (lf 14966595735) (lf 14966595735)) (node (lf 1646665) (lf 124809334849548) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 990896381692985366) (lf 15906676909) (lf 15906676909)) (lf 9060139036)) (node (node (lf 783718705347707014) (lf 116556688949300) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1071978771065159822) (lf 1022439171941974048) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2023609) (lf 120958896881702) (lf 2023609) (lf 2023609)) (lf 963872583899070522))))))
set_option maxRecDepth 524288 in
private def p25527 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2e3a9874b0b651c0e3a887029f031a1c7bfc7550cb13df60d68f7b8e061d443454f79862e29ea7bbc7570ca53dd616e8ee89ee7052406d80689ee30c6418d898a9edf03740344f6d82aa2f627b5c4c5161120ae41580689ed31bc421c4f678d26191a325c48f00a6192c3824f639ec619227b2c7031ec71d443754e8980720a9234ac7510d29052e0a580688e1f17ac264841f09421c3c38f86d10ee20be429f86349d0716442f58e829cff3a242ec8e7e9ec31b4c36c87108dfb1d4c37e4f5f81be01a27aec6d90da51cae3a1872a9dfb186c18c8efc8ecf1d9c365862f8c2e18bc2d682f49eb721343ac4f59883e130c24f4f578eba1c5a7aac5e90b1a18b27a9c55b0b9a12ca7a8c3b10ac93c7e38e8f1e9e9f0d2c0144f4d8b2e1592792c39900d13a061d58423096e12ca73ec61f1cfa0c3474082c705923c9233dc7550cf53d2e3468f498c96014a73ec61f0ac6092c1268e7c9e8f1a2c362c7510d891b2638986c89e8b107c22f4f238c8618b277fc5890c591cde39b85468e17187c2e882c705923c8c25a463d8c7a1d6a321c6190ece1dac321863d0eb21c2c77f85370c4d3c4630c83a10aee3c427a1c61f048e0c841854f41816a0ffa384c6190e3a1c2478f4f3f8b7a174422747098e1218b432185a10c513cf63b487089e3f186425184a10a7a3c7a319c6170c653ace2f686308e3b18543b3876b0c8618f43ac870b1d6518fe31f871c9e7716242f6862c9e5f15e4797862c884b109421380289e37187c78d447d8c3e058c78c447788fa170c23b4f398b22185c2f6831d0c5d3cde0f78e04875f0ecc1d780288c43185c31086ad1e6b185c2f4858d0c5d142e272850a9e6713b42c9837b0bf2147a798c3a71da918ae2ec862a9e5f1ab43134f2d844a087c281420189da13c410047358c861cd42a34f2b8a8e1d643b487349e5318fc3874f278eba1c2a792c3b71e470ed401443a9875a0ea40144afd95fa1c2a790c5230a111ca6394876c9e3f16ac3164f1d89de13c40144f1b86460c3a78cc429099a12d2373c7430dcd3c5e2ce8f158eb61d7439f473d9d0a1cf276ac5811da93c4e1d086171e231dac31e870b0ece190c3ac86210b4a127a787c5891e1b185c3174f0b838e081a784c0b5048e0c9c1504f07848e0a82782c0a307f91ab677887668c83190435647298ea61ca2781c23705520a3a777c6351dde0a3a741c61904760c6c0aa8e830c693c060aa8eac9dff186424f85a50c493bf616082f49df715ac77cc6150c4118b630b862c9def10142cd4ef5893e0ef438487690dc93bce3848ef18ed21d62355c7430d553bbe35587430edd3bb60ff859504053bae01e81ff0b2a3afa774c2e900a61b1c325c73b0c953b9e10f81bf03cd3b963338ee38eae1a22770c429095d3b7e06081aa81df03c407785d282af001c00481569dbb17940884ddd87160e1c6ee4edb828a01a276cc1bf03c93b5e5f8838117e53b5630f82410ac93b4e2c98ed1874e1592767c21b042e369a766c03d044601a2765c0ed1d9305140854ec7807e0e4c0344ec584da0262761c0ed02153b0604c809b0b0209da349c7570d253afe10f803d037e080a75ec03d0442081275dc00f000e000402983650c8a1b6e3aa86da9d73190c314c7590c513ade30a86cb0da2190c31f87590e1e3ace25084a30b4a39fe29b862896b70bb4177806896670e7403446cf8d9e18a43ac86430d961d1c17a85430b651b3e29a85390b660bd43a587530d9d2c6e0b18a7386463ac2512c0eb021d23f602e849a8df72d6c30b86fb062a29cc2f688fd1636131c51248fd96b623f45998e7f0df53a6e2cb84029d1f17dc24984749cff133453983150c3a0c8c1928ab71392164411d8ea1029e3a3a734c15d02c200a2426c7690d951bee47e8b330c3a2d6c42686fb029e05740b08163156e0ec42678e691cfe131c58d8e9b13920c6c2c8823b14e63a8630b82c10bda0bf474b862e9d3702d42cb83ff08060e3c1ba802909e209142b282a107a20acc20b4e7f8df6058c55b861714e617b418c8a258c621d9c3218a249cd3133c30e8e7f1d3639a274fcea709b52bf631e876a8df7187474f86430df61d9c2678ea1099e3acc30b8419084610a457e8b1b0bd6120c316845f0b22044c4e480b503492d6630e84cf096128963ac8a2516b139ee73d84b49d6b0dd40144eb38c3a131c7478b1a9d63187c120831106153abe05a82a09d5b185c18d8591047618cc741ce9705f123f65ad88fd1d06190c74fc7591d3e2d62749c4e30bbe15d47494eab820210e274dc31914e53a0e26287670e12185c74d86310c5a0c5429e8e830946055455b4ea98c3a3a3a753ce850e293a9630e842909960ec42564ea38c3a10a42658ea1876212d274fc61714493a762ed85790c45289631285db14493a6e2f68a729d33185c31886330b4214cc3114e978ed61b363ae86cc9d2b0afc17a4e9383aa13e2748c6170e121c2c321863d0eb21dac31085330c593a0e30f86170c5a3a0c29e8591094627240a78247061d1ba632c87550dd13a3e1d8842909693a3616082fa9d170b1c1014e898c32107424f4e8786860e342f185e506b93a163b487669d0729cc2f682c7109a18c43168315063a16144e48247016a0a94150822104053a0625985d1061939fe26084c7095a10a458d4e7d896639ee21784310051) (q (ReplayFast.packedGroup 6 0x1d762c8875ca06f164c2fc837b0a2d40d60808904a06707542ef84f6a063151417e502f8c06145a816c3111ff940ae2ec8624a05314e43135027847a0a82812c23d0ac924e62bb8938a04715c42bc8964a0430c042e946b18d621b14175501f9df21ab4318501d87b209f2379c6f30ed53fd62c98ff49fc7178c7f1501b8a82127a80cc57715b1405e2fa851e939316444e4470f82aa1c3a80ac5db1df13a462ed8e911e3d24e62bc89388e531ca4284501389ca17c43a55011849a0c2a807c5210a3140362ed8624a01719343ac4f4b9e9606aa804c56304f5401e16082f6a00b088c102500380c20d6a800c05d082d09be13785649fff0afc17d4ffd84820c1a7fdc23905f53fe6125824d08493fde03b80989fcf10747f34fe38bea3f8a7fac37b07f13fce2c985bb0b6a0dec28b860908e93fc61a383589fdf3a4424f85370a7a3f5a7f6c5e10e953f9e2ec87531d22127c3b58fe69fd73be4299862c9fd33a1424f8fe78a7a18b27f2c01f05953f8e293851c9fc33ca42504fd79fbe18b228ec5170a3a15242ca8f2d1fae07fa7efc6ad1df13f762ca85169fb7040421d8ef91fb31be43b14fd7837e140a7eacef91eb60bda7e9c22503fd3f46793849e9f9f17647974fcd848e0a927e5c2310a613f2615082a3048a080a35ac6b50c8d3f1e12383069f8b3c0c2514fc381de042a7e0c57309e93e8e2bc8ef88ea73c9c31e87529f1718e432d42b385660ac40344f5987421ce27abc4b7084612b2797c5771df13bce77986249deb08ec77a4f138aee3ae4781cef31df13bd677c8eef9eb60be275cc41f1d670e8424f4ea1844e07aa74ac22f0a613a3615b82b500d10ab632386b5055939fe11d82fc87f7155c1fd4e7b86860df23b4c02b1f451d7630b8eee8eaf186477a47558c2a3cba367c6150d9d196630a86588e1f186c38747538c2a39fa3a8c61d1cf51d3e2b58f128e9b0c6475047478c3a3d5a3a1c61b1d291d060198f8a8e77185c75c47398c323d6239bc58b1e051cbe30b8eb285f3186c17c44f589c613d2081c02d0205141e272850683b300bc0ec41db805e076a0ebc02f03ad023e015808e811b00ac04640918056024208cc0330231045e0198116823700cc08d411580660452083c02d020d029e01880a6815300c405441f3806a07ca0fac03503e907c601a81f0821300b40844105805a0412393c61b1d190d9e01b836686d300dc1b44365806e0d921b6c03706d90dae01b836a8c63185c31846f38eba1bca326c7690c991c7e3b487268d3f1cec34f46578e76195a359c73b0d65197e39d865e8ddb1cec37646df8e761b7a36ec7510e5d1a763a8869c8ce71d4433946698ea219a236cc7510db91afe36c86be8d771b6435d46a98db21aa2342c6d90d091bfe38f86fe8df31c7c37c46838e3e1a0a399c7430e6d1cc63a187408d6f1d4c35b46f58ea61bd236bc6d70e651c1e36b87068ddf1b5c37746e38dae1b8a389c7130e611ad638986b48d431c4c35046978e261a5a31cc7570c7118de3aa86368d331d5434c45b38e9e16ca327c74d0b6519363a385b28a8f1ce42a340538c9e014a323c64d00a5191632380528c77191402940158c76005231cc63900293c862c384e51e410bd630d82f485fb186c17e42f78c360bda17dc61b05f5189e30a86268c6b185c31a44a38c32128a253c619094d127e30c849e8943186425044a58c32129227bc4e309ed13e627184f89e1700f47854eeb843e3baa776c03d1dd93cb62758f2c9e13165c7844f198c3a3c62770c61d1dc13b6610f8ed89f7f01d476241ff807a07fa101c03d0405081e01e820686fb00fc1be4205807a0812745c03d1d1512c630e84b0895f1874257430f8c3e0c3a25ac61d096912b630e84ac8967187425941cb89e2072a28fc4ed0a3d048e01d81228a0713ac281451d89da147228dc4ed0a35146627685188a2f13b428b43078c3e0c1a184c61f06110c2e30f830a861b187c1864e9d8c2a3a727d9c6151f653a0630e8e809ea718747a94201807a080231bc637002901fe03f856486930df427783490ba53ef62e980fd1f6d3eee2ae824d0496174c7dcc42b085a00a27dbc55d0ab6021478e4fb58aea075412a4fb38c32185c59d4fb18bd217ac58e4ce999d2356c0b78dd6998b05a40b78cc49eaf179421185d28e4b35940b78cf08da71b4c36c87248d971854365450989ca163c2f885088eb73d5c3ad450983de1422311c6150c4518a62eb85710c2a18a27d7c5d70ae23be2353c7430d4d3bc60b68bcc8c4b18543124e9584763a5275cc41f09921282311c6230ecf3bc43b34d83899218b2660ccc1199605b46c14cc182d205bc66046cb9d721b2a7d6c4610ba53eae16585d29f53186c11d831705e91c963b98f348d731c943a186b88e471c8c3a986a49f4f07546064fa5841630aa7c8cf9100a53e8e0298f9101213e8624884749f3f1d0c3924659898a3cba052c0310eaa19640524f9d80620292324c7510c92014a347c6ef035a1b5c3474f9b881e3d8e7b180529ecf014c7b381d69f331c8c3a9875e9f2f119423581a29f2b06cc7bd848c9f271c04337c7550cdd1d263ae87490b65199e3ab86669f233ddc3234f8f8d1606d27c6c6b50e2619827c5c0e5022d3e2630e8f87969a3b8e59584c91629194e77186529f0b0afc16089da8d7b1d4c35e4f838bbe) (ReplayFast.packedGroup 6 0x468603a8ec0a0e303b48385099806e42628cfc01900d146760e182ca802f005c0344edd9dba04328cdc0ef021946660198f4a868b0d141ad519782163b7676e80eea32b17dc2fa837ca3270e7420b51919cf6463e2c98518a14f04bc853518d81f6108c0b3410580ee01e42b24009805a06d4344868b0cce19240048104a31713fc1ad509187324242882c21f2209027602f8067013a00841ac4c5f805a317a8c4c0cd0131461e06a8068a30b0f941f88564a3070e6c20b5181899e12b28bfc459022d040e07382cf0205023e129808e9ef73dec244517d8d920b9a838c14720e123f603088fc800b1b7c7a4800506c945ee063910a9dcb06b477281049667037c5995179872a0f2c226835898eb01c40534c7198ea1364638517780f63c72897d12f11d93dd609a8f74a2eb2e94620517381762e528b8c59917e545be2238a249f4b049c0728114982b45bc7d28c14a0cf04dc0978ba898bf3d243358104981b13ac2789066974b2e941678c0c98b7316c26c8c5ea2df085c1088c049ecf06f47b3516d974a05a45eb516b818203245bd5169889a0f641af4b7796ee05bc5d25167802e015404d5165a2ca30f41068c2aa2cb086c1088c1688cb0e442324bff99422fdc5ff84d317e532866508c8f09aa325a650c4d909ae32828b1cba909b22e9a8b0cc9322bf166461c515d825204bc5e191131751456e0a18110a2b31a0c368515781da043a8aac0b91e91444e09d9112a16742cc343515389d613c48935151803a026a8a7c129022d453601b8033177d452e2e085cd229311ec1f38478a28f02b41ff51459926136464e44a585f61514252514389d613c411581e6a28308ac13c513f8986107c250513d89d613bc222835c88cb13b4277846506f944ee3be8068a2730f2c1ca835a975f30545d782cf189944de1ca9094a26b13ac276805b00b214c2369c31b0da61d0a899c0571d8544c65bf816f175544be477852311e1428e06c90a2a2171924885512d83de229a895cee7053944a60b0815d1e39449e11481e6a24b04bc10890ac99172fa45f182cf173d2f266458ca108b22f22891c4eb09da448603280630a61447e22390528e231c447ae82f6a23b13242628a92a2372a442638a9ea23315242a882a0a22f1b7c3825115838e0b2a843c141210d444e075810aa2230d0c1ae510f87620ffa886c46f08e6174a885c68b036544261118202a20f03ac09d8122a20b06fc0f15103858e092c1834fd38a3e3f4c28b427d8b0209f2880c1471d8540be2fa902f0ba543fe6738deb04a6385a87ec5ff0c0e174a87dc03b0072069243cc87910fd43e60b1870b02c643dc187470b8ba21c2a87bc563049609343a850f58bda3c32879c3d9089d43c62f5841f1fdd21e643c88828e3f1c7c3ac50ef8ec21cc42cd470b896a0edc385487990f221f2876c37b0bf211d26c1c5eb1b053e3e3248f8ea1ab15fc13d487b88fa058c2b1830e90f3435443c85890c5a1dac31e8b43110121e6263887b10f143ae03a830a90f7131443d842921c53b4e2768ed2a1d33a147aa50e79eba1dcc78650e587563c62871c16320d11abe7bb86aea1c33c3429f82f48e6b1cd435150df8a4e184a86ecf290ec6189a439c8731101436e2c4856d0812166a439c5db10e5436629082a70b39435e13b827d056e026a3a7c589098a1d3c31647458d521d1286ac5ed10e9434e2e18612a1a33a1431650cf8e7a18b2866c56b20292d0e2b586268c131bec5a1460181ea03dc30486010ba50476011801d023a415a865c28d03e14326769837ca18f048c862c0f701ea174a812c3a70b2e4092861c36521831b8c33150bfa16618ea80bd0170a6142f61ee83c90ac91a3e064868f081942ee08182e70d9219b285cc143021942de14c9024a16b14140f94ed186ba0d642be8ed0a16719bc08a50b18056031431d50af89f60f341ad50ad818200ac01980e50c8a199c85450ab8aa2158c1ef50a982de0412853c0e702d20412200c6e30cf10fee1fd8400a127424c34850a581be105a851c3d3082d42861e18416a13f045400881f09eaf0eac7ab509d8b6a170c227509b8a92155c1ef50258b02409278bc56b1e2d42661c2864887870f0c1ea8564a12f126c2f285f50ba5425606c83cf082d424e34c81f2a12313fc1ae508f81f2174a846c0e50209422e0e181e689fb13f40f35089843e07fa843c46b024542162be90838bc6140a840c5130a6141fe076810ca0fb039c0b68104a0f701d404d50798d2e19b283bc2dd037a07d283ac06d1f3a02347bb865aa0e701b40535071888e0432317ce85109a18ba2d7c5a90b5e41be786906d9d2e0bd2835c0d9013541a61d884cf09693ad67dc905708ea048475a5067844e079a78bcf171df1004e7a480530cea1b8c08c801306c9419620f841b15d9418e2418e4d9caa393426b8dcca0c3131c2648b26a0bf16b417a505d817a02ec6dd505b80e23e7267ec0c9017e33f282cc3871935415e7dc84789fb7176c7ed4e7b871a39ea7b5c26503c92c4658c8f6b16213a9e75384e0a0ab15e43135053828e0442828c2410615413e3568626a09b120c080904b883610e2824c0d50141411e2c8863485a31adc168504582020b42821c5d91f4515ce2b984f88caf195c33550418b2226fa81fcf3d0cf93eee7dd8306a07b16ac81dc53d093d40e63b887631d31))) (q (ReplayFast.packedGroup 6 0x4af61ce90a49dc310a425a92bd1dc1436612290d8a57b0eac25f52bb827e048a8bec58922f94ae68ab810f05920c2243dc22504091c2e0b184cd0e1621ea57ec73b15fa360a951c6190c5a1db4951876a8e4715a415490330e463ed295bc07523814ad615f82d28d731ae41695159a2b205c2837c31b0b2208ec83752b3816a165c7a0856305414ac62ac827aa55f163428552ada2ae3552777ceef0c494aae15f9294a55308ec17d4b5987622d62953ce850d451a461bd85f90b263f4a162c5911fbd0b0e05a829a83af0b1416186370d22075a952c1ef0a154a8e3a58f27203514ee30b853aa54313247f3529f8b223c3294ec5890ad63f7a2d9c0b5034514ee29d85b30e963d743b690e08a77150c29d526b8b123f7a917d22f0e85020e041926a86f30de47e9529b872e0d8294cc6250d771aec3b252978ab6174a367c2c10bb21b3a94ac5d90c2a49a620d926889630ec425846cf88361b3a203c4071f1d43660fe90d8a1a716ec869529382da3342948c16306154a3e1c4840c8a2f17d428b528d8b7a1714309528b8a424212367c5f30d9d4a2634f868ca50f05a421c5285807a00fc28f528387420ef2940c1ef0e6d49fe7c081aca4fb409443b527b805a10ea934c4e524d149e6077810e9f5700940138faaa4ef0ec47a052758aea13d2939c6f90c9d49c621485d2a4df053c17d4f518b2e3d42936c07502cd129679e884d0949387e06480c11c3e0f3c66d47458e8a167a935c0fb02cd40fe81f81709c2b385492c8ce49b1f05a46c752698bde1d2a807c11308fd0a3e3558731051e16740f6900e86b30e5c1ac5267868e0e641ac52658ada15a456f5263874e0f7a930c08b0af6095a87bcd5519ca05bc6e743db848e0c2a186d0f70e160c321e3c3c707b6159292fc4050e62167a92ec1011aa9496e082809aa4433dfc910525981ae028292bc58b0b39495629392538bea1462928c5e30a4e3f8c281838d068615f41ac524f9b7e35140b48d8c86f300fc1bc8028a49b03648f7524b8a462d7291fd23f0959492601d8039034540d681a8a2c9e83165c7a05247848e4916193830e9fa3360c20f84c91fa21daa921c075013d43662ca829d21b21462920c0ad07f513de2b885d709ed0ede25784b108620edc01443b5885e0ed4256523f8b9a1592875c2371f693f161d08fc48e6b0aa411b873504ad435e00f823f21ad01de04f807721d548f611b82a91d3a3ed4354c6a90ec93f7e7ef8f0ca46340547ad8742a42f148c2844009825e0022850c0d92141425e2769096802700cc0094eb589a23ad27ddc61f1f7545f62b59230a03b15f480e511d842a45f2772c12f1dc940be276902e800b00dc00250bb826242ea1a4c03f06911d5e1d08756a1cf17b4873511b8716485a856d11d223516be09490ac8a7714ec2d75233858248ca87ac58921e904661c18118a41f04c49074f6f80763dba081c131020548ee05f905a811f030c0475207817e3e728bfc12d22fd457609b915ca15304bc8545075817241d285ac2112169473e11591cea3db0e7490350af873a42ba27ec22b09f90eb61d691eca3170e648c551cd844a47328c0c3b1230148e60a2810c9ed7089c7b5505d817e417267ec0cb19f924e62b58938a04715ac8114741824e1d0243bc87910ed46260399188a46f050c83f5111871a444289ec39722793bae0df8eeaa46b165c05a82a4a1cf0c648738efca46708e418c82f4a4633f7c87a522f9eba1d94312522d82aa128a915c23d053948a67b082faa44f2bf431a52258a6614e4837414b845a052a911c22703c5478e1ac91e306b948861c380cb0c75487e06c80a0a22f11542698119222e122208cc45506c9004e0098005000619d408c521d80ce01940ff80230245486e019812d0c91486626884768533092414c807ea42f087490ac1390c91484e06b91ee8dd31ba420652118ab2158c201520f859e0422906c0d907a641ea905c07520f6026476a8166a3c3051c8f0810ca41315242ac82768d671acc3465207879a13ec1b052058bee11fa599c22f1665020e04180810ac9480e1e584452379480606e8416a3ab03648ea5089837e42228ffc34322f13dbe09e8f6ea3fb3c542cf51fba02a0af480542a39efe19bc7ce800b02290a6e15185590535401e3b586cd200d47e60ef81caa3ef3c7474383430ba647d61638028a3e713bc275835ca3e303548f7c075013147b604a8243010947ae11d874ca3d3170c2dd91e78676184a846c127211919361fd8e7b237a0e9c2c983fe8c531934314508fa31e0df207dc0fb211d479603680b90119478e2be850284c309842b251e18032051c1cd8068a3bf0e4403451dd872e01a28ccc16b005603240949198a3b70e3403451d99e921c1424651d78dc6014a8eac3cf0135431630285fd2189474e32e8f9ca0d70b3c175427f879641aa13ac2750aa209fa8e8c40106d1461e0a49186a39f13fc0f351cd8a26080a7bdcf7b0365472e25484baa39305b48dc51c787320d728e2c0d523870f6404d50b3a16606aa8e0c0d5013546fe06a8098a37b0d0c1c68358a3770e5c24d51b980de02328dbc38106c946d621184b2a36704ac10e811505d21b263648676a363153c20151af81723e727a3c1ab1e8e0ba28d6c689036946ae0798122a35301cc066809aa34f11741b251a584563b1a8d1c0eb0245) (q (ReplayFast.packedGroup 6 0x130401f8039074e20342b5932107fa101426d871b0e2e1cc4793863d0ea63be43fe85a52076146a990c80d0ad613042c988131012413c7aa52d19022130402b805b0902132c1d887ff0936204c2f58ab9101a3bfc3b5835725a2201a28dc80d007e00f401c83fd080a166c29083570a364c844034ab9900a015401f803900b61fec55c841707f943a68748808957316143168ab910194c862918808a5ab0e441cd83f88d873d049b0930c876f0ed473483b685d7403435d82d2802304c417586c30cce1a4c083801103b5435e86b84c709922ca286bcb13098a2c2a2c1d2550b05403e2bf81df21ad3aae01d803f08fd28e651c816309823aac7c5d0fb21f13aae1918a3895033e2c7ce4a3989822afc55e8aad098e2a645408eab14712a068158627151615dc7ab8a809d5710a41d88ea325aa202440687610eb21cac7428f351e720c544cb8eab048a4c82326d1890c991af62f481ef1e720c743b7876d0e561af480792aea6d349542bf85272112420a8efc4d1033d07d616e81f4a1a300fc8ef46e5a1a21b929b3c42907624b529b2c76f1f3e3a4a9b1c23906364b7e2c886228c6b0c6436744a782de337a17ec4c9083e4b7c25382fd0ed614fc31a47458ada162c154874524c145668ac82faa6c30e3c1be52978c3a4a5c25a453b883617ac29d535f8bd218d27f6c41d1fd94d761d980b108053cae27185711e563eba1e0c7590c4d0eee1e0853707754d6e2bb92829f9f4ce43ac45739f9e3e642b9506d9eba1d9431346238c464d6c2d3906ca6b73c342d086229d574c347559234a6b30c6487a50e18bda4382368c57904721b443b181551df2169c17d4ffb82aa3fea9abc6a70ec2189a9aac22b03c94d4e163824b061d4d461998f08a69f0754607453d9d0a3cf420f84c90a7a360a9a6c5891fad265620f84c913294d2e191833ea69315dc80a534780ea00a2938c61d24e14d0e9a18ef8a68b067c03d81a2a28f10548a353439eb60bea39fd2d10e7d4d067ad8faea67f073427b533d8ae24cee98b84f49f834cec7e052d58b260dec96a818708054cee7cc8fcea6733a1479c4f37863a3cda99bc3ab1cd23c627f4cf3d1fd14cd61d08fd0a66705542628f1ea6631ab4319462b8ae218aa825c4832095417e31986310a7e417a21ac41b090610d2807c2e106c6403a950c5eb25414cbe2c486329dfb17b477e532d863a45f2995c3b10969489e2b5862aa0730eac25a475b8eb618923b3c59104760c6c3b3902a9e070dd423f4eab86c607b49574abb8992489c39d4ab988123a7a55bc3f915570e441be4aa18bee184a54bc5770b5616847818eb295133c4481c86311e5216ac96d475787624c322bdc57b01161d5a53fc4c7146f17ac77f49e38bc23aaa404cab915562aec4048a970bd6131c55b856b265526562f58fee901320242688a371512108455c8ab715762aac2f685f7092211e423a8375265a29fc3a78aa11d4639a44f191290e8e06243ac81c9038e3a1491a8f391329278e4f18f2ea65b13445448ab9156e2aec5558a370bda15ac7ab8aa1098a4cae77f876b0c7a3be44f1c5db13c52a264048a8915423a8c89483b11d4a28dc2688ab9097e2aec99589951e824c841e88f51848a3d42995cf390ed618f480689e295132a245558abb146e17b455c8fe7898a3f9a994c14900d20e44993c39b07f54c96210849108f14c8e00f802302cd4c8605a84d1076239a41ba8e9a9ecf02d41fe42938442071414981fe8417082c7b3509f8ce61a7484f531f84d2484a98ec5d301f612ac0b3531b872e00e4068814aa093050c761409f813e028492192592092007402e810b249d4c6602e810aa22f0e0c88b4f4d848e3d3227bc4f7262f3e647d7531588464602849c20b212543c626290f0823b015c08e45738bba15ca957c5e9255d3f062ee8fc0a4cb15ac9325277899e49da819c5752065449e0e19126a6273b1c034803907f542fe01a90bea3f7176c8fd51f7807e47da392c7251bc14c460e28206a61f12fc8c0530d816a3a6a985cf5b1f514c262c3859aa60f0c5c4bf40158e2600527d4c2c11f514c1611d82f4a5ab17e496a53039692131459b5301847e07fa97fc34306b5129e3668f27094d4bf6334908ca5f702d40cd52f9884641a297bcb5920d2108c25f52f5881215b42cf52f388464b9a978c5890b354bbe2b6893a8d5f1abc1554f518c3a3d42976c4c5203d4bae15489c4a063055417b44a7a062129a974d2e312c143b626890eca5cf053c83452e5818e3d2a971c0b5064a0abc2cb9026a5c323fc38f88dca5bf3d743b986d11e52107c26486350a7b14f425352dd9426055444c52db898a3aca849c1bd2126076a38fc3250e3d4b561bd847e84cf08e41334efd85820c649128ef91dfa4b52133c58921cd096e12d82670ac947ae2c891eaa5b30d3401450d58482435296bc2370552498296ad2251fbd3bf63ac853f109a3bf2969c84d0e854b4631e8faea59f48947ef853f0d954b1e00c92c68d971b2c17a52cd89ca2d1a965c9c324622872964c92d1d3a2782963c05702194b1602e82b88c53138c31452c3807600e40cd42d185a21d7a23ec3ab08f94b069218ea2a57f08e4873501b883a106c583471f89a202d495f41b18ebe1d643a58f3d203506be0d780490361142638f8508a57f165c81b837b1d3648441fd83a70542) (ReplayFast.packedGroup 6 0x2b224b5c4f109de4d1a100c221052a0802362c68b0d8a04c410a906a8e7f086c84c42e5a4361972152c03504221912145c0a9213e19720f8c20f05ba07c2141c5df0bb6259a0f2c1691e9507560ea8ba503ca1cfc5c88c57051507965d281d50506079417283152712154c2ae85cf03da0b7c16b82a512d62edc0c3830e974b07540f282e5062a4e242a9855d174a07b416b829d066631025d2c28305e24e2417281e50e7e3a242a981d50aba0c541508313062a0cfc620817b05b22eea39fc1d505ca0c542a9855d17fe0a720eac4f109d60a0c0f481e505ca13b4103873f180a07541788317174a4c1a39fc4f109d60a0c0f481e505ca4e2416b8c0917a213b442981e505ca0c542ae85cf0e7e4e2a0eac4ed09e2081c275828303d207941728315271215742e78c19180a0b645d9803b03aa1cfe9bc830e83ab4c1c5d781d512650a0e0f282e5062a4e242e784ed09e240b497182070e7e266c9c38c1905b22ecc1418bff8666307239fc4eb05ca079418a85cf205a4b8c5d784ed062e2744606873f054e273c99091b08e7f0b940f292e327120c5c60684ed09e2081c39f91430aba152c13b938905ca079427684f125c6081c18b8c0d0e7e0c542e7902d13a213ac5d78571139617c42a9855b066a3ebc4e187610e561cc430589cf26423c842cd850705be0b5c2028363176e0ff40ca8bfe981b4b8c9c14baf956a0c5c4e3428b85ca0c5414581e5271213ac27689e910122ad49c88bae97a32e944bf4bcb8aa615745b0c039007a0a92145c5530aba13b475f8c0d05390a0e60b8b6103ca0b942e085cd0b9e13ac2dc831705060a2c1448ac1156a2e240c3819517a24a5c6148c1f154d2ebe6268baf05b22f2a4b5c93309d62ad49c484f103d24c144f4473f989a0b5c61541e594f230f42768a7503ca26342c784eb14e229ec2b882a70a461cfc2ce41e5987a0abc49481e5066613ac4b58a70987b29e463884ed14ea13ac53893890b8216e42918c3d1d7e31bc9b58612987b31c461e82e5062a154c2ae829d18560a144c64c7194f613ac53885d70ae2148499d4c6fa7122ebc4ee42e589da0b9453a84eb14e229e42918c7118fe0ca46374c7189da0b9453a8a790b0e13ac538852314da29ec3fb860b22463bdc757832d067a2ccc6388bee9d5f3e9c7574ef78ae20ca419a8faf17de31c477b87609d5f13ac538855d0a963aba7d3c4eb267e29c2757c277125225ae7d389dc85cb0b94199896a9d1313b427882210405315e62b803d0aa615741938e8918ad2ed65da8c1698af173c9bd496b92d6154c2ae83251d5d303e27884ef00f603b40144bd78ad615c45aa496b92d60b945eb897f057a220c188899b13a213ac4e385710bae173477c8759109a40c417b92e713752f5e5eb82e512d613ac4bf8ba50652303a5ebc4eb09e207a2365c2390d952ed616e8bb4974b271c0ea8912972313b4278822504050b964b5934105ca3142282c68703550b96172832512fd0b9627684f105ca3074192820685cb4e2462082e509d613c416e8bbb0a0a2e44031813b03ce2e92282d389188213ac27684f109de03ac5d2914303ce31bc033850518ae04841be4b91831205f40c98bd717da2e4405d8c751efe1a1c0d5810b22d94d06276896b13960c94628530583aa302260fc49d1e552d76248905292d713b42788281040e307c5ae84ed10120c8c27684eb16a2173c278902d145225ac0f4934e96bb2d7427684f10502081c60fc1ef183d029603880a50d0d2d7616084ed09d62d445ae93412609307e60f832918394e26884832b271a4e4c9c48317271e307a9c9d3850b9e0cc42ae832b060e13ac2768ab510124e462918abea71f4e342e783310aba0cac18385530672442414e84ed27124e2c628538da70a13ac2768a7114ea148c53c538b862e4e1a9c4d3850aa60ce42ae910906560a749c15387901207bc4cd538586621834637538389d613b44e589cf0a46271a5e5d11317954e065a0852316954df69be8bf0a0b341641c58389191d416682c8ca4a6ff0e141c18ca4a27313ac27791389847326c2828c22a6fb2f942828c02a21313b42789108a6f74de492348538fee214c0f787cea6f3056c0af8f1ca60f4c1c4f44ef19de22e760b7816b1739079627584f103c94dde879835aa6eb2dac5f3825317c52f4e5e78bd304a62da2778cef1173d4dce609825316fd4dc66168c0904a62dca603c2150432301a9b7c3cf06b54db627684ef08d60df29b5c44922ed492e9258b56a1770b3c85d4ef78e623bda990c58b0b0e272a968c0cd00d1457e8af8caaa40b089410051b18bae3c5a8bbc39723e545c62618b3083cb089c0f25161a2c232aa874cc0322e22f9a81dc00b215140d607991769d672e6c63f828d18552ae61678de8901b40d45814723846e1c8a400ca2f120e040458247fd89a235923fdc57f0a4e420a168c2d11df11c6e2a491b08a37146c402471780aa00fc01c805b082e0fea28dc51b007e00ec38b88010e361d4e21492048e371c5c40088130a36015c02d84810ffe126c2f584c71eae0ec455c47178e2e131440947178e2e1fec28d803f007212041fd83a7080a100c26d85930e2a43a440947178a3600fc01c83fb0772015402d84168a371204402881125a2200428d87fb09821c6c38b84db0812203238dcf270c7a3acc2d28f2e8a37)))) (q (q (ReplayFast.packedGroup 6 0xe6460c84eb09de0d6c8e3855b0aba152c0a1844d1e4a0f7c8c4822b066a09da116c20b07323064275860d0a4217042a985cd0aba152c276913918120fac29883ef044a08ac305847504f205ec5df822d26e20ab45908a59176a0aa44d8832f05390ab69b884eb055a294c9b98bb4855b175c98b9274845b25245e4894e841702845c2822d073230643068c0f01422e1415684eb045a0e64276853117d22f9c10c8bf301962e7c098802d09de13ac8e3843307320d6c01c855b0a9613c4112822b17ca2f8c645803504162fdc89e83df00e600a407181070cd619b47a4911d1dae0b749b68bb0841700d45f380cb173e00b4240838717fe201c10542ad89de13ac11687bd238d08b66078c03105a2f8c10b802f17e60e24156936b17ee08b45f380cb0c8e486c8898bb08c8f2ebc5e6865517f613ac277844d22d20d7c5b583b900de023a116c2ad17e613ac277822d018a2dac8b48bfa845b20b45f1820117ca0344156936b17ee300c5f98389042e00bc01c84f109de08b45b580730052038c0758bb1025a42fc16f82dd17de0cac5f4422d97ca00d46018bf307122f8c10b802f09d613bc11686470d420ce45f48805010e2f9460182170ab613ac2a583df089a4444512937d20ee2ec2116d36b17ee04e40968be9176208b476d8b6706a228925b3c4eb09de20161af87bd889a2fea156cc0317e60e245cf880516d6031415687bd026204cc5f4931b17ed1ef64168be304022f9401a8c03042e00bc27584ef0c8a3ddc33387bd179a47245b7907c8f7b08045f2803909e213bc03d903500522ec407190bf05be06345f742ad97e620145b580c5173e300c1c4882d17c6085c01780390aba152c5f390e926ea09e43de8b67206a2ec409382ac96df10cc1dc835e96cf2dac778886c900b20148d4482d97f6454c2e085b9227a184a415c2311db5201e27584f104a24d549ba47ff89e213bc01c807300521f162e685cf02f605dc07e46738b8217342768e7b02f611e2330c5c10b72479a050c0a10cc219cc5f887c509d613bc1c6835b222213b473d80a30aa6156c1ff847117621ffc402c3d917f51ffe1dc84330ab6152c5b583df23ca113432a92fd173d1f1627584ef17e20e34402467389d613bc339839518120d6c1dc87c520ea2de23e2c39509da39ec8f98c09014631c40ba8491229519ce05185530ab60ff42a9855b09da31ba330c0a10f8a201c41686610ab60d8c61546618cc219a627584ef072a1ffc1ad46619812028c5c1833d16e219841b185530ab605e42014661817a0e548f9843318122da43308b6720b619743348673105519865b48071043602f41c280dd0062028c01d8f6f027a3edc07180eb16ca317c0988b731d9a08a45b78b6d050e06f405390b50d421982416c363073220b405c80bd183a302460c8b70905b13ac277839906b60ee41b1882d0caa19748f28c1d181230645b880a905020a1c9028b6e905b13ac277839906b60ee41b180310146154c2ad9075105a0ff2415d08d01d22d948bf882a905b302433484ef09d6471c219839909da14c47e5820904562dcc5b6802f241e20445b2882ba6d62df2408c3832429201e27584ef17e60e54402cc0906b62dac3ffc3b920e91f161b180a30aa6156c20283fc8b8f113491b451b883610ea259c5cd09d613bc2dc835f06b606161cb844e81432f440c284b317f630245f980bf006213ac277913d22d20f645fb8bff173e0d6c6ee8133180600b40308bed01420944136826917ce3b3c87482ac8967028c2a9855b09662fea0c2cbd10146154c2ad8c3d030a12ce89c83fd2272154c2ad85cd0b9e13ac276803f1cf644447db83ff089a11c407e42e589d613bc032806300ba05248f98c4106b5061605185530ab613ac2778c7107fa0e5406e835b030a0524626418597be028c2ad855318e20ff41ca80dd080605fc0c2851b03aa15742e7830f09a2173425980710b8e01a41048c8716fe32745e2802b017246bc1c182e48b8f13ac2e381550ffe201440888070bae43c22e3cbcb226a00f402c84eb09da1f1228dc55d0b9e0c3c2e6855b096617042e384eb09da16e49b58fbd00b200f489a8bcb0a362f7c0aa87c5905e1f14415882d0a463aca638c55d0ab602142e085cd0b9e171c27684f10b7200fc73d8fb702423ad49b58fbc987b028c2a9855b09da302461e8c6f9cf613441ff4c4d80ca018c8f98c418b9a16e41a8844f0286467c0854c3d8ab63024615c5531e0930a616c91b2981313ac277839526dd2f4605185530ab62f446048c29185601d48ea83fe9857028c2a9855b09da30ac0ba84031cf611445d58b7f178a1d0403680b90cea197c7ce4c2b8146154c2ad913907fd2f262eb933c977f2f24615845508ae2efa615cc8508ba2f0a614cc090146154c2ad8c0f07fd307e27584ef00ea0f6480191c292d700ec079896a981f44e45fd4c09981e44e46044c1d8146154c2ad83fc983313ac2768e94981f028c2a9855b09da0ff4606c4d11cf52ffe2e684eb09de16e41cc9377238d2f460768bd1089a2ffc60480ed17a211346534c0982f22fea5ffc0ed17a211349b580a30b82154c2ad85cd09da13045fd840302ea11e473d4bd1a3e601940864bbb81d63c725dbd1a907f907c609582dd03e20ba434f86c69767065423d4baf8072303a5d2c4ed09de4d82564c9470116) (q (ReplayFast.packedGroup 6 0x10cc171837f0c95191e048913920b2049410583b90aa6156c5db4183a27202840c191a922d5082e048913920b20a74092820a8b5f0284298c16f0369082e11880a1026e0b8c89c84eb09de082c21991f306be016c03283d922d60dfc32280531eee1bbc2068c8316f6123c0d48bdb02de02348f28ebb172a116481a8bc0891f05ac8dc437f805e00ac4164231a2120ab2105c0a1026e44e4105823105ca10343758703091d0b9605081372272156c2ae84eb09de320c01b845508b2325c5e0818b17b6080c5d391690f7a2014042420382d2080a118d139014208b605b818322d601cc8e1420b826e122438086db041603240638183190630d41b582011845082e24487050d6600146414125812244e405084eb09da13bc1c68e7b22220d6c2288433089a0ee41ec812522d6082a092c09109d613bc1c6835b07b2444422691390142328426c9163024a2dea105c13709121acc3838b7b174e00ac0b7879300a5080e0738c5e83532e9c83f8bda824b028427584ed1cf6444423884330b5e2f02048c0a10b9a16e4350837f072a47cc227809116fe05ac5ef8ecb040602440508125035217342dc837f072a47cc227802b02d632746558c4917be2ebc5cc803100da446c32e91ae824b02442e685b906fe0e548f9844f08660284092802b018205ac64e8bdf026e2ebc7658b99189200c41018cab071608743254203814202442e685b906fe0e548f9844f02d62f7c5d78b9900da3b2c62480c109d613bc1ad83b918322e448a18c39184e301c609828704a61abc04741258d422dfa048c6a116fe0284350837f072a080c60c86611722049409b84eb09de0d6c1dc84ed0a620824115809109aa30e46138c13194e00d412983e70ed20e0c64340918aba152c13c84ed04160244477420b982e3014129886a812300ac0508661026e13ac277839506b60ee48f98433006a192c1c18091225a154c2ae83eb053e21f2048cc331822094c0da86530121080e0508125026e13ac277837f072a0d6c1dc85cd0b7247cc22786a109da13c43cd86610f3e080c1048b7f1872082c8a58e7b0c8e45343348baf0459082e05086a106fe13ac277839506b604942dc879f16fe13b475f820b09e2080c10482070f36198409b83b90b9a47cc22787bd00d602bc04682e504611e7e3cd86a116fe459405086a10cc2049409b84eb09de0dfc1ca835b077217342dc91f3089e13b4278802b0f3e452c73d8647055a19143b48f7704a202348f2806b00de201c78e80ed03d22f4a403c03917311e6e74486a10f362dfc74480a1024a04dc27584ef06fe0e541ad83b90b9a16e48f9844f09da00ac060879f229639ec32382ad0c8a3ddc04691e500de2e645d78bde8f3f0284060802b026e1ef4035808d1eee32ac613838b054908c61188f908f3713ac278820903ce3052334c02b09d61da4324825104a6195476c91b9179d0b9627584ed00621e643cd8b9b0a461e7a118c38b0cd22e6a116c02b09d619243b4865504a2094c8f28ed9170d049627584ef06fe0e541ad83b90b9a16e48f9844f0d4202845be80c1130e19447bf82e5183230dc0928b9701822e44612828720e504961bf839505ca17342dc91f3089e13ac277835b07721a845be80a10182261c7bb86890072034c4038125045a08c479248079dbe0282172c5cd0b720dfc1ca91f3089e13ac277835b07721a845be80a10182261c7bb8807005632941728647184a45741524987811a47940378b97175e2f72172c37f0d422df44038647194a321401b80a1018200ac27584ef072a0d6c1dc85cd0b7247cc2278987172e2ebc1008bdd186e01bc10d911305c9261e060802b09da13c48f2865504060824111822d2131201e27584ef072a0d6c1dc83eb20ea2e5a1bfcc9d0142324c06484eb09de152c350855b07be0d6c1c6837f06be10cc2599145026e201c24487050e061a2c4c38b6716fe321c015816b006e2f7c7a48ecb043a31225b3c0c90369261e27584ef0a96156c1ef835b073232aa403c0a1192613ac277854b0d42156c1ef835b071a0e641bf806700ca0d7c21984b31956201c10e8c4909da13c48a98203182920b65b6915316e5201e228882d09d613c440381e7041520b68d1914c900f04dc06491450c95201622c84551782065464b46a18142302435087ff8192324a3e2cbdf02d22eaa1fec03f07f91a86350833118c51ef601d8bba8d430a7427584ef07320d6c1dc91c708660284604914509da327409b86a11cf6114464986b3870e10347b284888d43321c64e8383006e028409b8399181245148a18c13005e19cc104910a8ce713ac27685308cdb1acc1554661818e03045b842e585ca19147bb808d16fd191e9bf8c8507163232172c13702522f0a156c037006a3082116c137026a311a105c02f00562db20c1c0c922e5050e016802f1741028610581430142060c067803909da13c427782e5066a19849b58397067a01a419d87c5005208b4057820704650a762dc85c10c25060e1058143030508b62ae84eb0a9613c40f487ff04f502860a1820b01422e640c1d13d0cc1050e050820b02860e6460c8b8b0c1a2e3427585210aa615741978b93054248145c4828505ae262c5e4898682870e6427584ef06b6082c2ad854b045a050c0c1913d0ffe0f7a0c1c20b045a154c2ad81830ce60fe20a1c0cf0072) (ReplayFast.packedGroup 6 0x18ac3b0872b1f3e15c42dc85b70bd218842918f2120663c5c431828524f9051646088c30bc622f42f288b50c561d647428f3b1139050e46188bb117e29fc3b5863d0bca178c46088b50c5622f2092c5ed1139042630b88b30ae63f0479785210a461d7c40486f5206e22dc2f5841b0a360b343144107897e40e425d40a185ba46ca048c15513bd01368e887408097013402587130a4902362f682c105f900260508143001208b43304009814206a40978091227a4dac0848009226206aa004c09122ee10cc0d480a1181200244b5814b214e19ac092808d0cb644f41cb936d190e00dc0a0803b025e00b4649838124763d245cc820925a100266048009014206a4097802d0286024489e81070cd6324c61c8bc509ae00cc6538465190e0e040c18f48820f002405081a9025e00b40a1809122ee10cc89e84eb192630e45e284d7006603946538107028a1194643838103063d2433a8fa50662312416782dd18263b9c613418389d613c4104821303ce304a084c009014206a4097802d0286024489e936b09d613c4344868d011a44c40928c0912d6324c5e284d70066329c2328c8707023d2410481e71826084c61c408d812245dc21981a90142199c853913d26d612cc1dc808d211a04240a5896b1789052e048913d17bd0426048913d16fd002605081a9025e00b40a18091227a4dac25983b922ee10cc0048c090cc244c4084814b03061a24345808d16e21cfc5bc4183814202449b5913d0012302489881430cc206a409781b4829702448bb84ed092239ea084c0a101224dac89e8009181244c40a18661035204bc9c2814b235a0284048936b227a44c40a18661035204bc25983b922ee10cc333808d02122dcc167914316d9052e050809126d644f40048c092262050c33081a9025e12cc1dc917708662e0c8d6808d9eee199c81d808c8013052c0d7818302860804004821d043630b2100c389046100261008203012206a48bb843300120282100c14b0406152c048913d26d612cc2ad83df014206a4097802d02860ee40928c9312d60e2461c915f178a086c20880331ec506be048913d1955060e30780908297182c04841438286024489e936b09660ee48bb8433014206a45bf80c10306321c0d7814b17bd060e048913d02862dfc2a5936b0966156c1ef818307720fac83a8b98835f0284048913d02862dfc060839726d612cc60c8cab035204bc016818307720e140d78b9923ca19547bb9099054a08746139109189106be048913d072e050c60c8cab16fe06a48bb8433014200e41009035184e44945e2414ba14e195c2474143812244f49b58bab02864c7c0489177086644f4050814b053a2e645ef90a70cca3dfc91d414b814204bc0a1931f01ae30240c1809122ee10cc89e839726d617342e7803900e6080478e80e301fa05049b68069055a321c104822f045a317c1c083851935050e06b8c0901220e5c0a1931b035e052a118c231012106be2ad855307f9050e05081a9025e02449b584f109d63dac0a1818322ee10cc89e9175021219ac0d7822d053a135c6098c49194e08542328c87006e0e047a4429d81223024118d13d192508b66048203812244f43ff80a0835f02448bb84330352060c050812f09e213ac7b5936b22ea04243338689035d06a6048936b227a2eaa0c1c091227a4dac0509131024a4c7c0a2c091227a318a092c091227a4dac3e280a0812304941cc84ed09d63a54092839909d613b47e581450142024489c84eb09de04941cc835b07b245ac8e383b9089a14842768183191e2ea45be8c47184a30dc016816f043200d41018ca103520e046068c84840723b45e488f2830702440928399014213ac277835b07b2471c226855d0b9e152c0c18b770ce608ac13c831306520c3c02c93788307024489c81250a4202842758183179223b4101822c8307024489c80a111e6060c116c4d91869080e0508091227213ac277812507320d6c1ec916b0772471c3cc88ed0f2e328426c8c4516f608640d4848509a223620c1c0a1012244e427584ef024a0e641ad83d922d60ee48e387a50f4623cc65084d9188a2dec10c81a9090a134446e414597220496092829d22a6442460a4125853a024489c9059014213ac2778125191e060c2269169028a2df483f8bdd233228945e14183824a08b464281830142024489c8c8f0192329427584ef20ce2ea401690990d16080c219835f07b216bc5be4203824a2ea40509067053a08b411880912272323c064905904062f741718c1f16f90b8e09280a1012244e48338ba9191e0324116802d194a321484c868b030614c2116c1830142024489c8125191e032414e82e320b213ac277838d22220d6c22683b907b2419c5d4840d16fa0dfc0b786eb0f2619220d4c09122720284219844d20ce458c322816f1eee02340058c5e8307024489c829d01420cc462d4125812244e4050822d0142060c26c829d012244e482c8125046204dc27584ef035200b432280531eee199c37187070c8e0d7c21982e50915191e0489139024a028426c8c8307720f645bd816f011a002c00790a909060d920d4c0a10306136414e8091227241640928231026e0b8c27584ef22c611348b4814506be06a41bf8b7b0772082e3228f77091d060e14e80912272416409280a109d613bc10583b906be060c3238231026e))) (q (q (ReplayFast.packedGroup 6 0x200c40d40438eea3bfc53f84c510461c2c418404184aa4ce435140058ade2152001c02f005a1f2c00185790f56176c3d682bd05d5000e002879d106e000c3428765202a1f8a001c7e3005a00ac0b882f1000600040218045005e176c80a875f0d6e0b4c16a85b10b5a0af417486c10cf605643c98858800b00ac017802d0c4e1d843b186a70d060efc02080050f6a1e5c3ef825502e2176c17587c9029e0aec92340418c4e1d8c34187610d4e00ac017802d0f5e1f543c3825904aa176c1758171046a01043e04005808e189c3b186830ec21a9c3af857d000a14841ab80af0ef61e242ed87f0815f0d5c2f1857d0a060d3437a802b005a05c40a780af022a176440c843b0fe216c433f4115805e1ec412a87c2815f4414190824726a60c3c0f192230592016414d80af0051011e015802f005a1f743d987910bb63a743b0875f0ec61a9c35b868304b209541698171046a1f1c020c2bb029e4912002c587001200bc31387610ebe1d643b186a70e561cc435b86fd1d0a1a0c2cd80050eee09541d3880710f10016015802d02e6135c26c8f550fd2000c0208043008e0114017802d0bb60bac16a85b10b5a0af417485070d821b1c002866f022a117a252c7b9005e00b435d84a50a721f4c2ed867d202a1d7c35b87ef05a519f62b5880a8a731ee435d84a50a721dec2ed92990ff114e63dc86bb094a00bc0168539029e055433e867f0bb60baa33fc61509ca00b43ee87db07563c6474087d90fae17bc2ec841b24e6412a33ec2bf05821f4229cc02b005a05c433f867d0d0a1adc42687650ff240a439387d0894b00ac017802d107a1e8c40787e7057e12940b887e10d0219fc29c8f9f0d6e13e41698847100717841ab881c894b053c25281551046439441844a5857e186c27285ef094a20c4740881d0dd6178442547e1805600b48ac44a58c3600ac0168155094a107c0b886830c9d1eee2b5904f14fd0efe015802f0aee189c3b086e70d4e0efc2a282590f660eec3dd46bb8f7200bc01683130fc21aec42285770c4e1d843af86e70d6e0eec4014845901e1f9c42e85e90c8e4b8c3e6480390161f8c3fcc5db10891aee41e87dd1006176c9a486bb10891f8640d87d50fc21fe2425c41b24e51fbe15e87ee877700ac1dd48198bb220647ec8efa8fe300bc01687f0908b00bc01692b4877710241dd44f9805e177c27c48358b620bea3dcc7b9109d12962d385a5005600b40aa8171094a19f240cc41d24f51fc637a86b724f616c416947cb8ae23ebc7cc87ca8fc3176c15f82ea8f731ee442547cb805e175c27c47b98f7220642b5802b0c4e1d8437383bb081220d23dcc7cb0f7220223e5c7cb0ec21f8477d47cb8fc23e7c1d3856b001200bc27c88450afa201c3e58851265a1fc23f0c5db0fc11ee6425856b20da212c2b5802b005e2db43e592e30f7208e49ab825896db3ea43f84805851220125b3c20d043237da55dcef309411d2627185df057a1d22544d3311df5261e1cd8f5e813b019c1e7809d03c20d820ebc02f03ad1cd62c587348c3318647f6400d842600320a2c0e90289204601b881083e3083c0f8496b8c2a3caa46cc5eb157520b62628a888c53175c314451f89a2147a403c61f1e990ece1d39146810b0ecc04246578722195a3abc4cf0ead201605d8c748077108401d41d7857e075a39ac56f0e691ffe30a91fa8c53185431441b18c3206c23e2c0d524151ef68f98ed08f4b1784822479f8bb648ba3cdc0c71c3d1e6630e923e8f2713147f74769873e08bc7b94753a40e135c93f473f843245ea389c63d0d9a0afc80a853905e91c467e78f2e8dd7178482646b588421244357414b841a1ad40a5403b807e00ec24885f708f51b7e01f803b0ea51b1691386ad14fd040e0b4810283cb00b406381e4811f3df4246400d84a6023c00681d88287050c829465f872e44448de8343232a11ac743852f0afa3cb4847420b8056082a1b2c13102de1b1476f400f8cbe1b7c7ce800f06c91b2e21085f71f411ace05a8597064e3f3228fc5970bf20dec28f930d26ba07f41d78fb9024211fa357c5e5089d1aa6016802b19651a8610782dd02370ba4364811a8ce70a241438e048cdb342c68382851a2119ae157902705363bac90442558ade08dc15482548aeb2bec2ba8b0508964052334c021004a059a21ec12d025638da059c12d022d021612480b3010910de21e85a5086d199e2ca9255220a4942286d08f06fa14341ff4661817e02a232bc46b210e00941be465585b23e92329c2a921d5192e2b58649862e48c2323c2bf20dd15ce18e85728c571aa496b46218ad616be18d85ae8bab15ac82745b98bd6131c7eb45af84764b7a2b9c5db1fbd152e18d87428a630af4166451b9dfe12ce3568efa891f048c0d1448b8b121672232ce9d08973e647494443854e3c22208c5d71e5d103621190e287fb0a84776829a86ff162499a42fd89964d9c75142e589a20682171c40921dd0b362718f82855b15dc7e242a58e22128214ecd3b2526361a118ccb71a6605ac694422d826a3522101c5790d9508061128393210106d633681b2835f0e3497f41a982b60b24923407d80fa15920c1c02b006245520a5c2870555051609490b28287110c22585d28213050c45b88bf021220247f984c1028904262ea88871186179445a85e3117a230445f81090b12) (ReplayFast.packedGroup 6 0x2e7e9758682973304d47a34b7396e62e625bccb791a4204ac6984b9b841208141084b73818e2dca5cccb730196030c6674b97805a00bc0158cb4972b39d426b8e7897270b6416f8df8972301c42824b8d89de3eaa5c5c1c700512d860638b60946728cc5b04b6f825e2dba1a2c00904da09cc1318503068a15925c4c213043236a2519c0cb14651f1e3e381e909e2174a050c0e901412e1e10a821d1bc92e166a085991a992df60198b7c970700f4110806896ff135c26c8e228803100423d4b7d806233da116c13304592dee036920696f304c409781271ad51f5e01c87d696ef00f40344b7396e603040648cd896e733240628dba96e30ebc74d4b6f826a04a46914b6d80724b425b0d05d19fa342255dc595250901fe124807f053d1ac635882aa946702f467f49c9879e462a4c9c03f23b5261609781aa930704fc8d545059f3a3dfc2824967825204dc692401b803601a248cc0d31231105e06c84168f7f184c24c84910245060630e818113062fd44b387bf17f9260e30e898509aa135c4c187bf1921264626384c311d5261630e8c9909b2328c65487bf888a12ea3dbc7bf0f6d260e26b8c948b6f16fc2db861292e743fc37e4955877210cc8de41818abe15541ff8f4102f606040bb897313060cec19a89551885260e30e861f14c628f419a8f6d116125ce4b9833518d525ce4b9833518a525ce30e861f098a25cc519831d132125ce18c831b130525a62af855507fd259e60084d317f125962248a2484232594108821b041a37ea108c9651be208447084965841e087410c8df492bb06ac7c080a692ab314c16c8bbc873f43441cf8fdc8803062c23a436b88b245fc200836a852b0a54364c22103fd19564ef8a09063625d2173c12705b2195436482e69293404401449439472435a499ca69063a26fa497c323220508c6660823082e30a1c0b846a182561a82492c4c511a9053608f814c923f047c7634919872a105a489d2e310e1243e62b880687530ea476a490b847a13ac2bf8564921308e4311489f909a3a14160831921c121762bc93628e531ca479c4859872a429242ac381234d07060e081e290a303a41c380b2909f08740168131213104ce0998137027234c21b3d23b21820d9a425c3d920f513fe27f91270ba610841dd48478292126a422c6eb1fb2403241ec5310d0520d603192c4849f093c2b246f394fe1bcc8254831890629fc2638e9e9047165c7b3480b9016193a40ec94d24662c8a3e4c5970f91206e0aa82fb1ec21cea40ccd2b1b0a05bc661480f863a4a02405c6f90dd51dd66eb8d5b02d2366a37ec6fd0ee9200e44f88cb063222ca3fcc31711610d261a4878906f91fd66f682cf1c691f063f187c08fe30afc16089dc830b019408581848f831f044a947ef91ae132447047e7935a13244da4745846e10243a247e38fc6131426389448fc7256c26189508fc317b42f485eb14a915ee204857a8fbf17b443047d1857e1f423eec317063629123bac77512651f6e92093128fb305b40b58d34829b06dc0a647d781a201a2008c215059e0042021c23900851f562fb911309a24c92127c1c9049e007416547d38476439a3e8c2bd14691f3615e85ed25451f2e01e822500d11f2605a8fc88e7f04d439f47c7838607a23e1c0fb0ba63f940b347c18992251a3dfc7bf098a131c50047bf9416132450147b7943a28542618a08894f129c6e447b5863a21da3d9cce71aae05bc6e847b191d622e418c88a48f5f0c6444247ad80c2019c15c47ab8bee4c922bac9ff0aea250a3d1c5510a922d823bac90b063a247a37ec6fd0ee91e763ce8ab114da0c5c4e1479d8f3a264c18e8a348f3b0c6c18c89848f2f055457e42a58986107c1524791888a4a6a3c4c025004e0b2a00bc017233e059a3c3c06700c6126a3bdca3d057a27a23bac929062e244a37ec31b06322422363c6cd1e4e055491684a10a8a20d2360c5370b4a127a186c16306191ae62048ea68d071ae449783230d051aee2ed8efc8d7325a43418925064a243c11d859121cd1a8e6f38e27059e353a253c4a71a9d1a162a2849e8d071a0c4b342d5874215b420482d509451a0e4ae8969124a17b43418955098a25942c48f228d07259448c892512d21edc14184b31dfa2524385892e85f308ec18d82f88d0300242e9467f899e43e233ed00726b118c629190328b1f0b240ad83088b1b163c95245879aae0b3c6f5453982be00a228fc1631cf9144603290008a0f15b4204930889f315dc86e8f58896712cc53f44a59fd21d6222fc2bf05990f262c6858913910efe11f91f887770e641a3835c85d74c1c18c831d12e50ba611e9300825b039c85d40b3825a12347c980b285ab13840b59282820b153c2ab83c9020a4702145c4eb0bc6174a12cc5a10b562aea11ac4c5015e18c43198f29207905ce2bf908282e308341454159828e11248dd41158636411a057c4c50ee218c426287710c6605642628771015e4cbc30485f50b0a4a142f585ed022905662628771265e16442f68988822b147c52b40af8b1a4d7a023c0ad0372068a022c5111d7d010e7ac8155245101060dc81b700d10016154925680071ee4017802d094a0c44001883d0fce1efc00287f5057a010442384f90bbe1ae2020c8550be221743f382bd0f7e00bc01680410f9a0c84021876f0eda1b9c35b83bb05a6)) (q (ReplayFast.packedGroup 6 0x2c0448181010eb712ec98187fc8b83170451c84da8e2b073484145c195462ab426285c10eb61c542d285a11fd11d6e3ad85c0909f2a8c18c8a5e8b83131426d455f957a0c6453b44ef957a0c6c4e640838abe020a265c56b23fa2d0a03dc33300f6132c42785c10b9a13c427784910976472c7558e6895130e04026436787020d9a3a9c0710ea5259e26b81ac924b3b8425d44cb8c16132a442d18923de0692007c741001e19d2265c3350995172e074914e899701ec24884bf09761814442860f065217dc30e8ea301f610a4619927109961b7c7518429092a17dc24985cb015a061c00d847f038e0dd499b45cb9f2e0fea055c3ab0c3a125424985cb216e02ac00d45cba22a0a6a127c5cb049d1b4e5a68aaf14361b4c5a2488580f612441e584be909f01ec2488ea30975200e04089248ea703243a947f18b122a22220c15b17ed0d1e2208346845b04bc116477b8fe21dea002c56f00091ef606a8bfe8f3704bc4b341058abe04120f0c52f03c10a3e2c5828e829700d40a542d18bb60b421bcc5f906f107c630f91f6837b36cc0f881bd1b5d19ee5d68c0517f915564048523156501ee198807a8857068c92480f30051070e8c482632309055e01b80311a2901ee2488157085646a433d917702ae10ac0668039092a124c034860b0c0a17dc03984d1066a01ec194819f08c611ac09083a71e823fd41fc85550ba63c2c119826d0f8e070c96c467ba26e055a2a6cb8d17e910ae19a842a88cf15542af840282af1244829849102ad101e26883fb08d606921f2c0e91851055e19a815684173fc48de847e82af01ec14e842b09a20ca40cf846d08c611ac090860b016a02c405690370c0a2e6c105854d16e6303c5e18c37170a1a1c3458003184e19ec1f282f126a621e40ab82071e962e6420382851c110f96401879d08122e546af8e6d109e38ca105c60b173600e478e83f107ca460c1e684670416174c17f856488cf2e6c10585d30aca0724165420b87722f845d68c8917fa2e04656812f006e0e143cd820a885701ec194842a88c317b4442442b8336119c0d0435985120aae05e80a904233e34155407b892218141ac860b0bfa3a940c6818702ee2e745b7807b007210ac8b08bc30f7a059c61a831108c246245ed8b73042230dc1a38c1318421a2c882821b0b3200ac6138b871c651ef60718bc68857124c0c3807b031e00e41f883eb08fe1724216842b1f72059c12587bc86b30cd47528359065230e67cb84d107f50d6624883589867187c8104359865213441cd924903463e5c302811f08da118c305903718660d6461ac61f18690d663348358986f26140d581351a9530d618093790ba52e666df8e0f1c3237cc16b8b98986703cc20a83a700d2100c74d85550aa6174c1808f0b185b46741194c139c7636047358219182530ae86481c5211d2e1e0638be3170d309e73590991cb92f8e16c82d71add08466df8e0f19b638646b882110182304a2a6d263213615345f14b8784322e62108c211220a2e1a5e3cbc701f530964b182a91385308e1c48524975702ec0638d0a8fc71f043f18962970b2e145d54b899712369c10a8db697832f046ae4b11962241848b88b408e7b3c3c39e848a956f13bc276855b0aa62ada607cc0f1b3d3086676859919e530160b48be097f323cc2b58c049323441c0ce492581c22fe23f7c7ef11ea264446f47ef8fde26444924c1f9aaa373c0b48d96983b385c72d85991ca1306609a81291ae5305e6788da302d6378260ac0bb018232ba609c2d9173130468ce82cb039209da607cd8d0b323692606d21321ed30262f5864697cb00f40e38f4e97b72f4c5ed859917ca2f0a5f9cbf324992f1e5e38cad18f230a462544078816101a0f0c1e102e52e2e01f918f06ee2e2a2cfd0cf0b3d301e2b4856f0d05006e8ce82cb0466006a602c8f510fa23cc2d788ba9807007c0e28ec0980303b40b34bffa2a242e25fdc42309690b9e55c82e697b72f6c6f14bf9a28201a20e0c1c10a0215925fbc15f23e92fd613891e297e71604131856497e303845ad4b618b0209ea13cc23f04f128ce5b08a3285d30ba48448278841f083c7014bef82d235625e8c5db1e2507c66df8d6d1a0636cc6e3828703e12da674683128ce701b4282429d96d20a72336c6730cda2f4470c4bed84623fdc85e4be989c61ffa5f3cddb17cb357c0b78cec880f101c4624bdf9b722f7c6a14be3a1560e9c1cb87bd06860fe20b8c12b02e12f7e0b78cd697bb373c672816b1b2d2f6e6b3816f19e52f4e5e98dbe97632ec467a4bd399b605bc6a24bbb9776374a4a4d1030b1e25225e8c28d1be52f3e11f8750979b016c02b849a82e30b740b84b9d828e41fa1a3c397068e478a5b5c1ff211d2da66628d2d02d632ea5b2cef116d62e745b2816916d12f2e11787d6978b32fc0b78d269787378c6df85991bb519ce339866c978305bc6754bbf85b23ba25dec25d04d615925ddcdb90b32372a5dbc54f20112de62a492b0878f376c1e38d9e96df2dbc5bc426f8282431a12fc25f04dd2ed60a38fc2878f05a46af434584c60f1c1a24bb182de32c25a8d1ab03451c8627184e516a1177e1a7802884e31f1c8ce828a84c309c413044f58bbe13d49698720975f3c2c1194b85825e04d45c24bab825e04d46a34ba9828246aa5d3ce8d067d2e862b5856f25dd) (ReplayFast.packedGroup 6 0x441c60f8666814b02948c48bdd11ea22ec0ca80b50a0a0662151c0a9001629cc151819525c61e740cc42a38152002c052cd971ca6373c6868137017602940d941ff811a2d32054c18f0016062c0c8878b125e394c6e78d7b1a1a3904151813701760b7c16c81b31bfe38ac34382231efe02a40ff478b8322394c6e78d0d1c8204dc05d81b30d0e3dfc3ce80a9850202a23a6c79d1c810a8e7298dcf026e373c6bd8d0d01760a8c0d946679ca6373c09b8dcf1a1a02ec333467392c6248c18c892c83330fbc0cc83f51cc2366c7328d7f1cba116442846679b2e34345c88dce8b6f4cd456d4505863621f2046cb2b162a2abc53581550119104e2c99255167d0fb619292fa85730ae419f43e391ea21ac45d88f104ce229a1e6c96104720a4e5578b4d169229ac2c4874c84fb2aa44de91eb14c9098647a88a7225e21f439488ee84a72d345a48b451586148c59f41e797f223c20ded00320f5051688886671cf502062ed82bf2685003e1298cca80172f1c5e2800b032a0f9c04083e307da003c0f383b9082606f45128c1f18ce308406f814483cf216404041bd81be0ce42f29107183242743578063079a0d5c30985c90aca0a4c80b40818016065c19f81bd0102079609f86070bfe431a0dec00f0016065c19f9107027e06541f381570c0e17fc30690c7187632b45fe8be1193e2eb410d838b026e079200fcc291a35002e007800b003e0cb40cf401f801e06f400f408197fa020464a41bd865a002a0a2cbbd1fee0f0a005cbc7001e002c00fc19b07de2f12005cbc50332003c1f3801f17ba0cac005401f879e007a005c43d0016361c6ef8dc71a0636fc5ed8dd9043202f482d878b1022197200fc3ed07c60f9c1928199001e0cac06c809b003a007c90f843d0a22105c8c980670b6e07fc13081bd0216307c00540c181920512040c4d9193d002e5d581ab0d0e3dfc33780810a0a416c0058da11b3a45fc6b4408199f6346c67c8d1501d245fa007cc05001e062c2ee8013030e062c60b8081220e43da040c7ef1bc239dc68f8137018219ca009c07523a9003e5e38bc5180a003c61e818f03220f9c7658c41067e30dc00f80811c82455c21e81e7244638ac7298dcf1c9235ec60a8de905b20e0c22c82150025079e13e82b506ae079a61bc0ed186d31067658859067d30f60768075187a30de61b9156987b03b498c907a986f059c4978f4e801f2f1c5e2818f07ce003a614cd1909b2340a613c92f0b1e00a2610cce520ea3432007cd551a1a394c6e78e491af602ec1c18459001d306684e85e506a2184c1178068982f33c467784d519a1304e18d8e7e981f105460740ab8156226a607c41316b530162678bc690c7218c18c88608c07180c2fd85d297ff27fc2418a0885470a8c34342eb85d627724fccb0509062c9214fc5d90bae176c4fc41fd83fa0a7a5fbc191067d254e2f585ed14a124de4af8953128e0dfc49b4bf5a2ae490c87b4bdb9ada376422c8dde88bf186c22f4bc98b122bf2129c2531b5510f660c843d1ad92f1e7298dcf09aa395a5e2ce531b9e136472745dd978a177426a84d71ce12f166ef8de109a6376a2eece7309b239da0c2c185201e0d6a29dc5dd058214ea29ec53d0eb11c2e8568ab0864f0c9c3854bc38aba173c9bc8f1a976327447bc8ac097372f146b64b81970245bc60b4b999762340a5caccd51a7e05bc6d94b8795ba022c4b14b81970234f4669816d1b112e167108e0b050a398a3eec9a30fba2a125c0cb811a5e05ac65e4b8182de05a46634ac394d62d1439489c094730c8c0cf43659bde378471c8d6506ca33c213cc2cb233a09e24fbc5790ff927669648aae927f2d345e48b408ffb08e49a140c38ffa36fc0618cd08ffb031c0608cda8fe72af4515864713991f962ad91291e311d6e1608a6880f7002403d46d398fa174a01cc039007e0fea03dc33300f51b0631386c10c4918be2ed89f68b832abc4e091eb14d5157e74b8114886f1b4c4e040ab8c9222c203dc49100f61204194855f0c5e02ac1888437149627ec49f8e9d0eb23a1479c8f09134910de815875f0dea17043fe902b0ebe1bd42ec843713b21fcc080870b0872107452f44378bda3f9c3f2902b0ebe1bd421b45c1970e23c2055c62f0abe124403d84810626414c05584bf158640ac3af86f50eb617043fec43714311706815875f0dea1d6479e85c1266610dc7528a108b8340ac3b1863f147217044f284d702021ff23adc5d9117e3bf445640ab8c5e157c248807b170a18bc2af807b20561d640558aad113e29a2055c62f0abe01ec815875909020cc4302860b0eb62e0444f87671e7a4ccc18983290bee297c4c480ab24e12e06815875f0dea279421bc101086d1d6e2af807b20561d6431788bf113e22b2317c55f092201ec2408b0320561d7c37a880d086d157e194849100f62d7c2af90530eb628aa2afc07b0c161244580890316be0ca4302833120a628ac3178101097e157c6ad462f80f62af42488b0112062d7c2fb84810626414c51582bf0bc204045c092710c5e02ae872815d015518be55e89cd09de164411d906f0c5e16ac7b44ac395862a2c2bb85af25c626923f2c7e50e1628425c3c7a1115a1c2c2f68fe711cd1d6e58089030202215c385875a94732a2c556902b0ec618fc26f8a39098a2a8a5c2c9fb1516176c77e8a4a9703))))) (q (q (q (ReplayFast.packedGroup 6 0x46145f981c10afa1b0c1b242938f3a31dc1d540f981362ea49a2924906ae098407c861f17860c446198bb517e61b0c21f872481f3053c0b3918d0f3a0a4c07c8c7b0da5098e1cd809b2492187487c8f570f0e478424d8141033e068c2d9814f22520fc4131879d05e612ac674835d91ea21f445391eb11750bce1e591808287026c2fe860505e612640a1835d033e2adc95990c70c3e1e741e143df91e22c4c5a584ad106d0d760a182f3013617f419f8605156e4acc5d4934507fe187c1888c33176a47bc21f835d07be1fba1ffc79d02ce03ec1e1cc7318fa30c4640859909590d1e2f58f2282870bcc24c809b2492125c03485fd0c0a187487c84230786174c1a3815d233a08cc0e38142868f492421183c30c3a431c0cf42f3813617f419f860524921e1c17984bb068e2e741ae84ad0fde458495991dd02824d141d5831123de0f7e2b48bd287571e740b38c7901f50d7671c8e731cf238946b28de10712166401688390e7d0d1e3c3809b2492067c0a091dc85e7026c19f86050bfa0bcc1ae8065068e3fc4987434781364924894816102ba43e41d5834723010eae30e931d095646745c691e286bb026c924878723b90d1e1d584ab085e0d1c1ae8fbf0a020f7a1e6c3cd16861d6442682f705f608e433942f38136492430e819f028213c2050c5ad05e60afc7ef8a1c81370cec05040799eae41ec04d807917f50f0e2e79129252d05e69a48a1881430cbc05041719a1e38b46be8e1702e2380207ec8f116262d2c556870f1651028619e83ff0736037490083a7108e05e40508f0901fa05dc0ad815f137a0f0c1f48f310292434401f861f0bca0cd430585fd22060d5c21280290f8e153c2e943c3873648041d3814f108e3d5c201858507851b0e256835f0fc61edc58887230ca6242c353876104ed0f0e19a91031e9e207c4218afd105103f630f839b108e17940a490fb178603f40d290c7024617142fa8025061e2aac90840fda6a60e6c900884702f602c47a784250592056407e40a187fe0e6c06e9201074e05e44238f57029202840bb866907861b0a0b8c0bd02e11b0e1cd9201108e3d5c0a7833506ae1e7472182938f3a1c2c1af8b1104760a4c2eb8eee8ad312b41af82a90fc50f0e1618e9b0d8607ec8684263a312098c1e140a187fe0e6c0a480dd02f243ec0349201074e211c2f283350bfa02840d288d9137a15a463590c6937b154c5d284028ad33d5c3858357162212b42b4835f0b1626f42fe85e5218d26f611d8f8912d616bc5ec849d165923661618e9b03f6195a050c3ff0bfa182c19a839b2402211c0bd80b507d60fc405043ff8c160ffa41bcaad16523a0c4df443d863a23621ffc33502f200e41ff858f22060cf42fe843d02ee057c1fd8343005110f601c858f22060ebc7a081b902922524539830b0612156496a83f900d210f42a7c377175d0ffe19a83fe8a2b188459543ff82f200e40dc85fd0c0a20dc0bb93290f0e25a4041c3fb07222adc334908f155614541ff854f010525a62229314906f18142fe833d02f200e455b81b9029226f424b8069041220dc0d28969218d20de0bd80b50f3a39147098e3f1c4e35d41c48599019600cc09588371f3526f619e8179007206e43c39329016a18d43ce8e451c26166471f42a385462b9a278d0c7024613c42ad801d0ea121460fb829a828711141db40a18a2e0d5c2f2839b014209843ce885118a631446c88cdf0ba6050c0b6843f1aa902863ce8c5318a2028498890a0932336446a7816d19bd24b630e919682f3133c305833502f205fc49684bb07c924b622283e492174e045a348518f3a3c2c050cd911c4e35d472280a11bf90f9672c8e411b2e38ac1f28d7a8f17175c593474d8c8628da31acb4b16262d245798a690c6a2ab2333cb2d02aa2ac2282d2e30b2e3fdc15044eb8c3a153c2ab83ab24b507ae6e38d3b059e36ba0e0c1eb09d60702114c219043638ba0f1c22903c512c68d2908e847b242c11e912a887b44148c8434187321f2a0ccce171a1e0a1c70041858ad64062054c9fd0906281a052cc63001702940058185015212c4282832302be309c0cc92b902be0c8c613815b125e3d3c883843306823b2c761843d0a220d0c7298e4f222e39220ccc3230fde43dc333819924ba1eda333cf3f06963ff403b45058a3e0612258ce7d14721fbc8838c1e830b02940058185015212c438587ef183e264405a835f1ca6365c0aa8b07165a115c18d8d7b032639020c2c185015214143db464d9f0206ca282c00b030a02a43858f87029e0afc2ed850513ee1f8a282c00b030a02a438582bf1f0e053c971835f04760bec7ae8765202a15ac256d0d716950d7e3f389c285bf23cc47a88d711c24a84466429780ea300213bce9d1dc506665738af709922baa0c2c00b030a02941db83b5262a455c72b819904ee15f414b42a38202280a14bd1571ea2079c87b924d0c9909de1ae806107c647bc87b419997ea23cc47a88d711762334448886b1ca631846328e9d0bb217ac22982bf2015061605283b7047e0ed4005818503320eac2c084ad0f32174415181df077e1fec13b82971d790a8e1d584ad076a4b8c8e390d306561d320ccd00f06bd06161db815d076a3d5c21185e5030902a672b80a5801602a415180a51e860c8c16f9189032a06645ee88f510fa0c7445342df8336) (q (ReplayFast.packedGroup 6 0x9a617c841f12c615ac043826906ae2d047d787610eb21a9c79e868504ad0be61538f09184909a604389630c2a2b7492c8f1307423c242d18735138505665a68b2d083e0eaa04bc36514e611141378b1706ca020c04d809702b20a7204bc49709322d342608097010e2d2c24b84c115ba105c13480ff05f22cb4333903f1d7109a660f83c704d2493c26785990cce182c6d243ab965a2ac43338fe10da1025e4218e81012e199c5968069083e07842508b411e521d8c7d743458c3e2ed217cd1b50aae3d4c2f284970932187430585fd125a0a741a28c1e84df0eac17c83f306ca026c25d8bcd14e6187c1918bc320a60a742fe8605231209ba1f9c2f90756020c26083f302b2026c1b284bb11fa0a7460f918906520ccc3ba85050f390fce24092e307be0f541f983030c5a17ac54942638f3a098a1ffc31b0abe1d0a1f9c76b0c7a1db437a8b43162a2bd450d841b13c509be137819a87db1d6c83743af87be0ebc2d085eb0fe22a4c18d89ac875f0f7c1ea856b1e461e2c7eb43ab86ca020c260809b075e0c8c53984cf07560fb45898b1514a226b450183f1863a176c8be43ed87aa185c2f583b516922cac53589c11436258420f831d057a08dc15486330eba1db40f681ef059a104c5a243d58b1241021dac5eb076a1dac31e83c314323a744af43c3a19a3c8c50543b5946e24cc3194179968605e456c43af8106130417c83af062a0c940ff8303155a2a7c3a68a92875f020c17c83650982026c1d583df06062a7c549874d155d0c0e1ef830302aa2cac31089b487574b0c2f2849907da165c0e080b5054217f42b0855d218d0e6e10c86b086bb28dc2b5876b0c7a4054448430387be0c0c1ae436585f2053c1b28b1316962ca439d8f290ee21d8c5a48b4b162617ac04184c10c5a0e46299862686cb020c17c814f09820d9458b8b4d165a15ac20f84a11e521d8c80a8a1c86cb020c26082f9029e0d740a7830286bb16245838b150ad61c22181c5eb0b122bf431685d516550be6267808285e7045474b8c1285bf161c716429590321f64666816919710a4e94f8e9705f109963c3826481e31e740784099a5f21fba041c099065a020a135c0d700f1020e305808284c72d0c3ac8e8503962c5c5588a6d0d9e2bda0e5cf0f21ea17ac528410d8ad603e431385a70b5a1d647428f0f13863bd455840fd8a1a0fea078c1cb0495020e04c8323064a0c5404d8083052623f43c3826b04c6051c08691e101e241a408382df01fa1fbc60e426383ce08c460f84bf0c6a098c1e98bbb02d22fbc6a185991aa10a4e041809906460c9418a92f904d60a54223829285bf07fc72b870b06be12b411d858b0ad6188c3338d968527079c1ef81ff1cae15ac149429584d6020c97c849701320c8c192831501360a52151d18904610a560f383df0462307c0ff90a30ad63074149c7b70e1648c41af426b86520262132c8fd0936434499342638c6a098612582610ad6169c2d6926b0ef5020e0a7809906460c941ae91010105098612586350ad603e2125c5c11699072e0c280f88107020c1cd8099065217f40c48323064a026c0e58bcd11fa1e1c8c1824b09764c8c3348b6b04c5092e0c683a7137a092c1e590f6849718741e983d5076a0edc615826283970264191808307360ca42fe818d064a026c24c89690cd244dc5ef90f70f6612f42b48bb716f209d420183b3211212c2041c0990c0a17f40c6832307f6020c1c8861d221e164c1a440f98c4e1d64742884d05ee2ac455690f514690266305809881a32d440d0409981f2026c92480d1073642941d38099028212640a381a30b660fac1f888350666072c5e18ed483971e74149409981a20e6c07c90a501be026c924898709362e0c1138f57013209840cf934502b63d3c12582c70395098604d92491786187c8628122813349241598e8d0f3a0f8c04c819f268a22140b380ed16d2129a04cd1ab0246441c00e809881a3183c068425398a6431a068cab701f2026c92480d10c3e43e412981410932051c0cf81a30b6612ec0ad8835062240b488185c5052a0ebc8c7826121ee0b7a130c4bb177a09ac13283f721060984131cd7b1aaa39241318e5684a7034430f80f90136094c0cf81a114e6048c05a87ad01ee03d418790970ab2158c32b83f884a7026c92480d121f203e45d4815b02be16cc02391bb092e3a345c192130666440c2fe8029231e0d3c13091010d861eca068cab701f2026c06881410932051c0d185b30f3a20d419981e70526314c25383f307ee2ef2068cab701f2026c9248253033e0684091910701a202d405880f70f3a026424b810718f2431204cce8d07c602645b4823084a703e404d9249175216cc023879d04a646ea149c1e71c8635d46a78e3d04c711741514253892e2e0c0348209044e0ccc71f8dc91bfa35d46f38e451c4e0e240648035005e3dd20e0c499092e0aca07cc60b0c1e03e20a1c1a11306068a07cc09b01f2017405680472356068207cc09b0bfa0cfc302924902860e6c8c1826301f2067c0d0814107d60fc405a80b1093601a428b83570246441c13082530046081c11981cd1d8a2d945c090c7095a0d7c588861f0ad613dc291879d0e1648c450b40f981360cfc30285fd0286460c13183a724922ea49a281a30b660fac1f8851701f21e1c8f084bb0526187c5e183110606) (ReplayFast.packedGroup 6 0x2bda156ca1d169a058c7408af7208604043af86b715ee106c2ed861514da17cc15e929505a60b345a381cd24a22d02151c083143a09f42c0808d0482020c58b861f16362cb453685f3083e2d345a5856b0ffe3b4c966427d8106023458b8add04fa2cb425e82a306462d344b18b8715ba2d2c2b686270ec21d6417c86e70d4e3cf412b8e1526b63ae411b8333080a130495989c285472d3420f8b4b0ada0c445368a1d0be631843ff427d82c64bda13bc5db0559098e2c88f2284a70c8c125c4cf028507fe05f86e920b5075e1ea81cb874e243a07cc5e102022e8c3a540838106023407c8b13162a2b9c501856b12a605e480d8fda82b329cc18892ac81f317ac041808d05e2072c07c883b16922bcc4a1895f02b215e4950901f16520c5433f40f9810602340e581d70b1217ac0ff80f904c6286c7c38b2b20ca2bd453585e10f9907fe041808d0396075c2f5824b14363e1c595906515ea17840808fe90de210ea0ebc5eb02f20c8c41f867e83974b8c0468b1b0bd629cc0a781ca82f316240ac856b1fae3f7c26083150285020e4a981d7010602340bc8b13162a294450185db22fa0c744d682631e1212f456481fe82f3075c0bc8b49165228642ed899482f3020c0eb817912a602342c480f90b12254c30b826314d6286c7c38b2b04a618b2131c5890ad6098c31686ad0785098e2c484c10f6e1f0413b83a71e121d847a082a724bd03e604684bd126e03e4568808b04c33c240ffc2a7066638520bcc9530c2e0f540bc81ff049629ac50d89c116563ce4129c41f0ed61d241ab8b3e84970f541da84c90f6e1f9c1f88a5c83ff2d2486b8f23165105e61ea85eb126e03e45958b29136a2b44315817883af1034046414382c63e2a07cc4c91e4616da041c08d0c3e020c1918311205a17142e785d1021a0234191902d0ba216f4539814f062203e41208083097a075c1ea895303962c4c58a8a511406050c4d641d78b020abc335827b02ee43cc765833e83970f5457e8b2b1652282c52e89b5028715ac2b9410d8d5e465c02b81b7001503e658d808c8143055440d853f15f9023604680a1064a2d345a5856b15620c5496540a1811a0c540508aad15262abc2c485eb021a3c32050c08d062a02845a48b150bd63c3c3b586cd064a27047d48a6a8143023419281ca811b02840468ab1169a2d2c2b58a6d0582133c33380f9079a4b8c3ce408d814213040468aad15262abc51b810d8ed618f486689e0811b02341258b48811b02344a984c10b121754316408d94d60c64267808c8143075c050810d028610da086c1d7014204340a1c2ed016a1f2419b814283af075c58a8b4d16922abc53585f30b120b0495f906f12c24b8c4e041d7814204340eb8b1715622d2c5368b470be60b04272825315ee4b8c0ff86670799094e30a85d90836402c81541d783ae2ab4125ca691dfa176c50c41d78142075c08641ff816a3d5c97c875724ee0574288838f2402123a0ebc1d702b23bec3af81ff15262a1c4f088090fa24a520ffc1591dfa29444eb8a67255629220ebc58901064b8c18981d71526294495f894683af4b8c2c4856b12a618540eb8a3513c220244ec85db0fa21d843af917d1fae404c395845308b638a416b850a83af4b8c2c48b430eb23a14426889f1b06275c4918a5d057e08e493792f88397254c0e58aad07da26fa0e5c3d512a61e742ea8f0c821b1e74086856b03964b2c55841cb8ad6254c1ea81cb1fbe1dac2ed86cd13c225e47d489d682b3176431740a18142056405a833b02850566041834502b22d2c5a48aad14d22cf42eb8efc82b3020c1a280a103ae056458a8b4d155e29ac57a8b3f063214ea0acc083068a07fc0ac8b1715622bdc5368b41083617cc160862882b305645498efd14a107fe2ec85d715e105662c489530ad617d455d8efb02b23f5c3b0852109921cc47ee90d321b20ddc0ff870b1dfa29720ffce692655075e05081d7169a2abc5358589257e4ba20ebc0830bea17943098521068a028449f856b02b2175c5548a65113e0f020acc5890ad63bec3b087310916166c1538405256504365a48aad137e0f7c53486351f523d5c7ae876502f102861a3879d06ba04341308263169a2abc05089c0821b05641ae82ef0f3a17d427685e5021a0cec1988253033d04363ce814f021a092a0acc1590c6a098c5a68aaf138229ac1ea87d2820f041c257415981060d1413e814f0f3a17d42f286130a424be41ef81d702b207fc3338c07075e0c0c385427d8f3a092c13e8ab116962d04536856b0bae0b049a1823b138509f64a983d504fa15c4151434796262c5458b8a930c4226b2050c58b0bd641bc32385a7143615ac0504303860616bc7c3415987be075c2c5815915622abc54f870b068d075e4e089c306be0eba0acc1590cce055428a41598476162c128815910822d345a08b2d0ad6175c4b584f71e2e4d0c1d183a503ad05662f5815886bb2d2c55689bf181228621a2c5f50bc6437a0ebc21303ad0a8e2eb8fde84df067c0d09107054509a65e08dd882b33ab432387b6812f0c942d94083812e020c26088f511ae23cc1ae88f0812f09bc58b809709022bdc20d8b4d0bb22d2c913875f0dea10e40808a1c813717cc160874a812f11142f2826f169a075458b83650106130404d8b4b012e258c2678b2d02b209a414e85fd0689))) (q (ReplayFast.packedGroup 6 0xec430e81d50b2617d411f819f0e8e093c0ef82ca833f0d1c97b819f097e455c1a2884721ed08fe2fa85930676183c3068607178e145c5c5931c83bf071c2c141598646050a01cc15900724b8c0ef8a9d164a282458789b3164608ec2b582bf0bb605549a141df8106056401c92e303bd08162ed817883bf1dec11f827b0ad62d0c3ac8f3d109a08140ef8155083e130c24f89e9052728f42a082f884f72afc59c89cf14f23ea40aa84c31d6d08fe5608b3b02aa2b045d882a51675081679e884d227e077e553829314c505ce4e889bb09f2268a058c335065e48047208e4f08121f7201cc15900722a7450492e313662c94591856b0c92296a01cc1590071025605883ac80734b8c04181730072077c267823f1eae0ba40f0820504860efc0ae809505960d72121c81310be216c3f687cf0c961fda11fc15d029e133c17581e1201e0814165823f0e2e10da11fc4bf076e214c6ff41dfa5c617d42c9928504be0d1c30e9369033e108c2f28b8d06b5067e3bd814f097e455c9878c6518c210946aa841924ca200414f86270ebe1d2c24585f313b900e626783b125ee12d45ac92f90832170c218842f021e067c01c82a3012b08fc0ef901c8073133c1d884b5085e16045ac803904620cf4197827b21f6090c19b403987620f4c04a80390ea1067e2c084cf076218742c98ed3250a090c11f833682e7133c971808306520cd4924819f02e6097c2678f5706660ba40f0820508a60efe8c083b70ba20efa229c58102ba0d741ec827886bb0efc1a68e6885d30a8c212841b151e2c144ff89a90c96293212fc581099e0ec430e85931da608fc1db8e6906ee0f2c1fc417386660ca419a819f099e4b8c12f817306ba01760f0857f02ba492402e82e904f210de1df834f1cd10d760a7808305d7109493282eb158228bc4e88bb116ae492c27a42eb884a499421b877b0c4e1d843af87590e561cc4175884d0b4a0d742298fd525521f744e585230a0d114e4cd8809147a07bc790442596be2f5c24d435d956a4aa44e342eb8ef60f042478b5f084a29e20b9d2e306520cd40cf825f099e492425f930f076e106417581df24ce05ca175c08305471c843bd843706ba0a8c3af845284bf053c2679249076218740ea859304be1fec250931523020edc8ab8419047e1e643bd805d0ace33a424d8bb116861d7c24782ea894317d41a3815d03aa12fc3a382cb004e0d6a24dcabf16be28b44e7864914f1123e2458ac114f62d5c30d8412891718545a185db0eb2213424585f3147a4aa44c6448b8e960b342a182fb1569067e26792490762187497192f7096a06842c0842f01620cdc11f8ed3033d114e5eb862685472b045178b050c360afc151435d86ba28bc4ff929514510d7637a86eb151e2bec57f85ef08bd067e26781a1016249241d884b5085e0cdc2e185d10b76067c30e84f100c60504102835d077e4482151c5e1101505660418b1b08a60c8c9718a73205a0c44881845b064640b478582bb14e6057c0a783112206163c1518dff10a6122c2ef8a73029e0564400880d16861d6479e913f14120404574448b93762cd40f78a6288b717142c992851fa60ddc220445381062c6c120861f03aa12ec25e90250b023b4c1918a73205a053c15d835705450f06517862914450a8e7d983c105461bec5af8a2d164629e42f7841f08490a8e1518b25163226cc58f8a5b08a62d0a151c41f086e130c250870d1e521d8c5a182a3145d0f0659d8b31167226ec59a8a630782114e2918508888f371c6c78d4a887f352c6e3816f19b910ee4ac894f266a24ea21cc08b15ad10de2f785f314e910965eb8be916a9105e1918f090d660ccc1588e8b1f8d104e2f98530879b2c3c1e689aa87e714c45ab43f1907a246a1f6ce9d269224f21eac7631d3a40542b5896f205a29e415d85f307a90f8e9a48e9d12690f7e0e6928a87ab1d8c2ed90150a6a193a1e6cf39149d0f0e8069055122d0f068068b4314210ed6329835716ad0ebe4e28357134d0eae2ca82a0874b43cc8998f4e80bb46a483d805d01a1095e56a8ad713da267c520856b0bd615ca122c56f055208dc12b41fd848a07f21b8c8011aa90d967b88bb086bf14bc792435da0d2067c21892bb21a50d1e2c983710a52145a0fcc5f50a5607e48c743379cd21d420fdc1fb0a56494a181c5930bea0a3a169c13f218d06963b3864713f5044e1ab8ab28147028c08981a4855b392c72384571aed0a8e1668b5685273ea44dd427d9426191c4dc41e786ae2cc20ebc89f244a0f020bccef90eb23cf40aa84a3094215142d893428133164c929408d86360a4a041c08311e623d446b85eb1122176c0eb808d14e621ac2bc80990fde4d344784099810623c404188f31122075c0468a7310d615e42ed88f511ae17ac9a6809902f10236041808d07c5075e04188f3112223d446b814f04fa058c47081d710d614f474e41d78106235c13e816311c2079c0a7858111ea075c57e427d829e020c47988910bb622ec15f808d13ee21aa0f3c08311e622442ed88d7118a079c0b187ef1e2623820f3c08311e623142bb814f1122176c45d82bf011a1ff4435408d81064b8c0f3408381062d3415189630af209f458b808d143a0ab4596841f06060b4c5a543038a8629b417cc5f30ffd0b4e5a689630af240543b086a705f23ed45a083571fb6) (q (ReplayFast.packedGroup 6 0x53c2f584c7011225f44f38f8505e502262f587bb13ca02344bd405d80164bdc0b192e3029e01740448a9b136247ac52c40898016017497185db201a1d6442680b125c6022497b40fd935e152c54c40b1913e152c4c0408982c629f44c787111461021e0f6809880bb020c97b814f02c64b8c01c85eb098e01dc53f87710c7e05840ae84cf00ba021c2048a830c8e2682043ce5709c239440d3827f0a22042c3d94077957a273415f82f280bb020c97b814f02c64b8c01c84c714fe1dbc3b6876b0ee21cc437a86cd0c7e1bac02e82bf06ca0bda02ec58925c64bdc0b184cf15062a3420490db25ea138426d82a7034e12042f2852102c60ca4198805d0c2617d42aa4039898e17ac2ed900d09661d64742884d0c5a14fc2c88fff132d002e01c80830016075403b808701122c945048b0f104e25445918e9d0ec21d643538731109a02c44d9809f153a0afc7fd409f864a165c1d3892f1e8606a478486b31f8e201c0af82b108823a2c1bb88231e9e47b428b40898112027c07e89e9145e05cc48e40fd813e05c407e8abf12de05ce36881551e5244fa0b8cac112e20afc11c815505f63d8489f40fd813e130c20f85db0ad640540bc87591e7a0a4c39c409f9676256c50a8e9d0ebe1bd43758aef0896079a044cfb30646027c20f80890646027c20f8fb301fa05c451787ed20aa1d6479e913f029e0c244a489dd05760d342f983c082e30c8c04f858f1f66067c0e3817302e1071e25d92b906e1067e07e856f083e0c8c1ea8f290df21ce489f86eb0a82053c17c8f4302e2293204fc58f1676256c50a8b391d3a1d7c37a86eb15de027c4dd81739e861acc7e3815f17c9021e1898087164a28244a88b231d3a1d84353873101624d444d940b1a47a095400283df1631021e05883130646020c7d9841f010e02265af8a2d12de15e41ea8f290e72150417c8a78810f0c4c9a880831f660c4c05880fd0ade130c0438a2f0fd61fa44bf82a90b16415426587610eb21d8c20586a70e623cf431f824504aa167439c913f011205ac10b83a302a2137c2438bff06ae42c451181d10c6d021e0418fb3062602c407e84c3083e0c8c0b884bb02e6274458289f90dd61bdc37886f50d4e3cf438c82450ca644fc043816b16ae13742be840524c505ce74e83d50ec21be435387310dd626a491e8255000a0f7c57d417181fa107c0b889d1076a1a9453d83570be60fca0b8c0fd0ade107c19183d51e521ce42a082f9131a0d5c91e8a7081fb107c1918971123a15ac1ea8f290e72150417c892881630c4c0418b3b12b628545878b391d3a1d7c37a86eb15de027c9a889ba813f48f40f340778072020c00584bd02e2027c03b80fd098602c40b989f315c62b945428ba1040905ce261841f1eb23ca42bd8abf0da22d7a058c0b1123903f659c8ad702e6102407ccce5243e393a03bc4bd18c23ecc191807719ca05cc20f80f9127a27cc5718ae50ade03f20b9c43912b5027e0418039001605c404f831282e32c945048b0f12a22c8c567856b07da022c20487610dce4a0a04fd3510646002c0418039013d03f617c8a44813f03f420f84bd1f660ccc19a817301f224f44f98ae315ca0aa41ea809f1b7e336c794816b227d03e6261841f01f213e451740fd9376256c59c874515ad03e60588f590af63ca41ea8b5e816325c45e8893c808f17d476982ff1ff2174a005c0390762133c0ac831300162a745928a0912a22c8c30d82bf047243342ed85790ebe080c9a186b7029e12d497c841908622ba408787a501f20b6c52d400b80161d5c26780b5064a49dc1c7829f1eae0512005c083099e02c47ab8159062618740ea817101fa090c17485e3069a15f4734804706a60df400585c30bf6460428183cb03ba0fec9208041031a0ae2005c61d099e011c2f1834d1cd23d5c8ab815906260d240ef819f21ee002c47e91ee833f15f42f1816102ba133c0ac83130c3a12ac98e8271038e140c151852f07960cfc41a87da808f0cac17682ef03ca011c1a9806881fb133c7ab915702c205740ac83130c3a075404185930bea08fc1d991ef01fa12ac0cf828b222a495207ec5f50b264a141a3918101fa43da0cfc083099e3d5c0ac85750bea164c0ae8313076218740ea84ab033e174c743902e833f17d42c99285068e0b2c0e3824f03f214641e880410c16418a0b8c083099e02c47ab815906260ec430e81d5096a2d642dd85c324f205c412182e9033e0d4c189834903be08c48c483d307f5077e42380410a5e184a0cfc33b065609ba0b8c5c30b260d1c94283b316b62fb407ec5c30b76211c020852b0c2502c604192f72486053c267815906260ec40ea819f04860bac0ef80b101fa0d542f1817104f639ec1fd829f8a224804068427b82ee0cfc41a87d7044e39ec15241718bf617f40c68189065a09ec88281711cf60a7a13dc5e3069e140c8ca871a81fb108c2f1815d099e05641d8861d0e8e2e3413882cb038e03f424b827a81fb178c1a482a3054a05dc90080fc854b0cfc41a90a501a20fe45e585490a050a8e2f1818d03120cb40b8871b0a06182c14fc2ad04cb115422e8d788163178c04192f7099e056425f930f22ae35542e190f7101a06dc0bb80b104ca09ee296861283bf133c30e833b0656183c0f28bc7008e12fc1aa8b5a833f020c97b924302c2057426781590626) (ReplayFast.packedGroup 6 0x17ac30b90cd0dd6011c04a83570116107c5e4814f06120aec166884906962522023ca7f0eda1bd4375876b0c7a43343b787310d4e162426385eb0c2e022c20f8bc91fa2053c2a28537012a0d5c07c8047131614c41d740478d561a9c05780470ca629bc4078b4e81f30fc449340478bca187c02340af8d56162430b85490aa20c3c15d85c525460b341418b9f14de0c741479281169d02564d38941000a194c12a8521012a2be2045c95913722bb43298357165d011e27685930bea4a14023403d8016021400a92e30106131c2f5808b007a1fcc0578a1104c625ea01ec083011600f43dd89e714264b745e4403d810629fc3b5863d0eda1624971808b00ee17ac30b90cd007a107c3cb80a186ae2acc2988a3a81174b8c2c084c70bd6187c1208311064629cc769858f029e057c1e4862d0ed618f40458afd1422403459b408b8bd6131c30f858104823b4c1e4862d0ed618f43b7872b062224bc5e4808b13aa284c4bb8a0f242e489c506835713e9022e5e485eb098e18b43b5863d0eda1bd437590cd011620cc7a7408b95fa2bb2042c0150016021404584cf02b2028448a8a0513be099c4e940a1899e0564050894f15362c84058c26714b102862678159062640343b087590d4e1cac398884d01421d5c93b8363007e0e3c2028c0f01622a6440e8a5681630c942cb858909960a9c161833f03da010495781fb129620241338a548143176c2678159016215ac07c85af014103e6495898f247a001412a83df152902560e690848117021400a800b25c62c6c0458581099e18741d38a071362209454d86471f62097c7698095179d022e9718b1b02e22c6c971900d0eb2213407e85db0116263c050cefd1301022e2b5900d0eb23a1458d85af1e7228c2042c08500160054267808302b23d5c03b81450ead0216041800b099e00547ab8b1b25c601de03b85eb010a1fcc4be89a70202178437940858f7625ec42289a480ef17ac26385910c5a1dc431f876d0dea01dc04289fd13ce02a420d8ead20de137c2d39286810b17ac26385910c5a1dac31e87bb034a40ac54540778bd6131c2c8862d0ed618f43b686f50c8e1bac8068a8c80bb0e44791404393720ffc5524039857e028200ac0390016020c25e80150086045402e92e3062601dc5a187610eb21d8c3738f3d0c7e02144a28ac70812022c07c411596162c845658a99140a435c0aa827680bb01745008a0713d61954416405d80ba2c344d88a9b098a3c0202ed0cd0ec21d643b186e71e7a213431f805d010b131499982d514f901764d5854b1521010e00a80390106002c02e8115010a054459b896d15c22af415f804282a3131c2f589390bb643c4427901e822b29fc3b58f27022a1eec5098f5913e1045653f876b0c7a1b347938589098e403421d80891eb21b1c5414089954a48cc530405da5c6017408a80af011227940aa8a10822b2cdc277870f157902be26385eb201a176c3ac90f11d0a26dc08a8aa280bb1eec53f876b1e4e16242f5803d0f2e3d64541403d84fa2a9200ac03900160bc402e803d002a25345858b21159628144a18e9d1e221d8454b86a70c5a14fc2c89261088626ba00ac0830b122e8403b80150f6e245450089eb152e1d5203bcba10b122c344a78acd098a0e84045857b08120ef42d586e4802b16241f187610eb21cc474280151e120a9c97a8ac7098a3cec51f401587c61d647428f3d0ec21cc435385890c2e01dc49a8ac7133a205440b84c51e463c7c11b82a9247a001412a8f550b5205440a987330996074c0e78c230746005203bc7630c7e1d6479e87610d4e1b9c03b84c505a901de4a292d7135500f602e80390106002c01e8077010b284451584f913dd01de25e8077166e25b45708f5901163ca40578a77063a09844e64077927240342ed876121e216e43538ad312ae14fc2c89261088626da01ec0830b1200f43dd8a13266a27c201ec08314fe1dac31e8f270eda1bd43b787310d4e162419185eb097a185c80686eb0876071c03b81a91e121acc1539259007a4bd456a8a43083e1cec3a4814f15be4d4c04285de80ef162403b81a7266a39044d0831d1485071e8328aed25b62b120d3c58900ee4cd44d08a4305520c741998e1880ef095c96b89b880bb0bc401c8083097a002c02e92e3064629cc816814f058e116c10387e1033e05cc502894300ed05ce0b987b714021c7477f419f94b22c7479b89b082e7176c806851b0eb21314086ce850799017630f8039010612f400592e3064629cc8168311029e17142e785d1058e116c10383c900ba2bf44bb89d51e6e283a02ec4c70bd6017403b8b37139a10f453b40779d22176c56989b70e22297a02ec4c7097a29fc5e482570ed61dc4204863d0c7e20c486684db15da1204086403980160174267808325ee053c0b1924302e600e40588589174201dc48a8a0713be195448440b1929a26bc590885d153101de5d08077129e2b343a289b080ef176c1f187610d4e01dc15f85af268608e44864077925629f496b898e807300e403b8089145501de53f876f0d4e1eec48d89f125ae25f201cc4c70bd600e403b8a7f254e02c20b9c4cf016a0c943ab9277071e0a7a058c3130162191c673891101162682058ca8312624b5c4cc405d8016020c97b816325c601740588a0702e328140b0c9df0c4225d2058d2f702c6)))) (q (q (ReplayFast.packedGroup 6 0x444c0489156807f00641968339003e00ec00580d7242601d483d825d056a022401f915701da0a5c2f2892f074900fe2fb808908020534763803f0c2502262e8842d015100fe35a8152803f0ccc00cc03b0016006400f90f722262f74765915717ee1eaa00fc03f00161f5400f403f801617dc00f84d1013d007e005807b003200ec005845117a62f9c14e8b7306620ca421f807d19d208640218387003e177426c818f03161aa45be8bbf1735007e5f38043070e01f414e8b7301323e5438080891a7619bc0c387411735006601d800b0032007c60f8b5d001600ec00f8019183e444c01f809189a21eaa01fc10f258e008c00e85f71d69007e005807b06520cc400c803b0016007c88991de803f0f1c927844701961dd400f918904a209b475884d1043201f42ee879d050206d40f586b0803f1dd4927844704320f1c065807d08a206840cd847102ae056c01f801f0512024426c8d6302d23682048cd3b1bbe19840169220807f01f4044873f1f2a00b46b140198076002c22880750bee05540a280190c1e0cfc1918191031206349368dcf16de28cc0718d7b229e19bc34381b30302024200cc155001617dc01d8451028a00fc936801901c6048408a818f1466373c3cd8d7b229e19bc3438bc5036500fe00581550bee01d4191892f02c240b42e88401007e3ad20b0c155125e002c2fb807523de015475a4155801601ec2fb807502aa49b499180191d690556005832900ea0c448c484d102a9056e1c383811cdd0556005815b034617dc1fd846f03e1054e2fb85bb0bc64444200408980fa28cc6e38d3b1bb636fc6ef8d03043200b41c38088828b3b2c9a58296826711a47d6410d833a02c61f58476811300c48ec4085850a0b5c18f407d845a04cc0a2403b8226002c2fb84bd09761084248803b0f561b2c2f280a10242047c04290f300120d441e5835707ae0224058833106660ca43df820100fa061c61a83131006059a03ec00b0bee068414a83f700fa0c4c915810c80fb187c03e81f0821b0c4c3ce818104f2174a058c00b00121eac08f81210bca00ec21085f7046206240c380b1094e04343e182b303021e72044c4bb097a002c08985f7084202841ab83cb069612442f290f30d961eac090803b06760cf4197833502ea05ec3df894904020a6c4c880890f39024e1a181af22ce07848078993012600a208ac0750229054668b8e5f06b238720a2cdc5026204d469c411da1123bac78340f981f2373208ad32320ae04840b340fd892a124c034408981fa02242698d9519c605b46a9411389a2002a086cbf1067d040609b8f9481fb364c6a8816d19c103ee0df8c0281f3354c0b78ce28163124421085f70802057c0f840af9c562ae46aa40a980ea0c1c0b340a1a226447c23c409f8222043c829811c81330e1c246409589aa134c6e54091a646059c631801901f6181482b408d897635ec6ff86a11c55022e72a84591af902266cc8d5702da339a042c3c5089d01de09e90c680bb131c35c8a7e808f084405340439ac6377c0b78cee807b394426c8dd08073107c26181b0802b017420f84a4801700540058085007200f4021894d1042281459090d71616176c2bc864302f22a6452b8f39008e26ba021c039001600540428083007a16240218089098a022c2b5870900ee0242045c94f01622a6a044c589128a2a4495f8a4e808700541d383230112002c2c48039002a0214041803d0086022c48a8a070cb217b44e9408b8016020c00a8085007200f42c48043098a022c4a789b10ade0aa411b8a590bda0c743ae873d03da07bc29080991639022e0058083002a021401c803d0b12010c26290cd0c863c8c3b08f3b0d4e260401e808b06ae294c3298920811716ac2b58fdb148d010e4a28a01161a26ac86685db247a0aa43b08b091e2e1a9c2be85210e2a095201ed2e3010600f45028b21135e435c585900d0b22190c3ac8f23046a213412c831501fa053c758403da5c6010c01e8161140d00f6021808325c600f4262808b13623c0454d408b8086020c971803d00ef13142b586430bb63cec0bc8a308087020c97185810c3e0904188832314e63b4c183892f0b1e053c0af87e11e1605cc0cf88251e9e12ea01eca01161a433408687588073021400a800b007a020c26385eb008601dc045841f1fd21d6402e8a2b10ae011c01c8abc8117020c03b8043098e17ac4178a11166e255c2ed8579203e011c42740778106010c2c48a7f0ed618f403b808b17921e5c0a7808d0f76279a046cf0906663d0a03bc08314fe1dac31e876d0dea162402185eb0c2e43343758077083e1e5c04680a11519023619283a70113243c3d1804680ef1dac366895910660224023cc571e120ccc04f4043898e17ac0218047083e3fa43ac807700ba28aa03bc5eb098e107c7f487590de2185c375900d139a2c042c8862d0eda29dc1ab853116a5011e4db8b3712ae16443aa40438bd6011c03b80430f76279c4be92dd0119010e53f876b0c7a1dbc3538589098e17ac86680430f2e24c44cc86530225011e53f876b0c7a1dbc2c48047012a022c7e885450a6e0d5c3dd872b123625f44ed8a2105520c7490b8303144d025653f876b0c7a022c5e48a7f0ee218fc3b786a7098e1eec48d897d015209140b584de81170f0c5094047864629fc3b5863d0eda1bd43b787310d4e) (q (ReplayFast.packedGroup 6 0x68e02a82b282c701547b9406980aa3b6a014c0550051016e03480558006015202cc5890b3d015e74f862c80ab1e9c3d487a10b1215ac02a814f00ae01643c281630e121e3a02cc7a903461dfa02bc7a909821e5426284c70f1e1b7c3c640558f521e842c4856b00ae015402c805b0efe17b40d2832321f644ec26085db1fad06963bf87850f52068e35d877c829715e42d7814a834317c42c6419fa61618920cec37b1fc5066e2f9803881470b0418b823b0c821afc14880a305c106462f09268823b422c08e418d889a0f643de417981d648e20b9d0c320b505c6001814482db000c4824167873a1f2a0b0c12f02d21d4a0afc5ed25d901ee03d8aa081130a2404440b7816e48e20add1bd0416124c23b415780062332060c483018105560a792f682a70c742f682c482a317dc2f284210d010306794863f0dfe44fc26f84db01823d120a5c88310f221cc43a808b22fa21fa0a2c87f110621dc43988811df61d64742935910e904ce04588830ff2230a045c099113a0c6c43a4077855a09940454009801201da096c00905a50476004860282370024863411580120ea203fc00900fd044e00484fe820b0024082410f8012096a086c009204903e6004829881e300243e240ef8012466a076c009218903860048edc8187002430040bb80121d1a05bc00901dd02c60048564815315ac97840a1863222ba04fc56b0aee231a04cc3190f6902562d08efa8037440c00d40938d5a433203ecf0d1e6a17b4455406580ca01f2048c59503f902367888a971dfd022605d895c810b17943df407d80ce0e7a03cc38306d5011e10a812c807f0cbc183403d81c6048a00fd1e91d1d006e29c8948802f0874107401397262f8c6b940118bee444c3d5809e801f108423d400b9c9a025401e40038026002c752800b00263a8c001833d00060cec0dc81b702ea004c0b1815d00161334214861d0bee1b7c23c847f0fca1814249860b0266445400d4003801e004c0b1815d00161334214861d0bee1b7c00186050922124c24a860b1d1a1532001c003001e0cb4008800b0026133421485f70142129c3d986df0672058c0a68475003e0e4c59982b30f3a03e426a8016803f002c00984290bee133423a800f06723a1c309400f8022004c0b1815d0006002c26684290bee1b7c05087e5001e1814307860b092249c419f84bf031a44548ce823301fa1054070400f8016004c26687b317be1b7c3f285f702c60574214861d08f2061c0c484a7067e43f48ce911504ea0a6c37e879d01f2135400740118026058c0ae800300161334214832906260ccc92483310bee01ec3f2847908ea004425f87470bca1efc13c84fb035d00460058013085217dc266807b08f211d419492490fca058c189833302ba000c30e858104f23a1c88640038026002c00180d500223c642ad84ea8023000c009800b099a10a430e815d02c64adc0ba91f107ba0cf419a85f70dbe11e423f87e50c0a304409940038016004c26684290bee1b7c00191a9231243940c6818708f2124c24a860f00f62e9a001c00b0006124401d40038026002c2668ea90016004c21485f7099a11e408f812108ea1b7c3f280a1029e058c9068189007610cc7ab874700f209ac96082bb0f1244548ce81bd016e0944049829b09e61fec198800300fa03c400f8011007e135471a8d611c422e143fa839a807f05445b38e1c802334dc6e180111b59007e01f801f09ae13645bf820d1c1900fe5c4803f09a60e1c6828db50296370201fcdb11baa36f46808285055500ee1ec84be803f135c26c8b7f1a3a0d6473340179b9237346e584d30f39004e00b801300161f548ad4017822600fc01d800b0d6a004c0db81b906760cbc00b801f008e182c1f2401f80260cbc00b90fb067a0cec0dc803f001617dc090817b0086007c24986050c16101c07e908708c6480423383a70806154c2e991151859007e0058013065e005c87d803b0d6a06e40db85f7010a11d400f91e8810b004c197801721f606e40db800b06de01a401d86b5067617dc74386130a5e4442021d0fb12920c2c1ba9210802f00ec00586b500260cbc19d81b9036e00fc2288175008e124c3059037010a005c104808d1c823afc0214085801611444978417040e023203ac0291f723c0a023c00b0bee114490c801906de184c3e5808c8087355471582e71af500fe19a8012803f0d7c1dd40198b6a16ec23c401380160064009801f16ba444c268810c803f004c01d800b183e01ec00c803b0026002c00f829d183e462413983eb0bee19ec01f85cd038500fe5d98474803f00ec0098c1f00160ca41724013801601d401d801f0032004c87b401f801601d4005807b0032007c1948331066600ec2288bd3087e33a403e82190186010c5cd818b030e00fc991866906260944023404385b2046a01fc15f0602187c178807b00860ccc0618bd3066210fc10c807d065233a42fb8451249202149bc81a31732022461a910d1f7206ec01f8b95023a2e5c134838310223aec8e940898bee16ec7438400810b061c058404799d210ac5cc806b0512011a01fc21905ae432c042869f0da9007e926831124da048421685f700f6452200cc03b0016006400f803f183e444c19691de807f007c00c803b00160cb401f9101181a0ad424a84930fae30e201fc01f0076002c01f90f700eb) (ReplayFast.packedGroup 6 0x31741c38017185e032c0248b6309a600c462a838d068600d40be817b189e2e3c144866103fe197433183b90e061bbc0d791bd081e179c2198599091231b4228837d0a1e002201acbd5006231540008c59000e317426984c1070e005c61780cb00922fac01a8193171e05840388ba31f3a441c32e84510e06123201ac343189e074c959879c8063000462c800718ba134c1c3804909ce046422a86db0e021232003c03117aa001c02240318002316400b8c2f09ce03cc0c48ba9030e421c6278451171e315414491b721821982003c02d00622fac1cb8141002e30bc0008c59019601240b480e7006a001c038806f171e2dd40ca8b6d18d2082426b8f4b1dca0e04219865f18a900d6073803117d605a401683970282005c617800118b2032c02484e909ce00f45c7819518d2135c0948ee50d0e10cc31b8037006a315460d865f015a2dda01ec1690002316400b8c2f009205840448c69032e313a018c00118b2005c61784e909ce13940ba817d02f62f546278b8f06ce0a24018807118aa1984843865b01c603ac31c802d1745000600b8c2f072a000462e803d17d63dbc0ba820917aa05f40bd8c4f171e0a2405e8071014e197436c86950d3a035c60d8223043e089461f8c0b18da04bc0279107174500f60008c5d02822d8c029803d002e30bc063800118ba13942368c610796183c30587910c0a31b4114851d0f7203fa022c965174500f60008c5d004f480c6304001872a018c000802d00562e8c5ba813b01b2016a000c00118da0e2c00b8c2f0436018c0478beb018e0e5402480dd18aa0f9c63484d5004e114408f805b01b2034c5ba8b8f03061c1402540278092441c1f58ba3171e00f40188f8e8003023c5f58017185e2d8c0618001183602c462a802701ba08641098c3f181604fc0df84fd008a044c08d4027805e036c6058027239d037601b80c70092139c2728f490c761a3436d836908a2441c5d1803d1309036e017802b181627245ba40b186860fa485780b08003083400040c3802e30bc0478beb018e01245b18051070631541a183e707d242bc63484d50162306c06180d6816347340e283e10161035e27484e501b5018e00b8c2f011e2fac063804909d2139402f80630412035c6368167183600041c18c5507ce31a426a81b30d0e1a6406dc1f3050a0a1c6278193171d035e10480c700920e2c0008c1b044630fc09586dd0d16000c0d54001818e012427484e500022e3c0ca819318d2313c26a828503e6030e94481b2800300d427484e5050e07cc34c869d0c76197400080a6811f0e547b780dd02ea2f54104813d002e30bc27484e502fa05ec6278b8f017a0a2463a865d0d3a1b740f98c1b04460d0461f812b18d9014e0768122802f005c63083cb10b1012e024848c807b05bc0b48b7517aa4834630401798b2005c5f580c9007a31741c384d900961144029808f174605bc0b48b7517aa318406b884a811f012451284331ef5014e5f58c5918ba13641c380c918ba2fac024808e8097005c5f58c59007a317426c8082807b005c5f58339187e31645b18141072e00f4636822f179606c45c780d716ea012c06181228097139c228846b18aa2dec86091b6807b0504064804909d2139c10e83890096302c113805b0fae035c5c78b75006200ac858806d01fe00f431b404b843a00bc07f8ba9220e2f545d1812f20f2040a00bc339187e1394271805318ba0e5c0de8163024e31b400b82271836302c025910702fa05ec5d18c4f171e0b3c1469092809700bc27284e3009e03fc02586e080a7036c09e8339187e3164024838702622e0c02d8c1b041208bc113803518da302c095802f0dae014c05f817b171d04c62738399071a31b462a812b0e5a1b6c08c817f18d104be27484e3059e076a095c4e509c608741c58524825303244b341278442058a07fc46b18aa00dc024804f070a475a027c4e709ca11442358c55070a0da2024c04917d604a45dc812f174604d461f813718ba11240bc4049809205d45dc812720922e8a024c049009e139c5ea833b187e04e4098812b18ba2e8c5dc910702f611442358b8f02e63152014c8f31122176c01488bb11ea3bf44534029810603fc0148ea511c100a647a88f3040621ac4488e9d0ebe229c15e86150052055c2ec841d202623bc47885ed253a1c7c04c40ff805212ec23e84be805317dc101886b0c3e23cc2f2815103f20b1c44880ff08ca23b41ab834f097a00a40b28ea281ff23cc101886b0bee10844488e9d0eb23a1430f8151058e0aec2f281f90922229c478856b0d6a081407f80111d9211ec16884c10c2647345f1932f11e9081688986b4840723cc47888f51122176c453917d25c6026204ac7610ede025477f42018afa072a0fed03711fd07ee46f888d116e237435d88a28037163c00d4093911a237404988a31e764d6426087ef02b222da0fcc42705921a020f8c003119d07b600188e683d716ac24f41e781fa06a20f2c0030fdd078625d8e4080ab0b0417a401b80aa006a07ec05501f901d602a807483bf0154186404180aa01020e0c0550381077602a851e83ab015419340a580aa02920e9c0551291074602a85de839f01545b8411580aa04520e3c055130d070e02a9186837b01543b441bb80aa20aa0dac055166506c602a8f248353015475a41a780aa3eea0d2c0551f71))) (q (q (ReplayFast.packedGroup 6 0x22fc8be804fa46a022a026c4cd1dc2053c0ac804d000622742668159000600f415f902b0eb221342a582f705f6051411c92e310c50136001803d11421aec12988b4809721c4023804b098a00a2025c3570d0621bc2eb886d0fbe146a024c90711f622c446185d705821ff2023c047002a4c52023c8eb11ce0054014804914fe011c46a82050f55012643488e90ed618f474e803c808f13044738f3b114900560238015120d011e00a887106ae005402488fa802b012c00a8029008e013c1ab9023009a1a0a027c3570052011c00a804b0af2013426285ed007a176c28d88f6809b13142f685d71f5e26540af851b0eb202647428f550df61c7c46d404b808e12dc434835711c60126232803c802b12dc4528029008e131402480150c3e0d5c45485d71f5e26543ac88a31d0a05447aa82c70d2222aa00ac0151139012600a889d07ae072a023c86f008e12dc4748029046a1dbc7cf803d06ae3a4c47c4047802a23044378029096e23a42628903115e17b404c8f3b0ede1db401e8f9f057a011c1ab88f90c624b82023c617083e0b3410088f8808702644574015805212dc00a88e910de010c11a876b0d9a48cc45740438142005600a8319058217b40eb401580520bc425b88a5098a21840a59055002a1d640fd8e850e3e3d5445540158bd6005201ec899113600f44478897005213140468889008617642eb888b06ae224a021c03d111e226c2628042807b226444b856b209e00f2022d2e3028900f6014889b14fe223417e8895007a3cd2021c4610a3500f618a824b0f5e221a01dcde91aaa38ac0238d96806f381c70d82871a2500d630d809a806717dc0ad4031863219f2003c5bb000d00be0308064805b1344021402b821e08f2013c4970932016a009c14501320c5c461400d8026003200bc5bf0b9211e2006ce05002635fc16e8e30800f170c21080ee800300045dc802b174603940068c5d000e0e54272807918aa00bc84a8b74801b001c0068b8f004e31540008bb900562e8c27384e507de31a422e836d0dc619e43a0400d802e2dd40008bb900562e8c072800d006600b2013c027000d00be0008bb900562e8c072800d000e00cc1f58b8f005b02e40368062805700c400380011772012462e802b008a31841e591ff22f231540128383009e42e436d86e317d61c0433c85cb17aa12e424684a9007900ae003800100562ee2006c02d17460114006402b88ae116463483e718a90036003802d174600bc605802b16ea003406c83cf09ca1ee41ca809d06c201a41a2400d81b20e540a38449013a016a003c00718ba00340168ba300631124829400d98b200345f580c9000e31740008bb90092139c0258b75007631a426b8031174603940b78ee5035a10cc34386890d1a1b6c34986ed10aa00dc62a4031806200d201dc03b031e00d2025c035007603344258c60806f0d0c8de83b90d1e4a3c0288c6d2122184401b403b806a31640008bb9171e00c45d180e5009601b45ba8c61000e317462c8001177211141ec884b237a3154029845111f900c6003803118b900d662c800117722f540748035171e01c4025403597aa00d4035806f16ea033401d4035801a2fac0008bb901d200cc02484e909ce18e4344803516ea0334039803ba386318201ac16b1dbd00360038c5d072e31640008bb90066012427484e7029200345ea80e900762dd401580c500de18e431b86650ca201345c780cf00b6082401a864517460e048e4907d12aa3152026c001177203a4025403589ce13a40008bb9001a2f54074803b16ea00ac019806f0c721a6c62c80c5000e31741cb804900be08243228035071231b201dc00718ba005e6308445007500360038c5d001a1114630400d800e31741cb800d08a2211a006c0011772001c62e8017174603940168c59006613a427387410ce219d431c804d00a6315488891bd0afa0034931800718ba005c5d1802d072e31640008bb9006601240e1817704122e3c05f8f48801b00045dc8c59000e317400b8ba300a631548de83b906861d043388f770cee1a5c27484e300a20e2463681bd212230bc60581d9001a09448f88b7480a7139c2728a88809b01340bb8b8e802f112491b4007800e2fac62c8001177200cc02484e909ce005c5d18c610b8e11340c690b917aa2dd4071802b00de18e40258671171e045c0008bb908ae014c634404b817e00045dc803300c5005e0008bb9006600b4072804b18d2005c0298b8f017e018c0268c6080c713a42738a80809b01ac03691c516e9005e0258c6900022ee4072802d070e00cc27484e709ca1d04026867118aa18e40358c61238a2dd40368016809700045dc80e5070e115c26980b2800f31641c384d900962e8c003800117721d0433c80490e0e1232029c001177211641fa8c548097012c62c404f89ce139422c8368809713640648387008a0404240800117722d8c228845918aa0e341a18e7b22223a1c8ca80b7068901162268c60807b13546344037987e04bc605403580022ee427484e5028e06ec3e58c3f03ea306a018d07118c1005e1fa8b8e800f11440414001802e30bc0008c5901960124003803102ea061c0c4818b17d62e3c627800b051219343304031800e317400b8c2f00023164065804917aa00c4634817f032a065c5f58b8f189e1364326880480632f540008c59000e) (ReplayFast.packedGroup 6 0x249718145002a241c482856b015600b200ac03d006a22bc016890326b21db416085eb0012186c00a814523d6053c017801711d23a04468841b0322117c47f88f90b264da200bc02d006a22bc48193590eda17ac20f845f11f200a400b835711a100be0168035115e00540a291eb1206055401740358bd60024016803d057e176c03092ce802b4b8c004c02d0012005448380371205007e00292810e6e148404388fe802b00540048035005a007c7d18759109a1d7c11c8029116200ec16085f300aa1c9c1ab803902aa1ec201ac02d0012005400f857904723e8c3ac884d0ebe00a447d84e31162012416085f3006a01540a78039083241a43d8401f9f461d6474280291dfa29fc4564015801200a40168015008e175c00f40478012241c00a88f9120600a453f93650079005600a8907120600b4004803784ce22ba00ac5a7005a002401485d9006e131c00a87bb115900de0168009047200a4469905506ae1d644658f3d109a3d6417d92f311d50026014886f10da1de43bb88710d8a16242b58a7f0bd6131c004876f08121cc402e805700b2166c243848500c9007e47d801f00bd00be464837f11d100b601488c3117e230401b88bd008e20242f4802d1172019c3a7802e805b1624460856b00c604241ab88b300d207ec24885f7005a221c29085db00a501a646084090b1215ac3c18781098e017404a805700b21cc424384850152019610d92e4808f00dc45e858900c604241ab85f50a4e22cc81b840903f6131c2f5933500ae22e4240802c806f23042eb8065117200dc40482fd096607ea01bc065117218744608063006e148c0178047021a0514394889c80cf018c45c88bf00ca0d5c45e4065918213142eb81250a35018e45a806303f623042ec84b3117d018e09288b511823f9c01888b880c34b8c099405385c63cba025c7130ed6417c7ad8e98807f3c9c31e86c08077241c46985d90dea10d401440378a46141c78a84108067131428d402f800622ca016c00b0c2500ae4288036804b17142fe805280170cc426782ef06760cac30e85ff0c0e183c0018143005200c409680d103f6002c1f580768047000c430401f898e005200ed03300bd002600488648033237c04988da802f29fc3b8841f0bd6162426285e10f9a030200ac31924663a5c3974013897a005425d40098096219a003c009066a0cbc26887ab000e000c01881e0800f005c00381b901fa004c10f801903ee00ba00cc4d10012001c30284930c161eac8f1800909a217dc010802500e9005e00484d10bee0cbc19a801b2206163c01080748027001c0dc80fd0c161344009833b065e0cd419e8233002e00ac00d9103069a07a200bc33d065e0b0c017400789a217dc19d832f066a002419e81b7037211e400b801908ee174400391e91d8e46940d382250006010435182c30265004e00484d10f5600ca004c335003a05ec0be833d00260a6c0048175000600b4099401d836e048c001817b02fa0cf4009829b00120cd42c7813280270cd4009801d001205f40ba817f067a06dc0dc801f040e008c017c0030265008e185858f0ab209341bc8122803f422407d935304ea25ca009c01d02f605fc0db81b9002621ec289816707f5004e00e9089001205f40ba817f036e06e400f802f040e008c9a980032226048c0308013124a00ea017c5f5206e048c0f280f501ee02ec083401f9d9a401490e83730926007a00ec17d02f605fc19e81b7037200bc02d81f7043e007401bc1210b2e073c150846b08e609240d4401d82fa05ec335817507b600240bf833d036e048c00e80f7237e000c01b90ff20d20792017c17d02f619ac19e817502fe06dc19d8041222600fc01781e5024603dc834402f80ce1f241d58561005d00fe88282de806f218c438402fa232165404885f906e600fc01781a508e90026001800906760cd40be817b006d01862fb86cb010a089476340378082444c01b86a30cd6422201bc04122264414351400980520cd40be817b02ea05fc19e829b028a00dc00487ef1e6600b40a28061098a0f2403e88b911ca22943b985e903de028a030cfb31186241c48288eb120222c411d856b0b1613942f881ef1b16028c24e8546801305d430e803120d216ec2e1800880bf000c45440538b7e0544052405189a21b2a027c5e90f25013637886f51d0a1d7c7f54041800600f201fc24900fe03e4150402b80560354120803f009a468419d832f1ffa1744946804f045614b4020404d865e0c2a01fc241007e01340158a73058e0b2406a8241060a4adc0bb91a1022a19ac7758050809b00ac16480d504820414191929114e6000c0bb84bb234203c433584911dd605140f281988057077c015824116c212f2015c04d04ea43547738bb716f2187c1979051005605dc028c66d02e1013e115861f023901369a5824121aa09d4893832b060d00c6751814f099a00f40ac8031062a0c940a2804d0bb61e7c461889d22fa22fa026c907118247ac4574031829e13340ac804d1206241c4608031115d01360a784cd007a05642ed804d118622c4482819f0ad6051404082391225013601e85db099a056430e804d1eae05443d5809f01ea0b2c88a8ef903921d64742804f0b5e48d40a2404f913a22fc02790f4809b00f42ed84cd02b217dc214861d009a3b8435d815d02121a0416591150392)) (q (ReplayFast.packedGroup 5 0x240427285f10c32006c469401d916222ac2f4803280371d6474287610e563ce448081a106c6014200bc03d0bb600a425980928013000c020800906260114016828102661d0c7ae87650ee6003c866890721ea22ba004c003001a00a400e8003005a00240208017120e22bc18c803111d2131400d8e42802f000c016801700821aec00e8021114a13140258e5700c2004a010c0310011005e020801d000622c400b85db005a00240cf8145016a1c7c19287c90056025a00ec00309a2002200dc325115e05142f683fe802b0514154886e80230074011400f805e004400d800f002a055c58184c5149600fc3b58f391eaa00844d24015805e000c4828003007a124400a8003084200d400740158022003c29985370aee15c40128015004e1314806803f0eb21dac79e81eb0c5900d62ed80290022003c2628ef90eb23a147aa90ed0c1100be0b68083005e004400790f10bb60102013c01b16062b8c1ab8b54802b006c01389fa8023006c0f88011081a07b2008c015002207b2013c9ef06ae287a012c00f0ae206141ab8b3c8037003c00d85d902da009426385eb009a10d2012c025005e004626681590021009600188db000605b4007902b0eb23a140128f3911590096001816d001e006c81587591d0a239c11a80350036003c0b685d9083a013c010c71f0c11006e00180288023003c0018041005a22b435d8904801f000c481400d801a0ce40078009084200442f2849115420d441ab90ed1d29004600780090672003419e80290bca12440188aa1097a4af4023400f801a0cb419e801b002200841a584bd004a12441028343001d008601b800d004207040a24021801a009c19691030036163c008802106720a0441a801303a23a8401c40378022009c19e8036807300f408580ae806f004c0524027801a0cb419e82b5056e009c01b91030036004481685c5007202941a584bc807300840f34037801a0ad415b80270bca0ce400484210bee2a842688051123e11e2006c33900190046196824a801b0cb400684bb0062092c004400d865a0044004858f03ba00dc01d8009065a440c09186c9001a00e201bc011001200dc01e832d22060abc91180ae8077004400481dd065a440c19e86c9007202940a0800c8073228445188af114a4a844584037865a4ae2008c029006e00440a6803b044e00e2008c4d1002100ee01b833d0076011e26885dc807705342fb80df036a016c869838f09a211d201bc4950072089c0e38036807300f408880ae806f134424984950bee0cb419e8c3903021f5c0708227015e00f201ac989139e000c04c402f8006236a00bc00700110056001800983f6) (ReplayFast.packedGroup 4 0xc0078001028a4b8c0024001807a000486685db000a00240148007002e006445882bd03362c6c4754007807a00042ed856b000a0024014831105022c6c4978691003623ac0a988a480030014004802906220004140803d120e22bc15e8f390bda1db400388e9125e1864468800b11ba17dc348842111fe134435e400b9e721dac793876d0c2e107c7ac841311920d5c47c400780122c6c002c00d028a00f400390cd0eb23a140028f390ec23e7c2ed802914fe024c01888a500160072002c00d028a162c01e8007219a1d8439886a710e248f4154800504aa23ec29081cd210a00a497a88ca801740dc0ce85210021001e00489070052005400f8007115e3cec26281d511d1001e00a886f007a1dbc7cf800711f240cc318852103f9001e3b78731003e00244838029000e148486d82011191001e2f18009003e0c84123801500520084881800706760ce4307800b05da078c00983fd210a24645e2400786422a8424a84930346001c19f4021866201ea00fc907028a00843b786ab0e62007a010cf39115d005648380290b1221bc01e88dd14fe1dbc3538731001a051400a865304aa001497a88f9039a148484288c8801b00249a8800d1e11007e43781450086007c457401b807a43343ac8e850ebe176c00e82bd1e72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25527 : (runProg 6 (evenMask 217) (s25527,get4 s25527 0) p25527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6555 := (m.poolC false [29, 45] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h46 h64 h78 h79 h90 h91 h96 h98 h103 h124 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have good : Claims4 f s25527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4392,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R Z5382 u90 90),Z966,Z966⟩,⟨(R u103 Z2028 103),Z6340,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 Z3086 124),(R Z7594 u30 30),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4782 u78 78) u126 126),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1129,(R Z5528 u120 120),Z1129,Z1129⟩,⟨Z2242,Z6596,Z2242,Z2242⟩,Z3455⟩,⟨⟨Z459,(R (R Z4897 u78 78) u127 127),Z459,Z459⟩,⟨Z1479,(R (R Z5784 u120 120) u126 126),Z1479,Z1479⟩,⟨(R u98 Z2605 98),Z6941,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3725⟩,⟨⟨(R u79 Z739 79),(R Z5213 u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1825 4),(R Z6016 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),(R Z7288 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4608 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R (R Z5406 u90 90) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2112 121),Z6422,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7675,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z4803 u78 78) u91 91),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1179,Z5561,Z1179,Z1179⟩,⟨(R Z2318 u46 46),Z6678,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3505⟩,⟨⟨(R u79 Z532 79),(R Z5093 u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 Z1581 96),(R (R Z5812 u120 120) u126 126),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2666,Z7038,Z2666,Z2666⟩,Z3775⟩,⟨⟨(R u79 Z755 79),(R Z5256 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R Z7388 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4671 u112 112) u127 127),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1058 117),(R Z5446 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u98 Z2164 98),(R Z6494 u30 30),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3339,(R (R Z7737 u30 30) u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4824 u78 78) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R (R Z5586 u126 126) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z6769 u30 30),Z2401,Z2401⟩,Z3581⟩,⟨⟨(R u68 Z581 68),(R Z5155 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1659,(R (R Z5842 u112 112) u127 127),Z1659,Z1659⟩,⟨(R u53 Z2731 53),Z7107,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3829⟩,⟨⟨(R u65 Z843 65),(R (R Z5296 u112 112) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u34 34) u46 46),Z6210,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 Z2936 121),Z7431,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4205⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4753 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1108,(R (R Z5486 u91 91) u126 126),Z1108,Z1108⟩,⟨Z2217,(R (R Z6553 u30 30) u46 46),Z2217,Z2217⟩,⟨Z3388,(R Z7783 u46 46),Z3388,Z3388⟩⟩,⟨⟨Z384,(R (R Z4876 u78 78) u112 112),Z384,Z384⟩,⟨Z1367,(R (R Z5703 u120 120) u126 126),Z1367,Z1367⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6842 u30 30),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u79 Z640 79),(R (R Z5176 u112 112) u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u98 (R Z1764 u66 66) 98),Z5903,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨(R u117 Z2750 117),Z7160,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3877⟩,⟨⟨Z903,(R (R Z5333 u90 90) u112 112),Z903,Z903⟩,⟨(R u103 Z2004 103),(R Z6280 u46 46),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2956 57),(R Z7483 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4293 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4404,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R (R Z5389 u90 90) u127 127),Z970,Z970⟩,⟨Z2044,Z6358,Z2044,Z2044⟩,⟨(R u124 Z3092 124),(R Z7619 u46 46),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z236,(R (R Z4787 u78 78) u90 90),Z236,Z236⟩,⟨Z1137,Z5546,Z1137,Z1137⟩,⟨Z2264,(R Z6640 u46 46),Z2264,Z2264⟩,Z3470⟩,⟨⟨Z466,(R Z5058 u91 91),Z466,Z466⟩,⟨Z1496,Z5790,Z1496,Z1496⟩,⟨Z2635,Z6976,Z2635,Z2635⟩,Z3733⟩,⟨⟨(R u79 Z743 79),(R (R Z5218 u91 91) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1837 4),Z6050,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2808 53),Z7304,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4009 u78 78)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4624 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u68 Z1010 68),(R (R Z5411 u90 90) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),Z6438,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7692 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4807 u78 78) u91 91),(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1186,(R Z5566 u112 112),Z1186,Z1186⟩,⟨Z2325,(R Z6692 u46 46),Z2325,Z2325⟩,Z3534⟩,⟨⟨(R u4 Z551 4),(R (R Z5101 u91 91) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5819 u112 112) u120 120),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u124 Z2700 124),(R Z7058 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3787⟩,⟨⟨Z773,(R Z5276 u127 127),Z773,Z773⟩,⟨(R u117 Z1903 117),Z6150,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2920 57),Z7400,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4688 u126 126),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1065 117),(R (R Z5466 u91 91) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u98 Z2177 98),(R Z6518 u46 46),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3353,(R (R Z7750 u30 30) u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4847 u78 78) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5673 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2413,Z6781,Z2413,Z2413⟩,Z3586⟩,⟨⟨(R u68 Z590 68),Z5159,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1700 65),(R (R (R Z5848 u112 112) u120 120) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),Z7123,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3835⟩,⟨⟨(R u65 Z854 65),(R Z5303 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1959,Z6222,Z1959,Z1959⟩,⟨(R u121 Z2940 121),(R Z7444 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4229⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R Z4760 u78 78),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1116,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1116,Z1116⟩,⟨Z2223,(R Z6557 u30 30),Z2223,Z2223⟩,⟨Z3415,(R Z7791 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4881 u78 78) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5760 u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6852 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3689⟩,⟨⟨Z653,(R Z5182 u127 127),Z653,Z653⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨(R u53 Z2754 53),(R Z7184 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3881⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5339 u90 90) u127 127),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u103 Z2009 103),Z6306,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z3010 57),(R (R Z7527 u30 30) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4309 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4416 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R (R Z5393 u90 90) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2056,Z6374,Z2056,Z2056⟩,⟨(R u124 Z3098 124),Z7641,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z254,(R (R (R Z4792 u78 78) u90 90) u112 112),Z254,Z254⟩,⟨Z1155,Z5551,Z1155,Z1155⟩,⟨(R u124 Z2271 124),Z6656,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3488⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u90 90),(R Z5071 u126 126),(R (R (R Z492 u66 66) u78 78) u90 90),(R (R (R Z492 u66 66) u78 78) u90 90)⟩,⟨(R u96 Z1528 96),(R Z5796 u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2648,(R Z7005 u46 46),Z2648,Z2648⟩,Z3741⟩,⟨⟨(R u79 Z747 79),Z5227,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u68 Z1853 68),(R Z6062 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2821 53),(R Z7353 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4641 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5422 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3234 u64 64),(R Z7701 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u96 Z1213 96),(R (R Z5571 u112 112) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2345,(R Z6727 u46 46),Z2345,Z2345⟩,Z3547⟩,⟨⟨(R u4 Z560 4),(R Z5113 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5827 u127 127),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2715 u120 120),Z7071,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3799⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5283 u126 126),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6174,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u57 Z2928 57),Z7418,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4149⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4705 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1076,(R (R Z5474 u91 91) u112 112),Z1076,Z1076⟩,⟨Z2189,(R Z6534 u30 30),Z2189,Z2189⟩,⟨Z3372,(R Z7756 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4866 u78 78) u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1311 u30 30),(R Z5680 u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z6789 u46 46),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3595⟩,⟨⟨Z606,(R Z5164 u127 127),Z606,Z606⟩,⟨(R u98 Z1749 98),(R Z5856 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u117 Z2741 117),(R Z7131 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3854⟩,⟨⟨Z871,(R (R Z5312 u126 126) u127 127),Z871,Z871⟩,⟨Z1964,Z6242,Z1964,Z1964⟩,⟨(R u121 Z2944 121),(R Z7450 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4253 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4767 u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,(R (R Z5498 u91 91) u127 127),Z1121,Z1121⟩,⟨Z2233,Z6578,Z2233,Z2233⟩,⟨Z3424,(R Z7833 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5768 u112 112),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6878 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3707⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5192 u126 126) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u103 Z1797 103),Z5982,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2758 53),(R Z7234 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3885⟩,⟨⟨Z938,(R (R Z5361 u90 90) u126 126),Z938,Z938⟩,⟨(R u103 Z2013 103),Z6322,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u57 Z3014 57),Z7567,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4349 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2083,Z6406,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7656 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R (R Z4797 u78 78) u90 90) u126 126),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1174,(R Z5555 u120 120),Z1174,Z1174⟩,⟨(R u124 Z2284 124),Z6664,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3498⟩,⟨⟨Z517,(R Z5082 u90 90),Z517,Z517⟩,⟨Z1566,(R Z5806 u127 127),Z1566,Z1566⟩,⟨Z2661,(R Z7023 u46 46),Z2661,Z2661⟩,Z3760⟩,⟨⟨(R u79 Z751 79),(R Z5233 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u98 (R u68 Z1860 68) 98),(R Z6086 u46 46),(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨Z2878,(R Z7359 u30 30),Z2878,Z2878⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4659 u112 112) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5427 u91 91) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2159 u46 46),(R Z6478 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3319,(R Z7727 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z335 4),(R Z4818 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1231 u120 120),(R Z5579 u126 126),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2396 u78 78) u112 112),Z6739,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3568⟩,⟨⟨(R u4 Z566 4),(R Z5134 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5834 u120 120) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2725 53),Z7077,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3809⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5290 u126 126),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1924,(R Z6193 u30 30),Z1924,Z1924⟩,⟨(R u121 Z2932 121),(R Z7424 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4169⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4717 u120 120) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1101 u30 30),(R (R Z5479 u91 91) u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z6545 u30 30),Z2198,Z2198⟩,⟨Z3382,(R (R Z7764 u30 30) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z373 68),(R Z4870 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1347,(R (R Z5689 u112 112) u120 120),Z1347,Z1347⟩,⟨Z2472,Z6823,Z2472,Z2472⟩,Z3620⟩,⟨⟨(R Z625 u15 15),(R Z5170 u126 126),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R Z5864 u120 120) u126 126),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R u117 Z2745 117),(R Z7135 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3873⟩,⟨⟨Z887,(R (R (R Z5323 u90 90) u91 91) u120 120),Z887,Z887⟩,⟨(R u98 Z1968 98),(R Z6256 u30 30),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2952 57),(R Z7470 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4277 u90 90)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4775 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1125,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1125,Z1125⟩,⟨Z2238,(R Z6588 u46 46),Z2238,Z2238⟩,⟨Z3430,(R Z7849 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4892 u78 78) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5777 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2585 u34 34),(R Z6913 u46 46),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3713⟩,⟨⟨(R u79 Z735 79),(R (R Z5201 u90 90) u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,⟨(R u53 Z2762 53),(R Z7252 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3979 u78 78)⟩,⟨⟨Z947,(R Z5376 u90 90),Z947,Z947⟩,⟨(R u103 Z2024 103),Z6332,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u121 Z3039 121),(R Z7584 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4393 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u91 91),(R (R Z5383 u90 90) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z2029 103),Z6342,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7595 u30 30),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4783 u78 78) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1131,(R Z5530 u126 126),Z1131,Z1131⟩,⟨Z2243,Z6630,Z2243,Z2243⟩,Z3456⟩,⟨⟨Z461,(R (R (R Z4899 u78 78) u120 120) u126 126),Z461,Z461⟩,⟨Z1481,(R (R Z5785 u120 120) u127 127),Z1481,Z1481⟩,⟨Z2608,(R Z6942 u46 46),Z2608,Z2608⟩,Z3727⟩,⟨⟨(R u79 Z740 79),(R Z5214 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1827 4),Z6022,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2805 u120 120) u126 126),(R Z7297 u30 30),(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4613 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R (R Z5407 u90 90) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2115 121),Z6426,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7679,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z281,(R (R Z4804 u78 78) u91 91),Z281,Z281⟩,⟨Z1180,(R Z5562 u120 120),Z1180,Z1180⟩,⟨(R Z2319 u46 46),Z6680,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3527⟩,⟨⟨(R Z543 u91 91),(R (R Z5095 u91 91) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5813 u120 120) u127 127),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2667,Z7042,Z2667,Z2667⟩,Z3778⟩,⟨⟨(R u79 Z756 79),(R Z5257 u127 127),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u53 Z1888 53),(R Z6129 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2916 57),(R Z7392 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4041 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4672 u112 112) u127 127),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u117 Z1059 117),(R (R Z5452 u91 91) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2166,(R Z6496 u30 30),Z2166,Z2166⟩,⟨Z3341,(R Z7738 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4825 u78 78) u127 127),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R Z5668 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2402,Z6770,Z2402,Z2402⟩,Z3582⟩,⟨⟨(R u68 Z583 68),(R Z5156 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5843 u112 112) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u53 Z2732 53),(R Z7108 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3830⟩,⟨⟨(R u65 Z845 65),(R (R Z5297 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,Z6214,Z1954,Z1954⟩,⟨(R u121 Z2937 121),Z7438,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4213⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4754 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1110,(R (R Z5487 u91 91) u127 127),Z1110,Z1110⟩,⟨Z2219,(R (R Z6554 u30 30) u46 46),Z2219,Z2219⟩,⟨Z3390,Z7784,Z3390,Z3390⟩⟩,⟨⟨Z387,(R Z4877 u78 78),Z387,Z387⟩,⟨Z1394,(R (R Z5704 u120 120) u127 127),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩,⟨⟨(R u79 Z641 79),(R (R Z5177 u112 112) u127 127),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1765,(R Z5914 u30 30),Z1765,Z1765⟩,⟨(R u117 Z2751 117),(R Z7163 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3878⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z5335 u90 90),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u103 Z2005 103),Z6294,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7484 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R (R Z4297 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4405 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),(R (R Z5390 u90 90) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2047,(R Z6361 u30 30),Z2047,Z2047⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7620,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z248,(R (R Z4789 u78 78) u90 90),Z248,Z248⟩,⟨Z1138,(R Z5547 u120 120),Z1138,Z1138⟩,⟨(R Z2266 u60 60),Z6642,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3471⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),Z5059,(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,⟨Z1497,(R Z5792 u120 120),Z1497,Z1497⟩,⟨Z2639,(R Z6978 u46 46),Z2639,Z2639⟩,Z3735⟩,⟨⟨(R u79 Z744 79),(R (R Z5220 u91 91) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1838 4),Z6054,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2810 53),Z7323,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4628,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5413 u90 90) u120 120) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2123 121),Z6442,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7693 u30 30) u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4808 u78 78) u91 91),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1203 u32 32),(R Z5567 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2328,(R Z6694 u46 46),Z2328,Z2328⟩,Z3540⟩,⟨⟨(R u4 Z554 4),Z5106,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5821 u112 112) u126 126),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u124 Z2701 124),Z7059,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3789⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5277,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u117 Z1905 117),(R Z6154 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2921 57),(R Z7401 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4125 u90 90)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4693 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),(R (R Z5469 u91 91) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2178,(R Z6520 u46 46),Z2178,Z2178⟩,⟨Z3355,(R Z7751 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4848 u78 78) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5676 u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u103 Z2438 103),(R Z6783 u30 30),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3589⟩,⟨⟨(R u68 Z592 68),Z5160,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u98 Z1743 98),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u117 Z2738 117),(R Z7124 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩,⟨⟨Z859,(R Z5306 u127 127),Z859,Z859⟩,⟨(R u98 Z1961 98),Z6226,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2941 121),(R Z7447 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4233⟩⟩,⟨⟨⟨Z175,(R (R Z4761 u78 78) u112 112),Z175,Z175⟩,⟨Z1118,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1118,Z1118⟩,⟨Z2224,(R Z6560 u30 30),Z2224,Z2224⟩,⟨Z3417,(R Z7792 u46 46),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4882 u78 78) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5761 u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6865 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨Z654,(R Z5186 u127 127),Z654,Z654⟩,⟨(R Z1790 u39 39),Z5970,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2755 53),Z7191,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3882⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z5354 u90 90),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u103 Z2010 103),(R Z6309 u30 30),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z3011 57),(R Z7528 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4420 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),(R (R Z5395 u90 90) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2057 103),(R Z6386 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3102 124),(R Z7643 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z257,(R (R Z4793 u78 78) u90 90),Z257,Z257⟩,⟨Z1156,(R Z5552 u112 112),Z1156,Z1156⟩,⟨(R u124 Z2276 124),(R Z6658 u46 46),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3489⟩,⟨⟨Z493,(R Z5072 u127 127),Z493,Z493⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R Z5798 u112 112) u120 120),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨Z2649,Z7006,Z2649,Z2649⟩,Z3756⟩,⟨⟨(R u79 Z748 79),(R Z5228 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1854 68),Z6066,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7356 u30 30),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4644 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1018,(R Z5423 u91 91),Z1018,Z1018⟩,⟨Z2136,Z6466,Z2136,Z2136⟩,⟨(R Z3235 u64 64),(R Z7719 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4814 u78 78),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u96 Z1216 96),(R Z5575 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2346,Z6733,Z2346,Z2346⟩,Z3548⟩,⟨⟨(R u4 Z561 4),(R Z5114 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5828 u120 120),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2721 53),(R Z7072 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3800⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5284 u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6182,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u57 Z2929 57),(R Z7419 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4161 u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4708 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,(R Z5475 u91 91),Z1088,Z1088⟩,⟨Z2190,(R Z6536 u30 30),Z2190,Z2190⟩,⟨Z3373,(R (R Z7759 u30 30) u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4867 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1313 u30 30),(R Z5683 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2459,Z6790,Z2459,Z2459⟩,Z3596⟩,⟨⟨Z608,(R Z5165 u112 112),Z608,Z608⟩,⟨(R u98 Z1750 98),(R (R Z5858 u120 120) u126 126),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u117 Z2742 117),(R Z7132 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3861⟩,⟨⟨Z875,(R (R Z5318 u90 90) u91 91),Z875,Z875⟩,⟨Z1965,Z6246,Z1965,Z1965⟩,⟨(R u121 Z2945 121),(R Z7451 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4257 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4768 u78 78) u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1122,(R (R Z5499 u91 91) u120 120),Z1122,Z1122⟩,⟨Z2235,Z6580,Z2235,Z2235⟩,⟨Z3425,(R Z7837 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5770 u112 112) u120 120),Z1459,Z1459⟩,⟨Z2560,(R Z6879 u46 46),Z2560,Z2560⟩,Z3708⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5194 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1799,Z5986,Z1799,Z1799⟩,⟨(R u53 Z2759 53),(R Z7244 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3886⟩,⟨⟨Z940,(R (R Z5362 u90 90) u127 127),Z940,Z940⟩,⟨(R u103 Z2016 103),Z6326,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3015 57),(R Z7574 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4356 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4505 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2086 57),(R Z6409 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7657,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R (R (R Z4798 u78 78) u90 90) u127 127),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1176,(R Z5557 u126 126),Z1176,Z1176⟩,⟨(R Z2290 u112 112),Z6666,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3500⟩,⟨⟨(R Z518 u15 15),(R (R Z5086 u90 90) u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1568,(R Z5807 u120 120),Z1568,Z1568⟩,⟨Z2662,(R Z7027 u46 46),Z2662,Z2662⟩,Z3761⟩,⟨⟨(R u79 Z752 79),(R Z5234 u127 127),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1862 68),Z6094,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),(R Z7366 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4660 u112 112) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5429 u91 91) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6480 u46 46),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨Z3325,(R Z7728 u46 46),Z3325,Z3325⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4819 u78 78) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R Z5580 u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z6744 u46 46),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,Z3570⟩,⟨⟨(R u68 Z574 68),(R Z5136 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5837 u126 126) u127 127),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2726 53),(R Z7078 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3823⟩,⟨⟨Z811,(R Z5291 u127 127),Z811,Z811⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z6194 u30 30),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4720 u120 120) u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R (R Z5480 u91 91) u127 127),Z1103,Z1103⟩,⟨Z2200,(R Z6546 u30 30),Z2200,Z2200⟩,⟨Z3384,(R Z7766 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4872 u78 78) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1348,(R (R Z5691 u112 112) u126 126),Z1348,Z1348⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6825 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R u79 Z637 79),(R Z5171 u127 127),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R Z5865 u120 120) u127 127),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R u117 Z2747 117),(R Z7141 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3874⟩,⟨⟨Z888,(R (R (R Z5325 u90 90) u91 91) u126 126),Z888,Z888⟩,⟨(R u98 Z1969 98),Z6270,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2953 57),(R Z7475 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4281 u90 90)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4776 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1126,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1126,Z1126⟩,⟨Z2239,Z6590,Z2239,Z2239⟩,Z3441⟩,⟨⟨(R u65 Z431 65),(R (R Z4893 u78 78) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5778 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u98 Z2598 98),(R Z6928 u46 46),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3716⟩,⟨⟨(R u79 Z736 79),(R (R Z5204 u90 90) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u103 Z1808 103),Z6006,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2763 53),(R (R Z7253 u30 30) u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z3985 u78 78) u90 90)⟩,⟨⟨Z950,(R (R Z5378 u90 90) u120 120),Z950,Z950⟩,⟨(R u103 Z2025 103),(R Z6334 u46 46),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7586,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩,Z4376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4396 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u91 91),(R (R Z5386 u90 90) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7601 u46 46),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z225,(R (R (R Z4784 u78 78) u90 90) u91 91),Z225,Z225⟩,⟨Z1134,(R Z5531 u127 127),Z1134,Z1134⟩,⟨Z2247,Z6634,Z2247,Z2247⟩,Z3458⟩,⟨⟨Z462,(R (R (R Z4900 u78 78) u120 120) u127 127),Z462,Z462⟩,⟨Z1485,(R (R Z5788 u126 126) u127 127),Z1485,Z1485⟩,⟨Z2623,Z6943,Z2623,Z2623⟩,Z3729⟩,⟨⟨(R u79 Z741 79),(R (R Z5215 u91 91) u112 112),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1828 4),Z6042,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,Z7298,Z2806,Z2806⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4616 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R (R Z5408 u90 90) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2117 121),Z6430,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7682 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R (R Z4805 u78 78) u91 91),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1181,(R Z5564 u126 126),Z1181,Z1181⟩,⟨(R Z2320 u46 46),Z6682,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3530⟩,⟨⟨Z546,(R Z5096 u91 91),Z546,Z546⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5816 u126 126) u127 127),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R Z2690 u60 60),Z7048,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3780⟩,⟨⟨(R u79 Z757 79),(R Z5273 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u53 Z1891 53),(R Z6130 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2917 57),(R Z7393 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4043 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4673,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1062 117),(R (R Z5453 u91 91) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u98 Z2173 98),Z6510,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3351,(R Z7739 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4842 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R Z5670 u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2404,(R Z6775 u46 46),Z2404,Z2404⟩,Z3583⟩,⟨⟨(R u68 Z586 68),Z5157,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5845 u112 112) u126 126),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u53 Z2735 53),(R Z7114 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3832⟩,⟨⟨(R u65 Z849 65),(R Z5301 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1955 98),(R Z6218 u46 46),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u121 Z2938 121),Z7439,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4756 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,(R (R Z5488 u91 91) u112 112),Z1114,Z1114⟩,⟨Z2220,(R (R Z6555 u30 30) u46 46),Z2220,Z2220⟩,⟨Z3412,(R Z7787 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),(R Z4878 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1397,(R (R Z5707 u126 126) u127 127),Z1397,Z1397⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6844 u30 30) u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩,⟨⟨Z645,(R Z5179 u120 120),Z645,Z645⟩,⟨(R Z1787 u39 39),Z5958,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2752 117),(R Z7167 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3879⟩,⟨⟨(R Z913 u66 66),(R (R Z5336 u90 90) u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u103 Z2007 103),Z6298,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7510,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩,(R (R Z4300 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4408 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),(R Z5391 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u39 39),(R Z6362 u30 30),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7624,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z250,(R (R Z4790 u78 78) u90 90),Z250,Z250⟩,⟨Z1146,(R Z5549 u126 126),Z1146,Z1146⟩,⟨(R Z2267 u60 60),Z6646,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3472⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z5064,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1498,(R Z5794 u126 126),Z1498,Z1498⟩,⟨Z2645,(R (R Z6997 u30 30) u46 46),Z2645,Z2645⟩,Z3737⟩,⟨⟨(R u79 Z745 79),(R (R Z5221 u91 91) u127 127),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u98 (R u68 Z1848 68) 98),Z6058,(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u53 Z2817 53),(R Z7339 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4632,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5414 u90 90) u120 120) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2125 121),Z6450,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3232 u64 64),(R Z7694 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨(R Z1208 u32 32),(R (R Z5568 u112 112) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2342,(R Z6696 u46 46),Z2342,Z2342⟩,Z3543⟩,⟨⟨(R u4 Z555 4),(R Z5108 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5822 u112 112) u127 127),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u124 Z2706 124),(R Z7064 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3793⟩,⟨⟨(R Z780 u15 15),(R Z5278 u112 112),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u117 Z1907 117),(R Z6156 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2922 57),Z7405,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4129 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4696 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R Z5472 u91 91) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u98 Z2180 98),Z6526,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3357,(R Z7754 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4861 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,(R Z5678 u126 126),Z1296,Z1296⟩,⟨(R u79 Z2440 79),Z6784,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3591⟩,⟨⟨Z595,(R Z5161 u120 120),Z595,Z595⟩,⟨(R u98 Z1744 98),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u117 Z2739 117),Z7126,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3840⟩,⟨⟨Z864,(R (R Z5308 u120 120) u126 126),Z864,Z864⟩,⟨(R u98 Z1962 98),Z6234,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2942 121),(R Z7448 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4245 u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4764 u78 78) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1119,Z1119⟩,⟨Z2225,(R Z6561 u30 30),Z2225,Z2225⟩,⟨Z3418,(R Z7819 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4883 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5766 u126 126),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩,⟨⟨Z657,(R (R Z5188 u120 120) u126 126),Z657,Z657⟩,⟨(R Z1791 u39 39),Z5974,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2756 53),(R Z7198 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3883⟩,⟨⟨Z917,(R Z5355 u90 90),Z917,Z917⟩,⟨(R u103 Z2011 103),(R Z6310 u30 30),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u57 Z3012 57),Z7554,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4312 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4477,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),(R (R Z5396 u90 90) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2060 103),Z6394,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7648 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z264,(R (R Z4794 u78 78) u90 90),Z264,Z264⟩,⟨Z1161,Z5553,Z1161,Z1161⟩,⟨(R u124 Z2278 124),(R Z6660 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3491⟩,⟨⟨(R Z514 u15 15),(R Z5079 u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1553,(R (R Z5800 u112 112) u126 126),Z1553,Z1553⟩,⟨Z2658,(R Z7018 u46 46),Z2658,Z2658⟩,Z3758⟩,⟨⟨(R u79 Z749 79),Z5230,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u98 (R u68 Z1857 68) 98),Z6078,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R u117 Z2845 117),(R Z7357 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4653 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,(R (R Z5424 u91 91) u112 112),Z1023,Z1023⟩,⟨(R (R Z2157 u34 34) u46 46),Z6470,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨Z3237,Z7720,Z3237,Z3237⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4816 u78 78),(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u96 Z1219 96),(R Z5576 u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2347,Z6734,Z2347,Z2347⟩,Z3550⟩,⟨⟨(R u4 Z563 4),Z5129,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5831 u127 127),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u53 Z2722 53),Z7073,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3801⟩,⟨⟨(R Z784 u32 32),(R Z5285 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1914 117),Z6186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2930 121),Z7420,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4165⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4713 u120 120) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),(R Z5476 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2194,(R Z6541 u30 30),Z2194,Z2194⟩,⟨Z3375,(R Z7760 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z371 68),(R Z4868 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1314 u30 30),(R Z5685 u126 126),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2461,(R Z6814 u46 46),Z2461,Z2461⟩,Z3610⟩,⟨⟨Z609,Z5166,Z609,Z609⟩,⟨(R u98 Z1752 98),(R (R Z5859 u120 120) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u117 Z2743 117),(R (R Z7133 u30 30) u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3866⟩,⟨⟨Z882,(R (R Z5319 u90 90) u91 91),Z882,Z882⟩,⟨Z1966,(R Z6253 u30 30),Z1966,Z1966⟩,⟨Z2946,Z7456,Z2946,Z2946⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4769 u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1123,(R (R Z5502 u91 91) u127 127),Z1123,Z1123⟩,⟨Z2236,Z6582,Z2236,Z2236⟩,⟨Z3427,(R Z7838 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R (R Z5772 u112 112) u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2581 u34 34),(R Z6897 u46 46),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3710⟩,⟨⟨(R u79 Z732 79),(R Z5199 u90 90),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u103 Z1802 103),(R Z5989 u30 30),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2760 53),(R Z7248 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3966 u126 126)⟩,⟨⟨Z941,(R Z5374 u90 90),Z941,Z941⟩,⟨(R u103 Z2021 103),Z6328,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7576,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,(R (R Z4361 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4581 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2089 57),(R Z6410 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7673,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z277 u66 66),(R (R Z4799 u78 78) u91 91),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1177,(R Z5558 u127 127),Z1177,Z1177⟩,⟨Z2310,(R Z6674 u46 46),Z2310,Z2310⟩,Z3501⟩,⟨⟨Z523,(R (R Z5087 u90 90) u127 127),Z523,Z523⟩,⟨Z1571,(R Z5809 u126 126),Z1571,Z1571⟩,⟨Z2663,Z7028,Z2663,Z2663⟩,Z3762⟩,⟨⟨(R u79 Z753 79),Z5249,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1863 68),Z6106,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7379 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4665 u112 112) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5430 u91 91) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2162 u34 34) u46 46),Z6486,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨Z3331,(R Z7734 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z340 4),(R Z4820 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z5582 u120 120) u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6745,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3575⟩,⟨⟨(R u68 Z577 68),(R Z5137 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5839 u112 112) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u53 Z2728 53),Z7079,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3826⟩,⟨⟨(R u1 Z814 1),(R Z5292 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u46 46),(R Z6196 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2934 121),Z7429,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4729 u126 126) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R Z5481 u91 91) u112 112),Z1105,Z1105⟩,⟨Z2207,(R Z6549 u30 30),Z2207,Z2207⟩,⟨Z3385,(R Z7778 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4874 u78 78) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1349,(R (R Z5692 u112 112) u127 127),Z1349,Z1349⟩,⟨(R Z2476 u46 46),(R Z6835 u46 46),(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3645⟩,⟨⟨(R u79 Z638 79),(R Z5172 u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5868 u126 126) u127 127),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R u117 Z2748 117),(R Z7154 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3875⟩,⟨⟨Z894,(R (R (R Z5326 u90 90) u91 91) u127 127),Z894,Z894⟩,⟨Z1970,Z6274,Z1970,Z1970⟩,⟨(R u57 Z2954 57),Z7477,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4285 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4777 u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z5523,Z1127,Z1127⟩,⟨Z2240,Z6592,Z2240,Z2240⟩,Z3451⟩,⟨⟨Z436,(R (R Z4894 u78 78) u120 120),Z436,Z436⟩,⟨Z1473,(R Z5779 u120 120),Z1473,Z1473⟩,⟨Z2601,Z6934,Z2601,Z2601⟩,Z3719⟩,⟨⟨(R u79 Z737 79),(R (R Z5206 u90 90) u126 126),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u117 Z2785 117),(R Z7254 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z3988 u78 78) u90 90)⟩,⟨⟨Z956,(R (R Z5380 u90 90) u126 126),Z956,Z956⟩,⟨(R u103 Z2026 103),(R Z6336 u46 46),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7588 u30 30),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4400,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R (R Z5388 u90 90) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2042,Z6354,Z2042,Z2042⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7602,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z228,(R (R Z4785 u78 78) u90 90),Z228,Z228⟩,⟨Z1135,(R Z5544 u112 112),Z1135,Z1135⟩,⟨Z2249,(R Z6638 u46 46),Z2249,Z2249⟩,Z3469⟩,⟨⟨Z464,(R (R (R Z4903 u78 78) u126 126) u127 127),Z464,Z464⟩,⟨Z1495,(R Z5789 u112 112),Z1495,Z1495⟩,⟨Z2634,(R Z6967 u46 46),Z2634,Z2634⟩,Z3732⟩,⟨⟨(R u79 Z742 79),(R Z5216 u91 91),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1836 4),Z6046,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2807 53),(R Z7303 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4620 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z5410 u90 90) u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2119 121),(R Z6434 u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7688 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1182,(R Z5565 u127 127),Z1182,Z1182⟩,⟨Z2321,(R Z6690 u46 46),Z2321,Z2321⟩,Z3531⟩,⟨⟨(R u4 Z548 4),(R (R Z5100 u91 91) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u79 Z1593 79),(R Z5817 u112 112),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u124 Z2694 124),(R Z7049 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3784⟩,⟨⟨Z758,(R Z5275 u126 126),Z758,Z758⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6146,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u57 Z2918 57),Z7399,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4044 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4685 u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1064 117),(R Z5464 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2175,Z6514,Z2175,Z2175⟩,⟨Z3352,(R Z7749 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4845 u78 78) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z5672,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2407,Z6776,Z2407,Z2407⟩,Z3585⟩,⟨⟨(R u68 Z587 68),(R Z5158 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5846 u112 112) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u53 Z2736 53),Z7122,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R Z5302 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u98 Z1957 98),(R Z6220 u46 46),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2939 121),(R Z7440 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4225 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4758 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1115,(R (R Z5489 u91 91) u112 112),Z1115,Z1115⟩,⟨Z2222,(R (R Z6556 u30 30) u46 46),Z2222,Z2222⟩,⟨Z3413,Z7788,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4879 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1415 u32 32),(R Z5754 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6845 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3675⟩,⟨⟨(R Z650 u78 78),(R Z5181 u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1788 u39 39),Z5962,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2753,(R Z7168 u46 46),Z2753,Z2753⟩,Z3880⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5338 u90 90) u126 126),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u103 Z2008 103),Z6302,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u121 Z2980 121),(R Z7522 u30 30),(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4305 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4413 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5392 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u39 39),Z6366,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z7639 u46 46),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z251,(R (R Z4791 u78 78) u90 90),Z251,Z251⟩,⟨Z1151,(R Z5550 u127 127),Z1151,Z1151⟩,⟨(R Z2268 u60 60),Z6654,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3475⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u90 90),Z5067,(R (R (R Z491 u66 66) u78 78) u90 90),(R (R (R Z491 u66 66) u78 78) u90 90)⟩,⟨Z1499,(R Z5795 u127 127),Z1499,Z1499⟩,⟨Z2647,(R Z6998 u30 30),Z2647,Z2647⟩,Z3739⟩,⟨⟨(R u79 Z746 79),Z5226,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1851 68),(R Z6061 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R Z7349 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4636 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z5417 u90 90) u126 126) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2126 121),(R Z6453 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3233 u64 64),(R Z7695 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z321 79),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1210 96),(R (R Z5570 u112 112) u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2344,(R Z6721 u30 30),Z2344,Z2344⟩,Z3546⟩,⟨⟨(R u4 Z557 4),Z5109,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5826 u126 126),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u124 Z2707 124),Z7065,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3795⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z5281 u120 120),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6162,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u57 Z2927 57),(R Z7407 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4141⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4701 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1070,(R Z5473 u91 91),Z1070,Z1070⟩,⟨Z2185,(R Z6533 u30 30),Z2185,Z2185⟩,⟨Z3359,(R (R Z7755 u30 30) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4864 u78 78) u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R Z5679 u127 127),Z1302,Z1302⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6787,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3593⟩,⟨⟨Z599,(R Z5163 u126 126),Z599,Z599⟩,⟨(R u98 Z1746 98),(R Z5855 u126 126),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u117 Z2740 117),(R Z7128 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3841⟩,⟨⟨Z869,(R (R Z5309 u120 120) u127 127),Z869,Z869⟩,⟨(R u98 Z1963 98),Z6238,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2943 121),(R (R Z7449 u30 30) u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4766 u78 78) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1120,(R (R Z5497 u91 91) u126 126),Z1120,Z1120⟩,⟨Z2230,(R Z6562 u30 30),Z2230,Z2230⟩,⟨Z3422,(R Z7823 u46 46),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4884 u78 78) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5767 u127 127),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩,⟨⟨Z663,(R (R Z5189 u120 120) u127 127),Z663,Z663⟩,⟨(R u103 Z1796 103),Z5978,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2757 53),(R Z7223 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3884⟩,⟨⟨Z935,(R (R Z5359 u90 90) u120 120),Z935,Z935⟩,⟨(R u103 Z2012 103),Z6314,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z3013 57),(R Z7561 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4313 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4479,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),(R (R Z5398 u90 90) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6402,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7649 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z270,(R (R (R Z4795 u78 78) u90 90) u120 120),Z270,Z270⟩,⟨Z1162,Z5554,Z1162,Z1162⟩,⟨(R u124 Z2282 124),Z6662,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3495⟩,⟨⟨(R Z515 u15 15),(R Z5080 u90 90),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1564,(R (R Z5801 u112 112) u127 127),Z1564,Z1564⟩,⟨Z2660,Z7022,Z2660,Z2660⟩,Z3759⟩,⟨⟨(R u79 Z750 79),(R Z5231 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6082,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7358 u30 30) u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4657 u112 112) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5426 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2158 u34 34) u46 46),Z6474,(R (R Z2158 u34 34) u46 46),(R (R Z2158 u34 34) u46 46)⟩,⟨Z3317,(R Z7723 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z334,(R Z4817 u78 78),Z334,Z334⟩,⟨(R u96 Z1222 96),(R Z5577 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2379,(R Z6738 u30 30),Z2379,Z2379⟩,Z3566⟩,⟨⟨(R u4 Z564 4),(R Z5131 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1649 96),(R (R Z5833 u120 120) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2724 53),Z7076,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5288 u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1917 117),Z6190,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2931 121),Z7423,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4716 u120 120) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1100 u30 30),(R (R Z5477 u91 91) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,(R Z6542 u30 30),Z2196,Z2196⟩,⟨Z3376,(R (R Z7763 u30 30) u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4869 u78 78) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1346,(R Z5686 u127 127),Z1346,Z1346⟩,⟨Z2463,(R Z6819 u30 30),Z2463,Z2463⟩,Z3613⟩,⟨⟨(R Z620 u15 15),(R Z5168 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u98 Z1755 98),(R (R Z5862 u126 126) u127 127),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u117 Z2744 117),(R Z7134 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3868⟩,⟨⟨Z885,(R (R (R Z5320 u90 90) u91 91) u112 112),Z885,Z885⟩,⟨(R u98 Z1967 98),(R Z6254 u30 30),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u57 Z2951 57),(R Z7457 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4273 u90 90)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4770 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1124,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1124,Z1124⟩,⟨Z2237,(R Z6586 u46 46),Z2237,Z2237⟩,⟨Z3428,(R Z7843 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4890 u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R (R Z5773 u112 112) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,Z6902,Z2582,Z2582⟩,Z3712⟩,⟨⟨(R u79 Z733 79),(R Z5200 u90 90),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u103 Z1803 103),(R Z5990 u30 30),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2761 53),(R Z7250 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3977 u78 78)⟩,⟨⟨Z944,(R (R Z5375 u90 90) u112 112),Z944,Z944⟩,⟨(R u103 Z2022 103),Z6330,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7582,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4596 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R (R Z5404 u90 90) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2095 57),Z6414,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7674 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4801 u78 78) u91 91),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1178,(R Z5559 u112 112),Z1178,Z1178⟩,⟨(R Z2316 u46 46),(R Z6676 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3503⟩,⟨⟨(R u79 Z526 79),(R Z5088 u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5810 u127 127),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2665,(R Z7031 u46 46),Z2665,Z2665⟩,Z3763⟩,⟨⟨(R u79 Z754 79),Z5250,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1864 68),Z6110,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R Z7384 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4668 u112 112) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5445 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2163,(R Z6493 u30 30),Z2163,Z2163⟩,⟨Z3337,(R Z7735 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4822 u78 78) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z5583 u120 120) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),(R Z6760 u46 46),(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,Z3579⟩,⟨⟨(R u68 Z580 68),(R Z5153 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1653 96),(R (R Z5841 u112 112) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2729 53),(R Z7103 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3827⟩,⟨⟨(R u65 Z840 65),(R (R Z5294 u112 112) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1949 u34 34) u46 46),Z6206,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u121 Z2935 121),(R Z7430 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4181 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4732 u126 126) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,(R (R Z5484 u91 91) u120 120),Z1107,Z1107⟩,⟨Z2212,(R Z6550 u30 30),Z2212,Z2212⟩,⟨Z3386,Z7782,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4875 u78 78) u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1358,(R Z5696 u126 126),Z1358,Z1358⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6839 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3647⟩,⟨⟨(R u79 Z639 79),(R (R Z5174 u112 112) u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨(R u117 Z2749 117),(R Z7159 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3876⟩,⟨⟨Z897,(R Z5331 u90 90),Z897,Z897⟩,⟨Z1974,(R Z6278 u46 46),Z1974,Z1974⟩,⟨(R u57 Z2955 57),(R Z7479 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4780 u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,Z5527,Z1128,Z1128⟩,⟨Z2241,Z6594,Z2241,Z2241⟩,Z3454⟩,⟨⟨Z440,(R (R Z4896 u78 78) u126 126),Z440,Z440⟩,⟨Z1478,(R Z5782 u127 127),Z1478,Z1478⟩,⟨(R u98 Z2602 98),Z6940,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3722⟩,⟨⟨(R u79 Z738 79),(R (R Z5207 u90 90) u127 127),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1818,(R Z6014 u46 46),Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R Z7261 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R Z964 u91 91),(R (R Z5381 u90 90) u127 127),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u103 Z2027 103),Z6338,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7593 u30 30) u46 46),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩,Z4388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25527 ok25527)
