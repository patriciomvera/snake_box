import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s38009 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 1153022669609173012) (lf 90117)) (node (lf 7046766631) (lf 8926462036) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 918833285667848244) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 1080990362460094566) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1384601) (lf 3293521) (lf 8117450188125295378468) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 131950455947364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716465226405969936) (lf 1080966172667183162) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584210991) (lf 1044959918052671508) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3219847) (lf 8560262135479863541828) (lf 10403094675)) (node (lf 101716973740181) (lf 8486340038001930223660) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 123158993338444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 91266109374502) (lf 8121131109) (lf 8121131109))) (node (node (lf 10335977612) (lf 123157382332423) (lf 10335977612) (lf 10335977612)) (node (lf 174826577149998) (lf 8043618181331607306286) (lf 174826577149998) (lf 174826577149998)) (node (lf 17114603743) (lf 1035951073959657558) (lf 17114603743) (lf 17114603743)) (node (lf 141304359002337) (lf 1022438075651555408) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335431) (lf 3260721) (lf 1153029266813255702) (lf 1335431)) (node (lf 15637881001) (lf 1035945570965700694) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 1144013269855010868) (lf 14698504387) (lf 14698504387)) (node (lf 1080992019110232232) (lf 1022407284762116108) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1155085) (lf 3359067) (lf 8560118009296671146032) (lf 1155085)) (node (lf 62125695672361) (lf 1135033558256893959) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353681) (lf 981886981401952314) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 1022439171270885398) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252013892092182534) (lf 126452897726469) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 16577257623) (lf 1080958476085788716) (lf 16577257623) (lf 16577257623)) (node (lf 1008925627905540248) (lf 9298239989218691383372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800663) (lf 990888681689284656) (lf 8523800663) (lf 8523800663))) (node (node (lf 158331889188880) (lf 123157785649210) (lf 158331889188880) (lf 158331889188880)) (node (lf 8338874188302428700867) (lf 9298077843139431333934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1135024762164019286) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 8191020978444014092300) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3195197) (lf 120952453562400) (lf 1351813)) (node (lf 6862972516324592599178) (lf 1080983766262743130) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 123157382889524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941707) (lf 1022399588314824718) (lf 1941707) (lf 1941707))) (node (node (lf 1215997189164187654) (lf 3359079) (lf 120952453578812) (lf 1215997189164187654)) (node (lf 16174686381) (lf 139646433427463) (lf 16174686381) (lf 16174686381)) (node (lf 48933972369429) (lf 9298194943326812946490) (lf 48933972369429) (lf 48933972369429)) (node (lf 8892402629997261095088) (lf 124805575901216) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893717) (lf 1080958477495304236) (lf 5972893717) (lf 5972893717)) (node (lf 12416622745) (lf 9371927868729675431980) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 119854821228628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1040507) (lf 124807723647036) (lf 1040507) (lf 1040507))) (node (node (lf 55528357437477) (lf 112156897542151) (lf 55528357437477) (lf 55528357437477)) (node (lf 112163609419908) (lf 9298122879135705120814) (lf 112163609419908) (lf 112163609419908)) (node (lf 811075) (lf 9298194960918998990938) (lf 811075) (lf 811075)) (node (lf 3244303) (lf 1153030365653811212) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3342661) (lf 1153012775078117412) (lf 598033)) (node (lf 130304007577765) (lf 131956428636167) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966939847) (lf 9372080995515052818484) (lf 14966939847) (lf 14966939847)) (node (lf 8389501029) (lf 140752723230734) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 3457393) (lf 1044956066809086012) (lf 5436219409)) (node (lf 1466515) (lf 7527082324569524437036) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 1144026463994544204) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056437) (lf 127558583386144) (lf 2056437) (lf 2056437))) (node (node (lf 1270064576834265098) (lf 1035923578652311557) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 94905178124558541550600218) (lf 1135001672419835948) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218701) (lf 1135033558256894036) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 120952923586622) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 88859811084653856798556166) (lf 119852807913477) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 1135002771931299886) (lf 4899528773) (lf 4899528773)) (node (lf 57731273252903) (lf 131956428701808) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277083) (lf 140747018305550) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286727) (lf 3375405) (lf 972858889278570516) (lf 286727)) (node (lf 3825606697) (lf 138546787287047) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 8486421107193269551156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 1144040757646000230) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1138699) (lf 3473749) (lf 7969930278730879074340) (lf 1138699)) (node (lf 131403519221927) (lf 138547391594596) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432081) (lf 8043744288718243676218) (lf 14027432081) (lf 14027432081)) (node (lf 16175194343) (lf 1022407285433204758) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3441021) (lf 1153043563551637572) (lf 14161207443)) (node (lf 134702591025301) (lf 9371783753541599313964) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882073) (lf 1135030265090900044) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389566549) (lf 1022431475763118118) (lf 8389566549) (lf 8389566549))) (node (node (lf 120956615032972) (lf 1080962875541815348) (lf 120956615032972) (lf 120956615032972)) (node (lf 17181376688) (lf 8855274920576303972398) (lf 17181376688) (lf 17181376688)) (node (lf 140202699612375) (lf 1035945568885309526) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224686305) (lf 1022439175700070488) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1597579) (lf 3473717) (lf 140747823382554) (lf 1597579)) (node (lf 3959808043) (lf 117655797940229) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921869) (lf 963869284357554228) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 76972458213388) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 990888681219276848) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 131950321795184) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107603027) (lf 1035951072080609338) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 1022408385213284378) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14429659287) (lf 837764092583575559) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675349635222) (lf 8043744281021662281772) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 52233044189259) (lf 9372081008709192351820) (lf 52233044189259) (lf 52233044189259)) (node (lf 2089207) (lf 140752723509296) (lf 2089207) (lf 2089207))) (node (node (lf 158331889188880) (lf 1080966174076698682) (lf 158331889188880) (lf 158331889188880)) (node (lf 46734412161093) (lf 123156979941422) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 1035951074228093018) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227913) (lf 7674584201973245181964) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3162431) (lf 122052099424288) (lf 188423)) (node (lf 33538393350181) (lf 1135026961791287386) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793800333) (lf 1080962874132430900) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 1022408384407977998) (lf 1958091) (lf 1958091))) (node (node (lf 1171595) (lf 3228009) (lf 140750642249788) (lf 1171595)) (node (lf 8855234388183685070992) (lf 1144052852273938439) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 9372026955618059157562) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 6644269088) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 1144008871808172037) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 1135030262943416364) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 126458870415444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089211) (lf 124808529051708) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 1080976069681348684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8486484154289517969454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 9372026973210245202010) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 8560262104693537964044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 828752495416639524) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 15033491576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040648847) (lf 1008918479199895610) (lf 16040648847) (lf 16040648847)) (node (lf 8389500973) (lf 1022408384810631188) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3391859) (lf 972891874627551294) (lf 11879456909)) (node (lf 31339638579237) (lf 1008905284120641580) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 8486466156383682871372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 1022413883442593828) (lf 2056439) (lf 2056439))) (node (node (lf 1794203) (lf 1144009971790233646) (lf 1794203) (lf 1794203)) (node (lf 137451504287914) (lf 7527082325669036064814) (lf 137451504287914) (lf 137451504287914)) (node (lf 1135030266232520908) (lf 1144046255204073556) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 69826975096895) (lf 1022431477776384068) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 11342766243) (lf 15033475156) (lf 11342766243) (lf 11342766243)) (node (lf 5436416069) (lf 9298239972726016966702) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 139653010145400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277089) (lf 1153042460416114702) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548875) (lf 3522861) (lf 1153035863748902932) (lf 548875)) (node (lf 11879653543) (lf 139646433132551) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 9371864822732938641460) (lf 6107521035) (lf 6107521035)) (node (lf 108807751456828358694338600) (lf 9372081028500401651824) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812062219) (lf 3408215) (lf 8191327236412815376420) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 1080990361923141637) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101206673) (lf 8855401027962940342330) (lf 15101206673) (lf 15101206673)) (node (lf 17114718439) (lf 82470016352278) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801155093) (lf 3359103) (lf 8117540284307098763344) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 918828890037256236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900403601495359512) (lf 112158239916108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7852433461) (lf 140752723427366) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966546575) (lf 1135006071070359604) (lf 14966546575) (lf 14966546575)) (node (lf 17181376688) (lf 918829987132964910) (lf 17181376688) (lf 17181376688)) (node (lf 17114587355) (lf 1144031961552814166) (lf 17114587355) (lf 17114587355)) (node (lf 1157564759124345056) (lf 1044959922884509788) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 972862187813453850) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 1135024762768031830) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 8486484157588052852788) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1022425976460066828) (lf 909355) (lf 909355))) (node (node (lf 11611021453) (lf 3342687) (lf 972878680487854136) (lf 11611021453)) (node (lf 132503030849709) (lf 1144046255673950320) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586579) (lf 1144037463137697850) (lf 6107586579) (lf 6107586579)) (node (lf 141303419347121) (lf 1022424877887946778) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1761431) (lf 981879285692973100) (lf 1761431) (lf 1761431)) (node (lf 66524279119913) (lf 963864886311043116) (lf 66524279119913) (lf 66524279119913)) (node (lf 50033349713947) (lf 1080981565829988436) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440295513) (lf 1022425979412856888) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422871587) (lf 1144016568389681159) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 95665565368366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1013431976714764496) (lf 1144037465285181530) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178765) (lf 1153011673955860492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3547567) (lf 140750776483872) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 15033204741) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1035926878395613236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056395) (lf 124804099702798) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 3391851) (lf 990906273405468732) (lf 2214731791)) (node (lf 3959840803) (lf 7895990184446622285868) (lf 3959840803) (lf 3959840803)) (node (lf 102762974708232082422267924) (lf 963882476215369804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974947) (lf 124807723647008) (lf 974947) (lf 974947))) (node (node (lf 14563877013) (lf 837765197128482862) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 94566053871660) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 139653010145364) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050675347548) (lf 122052435230780) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 1135019265209892940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430052551) (lf 9371927869829187059758) (lf 14430052551) (lf 14430052551)) (node (lf 107598678076773038304280612) (lf 126458870415460) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 1153049057351761932) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3440973) (lf 882795691481989156) (lf 1646727)) (node (lf 1433647) (lf 139653010145285) (lf 1433647) (lf 1433647)) (node (lf 1071971074081079438) (lf 918836586618650682) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175177901) (lf 124804502355988) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 3539315) (lf 140751984590910) (lf 1543675923)) (node (lf 33538930286613) (lf 9297969755648862617644) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 9371909871923351961676) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 1022424878559035428) (lf 2056403) (lf 2056403))) (node (node (lf 12550627475) (lf 918833288956182580) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 8486313017503677579310) (lf 33539064504365) (lf 33539064504365)) (node (lf 192422991355990) (lf 1008926177660452950) (lf 192422991355990) (lf 192422991355990)) (node (lf 14093884496544902398014) (lf 1044959921273897028) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11745419427) (lf 8926298196) (lf 11745419427) (lf 11745419427)) (node (lf 7047094345) (lf 837768492375031860) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1135033558256894052) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178789) (lf 8117306064141126238228) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 738672806287671318) (lf 1204357)) (node (lf 12416524453) (lf 123159664312327) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1035926877187506228) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 1022398488668962828) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624254603) (lf 3227993) (lf 8560081975002093977638) (lf 13624254603)) (node (lf 1450033) (lf 126452763656294) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1008926175781404730) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718383) (lf 1022425977131155478) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 3473791) (lf 1153042465382170712) (lf 12147925139)) (node (lf 12416606359) (lf 981879282807242796) (lf 12416606359) (lf 12416606359)) (node (lf 123159866687688) (lf 1035940072535146572) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523817079) (lf 1022424879364341808) (lf 8523817079) (lf 8523817079))) (node (node (lf 14899429518) (lf 918836587491065914) (lf 14899429518) (lf 14899429518)) (node (lf 13624713411) (lf 918829988206706734) (lf 13624713411) (lf 13624713411)) (node (lf 2089183) (lf 9371981935014948159574) (lf 2089183) (lf 2089183)) (node (lf 3260675) (lf 1044959923018727518) (lf 3260675) (lf 3260675)))) (node (node (node (lf 303109) (lf 3440955) (lf 140748494503968) (lf 303109)) (node (lf 12550791339) (lf 119855693725786) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 9371927873127721943092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 1022439170599796748) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1171471) (lf 3424613) (lf 972878680487870520) (lf 1171471)) (node (lf 16174686383) (lf 138547391594616) (lf 16174686383) (lf 16174686383)) (node (lf 14698569923) (lf 1135009369001066554) (lf 14698569923) (lf 14698569923)) (node (lf 132506789224625) (lf 990876587061379098) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 94564711235591) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262794264) (lf 981879283478380588) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 104576584816600607743361050) (lf 123159932780628) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543863466164280) (lf 1044959920468590648) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476983971) (lf 963882479503720524) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342723) (lf 1008923975952810030) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214430691536) (lf 1135026961187111002) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3293453) (lf 140746884104204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 139271) (lf 3178821) (lf 999920069864292384) (lf 139271)) (node (lf 97318390292645) (lf 126458870415365) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988999) (lf 9298239976024551850036) (lf 14966988999) (lf 14966988999)) (node (lf 7584194661) (lf 1022435872199081998) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 3285391) (lf 999917870841004092) (lf 3288473613)) (node (lf 12148170915) (lf 8855220876281263800364) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587207) (lf 1035940071327039564) (lf 48934106587207) (lf 48934106587207)) (node (lf 811059) (lf 124809065988128) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 963865986695086126) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1035922480349102124) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305051) (lf 138546787418196) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 17181728828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810742502202318980) (lf 1144026463994478599) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127008023044291) (lf 1135030263077634094) (lf 127008023044291) (lf 127008023044291)) (node (lf 65428391796839) (lf 1080990369439416422) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277079) (lf 936826793187835918) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3178833) (lf 140748494700580) (lf 1646725)) (node (lf 34637904994319) (lf 126452763508836) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 981886979388637242) (lf 1712209) (lf 1712209)) (node (lf 1135039063399170220) (lf 1022431474555158548) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1812127763) (lf 3424633) (lf 7969930296323065118788) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 7896044227642150830124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 8855419052257054507084) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 1044959919126413348) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 963869285229969460) (lf 10403094669) (lf 10403094669)) (node (lf 1423171021246464044) (lf 9371756733043346669614) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101321435) (lf 981902374564741206) (lf 15101321435) (lf 15101321435)) (node (lf 1153061709118619886) (lf 1022438074980466758) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1384489) (lf 126452763508820) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 8855274923874838855732) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 1144046255204073572) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309861) (lf 7969786154746709934100) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 990873288056471572) (lf 155653)) (node (lf 3288670245) (lf 9060679764) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 7896125296833490157620) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 9298240003512342544486) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1646745) (lf 3342673) (lf 8191237164420267802660) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 8926462052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 102262635135034) (lf 14027432137) (lf 14027432137)) (node (lf 8523735143) (lf 140752723279892) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 3375485) (lf 1153040265016705092) (lf 12013707411)) (node (lf 99517816152213) (lf 8855274919476792344620) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1035951073288568908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131093) (lf 124805710315558) (lf 8121131093) (lf 8121131093))) (node (node (lf 120956615032972) (lf 98964972798004) (lf 120956615032972) (lf 120956615032972)) (node (lf 174830805049390) (lf 1008908582789791790) (lf 174830805049390) (lf 174830805049390)) (node (lf 1843423) (lf 123159664590934) (lf 1843423) (lf 1843423)) (node (lf 17249067261) (lf 1044959922079203408) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597575) (lf 3309873) (lf 8117459187627968741398) (lf 1597575)) (node (lf 1400875) (lf 1035945571099918422) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1008923976355463220) (lf 14698504331) (lf 14698504331)) (node (lf 131957033337000) (lf 1022408384273760268) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 42334217707533) (lf 3391835) (lf 990888681219260464) (lf 42334217707533)) (node (lf 62125695672337) (lf 1144040757645852677) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609772716176) (lf 9298140900131284402234) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 1044959918186889238) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10256777027746147745798) (lf 783720902088310828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101167016493206) (lf 94566053740588) (lf 101167016493206) (lf 101167016493206)) (node (lf 123159866572952) (lf 9372026965513663807564) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986798679) (lf 1022438073504071728) (lf 7986798679) (lf 7986798679))) (node (node (lf 19327623192) (lf 102263507681338) (lf 19327623192) (lf 19327623192)) (node (lf 1613893) (lf 9371864819434403758126) (lf 1613893) (lf 1613893)) (node (lf 141302345490649) (lf 1144031961552978006) (lf 141302345490649) (lf 141302345490649)) (node (lf 3383707) (lf 1153002877862707212) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1613957) (lf 3244349) (lf 122052099407904) (lf 1613957)) (node (lf 1417261) (lf 119855693889626) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 1135030263480287284) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 1022401787338113038) (lf 1941675) (lf 1941675))) (node (node (lf 11745239183) (lf 3408231) (lf 122052099424316) (lf 11745239183)) (node (lf 132503030833297) (lf 139647037456504) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 9371981919621785370682) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107209818288) (lf 124805710135328) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3825475609) (lf 1080958476085460999) (lf 3825475609) (lf 3825475609)) (node (lf 1515689) (lf 123156845854764) (lf 1515689) (lf 1515689)) (node (lf 9224371956933029675162) (lf 1135026961187029076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007707) (lf 108858295500860) (lf 1007707) (lf 1007707))) (node (node (lf 55528894308389) (lf 1035940071326973957) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 9371909855430677545006) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 9371981937213971415130) (lf 811043) (lf 811043)) (node (lf 3260687) (lf 1153035863212032012) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335897) (lf 3162439) (lf 6789194542823244169252) (lf 335897)) (node (lf 130304007577741) (lf 15033368581) (lf 130304007577741) (lf 130304007577741)) (node (lf 13624729743) (lf 918836584202731578) (lf 13624729743) (lf 13624729743)) (node (lf 7315693645) (lf 1022399588717477908) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 3482023) (lf 140752253059132) (lf 9731956877)) (node (lf 12550824099) (lf 810742496564248620) (lf 12550824099) (lf 12550824099)) (node (lf 65427317907527) (lf 8043744298613848326220) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007267) (lf 17180680224) (lf 2007267) (lf 2007267))) (node (node (lf 1269907) (lf 1080959577006932014) (lf 1269907) (lf 1269907)) (node (lf 94905178115550791936065562) (lf 1144008871808794668) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305037) (lf 1144040757645852756) (lf 15101305037) (lf 15101305037)) (node (lf 1153060609606910172) (lf 122052435230782) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10847144904496058220550) (lf 119855693643860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416071) (lf 1144009971320258606) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 1135039062526099568) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 990869989521604622) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548871) (lf 3440941) (lf 140747420975124) (lf 548871)) (node (lf 7046832169) (lf 138547525812308) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 8855355988668131672116) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 9372081023002843512934) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1006739467) (lf 3490133) (lf 8117504231320823922724) (lf 1006739467)) (node (lf 96218744414351) (lf 138547525812324) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 1008923976758116410) (lf 15101206729) (lf 15101206729)) (node (lf 17114734831) (lf 1022408384944848918) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 1153049061109858372) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 918828887621337132) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865737) (lf 1144037464345657420) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 1022435873809694758) (lf 8389566517) (lf 8389566517))) (node (node (lf 14765162636) (lf 98964099989509) (lf 14765162636) (lf 14765162636)) (node (lf 2097336) (lf 837765196256067630) (lf 2097336) (lf 2097336)) (node (lf 14967070935) (lf 1080981565830103126) (lf 14967070935) (lf 14967070935)) (node (lf 17249050865) (lf 1044959922616074328) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335443) (lf 3522869) (lf 972862187813437466) (lf 1335443)) (node (lf 3959775267) (lf 117656670634070) (lf 3959775267) (lf 3959775267)) (node (lf 51132458688581) (lf 9298122882434240004148) (lf 51132458688581) (lf 51132458688581)) (node (lf 892971) (lf 124803965485068) (lf 892971) (lf 892971))) (node (node (lf 9887797121270329483268) (lf 3539291) (lf 999895880608235568) (lf 9887797121270329483268)) (node (lf 11216124826914795094032) (lf 131950456012912) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6107619411) (lf 1080987068354396218) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488242360368) (lf 1022413882771505178) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237139) (lf 918828890909671468) (lf 1237139) (lf 1237139)) (node (lf 135252279607446) (lf 1008923975818592300) (lf 135252279607446) (lf 135252279607446)) (node (lf 52233044189211) (lf 981902372551442516) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577781975) (lf 101161714024504) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 102263507845178) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 95664223191086) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345474257) (lf 1080987070501879898) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260681) (lf 7969732107153134878732) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3211583) (lf 17180377120) (lf 319495)) (node (lf 26941055082509) (lf 1135026961925505114) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 98964100382772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958059) (lf 1022413881966198798) (lf 1958059) (lf 1958059))) (node (node (lf 1433743) (lf 3309929) (lf 990900775847247932) (lf 1433743)) (node (lf 1466419) (lf 1144052852877934716) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 1135009369001230394) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 15234203680) (lf 958563) (lf 958563))) (node (node (lf 12416393367) (lf 1144008872278605868) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1144037462198173740) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 131956428636244) (lf 1810525) (lf 1810525)) (node (lf 2056411) (lf 118753900298300) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 112159112495180) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858438) (lf 8855419035764380090414) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 59930430971941) (lf 1135026961187274842) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227925) (lf 1153040261258608652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3293511) (lf 8117396144929766834212) (lf 1187975)) (node (lf 1062946280693907596) (lf 138553498501125) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845455) (lf 918836585276473402) (lf 16040845455) (lf 16040845455)) (node (lf 7315497005) (lf 1022413882368851988) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3424627) (lf 990910671452045374) (lf 14026940557)) (node (lf 31339638579221) (lf 810742497637990444) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511405016791359471638) (lf 8855401037858544992332) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 1022418281489170468) (lf 2023651) (lf 2023651))) (node (node (lf 12550627475) (lf 1144009971319816199) (lf 12550627475) (lf 12550627475)) (node (lf 137451504287898) (lf 7896017207143898185774) (lf 137451504287898) (lf 137451504287898)) (node (lf 1826911) (lf 138546787582036) (lf 1826911) (lf 1826911)) (node (lf 69826438225983) (lf 1022435875822960708) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 127004935774371) (lf 15033073671) (lf 127004935774371) (lf 127004935774371)) (node (lf 5973286981) (lf 1135002771931463726) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 1144052858850623612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326241) (lf 738671706776043540) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3359023) (lf 8191345242015231868948) (lf 286739)) (node (lf 12416524455) (lf 139647037456468) (lf 12416524455) (lf 12416524455)) (node (lf 1679563) (lf 981883680853753908) (lf 1679563) (lf 1679563)) (node (lf 108807751488355205487591464) (lf 1144052852273938552) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9597722763) (lf 3424599) (lf 8191345250811324891172) (lf 9597722763)) (node (lf 1071953480082866318) (lf 1080990363332509798) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16174948497) (lf 963872582892437562) (lf 16174948497) (lf 16174948497)) (node (lf 1958119) (lf 124804636573718) (lf 1958119) (lf 1958119))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 8191345275000580702288) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601361141784) (lf 1135019264605716556) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16980549813) (lf 1022418282294476848) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966513807) (lf 1144013269854748677) (lf 14966513807) (lf 14966513807)) (node (lf 4765294659) (lf 7896125293534955274286) (lf 4765294659) (lf 4765294659)) (node (lf 17114587351) (lf 8855473100950141190230) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 140752253116508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3326265) (lf 1153042461221421082) (lf 1089541)) (node (lf 12550774955) (lf 1135024762163740679) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 8855419039062914973748) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 1022431474018287628) (lf 811083) (lf 811083))) (node (node (lf 13758505101) (lf 3514795) (lf 990893079265771576) (lf 13758505101)) (node (lf 11879702697) (lf 1144046255204073479) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 1035930175722520634) (lf 14698602707) (lf 14698602707)) (node (lf 132507057660081) (lf 1022431474957811738) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 123156846125100) (lf 1253401) (lf 1253401)) (node (lf 66524279119897) (lf 9298122878036193493036) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961290) (lf 117655797940308) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528440295481) (lf 1022431476971077688) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87650737709102135901454371) (lf 112159112200268) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926681079912863791333380) (lf 1135002771931168814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942040) (lf 1035947767908565082) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195149) (lf 990868890009960460) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3359043) (lf 990906273405468704) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 15033475172) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 9298194940028278063156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1663147) (lf 1022424877082640398) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 3441003) (lf 999913472794427452) (lf 3288473615)) (node (lf 3959840787) (lf 1008901985585709100) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726246480931749908) (lf 981896874993287244) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974931) (lf 124807857881120) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 918829990421299246) (lf 14564139161) (lf 14564139161)) (node (lf 33539064487963) (lf 1135001672419672108) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718556749) (lf 126450683117652) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020088513050675347516) (lf 127550328954940) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 774711505958748292) (lf 1135019264605519879) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503794375) (lf 123156980072494) (lf 15503794375) (lf 15503794375)) (node (lf 107598678058756990325784612) (lf 131956428636260) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162391) (lf 1153011674090078222) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3457357) (lf 972867685371576356) (lf 1187973)) (node (lf 26941189349415) (lf 139653010202750) (lf 26941189349415) (lf 26941189349415)) (node (lf 1071978771065159822) (lf 9298077849736501100602) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16980484301) (lf 81370504740884) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812111379) (lf 3252619) (lf 140752253059134) (lf 1812111379)) (node (lf 31339638464533) (lf 9371756731943835041836) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1008926176989364300) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 1022425978070679588) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 918833285130780679) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 8855247898978539700270) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195735) (lf 981902373222563926) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544365527102) (lf 140752723673156) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15503515811) (lf 6711574535) (lf 15503515811) (lf 15503515811)) (node (lf 7047159881) (lf 7896044232040197341236) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 1144040757645852772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195173) (lf 8191093040436098662420) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 1153011674626949142) (lf 1597573)) (node (lf 15637749925) (lf 123159664713814) (lf 15637749925) (lf 15637749925)) (node (lf 1663171) (lf 1080962874132299828) (lf 1663171) (lf 1663171)) (node (lf 131957033582760) (lf 1022399588180606988) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 10403045515) (lf 3277145) (lf 8560118003799113007142) (lf 10403045515)) (node (lf 62125695688749) (lf 126452897874022) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085556881) (lf 981886980059775034) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958063) (lf 1022431474689376278) (lf 1958063) (lf 1958063))) (node (node (lf 12147957909) (lf 3506559) (lf 8560289170271767347292) (lf 12147957909)) (node (lf 12416508055) (lf 123156845723692) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905540248) (lf 9298194953222417596492) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 1022425978875985968) (lf 8121147495) (lf 8121147495))) (node (node (lf 14899396750) (lf 102263507550266) (lf 14899396750) (lf 14899396750)) (node (lf 14161584323) (lf 8486421103894734667822) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212121) (lf 1080981566367072342) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326211) (lf 140753059471464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 565253) (lf 3473723) (lf 140748628738080) (lf 565253)) (node (lf 11745452171) (lf 119855827943514) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 123157382725684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1958125) (lf 1044959917515800588) (lf 1958125) (lf 1958125))) (node (node (lf 1215980696489771014) (lf 3457381) (lf 999900278654746680) (lf 1215980696489771014)) (node (lf 132503030849681) (lf 138546787581959) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569875) (lf 1144016568390025274) (lf 14698569875) (lf 14698569875)) (node (lf 141303419117745) (lf 1022438072027676698) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5972893719) (lf 94567060504620) (lf 5972893719) (lf 5972893719)) (node (lf 11511308765289616048152) (lf 8855419034664868462636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 119853479051348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466033208) (lf 140752723574840) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8338730055520019054755) (lf 981896877879017548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 963865984480493614) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859683) (lf 1144034160576069722) (lf 1859683) (lf 1859683)) (node (lf 3326221) (lf 7969876222341210996748) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204807) (lf 3195205) (lf 1044956066809085984) (lf 204807)) (node (lf 97318390292621) (lf 126458870685798) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382927) (lf 9372026952319524274228) (lf 14027382927) (lf 14027382927)) (node (lf 8389533805) (lf 1022438071222370318) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 3375473) (lf 1044953867785797692) (lf 5435957261)) (node (lf 12148170899) (lf 783720901215895596) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1080976068271833164) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 120952923586592) (lf 679987) (lf 679987))) (node (node (lf 50031738707979) (lf 963865983540641799) (lf 50031738707979) (lf 50031738707979)) (node (lf 32439015923739) (lf 9371981911925203976236) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766861) (lf 139646433263700) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020088509751603462204) (lf 17181925436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368103) (lf 117653516222469) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 1144037462332391470) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616103) (lf 126458870562918) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293463) (lf 990869989521588238) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3211601) (lf 140748494716964) (lf 1253521)) (node (lf 34637770711055) (lf 126452897726564) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418129) (lf 123157785247802) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 1022435872601735188) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3449251) (lf 8191291225207982391364) (lf 3422740499)) (node (lf 93091568007182266614972436) (lf 8043618180232095678508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8191327264458147414166) (lf 981896877006602316) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 140752723410980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328853) (lf 981883683739484212) (lf 14832328853) (lf 14832328853)) (node (lf 1423205656064114732) (lf 7527109347266800336942) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101321431) (lf 9298140915524447191126) (lf 15101321431) (lf 15101321431)) (node (lf 1153061709118619870) (lf 1022439174492110918) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 2751782949) (lf 126450682986503) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 837768494790950964) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 138546787582052) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326245) (lf 8560081965106489327636) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 1044916484390223892) (lf 90119)) (node (lf 3825541157) (lf 138546787287045) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 8043699249423435006004) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227497) (lf 9372026979807314968678) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1646761) (lf 3375445) (lf 8560172045895129923620) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 8053882887) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206733) (lf 1135009369000935482) (lf 15101206733) (lf 15101206733)) (node (lf 7449927727) (lf 1022401787874983958) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 3391869) (lf 8191345268403510935620) (lf 14161191059)) (node (lf 101716973625493) (lf 837764096744439852) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1080987069562355788) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 1022424878693253158) (lf 8121131061) (lf 8121131061))) (node (node (lf 14765211796) (lf 1035926877187244037) (lf 14765211796) (lf 14765211796)) (node (lf 17248493745) (lf 837765194913890350) (lf 17248493745) (lf 17248493745)) (node (lf 17114603743) (lf 1135030265761988694) (lf 17114603743) (lf 17114603743)) (node (lf 17249067249) (lf 140752723771472) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1204363) (lf 3375413) (lf 1153035863883120662) (lf 1204363)) (node (lf 3154485291) (lf 1080981567239487574) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 8486466143189543338036) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 1022413881831981068) (lf 909421) (lf 909421))) (node (node (lf 9887652990688889487364) (lf 3440987) (lf 999895880608219184) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 1144040758115811430) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 9371927876426256826426) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 124804904779802) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1252047977019793414) (lf 810742499852582956) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 135252279705766) (lf 1135001672419541036) (lf 135252279705766) (lf 135252279705766)) (node (lf 1794139) (lf 1135019264605880396) (lf 1794139) (lf 1794139)) (node (lf 17114783975) (lf 1022439173015715888) (lf 17114783975) (lf 17114783975))) (node (node (lf 19327623184) (lf 1035930177802911802) (lf 19327623184) (lf 19327623184)) (node (lf 55530505150531) (lf 963865983540953134) (lf 55530505150531) (lf 55530505150531)) (node (lf 141302345490641) (lf 9372081014206750490710) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178761) (lf 140746883858444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3277117) (lf 17180360736) (lf 1105927)) (node (lf 26941055131685) (lf 119854821228551) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1144037462735044660) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 124804099473422) (lf 1958115) (lf 1958115))) (node (node (lf 1187983) (lf 3424615) (lf 17180377148) (lf 1187983)) (node (lf 16174686377) (lf 1144052852273938437) (lf 16174686377) (lf 16174686377)) (node (lf 51133264076869) (lf 1080966173204283450) (lf 51133264076869) (lf 51133264076869)) (node (lf 9445818464106941382832) (lf 124806381305888) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5972959257) (lf 94566926450732) (lf 5972959257) (lf 5972959257)) (node (lf 1515673) (lf 1080987067414872108) (lf 1515673) (lf 1515673)) (node (lf 9224371956933029609626) (lf 1144034160575987796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007675) (lf 124807857881148) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 1035940073407561804) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 1008926174976098350) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892579) (lf 1080983765390327898) (lf 1892579) (lf 1892579)) (node (lf 3293455) (lf 8117540246923703418892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598041) (lf 3211591) (lf 792723698397610020) (lf 598041)) (node (lf 792728653582860428) (lf 15033475192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966939791) (lf 7896125300132025040954) (lf 14966939791) (lf 14966939791)) (node (lf 7315693613) (lf 124804502126612) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 3539313) (lf 140752387293244) (lf 11879456911)) (node (lf 12550824083) (lf 7896017206044386557996) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1008923977966075980) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 17181728800) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 95666438078510) (lf 1269899) (lf 1269899)) (node (lf 94905178124557991190806554) (lf 9372080991117006307372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 131949449314388) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 127558583386174) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10847144907794660253702) (lf 119852807913479) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286983) (lf 9298194936729743179822) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798886) (lf 1144046261780856944) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 1153029266276384782) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 8191237155624174780436) (lf 155659)) (node (lf 7046897705) (lf 139646433132549) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 918833288083767348) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642281) (lf 1135039055815180400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812045835) (lf 3539285) (lf 8191291207615796346916) (lf 1812045835)) (node (lf 792729753094504590) (lf 139646903238756) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16174948553) (lf 963872581550260282) (lf 16174948553) (lf 16174948553)) (node (lf 1974511) (lf 1022413882503069718) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 3506557) (lf 1153035867104346182) (lf 1220629)) (node (lf 828761849185206420) (lf 7896125292435443646508) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865689) (lf 1035940071327170636) (lf 66526426865689) (lf 66526426865689)) (node (lf 7852564565) (lf 1022438072832983078) (lf 7852564565) (lf 7852564565))) (node (node (lf 10403111055) (lf 98964972961844) (lf 10403111055) (lf 10403111055)) (node (lf 2097328) (lf 9297996778346138517550) (lf 2097328) (lf 2097328)) (node (lf 17114587355) (lf 117655798054998) (lf 17114587355) (lf 17114587355)) (node (lf 17249050849) (lf 140752723837016) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3227961) (lf 990876586591354906) (lf 1597587)) (node (lf 3959775243) (lf 117655797940231) (lf 3959775243) (lf 3959775243)) (node (lf 42336231399437) (lf 9371909858729212428340) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 124803965501452) (lf 909411) (lf 909411))) (node (node (lf 11610988683) (lf 3162463) (lf 8117450194722365145136) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 1135039056419192944) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839151171) (lf 123157785542714) (lf 5839151171) (lf 5839151171)) (node (lf 13577312604388730732592) (lf 84669039607834) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14429642899) (lf 94566926155820) (lf 14429642899) (lf 14429642899)) (node (lf 135251876954262) (lf 963864884968865836) (lf 135251876954262) (lf 135251876954262)) (node (lf 52232909905947) (lf 123159664312404) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023655) (lf 124806918275128) (lf 2023655) (lf 2023655))) (node (node (lf 2885984291) (lf 1135009369605242938) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 1035923578652622894) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345441489) (lf 123159933026394) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293449) (lf 8117306059743079727116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3244351) (lf 990899676335603744) (lf 581639)) (node (lf 33538393350157) (lf 1144034161046044762) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117504253868195217548) (lf 1144013269855141940) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859787) (lf 1022418280012775438) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 3342697) (lf 140750776483900) (lf 1187857)) (node (lf 3959857203) (lf 6641611587432091074604) (lf 3959857203) (lf 3959857203)) (node (lf 102762974726248130400632900) (lf 1144016568390189114) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 6644285472) (lf 958547) (lf 958547))) (node (node (lf 14563877015) (lf 1144008871808172039) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399027) (lf 1035922479141126188) (lf 34638710399027) (lf 34638710399027)) (node (lf 51133398294605) (lf 15033368660) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056379) (lf 124809065988156) (lf 2056379) (lf 2056379))) (node (node (lf 99517413499043) (lf 112159246712908) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504384708614) (lf 981880384332185646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139018789) (lf 1144034160576233562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 8191345237617185357836) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3342663) (lf 8560118002699601379364) (lf 1253511)) (node (lf 1062944631225090188) (lf 138553498574972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978771065159878) (lf 8486421110491804434490) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16980517101) (lf 1022418280415428628) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027202705) (lf 3473779) (lf 999917870841004094) (lf 14027202705)) (node (lf 29140480991253) (lf 8855247897879028072492) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038389123694614) (lf 963882478497087564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023635) (lf 90166597746724) (lf 2023635) (lf 2023635))) (node (node (lf 12550627467) (lf 837768495663366196) (lf 12550627467) (lf 12550627467)) (node (lf 137451504222362) (lf 8043591159733843034158) (lf 137451504222362) (lf 137451504222362)) (node (lf 69825364451415) (lf 139646433427540) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 1022438074846249028) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11745435815) (lf 15033491540) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 1144009971320422446) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 1080990361923141732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359011) (lf 7231862348601457147924) (lf 3359011) (lf 3359011))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 1153042460818767892) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 981902375437156438) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 123157382594612) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404873) (lf 16845135932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403029131) (lf 3178841) (lf 6789194543922755797030) (lf 10403029131)) (node (lf 1071953480082833550) (lf 1080990363466727526) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709085556937) (lf 9298122885732774887482) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 82470016368662) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981044251920580612) (lf 3408255) (lf 1153049061915164752) (lf 10182981044251920580612)) (node (lf 1098977826827436180) (lf 9371864818334892130348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622509769) (lf 1144026463994675276) (lf 123709622509769) (lf 123709622509769)) (node (lf 16913440948) (lf 96763667513392) (lf 16913440948) (lf 16913440948))) (node (node (lf 10335993998) (lf 1144013270325116980) (lf 10335993998) (lf 10335993998)) (node (lf 97322144410151951708749891) (lf 8043699246124900122670) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1827031) (lf 1035945570093285462) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 140752723869788) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3359035) (lf 1153049058291286042) (lf 106501)) (node (lf 11611234443) (lf 1144031961552699399) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 981883682867068980) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 1022435872064864268) (lf 811051) (lf 811051))) (node (node (lf 13758734477) (lf 3375461) (lf 1044936275599523896) (lf 13758734477)) (node (lf 132503030849705) (lf 1144046255808168048) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 1080966172667314234) (lf 14430134467) (lf 14430134467)) (node (lf 141303419314385) (lf 972862188551864346) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 94564711235589) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423310975000) (lf 9371909854331165917228) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825608357357961242) (lf 1135024762163740756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66527500640313) (lf 1022435875017654328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 112155823800327) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115941660810297348) (lf 1144009971320127534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 1080983764853358682) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244301) (lf 999876089398919180) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3424579) (lf 140751447654432) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 15033204743) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 9371981916323250487348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023323630321834) (lf 1022425976594284558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957263) (lf 3457387) (lf 140751447654460) (lf 5435957263)) (node (lf 1482931) (lf 783720899873718316) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 123158993207372) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 124808529051680) (lf 974899) (lf 974899))) (node (node (lf 972878684850667668) (lf 95666437783598) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576115755) (lf 1144008871808630828) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890977997) (lf 131948912345172) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020088513050675216444) (lf 127558583386172) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 810740302977712260) (lf 1144026463994478597) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430036163) (lf 1080987067549089838) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076771388835266596) (lf 15033368676) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 8117315068041846112270) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3490125) (lf 990882084149493796) (lf 1253509)) (node (lf 34637904994343) (lf 139653010145287) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978771065127054) (lf 9371864826031473524794) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484269) (lf 1022424877485293588) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422724115) (lf 3375481) (lf 1044957166320730174) (lf 3422724115)) (node (lf 33538661720085) (lf 7527109346167288709164) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 981896875664425036) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 1022431475628900388) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 98964972666932) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 810743598491795502) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321435) (lf 8486484176279750525014) (lf 15101321435) (lf 15101321435)) (node (lf 115457101795695841518534718) (lf 1022431477910601798) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503581351) (lf 9060515924) (lf 15503581351) (lf 15503581351)) (node (lf 13490512069) (lf 8043618184630142189620) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 131949449314404) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 8560027921910960783380) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 990874387568099350) (lf 1138823)) (node (lf 12416589993) (lf 117656670470230) (lf 12416589993) (lf 12416589993)) (node (lf 1794251) (lf 98964100251700) (lf 1794251) (lf 1794251)) (node (lf 1080992019110232232) (lf 1022401787203895308) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 3293529) (lf 140748628918310) (lf 11476787339)) (node (lf 62125695688745) (lf 1135033558256893957) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 8486484160886587736122) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 1022435872735952918) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 3539327) (lf 1153043565162250332) (lf 810731505810817156)) (node (lf 16577405079) (lf 94564711563308) (lf 16577405079) (lf 16577405079)) (node (lf 123159866687640) (lf 9371981929517390020684) (lf 123159866687640) (lf 123159866687640)) (node (lf 8121147479) (lf 1022431476434206768) (lf 8121147479) (lf 8121147479))) (node (node (lf 122056126677134) (lf 963872583764852794) (lf 122056126677134) (lf 122056126677134)) (node (lf 14161600707) (lf 8855355985369596788782) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 9298239994716249522262) (lf 123710025212113) (lf 123710025212113)) (node (lf 3416479) (lf 6051198665889813790732) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3506491) (lf 990888681219162144) (lf 1155205)) (node (lf 12550758563) (lf 1035947767908483077) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 1035951071677956148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941731) (lf 140752723214348) (lf 1941731) (lf 1941731))) (node (node (lf 9961448974183116652550) (lf 3506533) (lf 8560262128882793775160) (lf 9961448974183116652550)) (node (lf 11879686313) (lf 138547525812344) (lf 11879686313) (lf 11879686313)) (node (lf 981902380672499858) (lf 8855473085556978401338) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445818464107210014928) (lf 1044959918455324698) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2214797333) (lf 1035922479140667397) (lf 2214797333) (lf 2214797333)) (node (lf 1515701) (lf 981879284820557868) (lf 1515701) (lf 1515701)) (node (lf 122610379350171) (lf 1035947767908483156) (lf 122610379350171) (lf 122610379350171)) (node (lf 13872496542763149099064) (lf 6644285500) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1351717) (lf 123158993608780) (lf 1351717) (lf 1351717)) (node (lf 109964384813188) (lf 8855401021365870575662) (lf 109964384813188) (lf 109964384813188)) (node (lf 827491) (lf 8855473103149164445786) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 8191237151226128269324) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3260741) (lf 140752253059104) (lf 204817)) (node (lf 95119232770189) (lf 131956428636165) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966988943) (lf 1135006070466347060) (lf 14966988943) (lf 14966988943)) (node (lf 7584194637) (lf 1022439170734014478) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 3408241) (lf 140751984590908) (lf 3288604689)) (node (lf 1532083) (lf 9297942734051098345516) (lf 1532083) (lf 1532083)) (node (lf 65427317923927) (lf 112158239785036) (lf 65427317923927) (lf 65427317923927)) (node (lf 111830139851395718072385586) (lf 124809334456352) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1270046982567772170) (lf 981880385204600878) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550665770) (lf 1080958476622889004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 1080990361923141716) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131228) (lf 124807723647038) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 56628003282983) (lf 117656670355540) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 1035923578652753966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427989127239) (lf 1135033564967960678) (lf 65427989127239) (lf 65427989127239)) (node (lf 3326231) (lf 999877188910546958) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384593) (lf 3244369) (lf 7674728330355460833316) (lf 1384593)) (node (lf 61027123585063) (lf 131950321729636) (lf 61027123585063) (lf 61027123585063)) (node (lf 1513254010118275088) (lf 102261292957754) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7584211047) (lf 1022438071625023508) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 3473785) (lf 8117540277710028996676) (lf 3422773267)) (node (lf 93091568025196665124454420) (lf 1008908582655574060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 9298140910026889052236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 1022413883576811558) (lf 2007157) (lf 2007157))) (node (node (lf 14832328845) (lf 123157382332421) (lf 14832328845) (lf 14832328845)) (node (lf 1423205656064065580) (lf 837765193840148526) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 140202833862871) (lf 9371927891819419615318) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153061709118554334) (lf 1044959921408114758) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3288670247) (lf 126452897726548) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 9297996781644673400884) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642343) (lf 139646433427556) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 8117396136133673811988) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 140747420958740) (lf 155655)) (node (lf 7046766629) (lf 138547391594580) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1008918478797242420) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 1135033558257041510) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793767374980) (lf 3424597) (lf 1153029267752779812) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 9060679780) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948557) (lf 1144016568389894202) (lf 16174948557) (lf 16174948557)) (node (lf 8523735087) (lf 124804636344342) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 3416479) (lf 1153042464039993412) (lf 10403111059)) (node (lf 134702591025317) (lf 9297996777246626889772) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 123158993502284) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566565) (lf 1022425978204897318) (lf 8389566565) (lf 8389566565))) (node (node (lf 14765211788) (lf 1035926879268028468) (lf 14765211788) (lf 14765211788)) (node (lf 1507504) (lf 8486340039101441851438) (lf 1507504) (lf 1507504)) (node (lf 14967070935) (lf 1144037465016746070) (lf 14967070935) (lf 14967070935)) (node (lf 17249067233) (lf 1022438076188426328) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1153042460952985622) (lf 1335435)) (node (lf 3959791659) (lf 1080981567373705302) (lf 3959791659) (lf 3959791659)) (node (lf 44535388921925) (lf 8855401024664405458996) (lf 44535388921925) (lf 44535388921925)) (node (lf 893027) (lf 1022418279878557708) (lf 893027) (lf 893027))) (node (node (lf 9887797105876965343236) (lf 3473755) (lf 140749300006960) (lf 9887797105876965343236)) (node (lf 91882494582086001678942224) (lf 1144040757645852679) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839167571) (lf 123157785378874) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 1022407285701640218) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1253527) (lf 837764097616855084) (lf 1253527) (lf 1253527)) (node (lf 135252279705750) (lf 1144008871808499756) (lf 135252279705750) (lf 135252279705750)) (node (lf 52233044189267) (lf 1144026463994839116) (lf 52233044189267) (lf 52233044189267)) (node (lf 17114783959) (lf 1044959919931719728) (lf 17114783959) (lf 17114783959))) (node (node (lf 158331889188880) (lf 1035930177937129530) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042021443) (lf 981880382318870574) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709890961617) (lf 123159932862554) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211529) (lf 7231862344203410636812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3309885) (lf 118753161887776) (lf 122887)) (node (lf 24741897609229) (lf 119855828107354) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1035926877187637300) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 1022407284896333838) (lf 2056431) (lf 2056431))) (node (node (lf 11745222795) (lf 3457383) (lf 1044942872669356092) (lf 11745222795)) (node (lf 16174686353) (lf 1144052852743716988) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076821) (lf 9298239979323086733370) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445818463007429755056) (lf 124806918242336) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5973155865) (lf 1135001673023848492) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 123156846018604) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 15033204820) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2072827) (lf 114355853721660) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 1035940073541779532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736542807803314182) (lf 981880382990008366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859779) (lf 9298239996915272777818) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 8191327223218675843084) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3227975) (lf 8560081973902582349860) (lf 598057)) (node (lf 1062946280693907620) (lf 15033368583) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966907023) (lf 8043699252721969889338) (lf 14966907023) (lf 14966907023)) (node (lf 8389501005) (lf 1022407285298987028) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 3359091) (lf 140753058463804) (lf 14026940559)) (node (lf 1482805) (lf 8043591158634331406380) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 963882477154910284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 1022408385884373028) (lf 2007219) (lf 2007219))) (node (node (lf 1532059) (lf 1135002772535476270) (lf 1532059) (lf 1532059)) (node (lf 102816351084699) (lf 6862999539014284247086) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353229) (lf 1135039055815114836) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 1022425980218163268) (lf 2089087) (lf 2089087))) (node (node (lf 10847144907794593103878) (lf 15033073669) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028807) (lf 1080959576134516782) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563297027211302) (lf 138553498501240) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 1153035863346249742) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286731) (lf 3506477) (lf 1153029266679037972) (lf 286731)) (node (lf 11342766245) (lf 139646903238740) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 9298077846437966217268) (lf 6107521091) (lf 6107521091)) (node (lf 108807456308923179341512744) (lf 1144046255204139120) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885787659) (lf 3359063) (lf 8117540260117842952228) (lf 2885787659)) (node (lf 1071953480082866342) (lf 139647037456484) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16175079633) (lf 8486466146488078221370) (lf 16175079633) (lf 16175079633)) (node (lf 16175194287) (lf 1022418280549646358) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122323) (lf 3539325) (lf 1153049061244076102) (lf 46732801122323)) (node (lf 1098979476296319140) (lf 918828888695078956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691760790363645214744) (lf 1080976068271964236) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7852564533) (lf 1044959919260631078) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966546583) (lf 98964099989511) (lf 14966546583) (lf 14966546583)) (node (lf 17181376688) (lf 9371783754641110941742) (lf 17181376688) (lf 17181376688)) (node (lf 1827035) (lf 1135024762163855446) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 1022439175968505948) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597603) (lf 3277113) (lf 140747823611930) (lf 1597603)) (node (lf 11745468587) (lf 1135024762163740677) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 1008926175378751540) (lf 51132727140421) (lf 51132727140421)) (node (lf 909387) (lf 1022424876948422668) (lf 909387) (lf 909387))) (node (node (lf 13758472331) (lf 3318163) (lf 8191345257408394657840) (lf 13758472331)) (node (lf 11879702701) (lf 1144046255204073477) (lf 11879702701) (lf 11879702701)) (node (lf 6107586627) (lf 1135030263882940474) (lf 6107586627) (lf 6107586627)) (node (lf 141303419363505) (lf 124804905009178) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429642899) (lf 963864887183458348) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 8855401020266358947884) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1035945568885194836) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023639) (lf 1022424879901212728) (lf 2023639) (lf 2023639))) (node (node (lf 3422855203) (lf 1144016568860000314) (lf 3422855203) (lf 3422855203)) (node (lf 55531042086981) (lf 1080959575597416494) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005191888) (lf 1135030266030424154) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326217) (lf 8191093036038052151308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3350935) (lf 140750642249760) (lf 1171591)) (node (lf 33538124849165) (lf 1144034161180262490) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 8855473082258443518004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859755) (lf 78071969841166) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 3359083) (lf 972891874627551292) (lf 1140973581)) (node (lf 3557187619) (lf 6862972516317008347180) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632852) (lf 9372080998813587701818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 15234220064) (lf 958515) (lf 958515))) (node (node (lf 12416393365) (lf 810743599364210734) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399019) (lf 1080958476085919788) (lf 34638710399019) (lf 34638710399019)) (node (lf 68725718605909) (lf 138553498501204) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 120952923586620) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 1135019264605519877) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512067) (lf 9298140893534214635566) (lf 13490512067) (lf 13490512067)) (node (lf 107598678076773038304280644) (lf 9372081016405773746266) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 1153043559793541132) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3375437) (lf 1153022670682914852) (lf 1384583)) (node (lf 1062946280693858444) (lf 138553498501127) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999913480043151502) (lf 8855355991966666555450) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175177933) (lf 81370504724500) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 3506547) (lf 1044953867785797694) (lf 1204243)) (node (lf 33538930286629) (lf 810742498980167724) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 9298122895628379537484) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 124805576097828) (lf 2023603) (lf 2023603))) (node (node (lf 14698373275) (lf 918833285130780677) (lf 14698373275) (lf 14698373275)) (node (lf 1126002723126591642) (lf 1008905284254859310) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 192422991355994) (lf 1144052852273938516) (lf 192422991355994) (lf 192422991355994)) (node (lf 14093884496544902529086) (lf 1022439174357893188) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15503532199) (lf 6711574533) (lf 15503532199) (lf 15503532199)) (node (lf 5973352521) (lf 9372080992216517935150) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 126451891093604) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457315) (lf 7674584206371291693076) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 990874387567869974) (lf 1138821)) (node (lf 11879653541) (lf 123159664697430) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 98962758074420) (lf 14698520779) (lf 14698520779)) (node (lf 132506789404841) (lf 1022395190134030348) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3211609) (lf 8117360117232259432486) (lf 11476770955)) (node (lf 1071952929991475342) (lf 126451891093509) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178579145) (lf 9371909862027747311674) (lf 132505178579145) (lf 132505178579145)) (node (lf 2089199) (lf 1022424877619511318) (lf 2089199) (lf 2089199))) (node (node (lf 10182981059645284720644) (lf 3441023) (lf 8191345279398627213400) (lf 10182981059645284720644)) (node (lf 1098979476296204436) (lf 963864884029325356) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509721) (lf 8855473095452583051340) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023543) (lf 124806381404208) (lf 2023543) (lf 2023543))) (node (node (lf 14899429526) (lf 1144013269854748679) (lf 14899429526) (lf 14899429526)) (node (lf 13356277955) (lf 1008918478394589230) (lf 13356277955) (lf 13356277955)) (node (lf 17114587351) (lf 9298194958719975735382) (lf 17114587351) (lf 17114587351)) (node (lf 3227907) (lf 140754334482524) (lf 3227907) (lf 3227907)))) (node (node (node (lf 172037) (lf 3391803) (lf 90163980304416) (lf 172037)) (node (lf 11745452195) (lf 123159933132890) (lf 11745452195) (lf 11745452195)) (node (lf 59928551661581) (lf 9298140896832749518900) (lf 59928551661581) (lf 59928551661581)) (node (lf 614443) (lf 1022438071088152588) (lf 614443) (lf 614443))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 140749836877880) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 138546787581957) (lf 11879702673) (lf 11879702673)) (node (lf 14430134419) (lf 102262635266106) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 1022435873004388378) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2214797335) (lf 94566926286892) (lf 2214797335) (lf 2214797335)) (node (lf 11511308765289616048152) (lf 1008926174841880620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825608357357895706) (lf 1144031961552699476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164312) (lf 1022438074040942648) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476967587) (lf 963882479369502796) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115943860034904068) (lf 8043744282121173909550) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1153045214564909264) (lf 119854821310554) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3260685) (lf 140746884087820) (lf 3260685) (lf 3260685)))) (node (node (node (lf 57349) (lf 3490115) (lf 1044953867785797664) (lf 57349)) (node (lf 90673421238057828838834188) (lf 15033491556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027415695) (lf 1080962874669400116) (lf 14027415695) (lf 14027415695)) (node (lf 1941613) (lf 1022431474152505358) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 3506539) (lf 990910671452045372) (lf 2214731789)) (node (lf 12550840499) (lf 8486285994806401679404) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721043) (lf 112156897607756) (lf 52232775721043) (lf 52232775721043)) (node (lf 811091) (lf 118753900298272) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 963865983540641797) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 8855473077860397006892) (lf 34638576115739) (lf 34638576115739)) (node (lf 139103322218715) (lf 8053882964) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050138345532) (lf 17180680252) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502000967812) (lf 1144026464464650316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503777987) (lf 123156980236334) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 139653010145380) (lf 1892455) (lf 1892455)) (node (lf 3227927) (lf 8117360104038119899150) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3539277) (lf 999889283538452516) (lf 1384581)) (node (lf 26941189316623) (lf 126450683117573) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071978770662473870) (lf 963872580610719802) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906480301) (lf 1022425976996937748) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 3408249) (lf 8560181070686570725444) (lf 5570207763)) (node (lf 93091568025198314593337380) (lf 837764094328520748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 8486484170782192386124) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 1022435873675477028) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 98961684070407) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 9297969756748374245422) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862875) (lf 8855419057754612645974) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 1022435875957178438) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486285992611741450374) (lf 126450682986501) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 1008908583192444980) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 1135039055815114852) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260709) (lf 1153011674492731412) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 140747555176470) (lf 1204359)) (node (lf 15637815465) (lf 117656804687958) (lf 15637815465) (lf 15637815465)) (node (lf 1663115) (lf 1135006070466052148) (lf 1663115) (lf 1663115)) (node (lf 128108541313192) (lf 124803965255692) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7453250302387237781643) (lf 3342681) (lf 990883183661137958) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 1135033558861054054) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353737) (lf 8855419042361449857082) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 1022438071759241238) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 95666437472263) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 1035922479140995116) (lf 12013854871) (lf 12013854871)) (node (lf 119311374549144) (lf 1080976068808933452) (lf 119311374549144) (lf 119311374549144)) (node (lf 8523800679) (lf 1022435874480783408) (lf 8523800679) (lf 8523800679))) (node (node (lf 158331889188880) (lf 981886982274367546) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161633475) (lf 918829989548884014) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490653) (lf 9372026971011221946454) (lf 141302345490653) (lf 141302345490653)) (node (lf 3514795) (lf 7969660049559096819724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3522875) (lf 118753161871392) (lf 1220741)) (node (lf 12550758539) (lf 1035947769988956250) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 1080987067951743028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056429) (lf 1022398488803180558) (lf 2056429) (lf 2056429))) (node (node (lf 1215997189231337478) (lf 3539301) (lf 118753161887804) (lf 1215997189231337478)) (node (lf 11879686289) (lf 139646903238776) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369477) (lf 1035930176930496570) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464107210014896) (lf 140747823931418) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3825410069) (lf 1035922481221517356) (lf 3825410069) (lf 3825410069)) (node (lf 12416622761) (lf 9298140892434703007788) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066955) (lf 1080983764853276756) (lf 122610245066955) (lf 122610245066955)) (node (lf 1024123) (lf 107758783856700) (lf 1024123) (lf 1024123))) (node (node (lf 55528894275619) (lf 112159112331340) (lf 55528894275619) (lf 55528894275619)) (node (lf 112163408068740) (lf 963865985822670894) (lf 112163408068740) (lf 112163408068740)) (node (lf 843875) (lf 1035947769116541018) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 1153029266142167052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3293509) (lf 140753058463776) (lf 335889)) (node (lf 97318390243469) (lf 131956428808304) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730767) (lf 1144013269855305780) (lf 16040730767) (lf 16040730767)) (node (lf 7584194605) (lf 1044959917650018318) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 3441009) (lf 999920069864292412) (lf 5436088337)) (node (lf 1466531) (lf 9371729710346070769708) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1135019264605585484) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023669) (lf 124809468690464) (lf 2023669) (lf 2023669))) (node (node (lf 1270064576834265106) (lf 95666437914670) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178124558541550665754) (lf 9372026947921477763116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 126451891093588) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975724) (lf 118753900298302) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10846892702916925472774) (lf 117656804573268) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1646665) (lf 1080959575597547566) (lf 1646665) (lf 1646665)) (node (lf 65427989127207) (lf 1144040764222718054) (lf 65427989127207) (lf 65427989127207)) (node (lf 3195163) (lf 1044913185855340558) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1646737) (lf 3260753) (lf 7969876235535350530084) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 131948912345095) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884049936) (lf 1035930175722389562) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8523751535) (lf 1022439171136667668) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 3187075) (lf 8191327254005001420868) (lf 10134659219)) (node (lf 101716973740197) (lf 837764095402262572) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 9371927886321861476428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 1022418281623388198) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832279693) (lf 123157382996020) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705583) (lf 7896044228741662457902) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 123159664427094) (lf 15101321431) (lf 15101321431)) (node (lf 1148555360443678942) (lf 1022435876628267088) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3825541159) (lf 131950321729620) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 9371783757939645825076) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 1144052852273938532) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211559) (lf 8560117993903508357140) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p38009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe141955231a48a317c8a68bfb0e82195c4888913120648c48f0cc0d0cee19cc8f08aef06ea3172918c91911c623549228c5f0cfe21cc61a914d17f61d0432b840d239e317433a8c4b15de16f4113863890e748c44395241a29a2fec3a0876d0ee648f41bf8c5124822dd2439d249248a317c8a68bfb0c8218fc62e924310e62bbc3388c570f2219fc9278c29096615cc2ac8540a4a70f6c2f65251922220d48d7c7410ede1b541ae4873a48a317c8a68bfb044e0dd492492431216238c43988bb0cae307438491af0c5e18b433f868318ae19bc6068c4b075e10e42e785d5087e036c1f882071193184c46488f310fa11fa8d7c903122620d49228c5f229a2fec3a086410c7e493c61491af0daa0d8c0ab91dea35f12cc4888835248a317c8a68bfb0e82190431f876d0ad615042a48157235e04c4397836309fa0b2c2d483f922ea4712927c9031226244448588e311c2491462f914d17f61d0432b86430c8218ec390876d0ede15ac1bf8c4116ea032c3c784730526315c903c479240d49269228c5f229a2fec3a08657249e12cc6148c1d0e4248c462e8553181a19dc3378aef18ae0dd433f91e11206244c488876d0ad64922927c63f0a9619040b48546a49b45dc481524b8d4a0a6414752498c8218fc2a5924782d21512922c5990c7e18ec30d52438e8a195c9078750a4831c84909523f8aa231042ba8c34a47b1c7c341876ca477193437a8546a473107432a52378cda1e2c3af52358cf61a0c919c29703ea3142918c78d188148be209844aa24f100404351238e9a448c1b7912705c60b948f751618e9a1d843b186e722c148b63f4922b8bd201a2891c74d0ca608f411f9122a4531f9c416c8f3105920c64578830a44f17ac30f52258cfe1db2911c68f0d85488646a8638a43f155c3b086e50a8148762ac8544a3db1c9c3bb51258e9a1be417182e523da1522482c74d0ab205bc2a285430ca644923cec79d1209472e3a1840d0cce472a3d1c7a312061d4a1b6c74d04720db290dc0cb08e5486624285b0a407480c44952178cee02d413548a19226228290ac7410ee5484e614921187b6447a907c709183948363a6836ca4170cbc8abc299070d14763a691568a331464041851ca4131cbc098832ca40f0a64354520591421e8c280c8db0d5113ee28086ed09f5480e47d8916a403107c20d8030a3ff1d043a891c323fb1d0438f86830edd179e2df85e6a3f7171434983db0e5617ca3adc6670e121d6a8fcc5c50b9207da8fbd1310ed947d61a2838aa3e71e8c4678638a3e318e44818913119d22a615c838c8f3f1e7c45448a3920e228a8f7c42323db108401851eb8832105401851e98eda45b68b688a2a3cf17dc2f251e5918a245a8f1c5c70b9200c28f0c67318ba47668ec8c4aa3bf12cc2c58548a3bb238c43951db8ac219cc3b151d98e0e1d4a8ebc5830331475635291d3920a241c46e51d1a252236a8dec65f237a1a94409891311b5473e206874123954736254854d0a65472e48a879d114624443d189030aa21d443668532a39319fc8e3c7410edd47163978131064d470e8d4891090371be428147a18f42206a8e0c71f03de3142462c8fb118946fe114827ea37b089414d827ea377245c3b648d191a218e28d2c775234a09fa8dcc639114e46de47188d4a36b0b0413351b3816a09b28d8c575188146be259872f0b1604c4281476d8e821db28d6c4790d4546ae45091a99226240a40cc8e31031469e3a0822906fe0a143ba91a59032238c48c51a381fe04728d0c33900d220bc2f4c8d90f550a2602985e9051207da18bc041041e06d40ea430d861a1b9c18b519f827a03cc08981a3233b1f240b0c9010fc9057e0b0800d02bd466e06b819e8207041408186faa3330b5c1b4519785aa0c9a88fc72d223d465601f814f010d464e0da81d2a32306e4120518f87ea0fdc225518d8e9a08cc32a518b80a6084c043518984120cd28c3c4170ca94616480881ea30701541fd8086a303101435a86208fe724043f94001802200140008069078a1e94431c8ff10c545fe24a8086a2fb1a643bc517b880a021a8bcc7090e821c8425391790eb2240c3d1883511ce0d7431a86dca2f3189c31586dd06ba23ac47d8838a2831d2c2ba914082eb1a6c23b417382e605d40185177922620d28bac3450a4545ce16f834303d20c928b8c1ed05660a528b7c127033545b63ce8914a2d704c40ce5121a24215228b4c74d22cf08cc1b6516581960a4a8b1c74106fe1a1c114877322760d8289bc5bd0e1e199489b51618c860da28afc13109f945763a5855d22b9456e2af81690e8e456a8aec16922b7163c20e8544a2b31d1c8abc2dd06d545563eb88f30f81454e1879151870e06f414c8250a29f0a6412a514d8e9a0b740b3836aa2671d2c0b49132a29704c40cb514982d206628a3c0cb033145163a38673082e1d943728546a2871d2c2598587228310742a0513f8e9612cc2c3841d0a9144f6385866906ee1d4a89dc915106f241c41b5139859a0d7289bc1c50ba944d63a088a111461e8c3ce8903122a1d44312876ca26710742598548a26318e448a88d1920e2342897c6ff0cce1d4a896c7490f0e1df2895c7430952153c299512992262442893c547224b1be41b751238a8e448625c84bb0061447e2e2869503ea17ca30dc7290efd186630c80850c35) (ReplayFast.packedGroup 6 0x1d341b5436f8e9a0dba89ec73f22791d963a387648ec71d1c3b1475f8e8e1d7a3aec7470eb94ade39f92b68043010401052958ce24a5291dc74b247547e602991f88f271e4c00a52c780d2044c3e487a6873b0f742e3839d0df54b16327823f047a1bec961c4b5096e00c2960c64f0c9a027c8f152bf8316061404a80b6a57b1a0c2f252bb8cca071412852b985ba482295bc7430e82373a909c6850e3e1dd2161c2c324254ad638f87211b2d457e2bf915ea567107c064809ea5631a342098472804301bc01081d4a55f1a3424386c2a4271a3490947a38e7e1e8a956c707255708a4953c37f254d4aa6160826ea54f1a1c8d4c73f23514a9609f91a0a5471c1c33085bd0e7e22d441289030baa0bf42658758a5431c1c33087538e7e1d4a94fc829101b238c406529da0f2401c17990b6a5371a3424784748eab1cfc3aa5139845244e2928c68d091e1b0a29ac4ab0ada14d28d4c7532352494241ac56d0ed91e8e3d18834a53300fc02082d706294a5e17b88bb9176238c4145295807a0104158822f04d14a4e45c88fb1015204e4898812a5230714777528f83f63c3a935c06924d602aa946c3af210d4a2e08891a0a5131a3424786bca50f1a242f752858d1e0ae435f528391c622ea3dec04711fe1ef405d52818d06178a93fc7eb08fd1ea647987a900d11fae44181a1109e1faa8fbc47f23ee01a293ec8b911f6242293dc14b010d49e627884f503351f4e47f87d291d3241c47486dca4ef13243d5c7ab00d149d60d09243a4861f5a939c8970f9324043e451858aa2342a3d9c7b3230a0ab257ec37315f949c6579926f86e62c22936c069014a49ae91a87a6a4d31f9c0d452679a72154c67952658aa2153c66a526381e2048a930cdaf1a1215346a7525f9bd649766d7856d1b09496e0cf816182c21eca92cc4a1010d495e02880530659495638788eb91f623ac36e489991e62262929c7e3248f23fc3de524583422264921c8f30fcd49062a68d28a47f21ec91ac9010f6548ce0a68326a463013c02a8470a43b0dd41b98924a427124c36147ab8f56045446c87cc8bd301a42f4889aa3ef1ea4479887ca3db0b0c04347f591e61fd28ecca8d151e021a073c0e7010d473e2a68d58a383054c04351b1858e0b140435167844e0dd41b0512d8d1e0a4a5fdc139028e13a2488d12b0e1218a43a848cfa476151c32a84bb097208d411880309127059c8b3487385ca0b8c8f5483f907e2144455463f8c7e1df68a68bfa8ed323ec449463f8efa30d48d8863f0ed231743be855f186918fe320863f0efa491c61a477d8efa21cc614857b188121ce32b87450ed231743368c57189616f433a8aef044e19cc606840d118e317c2cc877d8ed231743398c0d081a19d45778227189616f43368c570e8a21cc32b863f0c761df42fb8c51119e30a44638c5f0e4a1dda467c76918ba19b462b8c4b0efa17dc62885f50c7a18ec39592528efb1da462e8673181a103433a8aef044e312c2de866d18ae1d1443986570c8218fc31d877d185247b462f867f0c72233c48988db0d461a9423c829b24362dd23bec76918ba19cc606840d0cea2bbc1138c4b0b7a19b462b87450cae231c3be8c5e918f19fc2b6872123ed1dce07680868edf214441f47698ede1da42cc8c5e8ed31dbc2b5876915de19dc606867118ae19fc3b9876d1222244c481923f24851dce3b48aef0ce2315c33f876f0ad619dc60687450cae1c8461488c70ee6473c61a85731881231e38f8c510c8618ec8ec476f8ed22bbc33b8c0d0efa317c8e092431216240c4718913118e24443b786d5225947661bf8b7503ea0abc147476f8ce2315c33f8c4b0b7a1d14321863b0ede0dfc5ba82af24260a3a8e0c553183944b6439876915de1df462f921d23b230a4896871f18a21c5c31e863b07b648c48e085f2a46319c4320863d0c760f6c23685ed080a188a896c76915de19c462b877d18be19fc3a2912d0edd48761bf8b7523c30abc1c651d98ed22bbc3388c570efa317c33f87450c8618ec390912d0ede0dfc5ba80cb055e0a4a896c76915de312c38385bd0cee30343a28911122e244c47d890311d6490c36e84a522591df6439863f0c761df28dbc8e3118d44b6320863f0a9615442a08c348ed31d1432b83750ed2244c48191d88b0b161489648d58c7246dc41d47698ed230d42c78769186a3104320863f02d248723b4c769248a317a3b4c2270e8a190c46a837f16ea1da406592348ed3233c48888c10c8618ec8f08c0d0cde312c62b85bd0196490414b87692427076c0fa91e718a1478632b86430c76103431c85bf019648ca46ac22706ea20d43a2835d0daa24448fe92510ee23144343856d24262dd2439c6570c8618ec9228c5f0e8245345fd8873186a478462b866f0d6219c43368c0d15de3174625840d044e15442de92431216238c46a86390d0e45945ba51e1a48a317c8a68bfb0e82195c91889111226240c8f092311222244c4818c4b0b7a246447188d5248a317c33f8873186a45345fd87410cae103431c822715de19d462e8551248548c69228c5f246215ac4398c350ada30a462092550c8218ec8fe8c5107b604c423685ad09f549568a68bfb06fe2dd4927c1312493032c0cd5231a48a317c33f914d17f61d04321863b24621db43b9923d0e2e1c841bf8c5118522dd40fa8131051e)) (q (ReplayFast.packedGroup 6 0x19a45a7538b875e17529c4c3db1c054e1e416833aa70b1d448e187709103208c4405383890a104c99ac69326694e063198532a6ef1c2c3349376a6ff024c018537d8cd21d429bdc50709d14de628384cca6ef0ddc3ac537585ae0daa9b9c5f50bdd4dc611c9180a6df1c2c3aa536d816a19dc11782af04d54dae42187cb02254da64298902a6cf1b5c469536587e2037c916d22d033d4d8e04280810a454d8634b8778a6bf194c135535d8c5a1db229bd1ab0a6d4d6e34b877ea6b30f5c0185357883a15029aac7c90f494d4e03d8522a6a318a43a8534f882e4cc29a6c227059a0d8a9a5c4a709994d2620b855d0a8d4d1e44388b911d6133c175873aa68b1c6437f9134a68724549a0c79d0ea14cfe33087070ea14cf62b38764a67708cc8c05339839a099a99bc4a92651498e20b9262a66b0f6c236533387360eea998c677016a114289ad1350a6618a4317875123861db2997c71111d54ca6384854f120244d4299891526514cb6428887ca65744a429993298c5e1db2993d2830b9d4c962fa83c30bd94c8e0b7836ea64317d42828736a63f470c3a9531d82de448a98dc88b12194c661d79317899a10e498ad1dd11114c4e38084ab0a0e4bfa96fc56125bd4c4620385eca61f17cc2f682150c454c364518532a61715942d753098762218403453078e6e4c1644788f4a60723a448a5301865e0c3a97fc3af23994bf63ce88f6a5f712442db52f98442187297bc7010bf21ce297ac23306dd4bce45c88a4a5e31e9c40281dea5df208c3d352ed84720da2975d2e30a6d4ba63d3882305554b9e2fc91a78cc6469a8e6c54d239a22da972c915114622da971d1ab0eb12406451879d12014b863ca87bea5bf19cc3ae52dd8c821d7296dc485082611b215bc2b70566021a96cc2cd06c94b5e2e792d5899a4b4e44588bca5a3199c3a852cf883a487a966c6ff2597199c2a8928123561d42964c2cd11d54af620e85570a814aa62b386730ec54a06255855124d7103429952638aaa1502910c6970b021dda90fc5590a81484e39385930ef50afe15f82bd010d47362668887114946f63d38823055946ce2598540a34f0ebc2e751a58cc21d628b3c22906c9457e10f8620a2731da4273446f8c9211ba890c39707b9244e2838736916f103445b4911806a49aa467c74b119d231e3a088c6920f1d048d249018e7e244247fc29b237923ee3a5912091f31d2c90f48f38d0e469a478c5bf257923be3a0921291db1cbc8af48e78e8a44e2471c04924c523862df928091b319c495445358e8214d246bc74522cd230633b91b2916f1d0c8e643618e8a0d822e7c5bd0b9d044e01b81128bc716fc2f141c9807207220e5c0390395071e01c81c6876700ec1d943b180760ec21dac03b076902a601a80a8814b00d405240a7806a029a055c0350155048e0248122824b012409241218092048205ec047017902ee02380ba8183011c06040bf808e02fa0f0c04b03c1078e02581e283bf012c0ef41e78096079a08bc037022d0ede01d83b683cb012c0f24115806e04521e3c04d078d0f2602683c8878b01341e243cd809a0f321e5c04d07951dc63a087708bcb16fc2f248b3920e22da429c91310a51ebe48987ae8f5b244c3d6488f9226230243fc913111d1e6646c879890bb236442e480391b2200a3fbc8d90fed1ede46c87b69043236441047c391b21f0a434c8d910fd219e46c88688f2f23cc3cb480191e620023ebc8f30fad1f2e47987ca90a323cc433482b90a220aa408c85110211fb645987ec911722cc4454875916621d2469c8e3244106ce47181b2919b238c470439591f60e5245cc8fb11f1209e47d8826910f23ec44348b191f622e2427c84f1161218642788609197213c466489f909e227a441c84f110521b6427886c915f22bc4654847915e211a411c8af1045201645788048ff322bc3fc479592021e5242dc90110b5210648088408fbf24043ef479391fe1e4a456c8ff1159212647f88488ffb23fc3fe46dd91e21b7242bc8ef0db9215647686dc90a7239c36e463991ae18e23f7c8d30c710e5642a83948fdb215c1ca47af90a60e520d9c7ef03651eb63f681b280d31ebc03447a78f5a01a23d2c7a700d11e6e3d28068802b1e6c00a47998f3200523cbc79700291e563ca8014a5630ebc331870d087e028413692af837a17528f3c67d0b7e479a1aec74506b90d963a2836486bf1d141af43638e8a0d8a3a8c73f0ea11d6639f87588eaf1cfc3ab512f8e7e44ba3bac7410ee914de3a185368a771d0c29d45338e8614ca29cc7430a7117462de85d08ba716f42e945d58b7a1752161c67105854a1e2e29286a46f121c95851df8cde4aba449c74d1125476e3a392368513084414451a3807e468a8ccc74723b5464e3a591dea3031d348cc517d841e464a8a2c22123011d263a4917c83ef014c0fb43dd80aa0f723bdc7490ef51de63a487788eef1d243bb477f8e921dfa30dc7490c35074e02081d28a8b1d2c2a245438e96150a2a4c74b0a9115063a585408a8f1d2c2a3455b8ab645123b0c7470ec106ee2e481ba8743171c1d045f38b8a17ca05bc03d016d047601f811c8be317142f845ef8b8a17ba2f6c5c50bd9074602081d083b301040ec41d5808207520ebc04103ad0eee02183ba877f010c1df43bd80860ef21e0c04307810da63a6836886d7) (q (ReplayFast.packedGroup 6 0xec73a5537806e4b1aa9ac6450c9a11b2a99c3051f1154c602580471c910a9e35082a6aa5f54bc79381fd1e1d54be10582011df913c61fc84f0aa5b054c1fc8522aa5717146c48d950c02364aa39c65928e554a62e28d652a4f355c2fb8d5eaa4b337466c85f919ad548e2fb8c56aa43491c05e551f81ae0234a8ed25b01493e262e48f88aa373cdc39a8f86aa3354646e886011bb154662fc85fd1ba5545e8bb88249e673ccc79784311c4d54562e68ed0aa2704dc0915511809a012474c550f81ba46f2a86c6eb0dea13fc22c84fcaa173e6c7c687351e75542631b8538aa0f1724a82c21b03a94b5e33183af25ad540e7b984c91f19540676884c91db153fe2e383bc915f22bc3d344f18b8a171c27883dc854f09dc15354fd88860ff41dd54f1807e53c2a7dc6eb0dee0c9aa7cc5f729ef3be474082f31e7153d60348861076d5136075944c9f1308640ea4f7b9d8e3b041798e649d433dec7c484e11d4153ce10881f6a9e3040404a91e2a9df1a5c2cc861aa9db19fc38c91c6a9d715b4645522787f6489a2f4c5e90a1d53a63218292a9cf219c44d5227842a489a542c7350b9a2a12a72c3970779538e42e889aa9c3053427a94df87f2147aa6ec1a70fca1f240895269905a49a28d1c14923450da60da81d085c7084410f85f0847b0b8c11e8368a9b719dc13654858e025212a6cc0ed07190ee633784970772113aa6bc38b0d760e1aa6ac16f0aba448a892c051009e067211fc177224a08faa69c4ab2269534620b85550a8908fe0bb823f06dd449637c9124847f194c11e823f11f5533e1d79494a99b104c2439334a99751dc47a54c9882e1502363d31f0ed91b16363863b0d89531e33784990d7953168d58538a9871d4497e8736a98316243bf54bf911e240aa5ec90b119a1a8a892c54908464492a5dc3db0e5613e241ac721106952e63008736a96f0bbc2e854b582ee0daaa59c3a30b9d4ed63a693b4a963245c45c8736a95f1e3c1c754ad83ee0c92a41d4830ba152ae2ca813109f552a6a418736a94f471c318835c8983209c45c88eb05f2130439d54a58e7222e446f54a38a2e16daa50c1c510aa4a0c2e8549f8e6a1332a4ec8d310a9526e9e791c6a9334a0c4535497a92610faa4ac5cf0872524e43a88bc85d70bac429549184360762a47c401078141fe84084c720fd523616a86faa917089c1ae48c7881a231aa39c67f0e321804a3991c6a45f121491753019232245c94188b90ba21ce40de9300a8f351e448c5489916623729fad3f5122d521e30085d129061ce2a42c6010b9d520e45988f6a64f4c9c47e5481a252471aa3fc2db02320c42a3ec26f04d6073411a8030a8f717dc2e75479919a1a92a3bd1290ed951d638583730ea54abe1d192aea8e7474435154718e121d42a37cb1b166e153c5a45431a8620eeaa36c27b03bd51ae068819ea88f104c34d9446a8d31a541475467a8ba1e6a22ac4550c8211323f5c0df0fd611f2a32c113066a518e41887cea8c3037ca2fc87d08f951763e98120a8b7190c3298450a8b349142875457860a0472a2ac4070c3d514e43687dc88eb043417984c90626305a237c46f08e95146348877e854f1e9c41182a6a89f03b4251544d888e128aa25c1210026077a9a7c55d269d512631d864908a1511e33b9394a88b17dc6ca47bd81221ef28eac65b23a9510e1f387a890371cbc098881b24115106396869503ea17baa1fc6410ca6099aa1ec347070d0cae389876486470cac3778322a87708849d65439828203c4a1bc4e1024550d62098450a7f7038c9fd542581e25092a19c5a70a3550c6242851a80cb01940308067038e1fe43e787b9285f044c00680a4a7730194030800f00264ee2a16c7f90f7150ae3fa94298f6a02929dcc0a527720452a13c0f30229509647194238faa1f2408a5421801a029aa0fc1cb283b078ca0dc7fd0fe150663fc87cea82f06ac0f15411811650423dfd2350f7d4f0608993c1024550561708030a827022c05e541181761efc91a80a6a35f44a48bb91aea81f1bdc3758328a81b1d14a0588d3107624648d7540b8da21b64a04d1c7280f44ec1ae5405883a163c2a45403842e07528ead1d50ea1500610c81d2a7ff04dc9f180f90f821f5c09151278086449a9fec3ef01be47da9fdc093016d4fe620993f78ac64cc29fac8b90e714fce2b69344a7e31c34387870118394fbe25584a71a854fb631291c6a7d71cec9f4c85311e94f9e93e85cea7cb03e409053e3812202ea9f0c687045246a29efc3ef1f054f767bb8f0b0bc23e2a9edc4c702294f6625584a71a894f5e33487090ea54f562b185b0a7a74b0c27e53d18df213f2141c229050544861fa9120a79f22e448b53cd8356071a9e5c25f03a54f2674082f51df14f1e38391fea78b19843348b2c89db0f0c27653c38d2607cc2f953c18f921f529dfc6870ee94ef637f8754a777198c9c553b98f6e1f329dbc40d087d48fe0fa832c8153036c240923f01514ed616e86faa76719d43af49078d0e241a9d8c2dd06d14ebe349872b07b617b29d6c4070c454eae0e2870f0ba14ea631b8364a65312a438c9328a74f0dcc47353a5867a0e2a9d1c32f064d4e863948748a73f1c6c475539d8e261d7a9cdc2df03ed4e66117826aa72f08bc1495395845e19529c9c0d701554e463949360a71f071417b538d8cc2) (ReplayFast.packedGroup 6 0xb6401855dd8d1a104c3378654abb7199c20685510871538ea7183b0abb3159c195518da5ea4634aebc16d02d6478a9a5c553269557568e986a8852b0b54187428d852a192c14655d38b7e19f48f955d18ec21d8c389863eab9f247490a444da9ca1132ae6c90b25061752ae5c2dd25d951ee32c947aab930cf48cb55c78cb651d2ae2c6ff0d8d570e34485eca367162c8d9477b8b221deaa11c0f128455706915889b0a2156fe91a9596ab7b111405b55bb8116033c05355b987265652adbc1ab03bd56d60d087bd8f7a1f8a92dd25b014d56ce1fc8086ab6300d406f9585826e5612ad7c04d245956b63dd95ab910611f2accc425014d09be046959884cb0994321826e8753022c03092350f92029c1d48114ab53048cad3d45307915696396861eab471f6443383c4a9c7538c28755a187f60f72acfc1532b3b101c28f559b872e0fd41dd559981b610c40535597811a029aac5c13d2b1556561f183c4a4eb04dc93a8122aa7308840435423826a508ca9c5593819e5042ac8c08b019e02eaac7c7c92b1b1f940d4558b81e24672a21c39309ca0f12183c04d2885005e00b801d010d0bfe18382ff0df556261f1847ca85f48d4a175463827e0bc48c49463022d561e21a80a6ab0b0124916558387320eeaac0c8e91186179a984c04d07264c22abfc2210c3d0c0608e830106121beaabec6930bdd55ee22283c0813304f4a134097812e026432a451b88060534279851aaaf310041de557784f602f21b4c20f06d11eae01b87aaa4cf0e4c2f083c688bf115c22f8654a4cb100c2d684a2a4c349949305241a482373a930d26724c149969329260aaeb163c2a0446988c611a432a557381e60bcc0895459898e5162ab8c7a72adf20c419a556d900a078aab5c13701f249d40905273822a49cc2875569883a151aab3c1fb0356072aa12c1352849559606e922ca33b06848ce8114a2f703b48bd556380760fac9155561812202f2aafc4e11d45557604d91e2aa9f0ebc7b853ff81a24ffa421c64f1085503e0288053281d5526aa78eeb1e5a0bd4736553781a2395a421c26d280609aa3dcc6a11da910de73281411db1008633a86e30ebe1d9437586f50c9e17142e382430ace15941df80210f723b4421b817b02fe3a94136826b1c3e46f4a01808d108a3b8418280a51daa3b1c06786bb289e391420183f708ba3b647698edf09f21cd426d9444886f008476587b90cea1b8c3b285650abe159c3af8e65086e210c17382f505e23b047c48ec6886f171c1df8ed10a96193c2e2824302ae05f41358e1f053246f477088451daa1aeca278d17086e100ca808d552a5317f46a948458862036c05548438042399433a86e30eca159c2e383bf1da21d7c32785c51d4a060407980ad10863b8430c86b5237a3b541338ec507d2553410d80e11d86187c02581fd080e3b640a095369087060405680211cca3a9407986750dc61d942b385c7077e3b44765875f0dee090c3a7878b06fa345c421884518921f2c41083150226097caa6806300ba3b147618ecf04ea0a923dcc0210cea1b8c3b2864f04861d3c3dc88472a92556c136826b28060b9ca94555b82fa3a92aa4c0210e9e5522aa8c2f1027e044aaa4cecb0f72211c121837b06a23b3aaa2c1352a7303c4090552986fa3b2a902c4030a4510de68b85c52a5237bc6db8d111bea130c33e840d0a7210c421b92049a2f171468b9529075e347c68cc5f71a31345e30085f91a2e0ebc6ae40218cea1b8c3af9539004131262e28c47988e312c2fe8c48aa731bdc2e286eb0b920e1415782bd29594daeaa28f7107d23e0a947d549251e3be293bc2f5279946f635b8618804319d437187650ace171c1df85650c9e55643af85c504861d3c135826702fa02b40bf954d00421e2c30c4e85828a04f473d4021804246f4a97936b24ee3ce474082191d094dae0998145026e04f473d8e630a461464a70840309e654d293bd53924ee39b473a8e691cd63e241f6804b01ba0b9c3d4884306f949dea9c8e85010a01bc040821923c6148c7898f2f1dfe03bc93b8f349d0b17240ea82e72aa24dac07980f11d09554602891e301de4daaaa6c64f2ab21bd437b86e300a60c5c8f183110636042a8ded5391eaa3c5c7968eaf1ce23d0410580dd1f1204f407983ed05ce044c3e6922b00960124781831b1d250086a9c86f70b921b8c1978143062207540108317010a02040fc91e30a4603bc8de8f551e2e39c47a08f031e9a49de06e83ed009649daa91c7cd022946f60a1832f2a72556caae82f12a9a548c735804b07e603748de869d2a965542aaec37d108620b43e5833b02261cd473d555b828654e47938f711d023c3c7c580dd05e2044c02583eb26a95566020803d04d94dae9b5837caaa7193c37b85c90dc609ac13394f12aa5555e04680a4a8071724a01555582a2148aaa9c31103a95546a9c85c50c32051caa6804b2aa239e47408e6b07e2038435091bcaaa3171430c82f11eaa3d0439a84c92a51548e79a8f4d05e239eaa22c5c51b3651146c64c51aa463142aa7d54f1ce20bbc733554f85e20bcc777554d9e060bc4734554b8b565132aa4c20704023b9aaa3c03b00723bc2aa2c3f107da3da2a9fd53f0f49550e06b80df1c6555063d487a50f6a50be3e4942eaa7f1f2408b553d88920efaa9dd52b1b1a17f46c55539806e)))) (q (q (ReplayFast.packedGroup 6 0x49d2b7bc65f0ba222fc458881111be094431886a4adeb203412a5497875e525ca4256f38cbe071430094870ba21b5494b56f18e060ebca4296efa5a6134aa44d4890d455bb632c84a90e0610341d7969b290a055c45e8875111610fc26980a1021a0622a68c57902d2534241fc83f2dad5bae2838d9ca6e71c8c475427f9032233413f86a503b64dcab74d4e108dd5b9e0ed832f06495b462b180b52da65b42b72c5bf0e3659e2b71c5632ccd5b86254868104521d1432e96d723721b4436c96d8adbf141c26756dd8446234ab6dc10102395b663a288a5115623ac3b7863506c9130638184c0adaf1534b5556d582825702b69c11b2d7946e62a6840d23715b4633b864b2892536caac81cf22fd5b3e2c0935aad9b1904329826c889b11b422a83f508995b2e020803d04c95b2634c861a885310a4354537b8e3a4deab63c49507795b160598454a30f19bc8c356a38a9a5a8ab61c0e9016d46e68dc96aaad83141c6d256bf839a09b2b5ec5632d7702d40c556b9914a14e2b5bc5fd0d495ad670696b39bee17e470156b18c02381ab51c70d075e5a8cb55c4a92d555abe94191dd2561521e32c9486ad5b18042e856ab881a14e2b54c6590c025a9ca42569b8a9a5a6ab53d4890d495a9642988b4ad4752642ea56a18826486ab4fc63b2d3b1924225439987320efab4dc70d0cb2180425483af081a173ca4c8538ad331a0435252bf831603a495f55abab5601a2b4bc71d0a0e1ceab4ac15102395a4e02a83d900615a4610981f6a623147ca6f9310ad1f19242a4568d8bee382ab45d489275551a60fa9468a47f1cb491f56898bfa37cab43c4a90a715a16028804f03350e7e1cf84bcad07147c0a6815306455a060b3836aacff1c6c33e85fd0bca4c1439c567d8cbe0952b3dc45508a2010c8f556798e8612a447456778b06451ab3ac7190e4234ca90dc69b243557de11c836ea61b20d4255856d261a24522b0c5612bed59ce11083fb0c4559c6160966f8ce21b0a7dcd07b049e3ee299cc231267159b694188cd0ba20924352566b83ea1cb4a2083250bea0cbc39c5669818a11bab33c0b5030d599634782b10ce21afc13385f5037a47bab31c631238d47be33087070ba10b6e37c82db23de1522b30c5792cbf1564b2e81730a86151425d84230061597625c84210a81596e20b80b50cee114a29bc40d0aa214dc99f49fd8b8a27f48f144b78e5a04c41ed93350a064f0c25b9200acb30b5c97a5657893202d4a2d8455255e23028bfc49b22fd595632c860125062334a42842f0d45594eb2394ed053a0a7c48c96531032012c0238284aca753b448c9283290a245c45c96470c021c64b268737028e558c4179188aca31a342ba8472ac9f19c41198266ac9b1804b25d3f529d9592638087071ad5591e33f865929da59163009478ac87089495d524b8d2a51040fa85f524955906347822f056219c4147831704cd5836b1689030c6258329fcc48527f158fe2ac931ca5d710342a892eaac7b1a043438d68ac77198c32c8cda91f31d8c32088f8ac731d04343822906fe234c41d88a72c6f0d9436d8538a94b5294352562986e258a2b1ad3cf29d958ce1bb8225053644f4b18d2bb2c5f2044487562da63e471a92cc49f24b158aea3a924d274d522e1668371291558a6166822706ba20ec41c880d104e1c3c0e292bb05ee589e14c832f071154a63009528ab0316fcac051318e8244c2af4c13d2bd1538e1f594e2ac4b100cabd43a9827a0ea2a2cc14528b14c261f093088603053c18055538c7a554aaa6c63d2a99467609e919ca8630fdca185465827e51929fec14527f94b163a692c4873b01541ce55f3828e57caa08c0cf28214d2e384934aa4eb03e493a55c58e325712b11c137034153aea758c98a8d7050ca35540b8c5a502ab10c78d2331473625491cca5ff1c3497f48ff8d0223fa8cfc037233d0a5619e8294aae704fcab9561f81aa4f8ab0ec0d50175499e1f69266a86f04eca1b527783f649dab0dc13d0229528e2bf94a2a5f7160c97d49018a9e240297bc71b25ed1ebe2e087ae8367170c0d947ad8b861eb2b0cc3ff0a3d1fb62e087ec872b17041ca5617843657d228dc5a10a3555d620083baaa431074aba53cd83f64f321dcc4150771521632c9484908718f44215457829e515a9e1c72d27854f2e0679412a71b085c9e552bd8cb64e32478c5752579238e38f88f091c304d4471481d8e3e2382155c0d30556548440e54e587ea5392b0ac3ff29fd51463929450a2fb01048be56138d36032c14b51318b7e44c48fe55df85b6577a439d1eb10e605ac1b75273828249cab08c1db06494e661589398ac1f1dbc4878754ac1b45dc1ae560b882e15742a256099a8e195c32c86630cc2352c66a8d4f0f16159c3b1483f907e0d8ab03cd510ef31a2c3c287290ef15816312862b2811580e39685f2ac03101c29151c1843a4702affc21703a157f620286b9043e188aafdc3ef01c21e6aafcc4030a3d57de3398764abeb100430f54e789b657d4a73850eabeb136c1e255f38e6a0ce2af8c04902761ea20e4c1ab039157be2ca84faabdb1a6c23853db81e605049ed55eb8ce21b029dcc64b0ca611da0b0c161233501969dc8064a82310d4a0855e989964672af3c63b0c96099aaf2c2ad2bc720843f455bd81d656f2af0c4452b3545ee10f917aabbf) (ReplayFast.packedGroup 6 0x36c46b884a7231630bc1b982cd0eaa36a48bc518ba9de36c419e838707161e4415c918b06fe2f124d0c35f0e7e53bc381854f193236c46b88719094e26846178373059a5814bd28da992120dfc45c9373178a36a448949a1a9de153c6d8833d070e0e2c3c882b9178a0dfc4d0518b9b622f1438c8687238e24543ce933f1b4d2686173873f29de1c0c2a592610a9e36c45e287190d0e08a48e38919122a4a0c3ce97dd28de19dc05a8da70b7a19844699653081636ac22992af11b10d7e39794ef0e06165409895c9032e066c0ab97ed06be5fd438c97f713422fdc0629787095204c4397873f0e06242448188a12d0e18cc4299347059614148e2832d2bde0d141e8918aafef4d4448a97f301965fac5b757f599625fcc622535191461e749a89686afe70dcc1668755120622848bb97032d0d0d7e39f8703193236c4617871906e60b343aa8909120645dc1af836306fe18d41138bc509822cdcbf8c32f2fdf0abc1c357ed8a9e32646d88c2f0e320dcc1669605120645dcbf6863106c55816166837324c251d489e9604afdb49848949177238e0d8c1bf8227178a4db4a3757eb86fe5ed2b02d60528de0dfc9b68bc4847b572c11e81f6afd305bc28e53a3823e4e8aa96c4fd2a5a140abf3c2cd04520d8a992c71d0a0e129c3b488b909ce4c9448957e5a3460602bf1c703094e141c38e8f4b11d55f862fe97292fbf482c352565b8aba596abeec37527ad583e1b9960eafb70b349b49474afb32f64a34c22f055e51a2bebc65911a55f5610882c8afa74af43a857d18dc65f3e8be830eaf93154c968541585be5052a60d4c102d25f22b32c22f2cc95f36a4783c107fa1b02be5c6530842108caac8030af9319242c457b3af663602be3c41d0b1e1512be2c3fd08d9162625985890a915f0e3298546af83010401f8314af7f16349ad54c18e4e5302bdec68322615eee48692d0adbb22840ab96d6a563477494185bd0cc65b7495851e9a3d222daa06c74104521a1cb1c940d06a65272989c56d26255ee62b59146addf0c441878dd7021a06f4883c3af0cc65bbc9c55015a02a44642649106af4b1d04bd257b78ada4cdabcdd4eb2f355ed634391c6ae4748ecb918546af6759ac5dc57b18e5a4a1abd7c20f03ed5eb63009485098a1cdaa40d48112055eae5698bd32f53071433285d4af4f468c19357a390725e8abd2d40b0dba23ac3b797a3922e529ab72d1fd2dca2452a05c63528155e862fc92f7260a238abcfc54f0ea1583eb0788e6af3b437486484c9200d5e6e64c8caf265232c2b00c1292c015e663378043007a5e32b84c8372e11186e2c8861aaf2f1ca43bd579582d2582abc9c4170aba4d2491d9723897212ecb918654af2319bc2439434af1f0f0c88f8ddcaf1b121cbc5c413089d5e1608f9784a31b121c209933090e70b5c119918d11820734439578981420992bb7cc69194e5e1c1d7976eaf0f32bc99f8ca6af0b0cbc8cb57838b324d6a6d4d73f1b515e06b3996faaeff5b342294dd18bea17f4a208dd0aefb0a640de8264aef70b5408d834106211a4634885ecaef31c749cad3e912251a6633a80212729165e39386990b2e1dfabbbc703075e4b54b8057758bea4eba97fc4a925fd5dce634854d19315b7e25396deacc315642bc85430dda1be4ba691252cc20c92bb8c4a726f55dbe484888709995bd6b7a890aaedb105c9fb484f8e6e13142e74015909e0052a4fd1a7075e527abb5c19923464fec0c0539f8b7e4e7abb4c4cf207e433c06f972caecf221c384873f0b7a469c1d788eb0e621332962c72f25895d960b39374aec7154c2a78cfead8f1144b638452aec3193437d42db8df2501216cc2d905b55d7e39191e6aebb05a42ac9724ad43160cb50575b8d2617b2bacc7090e7e5d5e2539372aeab10742a2575388f216c23d8c7930f615d460de938aae9f1374475574d807a00fc0c156878a9e5a1aba5c2d706dd5d263728546ae8f05dc906574587e211f2b50c4852d415d0e09f84ceae3f0ebcb8f57178b6206142829716ae831cdc25f9484ae7f17d4a20573d80a601542f9480383be200c3ec56fd83625bf4afd56b78cfa5adab9dc1572e154486890846cae7306d40fb57378cfa17f438d85e4ae6b11ec06b86a92e6718bc21e5253a4a606823f5c1370fd55cc6046925b81ae496ab97c0f302254f5628293d4ae5b03cca6ec13d29b95cae01b803b09a55ca62fe871b0e712c0657c93af160121e62b888ad10f12e1e5bf93af170d5c9e2d284952cba0ef29b9c5bf26e55c9620e85750a895c8e11d823700615c8620e921aa5a74b4c2ea56a78e1a1974b5391a6ae3f134c9db971d821a02840c0571b875e1c342de840d0a9a197494191dd11a6469c34f8438abbf108c21095df00620734187566183e25982b8cc3a3245d5c5e08684ceae2b1994941880d2e2609541d180a108a95c4e33285ceae231c6c2f1545b816a516c90b5493a9264edab87d17d06195c3625986faa76f15349db570b8afe452ab84c15706c5244e3818912ae0f0b7c90457058e5a17c2b4bc7032d2d4de6253937885f31c0c17c56e58e065b9217cc82711720be4263873cae0718dc1b152398d3648e2b80c3af29095bfe2a696ecadfb1ff40ef56fb83ea0c92b7bc6012ded59cea209673223d576633995d8a22344442188fc492271c7448956f981be)) (q (ReplayFast.packedGroup 6 0x1c643a0870329da245c48a88b911d6228c9bd86330b82170c7668539034605640ad82da8ab71b641aa855aa1df4714672502b89a240ac6d5815f0e321c0c8778c2f059a369c9c594ed06fe2f149ca8b370cea08bc1578267070e06f41979486a72b0dc40e296f324165bda9c5c6010b7a1c643a087031232245c94188b92e8223aa8b8c0cb0d36486c3298292a1df13448158dab0cfe057caec833d19e6369c30091572d4d40ae0af902b09a143ae17a84d2a0571e2c6d3866d273a30bc815962914e22cda815c37f11522f12804c7190e8216f430094a09b0f1d042df868329391b761bf940c8ab70d5c8dc4333859a089c38c87410b7a19940e288550dba4a0c406882b0ede4eac95d825705ee0d74304860701b20ccc1bf92e889a3057c381902b229a32c48758de52012157c0b491330ab606146c38dd71a16043425385072e020ebc45e888b09a14026815870302be453465890eb1bca1d146d884a921de311416691711b0e375c38e8703201145c68158db10e06057c8a68cb121d637948b8854b0ace342c8c58dd6a6c316540cb518b8cba1034254969b2de2525c8c3c1572e3945c6815870302be453465890eb1bca375c8b896ff1a1545c60af81310e5e19cc3b291398dca1b9c8e285952a5943be254902b0e06057caec82d5067a1c4c685854d2ddd43ae336878b21d229c49ce838b0ace2d2c6eb8c45065e342c33281c506e20b3494b938aa1d319b43c58762a1b70a6c85fc6810c025a2c35250b986c645dc45a503185aa0cf4192502b82be1ca43c19360a01316f430093949d6b5b9cb944e95922a20dca454ddd8d1e1d2c337979294e30b041c642f9914a5b5a0afc15f14e253bc6f5914d195e0dfc5ec82f90fbf05a4273c58f228d0be60af8a7129de37ac8a68caf06fe2f643ef8c43059a1c643a087031b5e12a417c8d850a0e15b46ee89170ed24e7cbc784e69bbb15b441a923d0cfe37740658de303ea36a615c828c85f3057c0988daf095229c43ef8c4329de37ac38c87410e060b341bf8bd91a0636a448b891511d64e7c45186331bba14ec29981f528820d4419185f5065e0be26d4d23d24223772681c56b249129c60af8a71229a32ba538ca7102be1f7c62182cd29de37ac38c87410e0614646c284a70a0e5e947af837111d62d2448b91c723fa1a1cbec8ddc94e3057c3ef8c43059a53bc6f587190e821c0c26a9133026236bc25496e52f4a37741b88b4928d22f6434391c7122e22e4475937b1d9a3a540d18a6fa4860492535d139122d1f7e0af87df2eca32ba3efc15f067a0b54a778deb14de29ac8e28da9070e0e2c28c8d8517b21e44283837f29ae1adc85c904721d2462c877435f8aba450a16dc7990fd109062ae94c882bf0d7cbf491710a3229c438c835f0e7e1c0c80482412f0e0b6c253850702be58142ae8ad32f92242444388b9099e5a5c3ef8bf7268e0bc47a547df8e7e0dfc8188b6e82bf0d7c538871922e21464804824105b6129cbc3850702d2149439f870304e2582c2ae8d0307022fdc634884b2f921f7c484815f1d6a4d1a681c507094e1cfc3818d032f92242444388b9099e5a5c48985f5041a5104815903186e60b34bf1502b987a519407a97589a07129c39f8703180e0dcc1668755121222e49cf89132e7e340a16dd7870e06322c611837f06e605a45dc87551212240c45c91292f721c6491e82db2f652b4e634837f172d090680491710a3229c41af94ef0e060b9c86d84a70a0e090419e816907160e1c3c886af0d621aec16082b9206215748158ad306fe5dba815c75520564c6cbb4503182d2141c3a58f87030e025c8ae96c2848353bc16a835f0e96152c19e81692476061c1c5838701d21e4435786b105820ae404b80b72692461c3728241036e0c3a804d1710a3229c438c835f0e7e1c0c85f979b2c1a129c2838f5f21d615ac0b49031208e065c8d19009233e4d1c484891727db4fb43a8560d9916308cb338373059a199cb0697c8af370d7cbc3c54b2c09599e6458c2319ca0dcc166816926921294bd250bfa9de45c428c8a710e321cfc38182e7067a436c253850721e23d7c85f90b90f224e8c5698687238e245c44388b911d6244c106960b0a96133c07a9464ac170d7cb02c1692f8d2b4e5c1837515a657be1608386a7470ae41c350dba1b6322a875c7190e7e1c0c8758f5f270a1dc42ae8667122e4d1c6034da9871636a41c3537b8e061434199873aa64317e447152afa75e4c84a5d503f9a0659ac5cb4a7186be53bc53897e9196129c6a7791711b0e141c28c8a710e7e1c0c81f52a7841a51928b8c35f2267162c8994a71a9de0d7c2a585531a16105c8b88d8714e231140b4960b0a8e15ac37c86ed254e242489e966716954a9e253876911724dec9d1969694e353bc8b88d870a0e1464538517186be42c62a591429b530ae43c8435fa29a0d7a2f3c6830bcd26868b79171010d0d7ea77835f13425e6c65849a193420d7ca7787031b5212a48588719268a15ac2b690db18460dcc16697f32f4a055c1bf819901962ee286dc33d070e0e2c3c882c105722cac5dc90cf86ea089c33492a6a163146439f94ef0e06361c283903f94e231141b982cd0eaa5f8c4844a7194e229d419e838707161e4416086b729ae2d2c1ba903f2162436c867918b828608349b24da993420d7c39f94ef0e06) (q (ReplayFast.packedGroup 6 0x1e749a883530ea930f645c87030b7a30f28ddc4a9237530f661e88eaa247470c99f503f8e065eb2035c16f2e9a448c81f8187003a01acb2c80b6a07f05bcba681852246007c81f524d8fc6068a7efc2c1242e192c7ef522386ba49343ac4fdf8ce20b0435f9671080a3f7c1c851bb8a9e18b25e9c1a51dc518b65e986270c5a52043a84c3b8e060ebc61d516d8c0259b28acc82705ed441eb4985f2a1df1c0cb6f50eb8cb61d4281fc06d023940ae339933ca01301ec1644fdf86920d1c8d88087093a1b0a76bc5bd26d24cfa1d0c3d507413a56021803d08a510f6050843c9ba7170c76681a582b2056c0d24dd19d2a53b26d3c8632b2936062e085c31dae06963cc81a49aff242448188eb11424e020d2c7e90347068c02e81a49a0305a4a024ca7a68223da61fd50906c930f638186012e8130ee30094a929092f5638192e697a71cfc47488eb122a24249f64b6f8bfa178a569c719244914d629a8a61a2da20d252ec67f1069295638184a72ef1294689d94ec9433171430c8f9a93034a4c95d497d8e5a5d6a440d1a3032d1b768d183228ab70dfca7644d1838a4eac45d82fc8667539422542f9859a089c0e283632a2e0bf216dc2b924450b46166871902bf0dfc3438229281103060af80c105a20b6c17c83330a96159c8c5855a8667453417c82db0a4a030416883332ee65bb4634433385f20b6c292815f09a21c6406082d10cfe57643398bf70eca1b7c37286e705d21db42b586dd29d50ba630086590e321c0c17442f981820be216dc15f09a2030416882db229a32642af860119320ccc63497012506450c47e891319150cce30086590cfe1c6438195d90ce62fdc3b286e5048215ac3b682e99232245c9c5928311721744174873885b7369cbf48ca685a3057c26880c105a21c6417c833305b6159c2de87410e06156c1d78663262622049d8915911260b74976822302ae5b5c8dc88a70d0e4a0cbd548819956322c8ed878b11521cbc37286e717061a1c8f4856b0dbb4714098952c8ab7453463442db8ace16f43a082db0dce1c4c5fb8c072762456497686630446055c5b7868723710cce0af80c121d2453465542f9a29a329a16dd1db195630fc8ac82dd067a05ec18842d18182057c16897e90abe43a465542d18182453464c40c189a21c643a08703292e40ac25483330cfe0b6c2de86590c0228641bf80c1059a23acb3c900905f2237c47b86a50d461cdc39c80e10a160824152888108f90306268949720560ccc16d8a190c0219642de867f09521c643a08703018223acb3c82f911be23dc35286a30e6e1ce407081470a161b748c440c189a2525c815833305b6286430086590cfe1d040af87030596156c52880c10ace301a060c37f0c0219642de867f0d3a1d04165835505a60b441a68a51180e2dbc33987650dbe5e0461e8619018247cc46d88f52fc103065b7897d1302104420787970f82032c0608fde94a31c64aec8713067a4c0441a90ee9433180438c870329da5934b2394731232245c9c5820901c24a0c45c82cd290a5c0439b83eb028e235619a86dd905e21a423e42db89a20ccc33f949720561c640af86dd18760b3446a854b0ace0b6c1bf8bd31a02197420691e914324c342b58d7f2422493c6c042f9881a12a4a4e88eb05f1286620684a90e321d043818d87273e0be61ac82f885b723542a584d10e821c643819497205612a419986dd18760b34a76891711d618cc48a88a30a6615ac29c81570cfe4c34443972b032e0b6c0988a1891ab1c0c0af84d10e32525c81583330dba30ec33f84a914aa294446a8d010a9a10348f4930d0ad635fc098819b05b6032c1bf8bd291ab0b3433f869d0e3219cc3b286df0dce23541bf8bd31ba24db45a1822706e2197cbc0861921c23d4c3a0949d11d614a48dd48d5859a1c643a094ed2f4a245c48a837111d620dc5a18635016a0d940ab81868dbb1344199867f292e40ac0af82d52bb20cf4680854d081a4c348e28d7e8667525c81584a902be134438c87410e064e542a58567220e23542de86dd14c229746828c3f066610341668b4510a6215433a92b1116a1a1ca068bd48dbb1c0c0af84d10e32525c81593950ace441c46a85bd0a9612a48ed878b0dce1b74166967911ee24546e98741095216f447588a506962b4c20686632d5622dc1ac876b29392b4e4548ad29ba716f438c87030e820b344298885116a23ac41c91fd294e471c343903f075e43ac9dd46dd82be525c3c5870309a21c6481593950ace441c46a85bd0a9612a4603840d0cc622a436e8b6e91ab374c61d8d010f1623541bf88a917a523562068741071a29c415c8b4317a6089c1b8866b29161a1c79e88d4a20f057c9ca85670a96525c81584a90e060b54389833d23b60c441878d05021a06f48838dd2a72b525c81584a902be134438c87410e0643a46e98a6114ba16f4a508c3f059a59e44298915116a0ccc5a28675281a2f541bf9394a81b4db4157822f1a0a099c331975086670dc419953958e8216f416688eb1072522c8e3940d168a1a1c9ca8d04a94343a46e984a905aa5764389833d2942341418888bd075e1534086888b09a552868748dd305aa5764389832b067a341432b9751061d525e8ad815ea81b16f43a088eb10a6245c45a91c723fa469c3438dd90bea51045ea5395a6da2f5216dc2cd0952) (ReplayFast.packedGroup 6 0x1ce439b832f0a0a13141c382992d5233d490c8d72b05319fc32d88fd119a607e352980185325b1619e8386949f153c37386e30dc25d8c52786810cfa2f446e1944725da4e0c5a08ca5300235f2527d7630a9e36ec32d854b0dfa293c47e88f7119a1e7435286a30ea60a6423c966d28b62d02527cdbb0a961bf436f89131afa293c39c8737065e13141c382992d51293e5278a4d0d3a1c6c6e19031067a57240f981ef03ea0e1c094812f053245fc8f596a927ee0e8cb6282c8ae4f35546b285f91ab9549ea949526ae4b359c6b586011ab159a6b089736aa731e1c6ff53178bfa17dc6fd52dd838a32fa457c247087d184e457861285d30ba4569503f8e3240fa65fc8b729324eea65ec63b2fc532a61d1965a993b1554bb697272cb5323e1fc83dc98ff0b0490b4c6da5d208241058738934b1014a9c48f198fe07a64d28ca903d2588463641e983d232fa2abc67f261907a60f48c8f094e141c381855711e232742a684cd075e32ca478c1e9191e141c38e8ca9134a23c43c48cbd187632ca8b9c41d02e923c665492dd13491a2e3c692dc8aaf07a465489a50d1632742bc855711e21be437698270f1a0982345c885114207a46478ca9116e15b43454cc3838a4eec66188b50ad6607a661c5b50b6611e428293169983157c3b149a78e4248924d2ccc119522694345c697198516163458584934b07a4647872118fe2694bdb8c9c934b31fca688c6d0aa615640f48c8f0af231fc25389a5134e5c94a90965d02e61be43769173304e59a424585b50b621e3c2828cbd197e5ddc659566987ba021c2489668b04f049c1a28326b04b15e493158238ada4b2ac0fc8a1116d206e2fa93aa85c34854480891483d304c42ca89a5134e07a440d920907aa0b8416f982283d304c43978595134a269cc0f821303d2471437c82e10a060f54c11c031304303240b2819cb03f6074098859503ee0b7cc0f84fb0e5e04c416f832702a616544d289a70336031404385151951607e3978131064e269c4d2859507a2066c0628345010d481e1c692070b6960760658595303704c40cd4ca78e06196c2a78ca71225606648993cf106912ce25988f0a8971f5c400944ab02f0684921d2432a8960561ff8043009e03948e05327a5ee17e49935813a34e0ebca4958118826121c22554e787ca539ac07c7990fc205728acd37706ee07148ac8908ae675ccc35157bb8f3e5eeaa59d1ef24fa4cfa8a7c6650826121cbc8868d296602848a7580daf92373ac05c40d11a560263c788a8afa31bdcbe85651891e5942af9c20d2be55f262ac9140a7771c349dd45e78e3e179abc6c7092f911d1e337978c8d331d1c34c51a78e1a469ab90c58f2e4159263869648a75719949d545778f0215dabfbc66d2fed519e025946688eb0cbc23a53478e0a4d1ac03c5f50bf217b470556df855e5b7a94bc6652756071494b56ef87221b0c1a396eead3b153c2a98cf8a5bb15940b4857925b944ae33a87629aff12a42a78d7f0eb2189c31488eb114a44aa348c7250d21105624c845108aa512420a9579298d4e76339939c91f31264b4e45778aee23e234bc6970b0960161b88b64b0075a845f75801afba4bf4489573581ba5cd2bffc5652e814c5698a843eaffb1594874432b8ce60caabfdc04d009213aabfcc4a9094e35f2bfbc78b27395fd62b984b3083a450ca5d85a726694d4e03f935282eb032c0ba57e38f1a5f8abf9c67d0d455fb605a8264a4271e1c90957e38aca1d8abf0d4970d895f664568570a43315ec90c53e98b7a4fa4a5c53c181e24f02bd9c22906b910f60ab843cac1b1cacb0653a9906e228c9d457ad81960652bd5c595228d5e6e33f86a2af27197458954b38d82112c2fa94b2af1f10742a452398e9648e2bc0c29b17c154263c79508a7534ea429d577982d20612bb9c1b52a0952863c7832f068e0d24a50576f8b7a198cba8576983b60a329c2c66727095bce66b8d55163a53262b184990f1e02d4a249670a70b15449c292d10c5a14b4481912922ee5322a51c78f29455a762da85b90afe5a74b79851eaea74e5c5d457518e8a1a1c11488d2ae831c4c3b0571da2b220e2b8bc59529751fee44f87fa8a631b5c29896ff8e8a089c32f88d2a9731c04a5c56f78b0616d2b79c15307155a763378499080e0ffcb4e94c6a5cb4b943ba552d8ab2450ca9656f18e02198c2e856ef869249622d7c57b0b5d5bb633a939c8523115c14856df845e099a47cc55711f14e5e06582af0d364e5ab55c2b9295d5a6e1e1881cad271dbc48e883d0f3e12ac2b687752d1718bc29d550989325422b33c66d0f124942b31d6d90a7158361ed8502ac1719b43c59284a5bb150c2a286e525b954b62ac952cab2b01d408d92beaa5b15e40b482610b6605440c2551784c2054c2d955098cde0b6a130c5b32bf216d212cc25904c21952a64d66306c95286a508738a9531a9435195fb0e6d529e0809694a9470b043389250a94317d492c86c4a92f15fca5185b70a2a46c2a40c563093216d2a06d3f919e950260b49724a70715ec9c153ed82ae59da905c65b0ea2242445c8739241647529cac165018e06629c5c163025a065a21ed717030e11e421e53818e6e1a8c2829752883302bc20c8450a6d30f0c2755341ae0218044898cf0a67b1a4c23653018cfa5f82973c5fd10394a4e2ac9142a49f))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c3b691c706fe46ac37386e52d02480a8d5c56b0e321b9c2b69681093632322f9c495121222e43b491ab0d6e1c6411e86e70dbe0cf4ae491c5023e2eec2538507122613ac2fa83c32eb5126e37e86e5255d125637297c92375008ebb6965b2da6125424d804329ca0ef401196d1010e17cc10a85eca377412435b87191f9208f437e921f2376326cbee8b38a43f3f2435b978d0e3208f4372940d266e15b42b593f919ce04c4b0648738cee21ca8ddd78d0a9e4cdc2b6875126fa5f4c2b593c5299a2c3a8d5cda7047936d60ab8be29b4f0cf45474cb5a75e1ad499a4cb3a75e5c5cb00960c8d6f1adc11e94510b321ada635c78f2ce12f8eb6b8bdda3565e32547c6e70dbe5bea448c6e70dbe4c441a092328d6f08f43499765112204c435b48918dbe572235bcd910256049c08f871d0a0e129c65d8a8f151a08f47e487130dbe0cf481893a5070e07d40f98be30d6e17b41e194e509d622443ce978d2fba34545aa8677016a47ac16082bf089e12543c846b79f921c4c37e86e50bea1adc3c88df92f921a04059920a90e75b44439423d847a103e3728d008613013402585e6847b08f4a7783091f921bf42078c9b1b6636ec38d868506fe471c48c8917119a22e45ee8db50cb64c025eec40f1f920c246d986850e3608f464d94ef1b760dfc8e389150f3a5e3467a97dd167202d433b82710dbe0b045ee9030881f1bf47e4830929de4e9411e8c6b081e32cc3c780c0881f1a1438d85bf0a9e12a439f865b0bfa415c855875123aa329c02581dd0a1a242c4848273236e233446988871172178c351840f2e56369ca544cb39bf232cc65a423d8dbe0cf4818823d04220e1a824c6e72d010f561ea850299670dfc8244c6b8a9e12a46f98cb30e321a1c1bf862d18d6471a824c71b237647f4635d04912292f7699c8265039e07da460d2fd2f190c2606088c106122f8c36f96ce86130304184878727410c2646080c11f921bf436f8df32062076c5cc8df920ae0c249d24b998f1e4e92460cb9901822f744608c6b0dca4dc490148c198d63f24372921f122a1e74bc697dd2f9233d459c822f11820c2cb5e521f8e321b948fe87711b6615ac9674c6b8e323f2437e9337237615b46359049122a47f485e50498a9e493a635cfc90a9e1bf4373904923fa47fc48a866726a2055cafb96a118d541269b888f097bb2e6438c8fc901822f7431d8db3266e15b485e4bdd81823f245ee90492749480ebe48c9a97bb03045cc85832d421bf47e48b9901822f7490186e5243e33d4bc6921b02ea242c24783c3236e4b9c6da52038d36194c20e80cb2c260a4c0ed82b920ae36d25eed3710e323f2499b856d17ba6074646518faf1a240cb6e967697bb1c647e493370ada12a42df873f0dfa1b9c5ee890912064e7c45083572dae5a8481f8ce697bb12a439f87510eaa18a41a6835110ae1e7cb434b998dca3f240608bdd231e2e645e3856d17762f7e373903e97333f245cc850725262eea5ccc6e5231e15ac9318b992f1a242445c890b236e154c37e87190dce1b7c855873b17be0cbc247841d0d1a11b41e196110bcd463e38c9337247a2f1c48a879d2f1a60945cc50c3867a4e8a471c71b260e238a85ed81d1b1142ee2798518a1571c6c32d85fd2985415e32d9737297e1d427fdc6df26b53f263898dfb1ab23f240604ff98dfa1b7c3b488b909d25e1439d4fc98e261b7c7e48dff2a7248827e4c7130dca3fe436f87130dce35646fd93a52b92047c19e878f1bee19fc37291c51b1e3fec7e450498a52153c31d878f1b693fee2b68ff9af9236e2294c6e7061214a47fc8ffb207f0cf48e24ffb8cfe1c6438986e50dbe0cf4ae48387023e5f2414c8a451b1e36e42b68fc99f9220d27fcc7870e260c2429486df2a721964300833d2b920e1c14c863b1b9e153469481311b4a1c74c14868130053f269019770948f246448b9283117240fa522c6590c0260a2294c3090e2618ec6e5854d1a4a160c3c387131bf61964709867f05ce1bf43739681199629149fc96a116c22fac14d837f148e15b42948da122624e0c7034a478cb219fc8559215218641241c28919034642ecb3687e7041a050c9c34a458452089c5f5936d16c128eea7284708c771b94be443098a961b9405993570aea02ca171c71927ea2b4a059c65b0a9e154c34e854b0dbe29142fa82e30bfa180467a8a39147636cc05983090616046408d83871ae607ac14c8b39014205e49ba8c9b044e5f741ba96f481671b7c0c596bd01660cf41c3830d2e1e085c31d42e3948a17d42a785530a9636dc67d85f7300236fc19e869d0dbe0e1c171830d03165af48be821701d218ee2f7869505910b8e5218a470dbe0c2c08c811b1ae62cf40f580a102f23fec9ba890b1942203411383752cf907ae17194e508aa07ac8bf863b042217ba171c5ed05c645fca2441eb88a6115432491eb22fe07ac2f74d73ada219dc15f80b52d9a463c2f64a458cb6153c2a987870d3a152c37e8d73148a36dc6e68a4719f6290c33f98010d4a237c46e88b10f3a173c8f78753074613141d684cb037a3fe41c2830d02363fec22a85ad2bfa45fc85e8fc920ae07e406b824f028624427fdc0b502f22cf49ba97dd19413fe61c383091ff650ec7fc58298d4a5aa446f84c5117252e26b9c787149e19fc38c854f0aa6152c37e98291226) (ReplayFast.packedGroup 6 0x7ac158933f2f1a152c48c928301661b9437186e10dbe08f44e689cb00d631c4bee8b110582125455e423d83d60ac433080b30dfa1b9c37286df0cde4d241208abb082a063c0bc833d04792c8e6a080b30f1e280450182b10dca1b8c37086df2c7e320c1ba8b230582125459e51bb8a960ac40598c3f0f1e23e28c3d60d07b64cd49e1812f2401118e3298463052d43d614c82929c031de40594c7d8a9e353261fc54f0aa2337255ec67115792cf63388a0314022af616096ee9577158cb2b42b18e2602cc15887791c25184e0c7818085631c4c3098beb05620dfcbb28cca956f187c3624aab89520ebc2a684d2955319c4af386c290e7160c23742b18e26184c5f582b101661b9c37286df067a40fc1928da103b62aa42b6887295531c844838299295e379a309c6130e265a846f346138c261c4c3728d011b9615b4c0e8da08c271c4c69281eb1ad60ac455d8ab701661a7437e86e50c2621ce6808dca8f43123cb904613881a15342548663075e1d042de8cbf116e4bfc45388a5250647744698887234e10fc21c868309a6081c1f880db0282184a158c71305622d84113822519964dc45f542b181661c4c4398beb056219c46b587a11b9618ac11181eb04ce09ac0de80a11146485c69248a3875e524c9dd48738e261e846e58d6b15722af41148ccb114615346f388731a49228e3898229199659640ab80b30ce235ac3d08dcb095218dc31882230e8207ac37186e10a72229c95895dd1a491e8638987a119961b9c11193228f431c4c059822304522fac1138b610dc619c491c42478fee20ba059c7a101661c4c1238d410ece1b94be485f281672aa412381eb114619843d086fd155602ccbb28b3d194102ce554824715561e846e2867f03d6228c33080b30ad61bf4372933f23fe240c6df9129238e1c846bc91ab19652cf62a98dad19f65a849fc8bcd167a0dd49f04aab9552228c1238dc503d619843d086fd1b5a4124650837f179a5a84561939719f636fc59e85f706ea31f2554c0b30ad61b9420e81690a91228e12387131b9618ec6f340b381661c4c45187a081671c4c123863b1b961e84554867f03d62f7c6bc87210eda24543ce933f067a02cc1c54aa99bc22aa448191290f4248f470082471b8a5fd46cd8721187e1db2554c2471b8a2aac55487131c1a5e3468f963f198a5f741858b5c848f1e84123871311471d9c2f948178e425eda123c7a10e26091c70690491996205c30c8e070e3e07ac2fb87131ad61b9c36f8583207e40c46d081db0ada479c87a88c306fe228c5f588b72d42349240bc2470e2641246658d6b15722af461f87a10dbe369c8d58beb1b420dfc390856d25ca349420984850b06572440b9030848f30fc12387a10dce40fc8c387210ada4cdc8a68c82a3571a4c37286df0af652ec1ed8515261d461ebb28c92987f1e84341867f0d0e38046d38be6848f461c2a784a903d619843d085bd05ce1bf4373933f1216240c450912922ee20d461f91ab23762f8c12381572cee2f9a8ddd03f19d930fe1bf9751238e485436a852f187d46ae373833d2d4247145df518783d619843d086fd230e33748d593f9164546ae113837523520dfcb508bb0a30f1b9c2a8840d261a40fc6994fc98b7a0dd4b7f890b25411fee910877b1b59091e484888712164774941854f0952198439f83af2e364eec8d393b709a613340d686050c06091c0a081c70ff6144263ec553234e49f43ac4bab8bee5fca561d673151d23962b190e2902f04ac35b47a18e261b7c3d097831c251e8636f97830f412056254971e8f43103c0f586610dfa37346b684a90a9e4cfc485890923ba221c3d08d27075e2f8c9db918709a51e862078dcd1c1e35b42a781eb267e242c8db8ac3157e1c4c37386df08260cf41938325238a04ac0ed8da30be612142c186b72ebe382235bc69303e611cc23680c926b117ce3c893a4892b0e4417f95e6847b5c3c19441eb83d608f46fe86df2d9e375211ec1eb0dca08f46808db6847b07ac19e8d571f921b9c24a87210479125699b856d047b47146c641eb847a07acbb28c7c83d717cc11e849517563f2437e86e503d653bc6ad871906fe4f841ba8353163a1adc69d97c91a8d1ade0ab93851a8e5b8c66b461b8c361644b4741eb847a1adc69d81eb19ae3f2424a8bab0be61cfc37e86e50dbe20543d092d10a9645046a3481586fe356c30d859102d25a3a3d0c90322ee44a411483650db21b543d0862f238e5efc6ad47a19206242c11491f32ea21a046ad87791aa91ade11e81eb19ae3f2424a8bab0be608a437e8551081a1d4448186b7114245dcb1b41eb847a3f2424a8bab0be61bf48d58375163a1adc05a833d0be608f424a8bab13ea27c47e486fd0dce1b7c1938325304e0e1c09581db05320b046aa8681237e205c40a87a1118a1e7447297370ea21a946a9854b0bea07ac6a346b7847a125435b8baaa35708a43a9890322ee0d8435bc37f29de356a185c55d016a4d3cb2d83fd03160c2c08d82bf04c917ce11e8fc90cb6199c33496f31a8d179648488b9121646dc38d86fd0dce1b7c2f296e70e71125636f8fc9047a1bf437186e11b4e40c46a981db092a199c3348cd7288e2c7224ad37118fa0cf424a8753121646dc6a397372d56355224ac3752fde2c7211ec0c10d6e1c6411e84951212240c45c91290be6)) (q (ReplayFast.packedGroup 6 0x48846a496ab1aba18048d69720861303ec2b581eb0dca4cfc2a5935681f72af419980fb00d60c240f586610a6e1bf4373968111f23204569867f0c02479c48c95c52cda2bda55ecabd0a6e0ccc47c80fb00d60c240f586610e320cf41c38299162241345d796450ed92c4629b96a106652af6035833301f60c240f586610a6e0b9c37e868725560dfc11483752ca623e49fc8b2095430dfcb2343338ece1c4c199869d0be50cce18481eb06664a8499f83090a9603ec29b87130dca5484550976518f52a862a5837528de46346a5433381f601ac29b8719120644a43b6923d0d0e2a842a58ba9157a19bc20980cb090e0cccaf64abd95863762550c06b0e320c24481912901f61bf43728aa109aa34049894aa180d61c643b68687247a03ec523c6e7207e4c8a504c25701b20942502cba71b4e34f2427c609040a47ba07dc06b018214dc0358719061203ec3b6868715a64cdc37298252d42160c4578bca81f70c24035871903d619843a085bd05ce1bf448c8917122a4a0c3b488b90f3a4cfc427860914122814253977117f623ac07d81212ade1f6a502ca09065e14dc03581eb061224543ce80c1267e291c38c93370dca60945024a098dca14dc03581eb061224543ce80c1304a4cfc523891711721c6499b9697067a2816373838b0f1e40fc6bb46e18dfa1b9cb3543098e260c245028a090a6e109403581eb0dfa1b84b928d6715a6196433f8fdf05c624640a39283119a52142e886a30d4a0fac10280e12b551b8629b833d2bde2c42184c53700d61c6438986e30dc21b7c1848aa10cde103c20984872bba2f7c6bd8abd1ff22f3c48b8b3c954301ac06083090a6e01ac0f587130dca60946e38fdf090a160c9ea43098a6e01ac38c81eb0e261b9c36f938501824c941848a4726b6244cb5088f526a22fa2184c6fd0e2607ac0358537084a030425487190dbe4cac45a888511b623d4b95932512261cdc285850d270e2b4c32c867f0d461a9448c85d1040603848db847d10fa1ea41848aa1270628ca9c3c7130dce4d6a992c6012d661a4c9c196a11b3a2fa49928687122e20d29c2c53700d623e4060532b91424caa9add03f1b394d6628288ed018115e60b48578a6a31a1ca3b5335af9231ea2bcc54b0a8615e406045378a6e2e6499a490786fe241a99ac6e7207e4bf499a87131a9d4cd697e806b0e321c4c37e840f24c24c4a991cd2f1b4e2e92989cd3929a634b297ec0c100d514de035853701824bf429b8d4aa5fb1c4c29b806b03d61bf43728ad30cb218047ef82e3123224540a392830f3a17441028d010182498499f93128a6f18ec97e8536a62719fc32c8601119a1a8c35280e1250652141f5803b19be28246a185e9081a595498652fd80d607ac300867f0cb22b4c48c88cd0d4a0a6437e82e3065e0e1a29bc06b0e3207ac97e931319b634fc8e585370eda055cb3b904ca62701ac0f586610e321bf436f92b1266e5a746de8cf9267e0ebc485890912064a0c89485cf0eda17d433d9325275e35da97ec06b0e3207ac38986e50dbe371c6b38d2125fe4c4c8f485051b3a1a0c2bf938909f149fe0a280df24fd4b9e34482c52b2a496498885b8a59f2f049c18be4948f291c56952b18cc21c642fc923d1232245c48a928311721e74427933ea55f1a243c794c6a4c72e046339509193d493e5de9371192148a6910891682df15640b797c32e95488645c88c500d607ac37386df26425b9c97b521f828606a49148334a407102cbb749078452241a7fcc06b0a0e129c7fc51e78cc22b4c33f86011232245494188cd0f3a52148f786a30d4a4cfc1d1842f037a11e414c854b18c650fc33b844aa37f1e3ca508390a3772c8c69f504d8cfe1a1c5d74fdf8e322b4c9e794b89c034ebc4784b3d8d0e1db2554c595196512568e19214856305f422540b3867a0c32035ce0103d60ac433080b30dfa1b9c0358d6d1bd21e3c24a8d270aa62cf45b1952d2d023734666840d15520dd4b43875902ae242c48491dd110e205259ece0100d637a40598b238f1e2322554c3af0aa61984453879f2506477448693bb276e093c3ac449580d638045548de880d71254059806b16231b7c337848708260cf43469031162253943a3844b02fe5c3a588c6df2b9211c40c9846c957b1a3415c86c12062489c1458470957709046d64aa9816623e62c188af88261a3424c866f08da158ca72922e80d7125403594c9016501ae24a80b318fe29945348d4d092a01ac15880b30ca608cc1178cad17ae0dfc3438fdf061636b48fe9215102e376c2b58cb51b0512564578713081e36b42b488af01661254160867103d60ac46a68d070aa61a34be6840d075e19842de82e70dfa1b9cb408cad272e2f5c82696392ea2467c4448aaa892b0ac44578d4d1a0e5e344578b471a9a07ac68383af0562154c330873f01661a742de86e512164a0c8ee93bb234e08f40e08495081a34046d648c98dca1b8c37086df0ce20b04b65839105fe0d1c1a48aa92bce496424f86bf2e7a187a457cb99016512568ee88d3087210fc34183f101b6232220ac24f219108f631b88ae80d724543ce82b103d64cfc2a5806b1a9a29a45328c7d2f1a36b4683931d061632b4bee8b4680d70ac40f589150f3a4a8499f80b323762c8c3c782b1122a1e74bc681eb267e152c059806b11f233ea035c9150f3a) (q (ReplayFast.packedGroup 6 0x1b7c8f781bd061a00fcae49827304a40c492b812b070e2d040f991eb27ee57f46b94529858a565492c449b8dca07ac03580fb093633843898d290a6e1b9c36f903f0a5114de0f4933f0af233fa294ccf1094e1c74283890b12124a0c3b488b92682244cb4b8d230bea0cbc34485ed140a465a24dc6df2f050d66300868105364752199d1ad243503ee3728d0101f50c26bfa8cb2850b141c1ab41e98a9e4cfa0cec6e52356123c8c340fb97be01ac142830901f615ac0f586fd06661a6c06581e9246e0674283856d0182123c90d8873078614a41ab8cf703ea118a1abc3af2f1a4c6c9a5419d81f615ac19980cb03d248dc035828503d60c2436f8357091e486c4398055083e106c065869b08c6076c0f881f507ba01e4018812b033a465c0ab832f2f4235d45f18ce886af01ac060830883d301ac18480c1066601ac14281e9061207ac17386fd2d420d5c1ac92a11216242494188cd1172235403581eb19d62b0c5ea8d9286b30dd41ac8abd272e2cba1acd39716190d5eb50806b050a07a418480fb0e3207ac17386fd0a0e15b41ab835906ea126cb1a94b889374e5c59d435980d60a140f586610e321bf4950962d12121a0c33f88b90dc236f21abc7410e320d5c253834d2542242c4849283119a221c45c88d52d2e33e4b4e949e86af129c2838ed727d25a72199c06b050a07a418480fb0e321d040f582e70dfa0ccc283856d094e03041ab8359179619fca5c93e911ee23d43ce912925420d348e343598cc21c64343822906fe4f848e383752ca6245459d879d27f25e3467c435780d60c245cc80c0866701ac14281e9061203ec38c874103d60b9c37e833306fe2edc254854f01824cfc76b890b12120d5c94188cd11722f8c46a8b9311f22ef2199c66105ce0ccc5db868704524f841ba9653165235dc19e95ee866719842b584a90a9e1dac060933f0c5e19fc343890b12122ef44ab895b2506477444388af17260ebc8d395db087e1334303860901b614348fb428583d203ec389849b0ada2f7c1428d9706b22f041bf833286b303ec2b68713050a365c341806b061203043a081eb0b7a5a84199922119de2294331840d2dae0d643f7428581f615b438982851b4e2f02142c71301f615ac2b6806b0612030429b871903d60b9c37e822906fe471c48c82852ca63672142c81906fe08a438980fb0ad614dc3498a3103d6123c142923708e6480c67742858d261b9c36f80b9018a0a140ed92872c06185c8c18341024e0ca229bc6930cfe1a1c6ce8bc1091e07d488f8463243514a638c8a46893701ac18480fb0e261b9c0f4903f1af6030436f833d064a076c28395c90256292c524856b03d61bf424d8dc1151e1a4c0f98bcf112248041bf90f10d6e1e3c23c94731b8d126e2fc88e283d31c4c29b849b03d2328c9b88bce83d3126c29b830901f601ac389856d018207a4588852926e24b3c5d0452996460c242a68b110a6e126c0f484a901f615ac0f587130a524dc45f24b238a6e126c0f480fb0ada1c4c5914b118a6e126c0f480fb0ada1c4c5888b23a6e22f02588cb1103d601ac2fc86fd11c6076c95c4b1180d60c24372935883d301ac18480fb018215b4254856b03d61c4c37e86e50dbe2e3464a96a118e6153429481e90bf22f5496b88b50a0a223cb4d84f88a531bf437293af297617d428292d6893714dc18480fb00d607ac17386fd209214a42b6854f01824cfc48589092506233445c88d51622126c0f44b1180d607ac99f85f90d06179224dc0fb0ad601ac38c8b110f1e22a424d8b7e962303ec2b5806b0e32126c9274529a09214dc1848b810a52369c0f44529a09214dc03581eb0cc20c2407d856b0d062c4446f8909267e5e34060854b24c614a49034b11a09214dc5888b80962f213c19a48d58cc21c6433f8601157a521435286a3297247bc39c83ad0406038428688d496230c2403587191172488437081e8957b5c04505d27d2f19281608f93688ed71c642a79123238d14de3b590490d0e0c2403581eb0e261bf419e93a5070e1e3c14c85371946327c300852923a914de07d856d0a6d1dae82480fb0dce40fca7545378d0e0c24035871903d61c4c37e86e7207e3254648854f0c02482a184ca050a6e0c2407d856b00d607ac372914d14162ea43b58c7a941718ec502476b8e321a1c3b5837f238d2816035853703d6198418480fb05ce1bf43738a050d0e282c69c914d18f24aac114837f06ea594c8dd8b18941703ec373856d207e282a523c5f9260e2072505c6e701f60c24502868700d614dc0f5866105ce1bf4696914d18ee4aac114837f06ea594c58b8b231a6128165d3903f0ada2e923b5c6610b7a246448a879d267e152c2a1854102ee102cba893348a6f1c4c07d86e7081e350c2b6903f1a690c2607d856b0e261b9c36f8309140e282c6a7833d064a07c429b965f1a8514de2b6981d1a690c2636f80fb061214dc37386df067a0c940ed806b03d6198413880fb0ad61c6437e98090ed6281469f85f90d064884990905711be46dc2a588fd27011daec0486e7207e1b7c19e832503b601ac13880fb0dfa15b45238d3120ae5a842a88cd08a6f34e419e856d232e04c46964309861203ec2b586e70dbe0cf46d3832524ae07c419989f92cbe3522199d22923f90c26184890b119a242407d876b00d607ac330833d1b4e) (ReplayFast.packedGroup 6 0x7ae38582cd1a0e199ca3a81eb1bd20dfc2738bd683d724243a285912982186ca288d83094a4dcc6ed419d8e5a1a4cb9e81f501965c8491f828d024e45ea0b7c023008200fc18940fb85aa40fa02dc7cb0f2e016c08940f5875a181c2e740b38cee5dfa035d33f037a242c94191ee8047008c7fd8599004703ec07a8d5101ea03ec011816f27f23382011c0fb01ea2c9c0f580fb0e2603d46b780232092321c1ba92a112164a0c8f781bd016607ac07d871301ea35bc33080230dfa412464383752542242c94185cf07462034122806b1ad206740b78ce1229e05fc3a3406b81f603d40358245844e08946439371176901ae37e871303d601ac07d802301ea600434e819d02de33846b7824506ea321c9b88bb506b258f42a596a92e323542122c6612542242c941880d119a173cb3e86ad0746028423c978a833b600407d871301ea35bc0b78ce10cde35a40f5819d190e0dd4950890b119a089c33080230dfa1ab423c97150ac635420cec643230105be12280fb0e2603d46b7806b0dfa1b94186819d11ee1e74968912f0aa235143c7816f1192109e6438375164d0676186824501f61c4c07a8d6f004601ac37e86e5033a34dc38e87370a0a109c48188a12f923514940856b091e14a63c785b6884f01ac37e802301f603d40ce8d370e3a1cdc282830d048a10945098a0f0e2635bc968854b0f1e46fc2dc82c10a510676186824503d603ec38980f51ade1984011806b05ce1bf426a878f033a358c38d92f70e6e051c2828427267e242c94185cf0756143c44e8831162d109e2a585511a8a15cc2d9419d833a0c32122c0fb01ea354407d871301ea35bc6b481eb0cc2008c2bc854b267e242c8ee88cd048a11ec35680d92e6509160f580fb0e2603d46b7866100461bf40358d690af2152c99f890b2506173c1d58a11121222e4122867d1ac6067469b871d0e72213c50685e50f4e20c40f5806b01f61c4c07a8d6f0a964cfc4859283121222e401186fd0e3a1ce442785e505ce0cd2122c0fb01ea07ac03587131ade198446680230dfa4a0c2e783ab2de246dc39f8a11141a16f417386a50d460384101842711a609143f887f310c61e942f28d372b720674b888d628bcb1c7428487368af303ec38980f51ade01ac6b481eb0dca45046a28551267e240c45089091172242c466866100461bf42bc8d370af606746b1871b0cfa4e022bccd450aa210346b4871d27b24a0429c856b02ae59dc9c0963d1769067607d80f51426283c2bd819c8a6f19c49cc4245840609140d681c689371434ba1873c882b19849f381e881eb01ac0608b9901e90c2e50591a681fb2424bc640f583d603f407a802301f601ac5ef8d9f0616242c466841517862b0c6cc867d0bc910563308681303d103e8ab86a4861707ac03580fd157a03ec372853701fa01ac18580c081fb03d407d87130dce40fc6d240f5804603ec03581eb0e261b9448980f511ee1e7407e85371a5103f603580c103d61b94389806b01f603d4011891311ee1e7407e88f510fe23f48db86df06162b1c56595c9023e04ac818977103b615acb9b8e0b090a104c35b430b8dca609401180fb00d607ac527933e81fb384469181e9018260946e440f5804607ac8d388bd11160ebc07d806b0e261bf43728507094e4d2c96b8deb0a9a6032011c06b03d6180407d80fd01ea008c69185f91c0a35a42fa8285061503f620780230dfa07ac03580fb01ea105424d82e701fa2e646a840fd8aa2182430385f509525e341428909110e5cac07e93af1469105630485f90c0e0b9c68e8aa71546358c07ec3af09521534330978d17c6242c484928323ba221cbb395db276e2aac26680fd01b60504963440f83d601ac2fc80fb081e377c0f5806b0bf203ec207863b1b85103e20784150c76008c24d80f50bea03ec03581eb275e0a146be4415881e03ec31d8d44881f03ec97e840f1a89008e011830d81f601ac120c0c11aa1008e2fa8241255e090407d806b03d618042fa8d6901ea008c185d3af1b3d0c263c797e0848307ac03585f901f6180447c8e0481eb01ac07d87131ade030436f871300d607ac30080fb1c2217d42fc8e0b250e35bc3c782410d8a084414c86890d7a19046358b65298e34a40ed80f529ca2b1c56586fd0dca0ae41638bef0616152c2a692e71b9e15cc184430b844a180470885f91c161a242fa878f298e34a41d786630c12181c18588b5117a204c43a830d087210fc06d8ac5158e2b2456591f707a604cc043430b844a180470885f91c161a242fa878f298e34a41d7866327760c2c44491dd10320c3420a843e861b18bc20682811b9e02e4b28430b875e4ebc9bc8da4848307ac07d871300d618042478e1081eb17e43008e111c161a24c0340238482008c37396810e7e129c035871d01f607ac17386fd194a153c0f48ed71212221c45c90ef12265a5c07a860928c9090603586e5304a0302011c06b05ce1cfc253871d0a0e03ec0f586fd0616244cb4b94b90bea1824011830d04824cfa186c54f1b924abc06042419dae2424169888728ca43ba011c06b0616244c2fa850703d61c74a5c80fb0dca1b7c120856b00463fe44844023afba0304957802316bd0c2e0f580fb00d623f447b92830f3a07a499f97dd01820c342fa8601255e2ad45af8ab106163722186c54b067a07ac07d86e70dca)))) (q (q (ReplayFast.packedGroup 6 0xc368a68cad06ea0d5448a879d06190d568a68cad06ea089c33f865b0a8a0dfc1aa8bd68a8b471c36491a886ab0d5448592830a8a376c396944103ea17d48188c41275637522a2d1b7229a32b433f8a6914ca16fc91e856b2dfe102c90d817508b60f0c1fb916f0bce0adcbb44355a29a32b4ae393a518810a466f4865b229a32b41488c4106e61c2c955876a85233754383865b0e9e1a743c88291120644a4485928300460a541aa81bd1a9a4eec6834355804637a48a68cad052a4db40de8bd70ba20dfcbda85f50bee1c846ed93af1b050a460118a6914ca5dec6ea933f0a96353463e833d2f1a36b4a3f95df1a0e4cc4b2d83fd057e0e42094d14d195a04a46f3835506e631040118375168e0a446f0865b121a22f414a8d4d037a3754384978d03d217546838ca91b590d560948de7121a0b0a186d3d71a9904a60948c412bb2341c01188bd05aa0cf418786351a9904a634882910a8a15e46f08de90cfe0d5448d883d229a32b41868b4729160dc41bf836317ae055c09497b90ed90c3614885451bd2378448d914d195a3534388830d0b7e1b446ed91c906fe51a45eb430d9a9a1a4414885451bc237a433f8355123620f48a68cad0e8a0c34683936d20562f5c6ea86e506fe196436d83650c7215ac2978aba861b1a441488de10a8a37a433f8355229a32b43a2865d0c7210346d6855f22860c346c1872110ad1a4645e914d195a088c114822717ae2d1c157867526da099c6a68d070c6b06f49dd8dd48c2f51a46ed45798a8a37a41aa82911bc222f48a68cad0e8a15e411186350c6e089c5a396ed0cea44ac620875f1a9a4aa42a5855f0e221b946838dd51b5a5abc8d384a910aa17dc3908ddb1552360a2bcc2911bc215146f4867f117a453465687452552341c6a68dd50cba16f49dd8639081a36b42af912b2ba207145a345458522378445e914d195a1d143c192a91a0e35346ea865d234e16f42fb8ddb0e4a1d242bc8bd704521a0431c4355a29a32b416582cd18820d541a685451bd21a446f387832dda185a348d14d195a0d541a685451bd20d4c14886d5059a310401186cf1bc220f445e8a6914ca235c5a38d4d067a0a54a3f81bd039a37549dd91ef0bee175468385f51bb60e8c33b80b523d61a44a288459089d0d5614886d50d9e24341aa87531bcd185e3948023067a5f3c81843558c2e1e145a3914d195a0d5414886d5059a310401182cb101e0cf48a9478585221b548a68cad059a310401186cf1bc222f43c28de906fe0a545eb81bd1baa51a42e885f71bb51e168a68cad059a31043c196ec8dab378432c8dd48c2f15146f4890d0522378436786991bce1e0c48682911bc21b3c34c8de70a8a185c6f446998cb61d4a30bc2911bc2453465693a117ae1a041148729059a310436c87452dda2d1c32f86390af257646834579881a1fea2a2c6d50522378448d91c885874a846ea42919baa0b0c15c868f0f0a22f42a286410ca60b6c2bc8de72fee1f2c5a38267062e0a422bcc2c30f0a22f42bc9665168d15e62bc8dad05860ae43c2890d229a32b41ba869923be341a2a2c5791b5a0b0c48688bd229a32b430b8d070a8a2d1c3e58de706ea1a623e5d60b2fee17d49d58c408d33198c38385510eb11516161868f0f0a22f434c85448c2f0b0c15c878523bd15e68a68cad0af22d1c16182b90f0a24348ef8d070cd6185c3368dd51bce1c1c1ba87590aa6353230bc2c3117a0ae43c291df1a0e4a142fa8dd5234e35322bcc2c30f0a22f4338822f247200846ea8545acca379a161cbd70f0a246c41e914d195a1de46f4868706fe0b0c6d685450af229c45a34545a29a32b416586d5059a1dd4620856d067a47146c142c3a29a32b43bc8de906fe1a1c114891b107a24343a282c3168e522c2bc8c410d9e1b6436a97f70eea379c2b5866906ea235c31c875902ae102c2a5854485874534656878505820b0c1668c4107130cf41c442c3a29a32b43bc8de906fe1a1c3c2891b107a459c0ab82c31bb616fc38f88ef0ad65e3c8a68cad0e8a1b9425293b310ae35343848de685870b0433887791bd21e1448d8a6914ca1a2435f86150c2e44fc6c187210eea0b0c2b58087024e065a3c2c91b107a24348a68cad0f0a1e2c6f48de70f962f5c1bf97b523fa4e9c38b87211bb631046c185c500460b541478d4d1b5a07a46ea47cb8f964e5c5a347cb8f16379c486914d195a5f746a6419d833a36b23b8c7091a991dae9cb8bd68e7b0b349d383730e165c72389c21b03a51b8616e8023067a0c3a36fd31f0db748543b8923d0d0e1c846ed8bd72422360a31dd129114212ac2b6968b106918be33f86c68c3712ac2b687212269182604a80308bcb19849e344e79a9a22dc683428f8e965c32094c71f1bb6447ca2083fb0d2a07d43908d8314d22994273828f070a0adc094832289cf1c7c6ed87211b061c5c5348a650c96139c5eb911f03ea08dc11d83d9220e5054097923e89cf194c38f8ddb0e42360c36a837f0d0e139c6f085790ede247490a856b196915e6113948b06ba31041ba802323b6379a273c37f0c961c7c6ed87211b06139c1ed960289cf076cbba88fe8657375438690e91bc219fc3a085bd238e246448b928311d60b2c1668c4100460cac19e8d07061e06f49dd430d894e360c2548dad081646ca122c6db0d9a18c431287a306b9) (q (ReplayFast.packedGroup 6 0x19f4b9b86a503fe284a46ac5c90b8e2352523c2f31ded284e06e921e94171bfc37586f70d32242c8db9668940b1e4450c49a1859a0dcc17b491d859a214a482ce6b09923c6247fcefb1e52092c71e48ef9df63cec1798e8291af08548fc48c98b8a232246ac1732475232646486010bee3822464c5c52d1237f2457c6a11e5122762fb96a6912303fc960487f842e074a3dccee10f723b1242bc1c516bd204e166870f044e071495d929f05ed1146326863d0b8e0ff422883be8bf737e42e28e050c9e18f42e493b11992213c42b85fb06860cf443f81d5102517ee6fc8aaf1566171470288911e5a3b2c78b8f55041a050c06e85f90bf64682448c89118b60dc41b98b5f00423842448cdf90b8a381444885f90a85224637b86e306220b9c31e8ee11e723c9c0a1820901ba46244178821055a0dd41268e111c7605fc3b2485790ae193c9d88cc91bf2171470286f70b921b8c15982af03a62d7c43f830f18b60dc494848578c9e4ec46648df90b8a381437586f70b92215c5af887f29e60c9243fc32f067a150c62d87010bf20dc4166929690af213c32793b1199237e42e28e050dd6008415e8e1123f240c462d854306e617e47aa4855820e5572427c5c50c31204e1338b5e901f0bc417990748483090409447fb8c9e4ec23f7c40506191f2e62f8c4d0bf231523d1cd691ada18046ad478581ae1dee09e819e8eeb15fc27d40e78806039a3b8d23d23ca179a3b5c0c102511d86062819a8e9303044f4472582ce1b7e09893608db712ac9f946d58cce1bfc2fe94bd25a11b3e37f90aa8d231e2c3ae463980da01c428f463587f2100c2364631a4360cac0ba455580a20154281423f8aaa121422a41778c6215ac0bb9125047e241452f4633a5c202ea318d75d1955165e02a95b28a93194c3218e948a8704a42a186971c1d150e094859717ce150cb508d1e8a8704a42cb8be70a8638348a68cc50a922d741ba82272eba37142a8863118ae0b349bb890322ee4fb41b1463181f6359440b8d9a8b2f150c706854916ba19a48a68cc50b230dd4113837f0abb1a1c1aa45498a924e5c5f385431c1a4534662975d1b8a1034333855d2ea2242cbc68d648abb16f46fa4549a7f2347a2a1c5652eba37143c696212fc657448958d1f0cae35943888df516ba10342a684a9075e330a273c21d059110562a892d086d31bb437c982686cb15b4255969327520d9448a86310ee90cae1fb83dc85b30b34385922285231d2cbb08548825304a420a8de6825304a48ad8dac83d707ccb01419d825236b40f58c41033a379c2af9740833b067409497971b5907ae6a681291b5a05a416c8de703d60cac376877b033907ae0948dad229a32b41b982911b060b340b4854b0aba07ac8bc97971bd10cae0948dad229a32b41b982911b060b340b493490a86341c0f585910aa645e46f442d98abe330432097490ec104a6094888b10ea1e7c20a8de71a9a0b646f0878b2fee3104388832b2552341c6ea96d70cc60da2195c2d91bc210546f3854b21d10b6616c8d4d09ce360c20a8de70252222c43a879f01f63104388832b168e197c9548d071baa1534b6b836982ae2052195c4e71b0604c439784151bce44e49d942d9a9de37a433f8d4d09ce360c094879f229a32b45348a6505b2341c20688b72dae19742b581572f562f5c114837f2262165a16cc36929de37a46a684a909ce360c20a8de7229a32b481595d90ace1b946208371168e4db45eb82d906561c7c5548dda86d345346568d4d09ce360c20a8de714ce298c39781312b923104166871120561b9c8e292091baa0cbc1c28369062e5fb45a3436984860da40e2929720ca40dc80c86050c060a8c09b922c8c2f12a499745979bb60f6c9e1869315524b0c20fc41f019211da273c4151bce139c5a394ef1bd215b439084ab02521e7c8a68cad1a9a22dc683856726da0cac1bf8bd689cf53bc6f4856d082a379c094879f0b2e37843c592a909cd165e8a68cad044e53bc6f4867f106a245c39084ab082a379c8a68cad0e8a165c319840d1a0e57648158c410dfa4b222cbd4ef1bd219fc41a8919229a32b43a28dd50b1716f4beb457981b65b522a2c0af08a511062de866123e24a8221dc7a306c51056a77819c87731104314843a861b171430f42d9a29a32b41bf94ef1bd10a46858858b14d22994bca81691a0e35348c986670e1219343ac890322ee0a44620802305b20a3c393819c852305a42c59795229a32b40f593a717ae165c0cec19d0cc237520cec2911bc206748a68cad06ea2d1c1b98c410ce20b0499c802314d2299419e82952ef63534a3f8dd5037a073c38482c31a0e31fc05a91eb0c9651f41dc8087093a57ac9a7844f0bea36b41d1841485875e3493e93ba833b0a446f08de9229a32b40ce837f17ae0b0c6ed830d0ee21d4a186c71f0d064534656837f17ae1a3c15c890b120644a43b6856b061a088c8b2430d8d0616fc8a68cad06fe2f5c347874514d22994469840b2436032c246849313410b0ea34872d288207d45a38dd50bea40c49508c411216091694193aa833b37a416186831bb61a1c5eb914d195a09145329441242237546c187070e421b7cbd2856d05960672161cde9229a32b41aa8229044e2f5c5a382c3120644a48fe8616852337a43a7869d0f220a441868b4686ab46a42a286cf280d) (ReplayFast.packedGroup 6 0x74c30c82430d3a0aa20d5c7d51a9a06aa67bce970b8a171c1ef87ef162e3dc41f38f6707ba135447047ef8b8a55fc9b541df8b8a1a7435086191ee106ae78287ff1a3e1fbc67b8f71040235d40ef81ab1de20cf47c44d759eba3dcc13a83851e3135ce06f81a099ef19147b9864d0b8a4514abf83fb08d91fbe3f7813d1da11fbe7ae87ff006e172467b87ef1ee22f5c6838d8303563bc40208f890432074c99d8f411ae6394c06980cf1ae935ce02885c510aa3ac41a88d7311e1360ea3681e31ca635ce2f084671ecd1fbe6b98f5d0296014402587ff0fde3bc40d5946d0326394a3f7c2210b92010404387ef07be3da43d280db01c235d6717938d1e3133de0fe82011e3233dc7b84d73829601442e2807f1ae607ec0fe82011de23c647b888c925f135ce066807f009617143d28bd72afe3dc268fc7d51a3d359626a85c50b8e137c2728f6b191e3d9a6a6c31b1a3f551474b4d07809608043d24d0180960124782831b1d2d33de2e291bd1ee52f5e1ef8bd707ce33164098f6699871bdc3718311280533061ef8a6526d532ee09e8112996b21fc12180a4996701449604cad82ca478a547c0d101ba392a46bc6450c7a2a3c65688d70d7d32b631e928505b608543f74cab8bf217dc2a14ca99d1a03fc7354c7f81ba067a63ec6a523a61a62635c5c50f1e186262bc03f0b92171c04d81010061224637b85c90dc605bc1878311271a224259ecb3d199e601463047bd8f7a51aa5f3cbe71da5310662083f307e23dfa620d3df1f152fee2e394fc97cf3b0c2f08ee097bf198438395cd267d2f5e1f683f31ed52e667b385cd1de52d762e68ef70992399a5a3d5011cc92cbe7cd8f730b9a3bea594c5fb1dc124164828f1e90af37e442b8c5a94c7193c37b8a6289831914326923087770eec26086e323b52c8e2038a64962f08843f74a65843e0c3243fc5c910fd223e77a8e2108623bc23fdce2f08663da230fcec504923b2a260c7fb098208841dd869d0c9e18f42e2833d0c3e1fbc58b8f8907f6101caa38b472762223c59e8eef1e923d347a2804d14ca0b6c46b8f031d9607ec9fe4a659f123bbc5a3878f1bae31140e28b4a911f1fec19e8c611f120eec3278b472762223a260c7fb09822994594833d16463d52594c7fb0982193c594833d1eaa4ec459e4b298ff60eec327863d067a0b047c4826694cb1fec26083bb0c9e1bdc7aa8b291f123be4597817906de2d1c59e8a6518c12cf659e9270968f193c31e91b4967b0ddc1ba8bfe965f13043fd8f891df23d54327863d1c7609b41278b6515e64ec49374b29867a1fea591cf892792318258bc5c5044257d2588ce2b1e8210c47a444518b8e53fc1df856308a12b2ea818e829427284c6f54ac59c3e3b141258ec0958709ac0e94abb880e0c3255ac21123f1223e4478cce955308141048ee8951f17142e482c5057207da3fdc6f70dd60eec3fd838694d3082406e82ac91931724020821723da074a409c5c50b8e13d41ee47cb9dce173478244c189821f2c1dd86eb0dee1fee16282b923f20c923e5c3bb0bea18f432286bf0f1e0902260c8c90ff6130431e864f0b8a17241a1833d03aa1f2c133881306ee4a42409cb630bf22d6a2ddd13d28ea2c22260c7fb119217146f98dfd0e3618f4197873f0c9e16ec2e48343067a07543e593b104ce32ec5aa8373059a44f448484c11ab51fee19788c90776171414c833d070a0b043e587fb10262d541bb8f58902729a42fc88f110262d6a534cb63199a204e1bb881294cf358c2fc8d6c94c7575c1b748c99bfe171470585f91c2517eea8a8ec0877717ec46483ba909f5a346ff43bb94c6213c79c83bb05ce1bac37b8325062e3be41778f54911f29945b283711ddd0eee2e2861914c60eec37586f70b8a17243718a6918c20c3c53381cf111e0abca56488f8776193c9d88ccf1eaa298ca079553111d299e53186f70dd6299a534ca630dd61bdc31e86e300421d7c3c68c4514cf5f441924a63877617ec31e85c50dc60cf47c4861911923be45318c6100422bcc7aa875f04920e147934a638b8a18642fd88c9067a3e2477c83bb0c9e18f437193b11eaa4f245318a650ebe1d941c2817b1eca3c9c75e824906a22c22532cdff038a2d92531cf550c9e18f4010826d1596333ca78888f9eca0d4475e43bb8bf6193c31e85c50cb60eec197833d1f121864464888f0e164ec47aa837306ee23c46668b090cfa1c6c1338a4f85325292447c8c90b8a18647c4832f0cb6193c31e8c4d18aa317c383867d14325ca41c288fd1eaa099c8b68af2877717eca07888f1416213c5278a631e723a041dd94f71df20814a3280ef01e6478c0b28ebc8777193c2e485c7280607540eb8f27010a3d5490b946305e20eec608954f1899298e46485fa949f17140208995151a53e45524a0b8dee1b8c188488f8b8a18644478d5b0bf617146f9867d007e503c32785c70dc623246fe8f3914163b840a193b119760dd41b98b55189a51fc8f18a4f015a0efc68a8e3b1ee2154c21886d4949f022421280af24b638ea525c039040a48b2509d1851b611516326863d0a89223e4478a058dd61bdcbd3488f807e503c2fd865b0e9e193437b863d0b8a171c37182e728fe0c3c8f181bd0c32232450291ef1e7222d44588ee1111e237c484933f0a9623545099763015e5b1a509cd6d1ac6))) (q (ReplayFast.packedGroup 6 0x3b8462b8ed50b92171c10c8f892a66074c1738e652c2a3b640a08e0d2a7a00dc12183f10c9e18f470f826b01b650bc6838cc51d85383632693310fdd37d6110919498a317146288c489be710941df4de98c8a18f42e2861914ca1b0a6f3c66506ea4ab26b2c1ab18ae3592656c163195935960d580b90c8a33de3268a3a8f8b20143e24cb38c8a193423848af8b8a22ba62bc3fd29fd22be35c915e9047171cabc47fb9f0e138474f47ef8b8e0efa3eacf9b115e3e123dfcf8f1ef2139474f46099d42182426d84df1d3118267bb84e51d39041e02881070c110a9e04595910f7e02920d5c7d5054e1fbc3ea82a7196606ac239c64d0c8a11ca0d5c2a70faa06ac7b787ef8b463dca0d5ccf71ed21fbc3fd8e971aca013c0d58e7518ae3ac493a8ed08ff733dc7b4804f035639d43ea88231eda00fc07f91e30112024c71787fb01b6029c3dd88832b123d9c6ecc3f9102533de3ea82a7196716b47b947d59ed63b440a28dd90faa3ac46598e9701f233dc0918de18fa64932659c1ab1cea32cc01f805101fe478c0498e531da203443ea8eb11ed6377e0a295b499671f5476881ab1cea00fc71780d71bbe3a5c07f8cb3035639d43ea8ed11c5e035c6ef8e970c9e03fc01f804f2566478a6efc7d51d6237647688f6b19ee49d23eacf6b1da205140d58e751a9a05e47298f411c5e03443ea808b2a39376ead695ba9bb30a9c41185830b61375e270927499ef13542708cf690470a9c7688823028a3dac2d48f72904706ac73a8ed102fe38bc0bd8eb110463d026eac6eb0dea014402a84fe80df01bc038830c9b0718f437187648fb7369c09442a7854e06ac73a803f0c9a1bd4327863d0dc61f6c02880ff031e064c8f1809f015e05fc7b685471ba91f6e74b8d830fb63ac26eac76524c11f6e1538ed10fb655aa6e2c04f26fd1f6e06f80d10fb63da26d6c6bb289d0aae13c82aa9b4f1714a8c4d9b81fe478a6c9c6b50c310a9e7b782a71eda360c758852b0c9a1bd42a0864f0dee3d041b78c9906a23d726c1c1ab1cea360c0bc8e2e9b0706ac73a8d4d1ca63b44ac8924724990a9e0d58e75054e3dac0bd817f1d623d047688e2f028a208a6a6c04f18ad33de7b3832b8b8a171c19542a7854e06ac73a8cb582a24812153ced11ed206ac73a80df054e3ac465a81431e5e54cc778817f03463d0471787e5049e32ee91a9556996b0a9c75881ab1cea05fc7a08e2f1047547c3eac243049e0934778887f1e31187628780c10a210a9e0d5817b1ce906ae15381ab1e5e043410482051e32330c77842a7835653ec30e8f6903563cbc09f803700a232d43ea87cd0fde208c72980470f4a1fcc1538ef105e655cc0898eb101de004c0e38609197638ba304c5c90b8e00f430442a78c3a3da43f78cb50356208c729810d0dee1b8c18881ab021a330c78c80471e5e04fc01b85c9062e541c0eb8f051ee2090c15348238faa1f3402881ab1e5e04fc4118ef10082215475880f319ee044a411c7d50f9a208c78c861d1ed21fbc65a805103563cbc09f803705e655cc0898eb1000e004c42a87a5007a1fcc717824b038d208e0d58f2f021a330c7789573031a3ac23eac61d10461f52680c211198b0a1c8fc47d5806e18747b48cb503563cbc09f922b00963c1400381ab1e5e04fc66283171de21f540d48ed0998b0b9ca324cb587be0fbc1f18cc51ed518760d58cb51d6203cc7978d010c3a519268fc08d01b20292680c1ab1e5e33de1788f40996b3b440d58f2f027e043465a80dd01ae034478c8e2f1ca6330c01e804f08ba2154aa48f6f1d2e35949e04cb583563cbc09f8cb5033d18762e281f9041a08247b88f190d72101430e4cb583563cbc3f387e910421f547788cf705ce32d267bc1ab1e5e04346618f19041204fc01b85c92a0e075c18b8f7104863c1418382a51ece09dc22d8e52996b06ac797810d0faa3bc46618f1904121f9c416813f06692f5e47b87368fab1f9c41681df827e08141798334835717140ef81ab1e323b4409e8c7f0fce1f547b891451ee51f6e22e8e528fab06ac78c820b1da2037409e8d01006e1f5c3d48bd719ed06ae3ed81ab0f9217243ea8e2f007a02549c68ef11e820bd4768813d022603bc07891e300a23a5a3eac1ab246a32d43ea8e5301160294121887f19763bc23eaccb50faa06ac6a68ef11da204f4a178cbb849e3d0265ac0d71da11f6e75880f303561f24768813d02261f561738f891de20bd47a041df806e3da43ed87d51e0a208c65a8f191da204f47ae81fd009609d40ef92e8996b3b4468f8e53197638bc04581ab0faa3c14411804b0fb648d401b813d196a3bc40fd87a90f8202ea65dc5c9271a3bc43ea8f0503561fcc3e48f4105ea49dc1218d83012a32ea6c1c64d0c7a5b0c225817d19773ac476880f31975347e0d588230f92013c6a68ef11da204f468f803d0126478c0778f411aeb0bd40894d1f8faa3c140d587f3104635347788e2f1a3e3d026a6c04f043a06ac91a85c900823e240e9938d05ce090c717942f2aae04d475888551d2d347e127927690473da43f7c0df1da11f563ed8f69042647e43ea80e101aa3c641438e528fb70f7c3f747d58faa0c6c74b81351a0200dc91587d92a891f5610991f904e235343ed87d910461f0c3ea8f19050e02fc72947d5842647e413885c50b92080c1058ef11ee2) (q (ReplayFast.packedGroup 6 0x1f6a53dc06300be07e42e48e691c464a3c7c481d305ce090c5fd489188920004031805f03f202843fa85c91d0229ec7c481d305ce090c4488e3b17f750bcac64a7b80c6017c3fa928f0636605c7514449800202840d5812d17f61fd4a9994e5251e05ec18d84491a0e54cc947831b00be081c53d8e8924ea3a9a224cf8b040e3bda000c0a1035604b45fd8c410fea171c0008f7f1f16037c224953d077e38d40bd84251d6e565c3dd888309021a847c683851e3d11260008c571eee1fd40d5812d17f63dfc06f8f8b1d0a39ec01b8307089133de19e91a293f756fc3d240018356171c6f9812d03562fec62080a118ae0002224c7e703521fd2000ca470fea051419781ab17f6010c2e394ff077e01c4224954313f61e940349235110611f47ba8e332b2e3acc05395bb0002395c27088551d3527ee01b8039006a27ec70c4a47833a0c6ca884891835604b42e3953c814306ac09685c711220284523953d1c752c7e07987aa948f06ac09688910142171c1df84491c6a389c39a85630251224637586f70b9207e4523820b041a081c1008f131dd63bfc0ea8cc300a634044488326948f07e42e48f39041207fc1028f271e1e3be40298d0103aa330ca7d889182f62242050c7f51d2e06ac0968bfb188202843fa80d7006a06aca7295af1ef902860d5812d17f602843fa80d7006a3a5c62094e52b5e3cc2050c7f501ae00d474b81ab025a171c0508a471cf60efca7284251eee0c1c3da8b1e948f1cd409481ab0b8e158c1df40a18fea028474b81ab025a2fec62094e5148e1cd42288128948f3ddc10687f501ae00d40d5804d060e1ed401a87a50f9217242e394ff077e021421280a712220034121811303a6291a62bd4e503553146105820304123be4a998f38989308848934b1f814e56ec0468e591a9a3ada53dd533251e3bcc270831b1d1127ee71095331c4d27ce2e286010bfa29ea4f7c0511b3504b60d585c72af206ac62b812c9203037406b8e248ff7051409b8e9c8fdf13842f4412d8c8a06ac0968cf6833b01340258f06825b04b40ce812888331fec7bc419d8dd60674b6783ba833b360c09685c5033a381c0ce85b1025a06ac021804f11aa17146df8d5f102e15ec6ca419d8b6215ac09681ab033a013c02188d5247a246448a928308321fbc6db89011aad1fbe33087070b9e1e3c65544198b6215ac0d5923d123227cc9418c49009e360c09680431d321bdc31e85c90b8e1b8c4f787ef083200c44fd8119062927ee5b096492f5231723f7c7ef035527ce70681aa93df360c6fd412d825a06aca72819d009e010c46a832f18923a64375864d0b8e0efc9988c510b6215ac4f78d8313e65b3c1dd923d122e22e44fd969725ee48646c749fb8d061c6c381856b11aa27ec9588b390cd21b1c1ba8a63193527ee38d856b266e27ea4f9c5b10b8a27cc6d98df1095215ac2a793450b0316041dd49f38b6215ac1978b1f0f1e27ca58fc7030ad6180417189fb8f0e0eea4f9c5c51b7a17143c3962107764ca470149ef865e31442e381ab077e10943fa85c513de27ec4fb8b1f1aa627cca94878f1ab927ce6208f8b1f063be40a280df28c207043d449ef8b8e06ac1df8425065e31043fa85c51b4e27cc4f7878f1aaa54a47c58f83028a037ca3088990f52143c947831b1989369e38093270cca198432c8b250f122c82628c5c50ed658246a48d470e024c9a0cec6450c7a16e40ce86bd1b4e3e6a096c12d18a13a6632685c90b8e074c99883be9d2f051474ac1431e6939ae0fc91f9251d38be92995609acb037ca9b4c518c9a06ac3228a3a825b06ac021863d009e31443f7841923c604b46b24e0f9a9217e46a34d8b8252030460a4d65809e06ac021863d0fde10648f186f70dea38ba628c1ab0c9a171c1df933118a22812683cebd1f063a8cb7c8cc59f16557c7be4c518dee1724371830f03a6312604294fe958b5114a9585fd0bf2362a4a1c5c5189231446558601189d1fd67728d650356171c722957918ae3b846628ec1040e00e402780431daa0fc44a196151db2383c76287b91a0e038473587f52be23a1c07f91e301262b1418d8ec3279a39d617391a29cd7038443e85c71be61202707c9431daa013c02185c90b8e383c06d8e1f012600c407f8e4b870a53ea707ccc51d82340476189432c2a3b646a68ee11daa0fc41038039009e010c2e485c71c1e387c049803101de03fc743813b28cd383e761804b1d4a3b8476a83f11d82081c01c85c7011a383c3d292352b320efa707d6151db2051c1c28ec692873b8476a83f11cca392c70f80db1286383c09f81411d8e605476c4e0f998a3b046808ec300963b8410380390086171c3d292351c1e3a946f995969c1f3404761804f0b92171c04d885500623a1c077946692873b547258e1f01b6399477083f1198a3b041038039009e010c322864f0c7a1ee43608ac504d2250c70788551d0e04d42e38df31221383e4a18e1f1cca3a94aab87b50f5205047074e539d8203bc7328e8728ba3b2c3e38d749c97013c2e385c90086024c01886f50dee04b4717ccad021504b6322864d0b8a064c09691209c1f585476c4d079d8e3b8439a8d06998b3b846628ec7041a315c76a83f10b92171cb0a8ed9028e1cd4683938d10fe387c12183bf29ca036c2128ed3009a2442683c6450c7a1ee43608542998b) (ReplayFast.packedGroup 6 0x15c043846300360f748b9432980360f742b58aa5151a0ca48b98a4c86531c3433183af0ad615342068a73019611bc247847906522ac2231c56b28821a5488f81f508c6032c90d95fd05191fc64608912851f1cbc01182d5051d08fe01e8043047d1f2e1d791368f7f0abcb6544758aca44aa02dc02305aa5f0202cc22f0cea556202bc05500a6013c2b5800b8d364ee414b400981ca5f52003c05700160024003800500b20bd402d942883ef02141e981f6876f0bcc80243298bee5252073c6010cfe198438c9225123257141719283296d03569e7969680bb198ca67401381263a1c04980131c963b92009c01300ba05e404986f70c9e0dbc37a864d02fe151c31e86e30eca3b7400086eb1d8a034c0708e451daa0ac408c80e7098a3b6406a863d0dc61d9476e864f04ce3b0430f946f0b5a3b92073cecb0c9e18f407382671d82187c5718b2506e62bda073c6eb0dee0356a99831706510176009809300ba018400080d502fa399476e80f1099604543e3886301ce3b1406980e11c8a3b5422d845d1da6510c76f40e781263b2c732801300020e8c37b85c90dc64e341db8ec1062a11d472240d581ce004c01e809300ba033400083a30dea1bdc2e4810b0562399472280f101aa034c76a8ec508064e3441187bf1d822ca47618ecb05ea044ca0c95668a57132ca1140e781ce0edc049805d00023b647328e45099203c406a81151daa1f1ca86832b0fa650dc769447585ea035460b8ed510462ca21dbc5c900264e34049805d1ca60ac2073c0931d8a3b6473280d301c203c47228ed508b63b4c27080e6856300f42e485c71b89039e0308001099249ca009c0930562036476282b1019e024c0098d011c89004e1db882301ce5434195809300ba018402f800108ea3b647618be71da60e4c27083c92b5221ac009956c88eb024c74343b7876e0ac2073c2b101ce0ede06d80931da9039e15880d9019e024c7228ec508ba116c04988231a022f9c7708ed3009e3a1c20180cd00020e8c37586f50b8a3b7c28184e51b1228842fd91c1042e330c0a880e68563024c70f4099a2864982049c0610002035c06880990126550c70b88231a0238ec711845b1c620e4c2f082b11c360edc70e80f908ea0f24a29951288eb116c71884e508ba38e21dbc00108b638c41c98d4d08ba386471c84e52b4e2382158c0d701260264aa188231c76034470b8d011c46116c71885e10562013c42a83b6856300042e28041056229e21dbc09301ae02640688e171a02388caa188231c76116c71885e10c9e1bdc2e28e1d1c560dbc47883511c590ac62e68e208127026406f80cd0b9200f49c683b71aca3bd402780931a023d24784847505623acc29589ef1cf20bd48cf42b18b924e3477a80010746193431e94f11cf249dc12182b1016d14ae06f83b71d3637841db8d65009e00f404991e301de0174090447581be0edc2e48099271a3bd46b2804f007a024c8f180ef00ba1fc43fb87cd08ea517474d44759e9200f44f78d751cf10ede06883b70a5602642e4938d1c8e00f4322864d08ee1f2c28d803d076e172404c938d01a2391c29587cb00a2395400088231cbe173403080cd0dee1b8c72c87f510263924108831b010e39340a484751c7d204e00083930b9a499c43287f310b6559c1da82e70992468c71f47f58916123406883b70132208c3ed8e5e8f97034472a87cb00e232b40ca47cb81a2390400083930132208c72f85cd00c203342e287cb1cb2543427083c51b12287c43285e110b639241da8211099253ec043814f1c7d1f2e06880010132017c06687bf1c92499c2f0886b100a505a3dfc0530f7d14ae0008099104603441db8e5f0b924e3472385cd019a1bac37a832b07ee116429587cb09fa169ca2686bb1cc11f2e06680d101320edc00088231cbe17249c68e470b9a0cac1fb84590a56204c72c8e5f00021f2c264817f1c7d1f2e2e28d47091e549c6aa452b9cba01540008e5b22861f2c08388131c86396429584c51a751f2e01e86eb0dea13f43dfd1c129f50ede22d863d01322244371817d0eca000402794f10dea193422e8541020e00f404991e301de340441185c9271a034402e86eb0b8a140c3fa87bf076e398c73f8e671cd239dc2e685e109ca36223dfc7bf1d3d0ede02e80610002132c08a87c70f9a218c42e87cb1a7635642a883b68f9700041d18b9924ce1f2a3facea31df21fd47408f551efa139417a93c09123024c027803d23c611740958196904710144574803900604823dfc11f00ba0184000845d08b61efc7bc81230726568a04cc0dd12022a3c06f8f1d0132013c01e809323c603bc411845d1e49208e0d187e30fa6544c26a84e506563c6a04cc04f007a024c8f18ca91d1a041c755882301321f243f281a290473a3408386f70dc61bac37a845d0522013c01e809323c632a408680010746132c4828f23088e169c9fd80210ad114de0fc820b040e14da3face5f08ba3e62228c5c51b251126079919c83570f8c915412d87ce48aa08bd58f022d00060d596150356208c0d5812d0b8e54f400040a18b9254bc9c6928e800300044488201089202843fa8a7b089200044488207014207e4105853700be0c6c22845378c9e18f42e48ac31dd111462e285c903ee09c40d58d0108a2399c7108e891c8e504c8aa954488a317240e9853708a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c941912915a605bc2fa9441152628fc3a389c5075e0a14000913714420a3c4c3416f87ba0164174807700ea01cc03c80570e3215cc48488b912164a0c0ba86ff256216f42b082430e9e1d04b8987390e6e0cbc25f84c511d60b2cb35816f118103d607a88b9044e1c643a082cd038a4aec9bd8c3d141231b20bac3dd00ea01cc03b807900ae15cc4819129247a0ba42b981750bea242445c89f114f2244c9088a1c8ae701642b0866905d21bfcae5805b13791586ae580590ac21efc493805b243915861ee805905d21bfc38c807500e601dc03c80570ac215cc33f865b0d8d15ce01e80410ae608bc94a82af0f4227222b9c2e912562504a8487488ac301dc03a807300f2015c1ee805905d2199cae2867f0d0615844a0889d127d15861ee86830cfe4a54a348a9285d30ba43df894485d301d4039807700f2015c02c866914021c241ee82e90ea6242c4819283225248f454c944103ea1cb42fa9031131a4eac54142e986ee016c4c640598ac20ba42b98059125600fc01e8567031515861748573007a01044e88947045e19dc157826885d30ba455c857313a21584ae589ac8ac3016c4c883dd00ea01cc03b8079044e0dc416680570ac2245441b836302ae00fc01e81830ac629b22b0c03d00862b4c3a38aac85d315cc17489bf2c422a0c06089f085d3173c174856101821e348cc861380b625c22b0c9b312ea008c2b089e885d30ba430948138aca204a174c5cf07ba01d4039807700f2015c17488a91392588406045cf939657644c681c52bb226342e78371135640ac37392ec8b9f280403a803f0082010c03c90711fd61324265907320ea159429145738ae6173c30946a7a88207d439694690bea40c449693ab12e9184e02d897500b224b4ae5899b06e227c40e2807700ea01cc03c8057007e00f402090771fd6508c30990188b9f01dc03a807300f2015c1ee86a700b6224402c95cb142a22dc3cf891b15a6173c53e88a98f1622a22e7c07700ea01cc03c8057116e229444388a7250612a438183dd0e321d042de83af0cc632fc5ea85cf155623ac2fa82ed13b92856020804312f628e4498899f075e07141b89070940f1c9450e49dda882261a448ca83131a290c65f81c500b22512353c55f102515ce03a8073007e010c03b8079140e2ae402b88910ae6141c518857b0d4e29242ac89dd098a131c80649dd807e010c80984c922091a9e55c8a0700ee01d4039807900ae1a9c1ee88b70f3e246c5698aad13ba278e02d899093bb4a544a381c5151115ce03b807500e601e402b8a070ae6292497f8a888ae722442b9807700ea01cc03c80570086278c21a8433142a440c4ee9108942b285487f85a521f128562d685a321f5278e448857300ee01d4039807900ae1a9c5038ab9142a251c127855913c6147c2bd90de942b0f7494a8aad1fbe2a224f1c03f007a010c88b90fd202a169488848918ed6281a2b9ca070ed601dc03a807300f2015c55c8a07007e00f402185730a0e28c42bd8fa109923ef22b9c07700ea01cc03c8057140e2ae4381803d008622447dd8fbd239a147c2b98a48912301dc03a807300f2015c503803f007a22444f1854d099629247cf8fa10ae6147a4f1c075007a01e47e68fc513bb15ec28f4891807a22447e3859f1f95224601e85a90b363f3a353cab9140e01d4039807700f2015c35380c100ee01d4039807900ae010402189dd112200fc02089e3086a3fc4264908e93c700fc020804320fe3fb24eec07700ea01cc03c80570082010c4ee90830b3e421a4eec9dd007e010421889e30b3a42242648fee93c700fc020909109923fca4eec0410086166c2d3908308624232353c075007e00f4020804300f23e747d38faf0992132c7d586a71f5926f689e875306ea25b24ddca890c022ab24dbc40d0aa24c324c0d1291069241601e804312033f4488584312229230654f893f130e22be0e294b2913b07d40658da89123224484090930862168484548918082010c21a84332106168483e48658b7a495242ec65b0ead215633392ea8f4319dc13446a78b36148a1eec6a700ee01d403980792b9653bc02b89af141e016c4ca83dd1026152c3df894b0f424aa42af8a8d13ae4b7452647a1844e26541668ac726ee240c8bb836302ae1e82409c03f007a062a353c6a70f4300fc01e81808d4f53bc5078abf0e06572c4d781570d4e1e341ee878f158e2ac434c890322ee0f7402d87bf132a4d344a546a7a9de29ca1eec05b0f7e26541b8894a8017032c0054175a88229e202bc56b2d92015c0438175141e05d402b80870f420f744f1856d13b90f76065801b0ad65c848b9847907ba1cb4a2081f50bea584c1468223045e08e414c86b92062266c4ba892d13fe0b341b8867f0cbe27a435396772e1223723fac70d25ad05d60ba87a18262340a194c6f9247d05d602b8087007a010c2b596c902ea204c194874713ae15b44de87a113750ca602b808702ea204c00d856b2d920ca44eb856d137645cc3fa83dc8653015c1948086902726dcbcc832986521fd6311944088c74eac1b889808653006c2b584130c6105d602b8087003615acb64846307ba0ca43fa869b019605d49dc829308160a64409856d146e28e451f929b0d06227452048138ad611bc23c8a15143a28842a683af0cc61c34a4a8a170bee4a6c51247f58ad6) (ReplayFast.packedGroup 6 0x640bb81750cea5564019864b00f21c5c390930f07b628aa0bbc175128a006c019817702ea0a6c2a1417780b605d44c68175128a00cc0ba8a8300e6015c03b82c90082071483283710aba26aa0bad14d00ee00cc03c86230e32016c00d803f008205dc0ba829905365b2c49b8927124a1c04300837f047e592c17782f11fe905de38c80190066006c01f803d14fa26a44c485bd0e020dfc16697b5122a20dc8b389ff02ae59e40c4855f148105d600c805b02ea19d40bb97e314a505de03b803300f2188c38c801b0d0e00fc38086590c02591c35294a506fe237c4b688b101ea17420bac0330036015c0398077059205d449b8aa1124d05d603b803300f2188c00d81751346260c1bf8dd082eb0104300964720ce0dfc0e2896c803300640198aad0036015c039807702ea0a641648ab915120064b23837f112626b20bac01900662ab400d8175053605da0bac01900662ab400d8ab905d6236c89494ed06fe05d2175c2eb003200cc556801b0d0e26ec35242eb803200cc556865f02ef5b2c4a3403380660104021817705d60bb41b8878b076e14d44d182f513364aa41ee43b7806605dc17682eb003600f4020878b09860edc28e8fb90a6a0bd47d89039027a466c3f187d32a8a406c18d906104f606347e94535807e00f40208ff7049e3e8a261c03f00820bbc1788ff6876f00fc020906f05ea4002176c2eb2fee476c87486e70a960bb44b6801b0d0e14740ab8725296a25e429a897a85db05dc175878b0066006c01e804106fe3ee2175c01913c600640bb803306e205d20bbc01b0032016c0bb899115721c640ba823f859a057a0bbc05b006601d401f8041008601e43c591db1eae41e480390c90dfa05dc0e28975075e13244b890dd2332148a0bbc74113062a0c4f882f305da1c6426484c327d500ce01e804111b2251400c8033125a5ff40604033807a010446c89468037016c00c805712ce006c4b190e912aa015c4b285650181006e02b895500ae253c02b895f0cb219fc34e870f007e00f4020807700f200cc491826505322594311801b0e321804a5280f585de0eda019c05712be071400dc05712be196434e870f0b7a1d0401f8041008601dc03c89650c461c6430094870ba23fd484288b509860baa00cc0570032006c019805901ea248c2b9894f227a242c941895f00ae4eac300896481eb00cc2b98033003203d42a49633047e05dc51c8817140d08fe07a80190cb619fc14d801b0c2600cc11f854b21d6242c46686a908f200f402187a08a93006432d867f01ea0a6c00d8613006608fc2a590eb121623343548479007a010c2a4897b0f43105c22786432e8d15264ba8033102e1c944bc423f8a924ec207ac01b0066016407a8931047e24ca07ac01b0066016449688170e4a24ba019c6130032196c01980f500b61e8444889268f43006400d86130cfe19dc32d803d0082010c13296cd0532114c227854b08f2575487546a786e610b207ac05701ea016c4a740f580ae00644a895c71216233400d8033124619dc32d867f007a010402196cb05321aa423c96cd089d00ce30980190cb6015c01986a7123e25544a88375044e5f74485890925062034413805b129e0b343d082a10546257c07a81c52756180c17b928b05f91e8602b92bb12bd1a9e3098019219e016c4b696331345184e384870713e1157601f803d02ce06020bbc9752c6627c202cc03d008208cca6d401ba29a015c00d895312aa01644b2871902ed016600c805712aa5e34481912929da259200dc0190cb600fc01e805900b6006c1bf962b12ea25fc2e781811b6a25ea00dc0590036266a216c37f0ab9016600c865b13320dfcb15861280331a9c00c805712aa1b8400c892d0dc21efc00c87a113e2006402c837712e90166112868700b200643a092a10882242c941889d085a44dc4ba489da542242c4068059044a1a1c3a08441081a199c12b81c52fd225ea448d21d25551e8600c87a08f7f006437085730f43015c4aa892d13e2379c4cd47498e321cea370c03d0082236202cc01900b21a9e00c89fe8abb08a42ae44bf86ea0d5202cc03d00861d1c4d940198032016c02b84bf00b21c644b2898d2f32272cbc6890322ee1b844d58893128a12f454144bf807a010c48a88370f3a5e343a3805b00ae254c4b886e1227a2664449892a80b3016425f86a706fe00f40218747229a266225fc057007a010c25f46a780ae00f402197b5097f1d1c4a9405982ee5ed402c417782ee0166bc689031142015c02c895d266e205cb6b856b12b2055c8a5417786fe453400dc01b133e016625f85590ed5006ebc689031142205cb6b876b2e76267200cc6a7120645dc485928300ae258c02d89890dc226a444989410cd20ddc53e93ab1352015c4b186870e9e006400d854319561c54ae28a9302ee1714396872500b11b861bf93a68d4f5e344e487090d4e25049fc8a5e8d4f015c4b18041219e44f44d486e11311173e01f803d0ab2062a2b9c023253115865ee88b6897f05a4ba644bd875e154c0b743dda51a2662174c13106450a3e23c979a850b19fc3524175a29a26b20b7d37724fa44da02cc4bd2769015e02c817507ba01d4039807700f2015c2b9890b12064a0c894923d0d4e27e202cc1750ac20f7402c82e90dfe1c6403a8073007a010c03b807900ae15cc95893371216)) (q (ReplayFast.packedGroup 6 0x5cac44491dd006a00ec33393b68d9b0b043468487016a5fb4af596170e8d0dbe4fb870904a628f42a784a92e56221c484937c85af00e401d87070ba9094e12989f70aa6270ca688a5884a700ec01c8bdf14ed08e612989c313ee5e34484888704a6270c11c8a3d007600dc384855309a61294be48a5884a7196c12988f112ce00d401c83751319094e12988931279094e129890b13221a648758921131228f2129c9912506196c01d80390baa29da11cc69d130e23c432d8035007200ec2a8840d087e21bc43b91dd1142204448584150d9a1c2c29c898502ae0b5cb2c836f127a088c11c8253053625824c4c54f13ed261e5488989130d264638489f69313196c01a803b1312270c2a8840d087e4774485978d13ed261e548865b006a00e44c38961272e24f44c6c22704ae203448593d713ed26261ba896792ce24f24c3c65b29de10b45514967a7f22962490c92106ea259c4784019803232b24c1c01913dd25fe00c8a6291ab006446a45978032165a184c01906111ade00c86b692f70064a4b4979803250524bac0192e4525c600c92c492db00646ee49698032597a4b3c01929a9259600c92be92c700648bf44b7803212da4afc01913f9257600c925892b300648e0495580324c720b9c01902e5254e00c917a92a300649e9494f80324b0a15bc019056d252e00c92c0857f006415f48cf8032233a4a3c0192361251600c9200928300648f5493f8032478a47dc01911f524de00c91828063006401840878032021a3f7c13b0fdd24ce12682491f5124c638391a4892b125434c47738032100c3b9492f810a55ea496c3ef24fd24ae39f8d7e924f1974b9a41ab809a06aa30bc7430c2d249606b962292472d7400042d986e60b62220c73f08810d96390836486b31bfc1ac423d8c5608f248fc67f30312416385915888c7089c23148c18e16268245fc70326f1228e3868aaa913b198cc0948918cc6228a433c6ff20ad0be61b882f89027198cb5146218e021882089c13502250a1e079955080130a1c0044007849e001a3e1c1fb2b6d0e8625a83a08f7f008cbbd429580460a523dbc02328fd0c3e011830e862b008c18a431180460c4238ac0230e290a3615981ed05191eae160964e8f4715348c547a18e3e361a3c1c74323711de60608d388e531c3c94b42f98e1e0be2392c70b2c1d1bf632097ca8dc305a4b3046a58e865c6a314c701290d188e38c964a8c431c64b26461380764c222e7cd17000116ee1cb9430822703c408945738aba0e762f5839c8abb008c18b41ab81be06aa0bac43102e90d763ce8837059a51d4315835c8a9322dca4c91a68627008c1894535a48a1872268c019282a4822261c24d1a3d112600c89a4878b00d44fd42ff81a2112205dc0d11c5d00463e18867017600441e241eb84320bfca8286232afe1a240f543df82a258621eec0d701be3f0a1dbc07f00fa1882176c32327360c9a175c7190e3e36fa0eac6ff0e1235020c4c6ff0e16483a0bbc4031b5905d606b959680f30fa41f890f680ef09e413b909e80eb3f5c7ea82751fc5016e6ad81c50e1e1994173824314220b34113837100b64eac23184d1252e22d445f813f041245dc40883631412095c07994270f561f341ef87b72b2e10941d583c120e25244863405b80b6356c33282431ade0d2c50885bb00e70dc411382cd038a1c3c332890b1212240c941880d104e45dc89b82511412268417e836307da082409f8b1e80b717d41b88d5b038a0b9c12187a314ce19b4344878b0d7e0b140ec907880b320f43b7879f121e14e4314875680af099413581b703a9010e00c805124f500fe384854f25c65a1a01ec019257e0e3200cc05b003100ce329844e80370a6cb214019803253bc00d8ab10066252c0bb8174806700cc14c96ca80670064a778043135e05d400d8ab1003200cc563865b06e6015c0198019158e1c2c01f803d0eb2152c0c54057921623340198019158e196c02b89690d0201d4039807700f21a948ec8601157d010e00c801b29de2ac402c804314e505de0198019158e015c4b496331519016600c805712d20a6414d96cb1295010e019801929de2b1c02b896902ea01d4039803d008601dc03c817713ae121402c84551296152c1bb822526ee58c48ec4177a9de00cc00c8ac7007e00f42e78181141e36d4526417580322654bc180190e522652020c4ab0a71006e00c801b0ef2265200dc779007a010446c80330032010c563894b06ee2a340e290710e8e006a019c175272200ca0bac783006503d6387938e806700645468033157e1c043c58ab10c02196402b89690d0201dc03c8623007e016c4ca817512965b2c14c83850d4a237c45885d101ea42d417a8ffe82eb015c039804100ee090c14d81c50592419a019c01900664aa44eb4033803200cc4ca8abf151a0104021842502ea2ac4370894b038a006c8434175884a204c039807700f21a74300862309462412019c019157e204c546807300ee01e4bfb939d0c46128c55889d70c02241200dc01913ae0ebc5074019803200cc00d868702ea05dc33a96cb2ab2150c5418299046619644d5837f03122a642fb947923f9062600c817702ea016c4c686752ab208cc4d58a01059a006c1bf8a830e1e16f401985430cb2192c11196cb05321a1c3a081892392246448b827f11d61cac2538a2a8313) (q (ReplayFast.packedGroup 6 0x298e20995ec92571c2449549d1affe44ac4e8811c949b087449d4a4b841248b2251ca4b272101de20184a280eb01dc03a8a4d2151003e09c800e812b025405b40338c8600ca29ec53d0ad1297e225817f089d29660249022889718f4326844a94a718f43268452949b09ec84b410b8dee1bd40854a4b8f0e14624ffc08513fd01fe03f807b0a3d27fe040851e93fb27f44ff9063040e42820d5c1ab20a501de03b8074949313c4659426d8c7a193c1364a4384b6098c32a4a418c7a193c1354a3f8c824d7a474c70511d22f5a51ec6010bfa343251cc6590e02520ca5c4a378d424382518cb6106e62c12515c037144b04f49164a21857e0e1a50ec65b0cbe5e4a50bd7810549283e32d94bd141d285698b96b11be1283e38586988b27100c2c94a078c022d624fec9ff13f91ee634e85c50c321ee2500c00104ca389478b8f2709b23ba2085c10b127d06ae81e86a120b501e606f81a10fce1fa43d481ab00f126ce06f89b286cf0d9c0c2419f826e29bc0cf49ff8416080c104831720d927f64fe8317862e270a4fec205041a419a4fdc0390b9a0fb4a7a49f98fe6072a4fbc0530422021a4f8c0372a7d27be045961c93d30fa41da49e38c1a18142ff8dee9277013c49d49dd80a6021a356c6ad222a0f9c88646ad87e20f8c88746ab809e038c043401787fa005a312c6ad0c4a1aaa4ebc65b0dfe31f200bc0eb002d1a5634a973c87eb01541fa80868157092c05543cf84960f3a4e8c025016d1fbe02487ee8b27164c2904017802e56f2189c5c90dee074c189412d809a04b208bc13d022d001691a8005014919be33798108d171a2c62249cb829a14824e4c35111e1113e31e864d089d0c0e01183030df5271612f96c29387270c4e2820b03fa426a4e2c9c3212a080485049c383fe08341049098937f050c52549bd829a165a4ddc4e1286e514c1e5484797e630b41bf8b6a8f9f5cbc1a887cf108e0de24b8c2dd12e11cae3b58d4a8e531cac27f4463859a0dc423196270e51003e13b800e933f08a44cf49b381a23f622c8c5912785194607484e68b230f4c0f980870bde088419244bf844e12fa12ec6690b2107461f9820d0e6a57020dbc25d036e0742183c20d006e04fc18346478c8e194423849af806e55024d6c1b50512014c200917d04b22504ac149ab8e7e5f6a4d4c081201126962b688b6934718f43ae48bb91762cda49dc0e5010d24e60288053064524d60298215010d0bb609882ec8783566cbe283c0917715b459547558922122c043468b985e15b461146578e1a1c44626433b841a050c934833a81eb03d445d913689b3093c1e7c5cd05490d3e46f8284866301fc04282c880b73084593805b190d0c261e78030854b195c1a78b5316a22c74384868b16860a9457582d5067a4e943c7830f06225f4c8be810d121240c4443872f21de2cb2152c9a316aa1c64384893512720dcc11f875515aa242c48488cd11724dec1848b4f257a19fc26c873923aa5e6c39b833101c20a941f792ee8613268c5aa871912765aac1978343068a1ce4b4b895d0bea0c24596468b869e2d4c3458b390a9e2c72345cb43069e2d4c34594d1161d1a2e2a98b1c8caf453457f434f96860d3cb108b0e869f268c5aa8741163a2d4438c8703168615943458b39081a12a42a689a521d21e34bf18b4f22c23e4c87186570cfe2bfc1a6834f293926962a6878d21e51a2e3458b4293474e443c38b4286c308a41bf836089b317d42fe944116990dae38e88c511724e7c2f184d90e6d05c6172817106d5268638088b11172174439c81bd065e0c3a4cfc68123e526761d792d52775266e33290da933315d44b446539f4a413c21890548c6318c4329894503e2584a4cacae706ea2fd24c8d73d153521961668864931b15b46d7423783ea08da401d3f118961c446ab439b88020e6c1de41058a8e041408e44298cba233421488d286bb0dcc1ae47c185aa0c3a05ec037027a03743cd400f83fa512c3e080bd001a003c401498981f2137c091423b819e494c9e542378d26580c1eb80cb052e08ec11b8979006204ac91f498786fe4efa4c2c217061d259e1b98157007d25860a39570927b103420a85512989083e1079738926319b43c586c29243049cc13888db04225e204bc097016d08d611a80ad02ca4aca20fc72d0d265cf48fd83db026207cc20f894f0a0521de14d969890571d0cc0546cd816a5b3499842fb8cce0bea1b7c7090a9e0dbc335d31b21d5094e3308253126118a601a803b0a9a103432e931506dd174e07482c88aef12142b185b481fb221c07e42fb806a00ec2068551087d08e617d8a3d04722a742e98aa30aee29622e9c239153a0bec51e855f21d22a4401d8a77152e521445888df0cb2180401c87190cfe5f7c31442fb84722a7417d89f70a9a2964b1089c285f727dc366898514ee1c3c2de866b11e20b343a18039007600dc254972b11122214446928310a620ac2e982fb0e662a5a408c03900761c3c2ea466b912600ec49e866b130a27dc25487112e562224941913714ed19ae49e8239153a57644e1866b13ee08e454e8035007657644e1840d087e21c4443836f0e062a5a366c239153a57644e18035007229dc44889f686df12a4b9542d785fa4a7c12b4253a4fa0b5a11cc2391522094c51e89f706de24f440886cd13852046384854f0952) (ReplayFast.packedGroup 6 0x12e48a681850d6202740938193030e0e2c61e879108e2251c46796c30dd21bcc323802703ee0c9204ec187229a5eb40ca845d08d611949fd809d0a8e19420aad14d002212e40c7819102c6059416281790a020d141c3838b06460554b6182b703e231341848a62858b05940b18191229a062c358853f0d3a0b14230833d0d5d14fe8a685f30d7111861918a9729ae1954230894514b206d43e08ae90a7d1ac65f883870d3a0cf41a186af98ae2ba4358450182f20d1454b8323070e5b0c0748211082619541644345867a2ba43b5901d2846400a082d02d1fb656d4820407586e632b46118817185d00460829397097200440c38345032601d45f8825f052a105a211c38520ba44640a28c6c882f468c0c2407585820e1c094831b00ea2f6c5dc8bd90db62f121a2c187272e06542358465082e0b04b628344882f06549cb8bf1013a290c1c28f96868b224c3b58cad165900462b5818f032200449d2833d18fa0e1a008c01111262d0a008c2c1070e25d4160838706860d143b5868d112605e4058848d2bd624dc6568010820b05a428086af030e04145f88417084514fe86b9041216643444d9853f20e91abe0b489550ad61aba35ccae90d1f1e44871453f87de26fa280c50102d2061c4aa95690a7e1a3a358d0d7208224b4868450182d21ae225cc5010a3a12e2211c4232d8512e628081870ad6163c25c8b4324c232cc2a3c63b1476032c59644b99512061a082c74b030e06142a386ed097612e41b48105274a0cf43e09031070e06d401880af16421e42347c68d0ed60904587863b18f62cac4b6868f05724feca7446afaad212e425d81870d7202b4018862f039b0cf40e687c08cab0e1c1c583230d620ae435791910ca91ac61c386b107151406280856b02ce05a4930979116852fde64c8caf0a9e31ea5a1c5f30c5d1cf61bf873c86cb32bc6218deb059a0dfc1b24495942629dc57e8a6716860b341bf836506e612525a4ccb106e63112280c56b02ce14040b481911692498451d85f2969349843178a3b88261a3451d866e86cb36bc1b28d8495fb310c6178551180d2ba65748b4906ee2bf2574cc4317ee0dd45744b4996920dc46574c4184be0e1a317c2410ed62c3c0c496750e565824656862e8c771dac5878c7b06ea2c6a280c15708f205a4659926118820a643b58d391a5a3544b048d4b0c7619fc2804d03ac1231ec6a78c15195a33ce38582cd087532ce24694d6995b353c63d8373182931fe63f80dd2bc91de63bc8d409953120c5ac4c7d85821e42238c2c708e1233e07486af08e20b0446747bd81a21ef2246c0eb091a2d62636cfe920662d3482e40e3807648b204ec0c901c614741918211152e290cb6182c9013a577254bc6e9152d315e24684932329313624387908023400c7ed90d72082432c80e80d107ca1384008447188261a3433782c507ea11c2620c48717e130f6a6b8bf496bb2d741c34bfba0b23f340b0c16127252fd63c8838a97e31e441c64975831604044ba4ac7891a2b1a5eec37f22cd2f5e1fe845297ab2c0c1bb8bf89737008ca4649758316515c132468f8d1e25d25ccc373047d2e5e5ac838696d70dd41bb8bf096431abc467c2c716411ae6346841d0ce2233a35ac6b50d720e425aec48d09262d661a28343010d2d561b9837515c12d4e38c94cb0e712d4647886a71735298659b92608a7719fc530853a969f16f43a282cd2d4a44da432c74510c91256385849496575824595435b86b623aa24bc49d092e021a5a6c0d12b692c8635880968e0f1c1c363498d931a37aa534d4eb196127ee3ed8a188c2700044fd86131de5069e53480dd034d1a463368690956f2c8455b4b439bc636ac2a88d049673191431e8de90d792cde00083a3016a294a596c76b161e31ecb048d51165710b45d44a7794ee31a2592c40708061b02590c40708061b1222ac3ff08a92c7e00083ed07c23df258ec13103da0c8a1c7c343071d2c3e3b58d4e95ff1cbc8cb4a9988622a62575c76f2b9d0aee0f98030856b0ad415d8086911b2ebc12e8b20864f22341934ae78e821c7c981923c95ab199c2164ac78926021a122d13b130d01ce485807304892b0e663837f17d12afe00083a326d63b847c18e3b2b623a8a55cc65b2baa2172558c129018233523ecd13f0ad1004647080110fb12ab63f2878495571f8c3f287d3246a50840914aa581f2544a551c29b16112a864d18a9f1f2925e64bc8326953f23549304a9d8dfe475224ac67f09292a661f18a98815703640554989828a262243bc13702490a2e32f8876813b02741454a49949211ca0e4c1fb039105de2d681768743106c1d048158cc6205213fc68104fd126e381849a953722c461e497b8f1e25ea1e2c0d707892a6606d8dda81cf1c1407346d58cfa1b524bac74b12e912de2ca84b6952f1bcc1934a93951a2ea252cc04d14b1268e37189a295234cccacd8502951f444c85786a1223527f637f8698862f0c5c4fe446fa4f2165423740038006544a546cbc50a9e2f62544c0b524c111b6209969f08d929cea4485d0917722ec5a5428b8516464251eca3d14e52a0e8e491d1050929f66858cf30ada33920d3d5e3034d29ee8018ffd05de3fc253cc037254929de64c8551195d29ce68c8d10877b00b41de4a6f881a00fa22ac40308a929b62b1851894cf2f645e28551172d)))) (q (q (ReplayFast.packedGroup 6 0x3c3c055824d285a49da499c6f7061e1fec50091a3079e24cc3508abe8ebb000401d875c849309241268e2082e717242e3856902e606024c6d3fb149125e6a99826892eb000401d809314491d76916813d028639b2134c64f0c7a09a400083a30eb9038e0718000833b22ec680819c92db07fc0fe8f128c3f3b04594861f05492156136885500010f3e0008e2b1dde0f3c7aa458d8dd61bd437b86e30ad2163414840d981263b1406c8e1e92a313142658e7a927314f40be8190908b0004aab88451d6524de2e49400925b024c76a80e11d89243e00089b913be0ebc50f46ed8dda0002137c00100761e9491692351daa3a941378e1e91ff00041d18ecb162238acb988eae91df3b040fd8ec291d33bec0fd8f10919f3b2c0a28f4c9043158c9fd47fb90422aa41018eea82771fec09d484b90963a5476c48bb809a011c72a489980020fa41f58f7e886f3a1421b485d80020e8c5a348559d823b2c70f84d91dc1212e0a381451d8d20865548f1282773b6409d8e86903b012c0248e8a8f673c240fd8ef48f2b04a40608e0e802314640084779a32e1f04191872d2f5d1d962f08a228ec704a452b85f914b51d7659788ff054913ce322863d09e51cf6322863d0e7a1afa09cc75d1d8e04e4743475d826e050c747473d962e1b0a107c20f064513ce2798b25139512262448ca88de70f8c1e3932d08fd1ba637490a28ddb0f841f58f768dd328dc86846b98e32526c39d46b198de348c1bf8b9c825b080409646af943223bc4a1469595462e3a1eac20d040e41a2018c031129e0f52347c4fb00aa2542345c1290182279c4f58646800701243f187e70fa6000c3d4468582621cbc069465588fa0fbc32a46498e5e192232ac3e907e24402324c13127a24712323c3ef0bd119061f7851080af19dc02b44d789ae5d3a312c2990c4918ee1bf8aeb2f6518c614d8ab88c5f17d415d88f08c2b1964539453b895614ea2f9c5bf0d0a20aa2a3c1571279151637f870b18510aee396897d2afa0f5c15d453f8dfe43aa28ec0db2b55125633f849484ab197c14d822504a9144e33687890eb914063008a3889db16fc57344b98a0e30ea256d3052e511256390856d25c90f0650a96b487330e641e042ab8c2a0aaa246c7090dfe320a11bc72d046d121e2068040890719f42fe97370bc6076c1e1800a846f1a5411b440fa23e103c91f44718e325ed2235c2cd11d111963ca884a88c3170425688ea889f5cdc13a96b688471c2c42a440f823e13b21e9c60127550e2686e901f09be43921b2c2370c610d161608388864f1a2439686152bd60fdcae142b98572032c8b8828d22de2b1a184c65b0dfe19fc34c86c7121624248db88b906110c961bf8a5106c10c262fe881d09b61cda162c70b13550aae1e9897c848b0dfc12288e685531e7c486885c81a75a14193400f81a6003a14ec6410c921af2143c93912f1069e01b9355050d064600083a3089d04ce06c8209026505861fe933282ab02441554133849a1ecc26140bf8cda1d8a04bc2d50621009e4e2825f004e57fa03ac0e91486025a008c075002200041d186e30c7a1d944bf8019030a061c09980bf08961514195893f130604640098ae91e9a3b2c7a28e931bae3aba099ca61015a3b7475d8983012655ac74f40bfa4c24fec76e8f871d76396c0498dde80eb2354008c12901820044b0281328023004487481548023004428e81670023004405f80750551004600881a7053a05840c842a980225d5214ec01100ea22040c241a78c76004403a9755030e02d414e407582d201d405fc76b026501d605f80750022069c0c880750c75069e31d8161a1862cb205fc07502d2055c57480bf14d21a2c45d82cd044e0d8c3b7890f02c244f46f54161a27a497205fc0bf00ea2ba400890d92086058431741918f2243920b0c69d090e24b486940bf80ea2ba40b48157002202fc534868b11760b3411383630ede243c0b0937724bd05860b49260817f2ba40ab90df2086068c3f1924714ee284c574916314ce032c7ee80d1017d01d603a8161016a062c08d8677016a50d42418489057e021c0e797ec82c305a414e41339a5a35442b68d3880eb058c121816902ae00440d38425016a4db40c5811d026601d4534868b03220b34154904102c23eca154ca9306ca08a4681854f1ae236c4390815e80eb2fec03a904302c23ed203accad17ee2a341b280751691069e3b581a683ef136c1f2851083231a2c53482c50321069e0b48157002207dc0d38a6914fa4e5c15490d70d1e410434e82c1125a2d7486842a99426299c56a8364834f437c86c9043142629dc57e8145034e4e5c24a41a783461fa441082430d3a0b0485280dd034e31fc15482030e7a0d920fbc19103ee29a434582c586e626320fbc2c520b2445c0fb81a30fd220843f38899028a090c34e82c1215e03740d38c7f0552019c10583650a261bfc5a4868716a50b1653b8afd06e60d949cb8a66853b498409482410ed62c3c3bc86db1a5907de3c8911c8323361464583731845004600890e90ad6055609480c104821cacb048d47020b1c04300867f15a60b8c48c832f119a103a04ec29d2ac9004600884b9229a05540c286b1013a064c08282b908462fd2082c01102aa12e48a681850d6202740c9818703220cf4328848d15d2435c82089b3028a04120c8c01102aa) (q (ReplayFast.packedGroup 6 0x297c0428407164a15a40e985890f2209a2056c0ad070d042e22e894a815b02a400c817f12fe02b408580d92a6602ac5008c5108b2291c37680e319ee04ea085c3870c7a1914360864f04d61baca998a01146e092408597830f21042e31e86450d821f545a240ad8b8a186405680af962e1ad2056c3870b8a18f4327817f04d605ec326957f07f6291c05780ad143e04ea057c5c90e260cf4057820315d23c5a057cae91ddd02b644c80d904dd027e4c1845d013d02ae327863d04ce00041d1861e803302ac31e86e30ebe1e2c0548019015600849a985670c7a1b8c3af9265131a298a055c019015202bc27980ab01de290405689b281df1bdc2e48a4303ad02ae00c80a9015e13cc31e864501562c9400083a301de1d1c0b940ef89e254440098b1f02fa03bc09c87fb0eba3b2c7328ea5034e3b1a077c1530b2a1482057c01901520e1c08580a900320e343c8838702a6164c0578939030102be00c80a901de193c31e8267003202a485d80af1319042e49b8a41015a05f485d810a81df100ca2640ab8152006420393630619006600086f70b8a172437184370156008400c831103ae55243fd91db0c320a5c4a180931f163a041f584c912ee27c200cc0ab004210dc07780010076191432786e302aa24dc00c84590dda291c8ed845d052e0a4c0498e6b24590066055802101de05542b386450c7a22643608297003224dc322864f0b8a17240c093fb05265a44735953106f10a5e42e893f1dc1055632285c508a224c430c40ab870e0a5c21b80a900020e8c322864f0dee18f42e285c902aa05f429e893904d60364212845908ba24dc523831514020f3c3a382932d2239ac05583c10c26250c49183770549055614b843701de02a40c082ff08b2111c3768a47032a055449b8f89048602b4173954d2a5e0de47658e650f9e3a920aac69d0c9e18f413393fb225a39ac1bc8ec51d4a3b3c0aa8e4486f310dc51d42ff81de02a431e8645052e1b042cc8790852f03bc05486f708a224e414b83112a0e0ac6aa48d8a852f0cf40c080a912fe193c31e950704ce0a5c9fd82b1025602ba14bc64f0c7a099c57482fe81df191431e80ef0353171430c873d0c8a18f435a86c2832b16343c841338ed627ac13740ef8d7e2962054c0a90b5603bc099817f0716208ca9984d881df02a409988230b5618f494480ee82eb10dc4744133815216ac09981750e7a0e420bac5ab0b8a18640bf8979072104ce05485ab0c7a4944077c5a70b562962054c1330322191405485a9000218f42e280ef16461af47cd8f851c7a173c21887b2826705fc05485a90c7a191437b85c901de4e3459183150d7a1abc05485a90c8a18f407785c9271a1bdc18a8b230d7a3d6407480010746330410e81530b2e06742b1817d026647849fd819506360a5a099cefb0c8a18f435e8e6b1d060bd44ba89431dc103be05485a9071902a62b18899000217140778a6702f604cc0ba848103523b5470f88551d4a3b84218887f011a28f412180a88353212c0ba88990dee024c0d487e5246a210447f837910fe0c3c8d181951a02272c512826e86f3090c421884505ce3874716835106f11206a99838509b105d644c86450b8a46f430c8a650b6e1a74b3888d707f621fc0ce81751096288c51c801311de09ba0baca6507f606742e291bd0c8a1864b38887f11ae1a7444c8cf7002604ec13788ef012600041d1826f090206a444787e503f648d47118ea902ea3c22261c89900020e8c58888cf09010f1642a800107462c4446789df13820f12099ca6712fe05ec07785630aca294453984c31c3e3b2c75287b91d8a04cc76344c39096193c31e826b125a22640d487e5246a271449497d1138609bc0258e231dfa130c7544929909618f432286c10c9e09ac49688990b8a17248d181d7062e2afc534826f0782250c4998373125129cea99838d0b3e065c14a91a294d3226409d8abf04de173c53f4a6781de298e00c818094b300041d18acb14af24fc50c4a518c8a18f42e2861918d61b0a51cc0010746024c240888f137e3cca512c00100963c3c77f8ee7150a3c2a49fc5c52a4e2892077c56300021bdc2e285c902fe05f451c80ef237a4e3418a878f070a55244a18f8b1dc23a0404984c9022d03be2b1817f02fa28e42cf8c6b01de11ce9fd847281df24b40bf843702fa2264327863d048602b4133893f2a9a03bc050838702fe3e241738a5114ae556c73287cf8f9e3b3a52bc001007648b4a6e804b1cd1294676594dd1ce1290e49b831094730e34521838b27f617249c68195086e226418d953111d10bfe0008ecb1e9a39c47578e5109920bfa474c00100763b944748a38948702b449f812b021528ee000803b1473024c9164a37832200041d185c51622277c7aa87b3947a343a240ca3711de06a43f4886909021eca51bc001007601a4916888309023b52512c5c52e4d17a6000803b1f16397c02385e8944719343278a1f9306064c04f46098c12243a509c43106a22bd24f3c4c51f191fbe26287ee92a3254400049df80023bbc2e68f549397272c10682011dfd272e79c81ff1e1d0f160008f551c563abc1f683c4938b00047a48e2b02ea3aba057c0af136705f408549abaa6605fc26cc26d00023d647cd8e3d09b23bea14bc6450c9e4fec14b8650849b3d6474182f51df502ae71d8e811df2) (ReplayFast.packedGroup 6 0xfac26281450bd102a603280ab0b4a011c0028001074618f4917864d0dea00142a085c50c3200040578f8b098a02a2055c0470b8a186400280010746112c9b580ab078603640578ee11f163e0c04984c5085e337c66b8cd919b626d466e86ff0e3619f42f188c3236e22cc47e91ef137e5ca206cc0050dea4502055c00500020e8c22580470b8a186446a80ab015f17141e0893f0b9e154c2a78cf4815700041d1936b1dc23e2c7c18f7d0126131421783930762216c43d8654808f01c40328005000200ec37586f51dba3e1c04983eb028a02ac2d280af0656116c1fb84fd0922396c0a48087008e07e491640af800a3e3c2e286191f223e1c37586f509f23de426d8ac48157019400285c50c323e443c383bb1dba3e1c0a2800107d601c41d1844b0b62173c2b580af1d3e02ac02483c31476278c10087711bd902be00291a305ce024c67b8f372a360cea055c0050b8a18647c886eb0dea13fc20c953a813f001446a40718b8a18640328001086e01c414b8951127e3e2c740809f0b4a3e640558f7d01520e4c26d842529c502ae00083eb01260cac26a945881533e6432686f5000a15047c586eb09f23df426d8cd11a56154469a409f8b8a1864002807112a224fc7408297012600041d1844b0b623e0c2b5842f19be335c66e8cdb0b02039c08b4065800a16e4247806480e3171430c800500023e1c7c88e7d099224fa032c0010042279c52b4021800a3e5200cc05100aa01bc00c4005800a008403680710a460014010806f00aa01442e28dd514361d8c6624021800a015402886eb0dea158c01085550c721822010c563000a01bc02a805100e2167c2cd859d167200666ea8007121e33144f985cf150d001e6ea806f00aa01442e28a2715022a546558cc4800b1bdc00c8005000e05ec032802110fe069c187888080cb00643758005000e02a43228065196a02ac41189fb013e087462b4065800a05fc03240ab8d76042a04fd50b0251001e0038021000a02a431e86e3013e159c0bf817b12fe1d7c0558cb50f16000409480c10fb6352c5588b1b13d6351c7938ee11f160a841d58145147502ae06c8132813f0554003c007000a02a404f80ab2a660e1a055c64f0c7a09ac50083cf049204a40608b1a813f001c03284510351019637b86e30dea0064375800502f60a4405481910ad1001e0bf800594c602a400285c9271a001caa486f7062a362a003c6f70dc61bd400c86eb02fa0a4400280a9000e111c0d38568800f02a4002817d00ca17249c680070c8a18f41c286bc80cb17249c680070dee0c54032954912863b847408ebd01265cb2032c5c9271a0e1413440078dee0c542e291bd049a362a002c0010076193c31e80af013e09ac06c80ef015628041e78249054a001c1f685370276173434e8e211cce0ab409e881f000a543a003c24900023be47408e3b2792080c003813d135e0eb4032409f803202a437586f50c9e1bdc371817d0522027c07180ee813f1bdc37186f500321bac0be8291015e027c05486450c7a05cc36084470f1615a20b9c64f0c7a099c04f80190c8a19340b9954b088e0fdc9fd847682e7027c327863d04ce006437580a90c8a1dfc3c8856708e5042e3bf8790815f027c00c8451015e0e1a071c021242e15a2057c5c52afe0feca9a409f8152191431e809f015e1afc13480ef148203ac223807714b102be2e280af0c31027e322863d0d8627ea00cc01902ea208c22c8b1f033a02a40b981d7196a05fc0bd884b02161aec136887f048600841578195156a027c21289cb002624440718e1e84db05cc0eb86f7061e2812085c82309b2500c3db810a83af05cc00c81751046116458f819d1416330c0eb86bb2a92250c7708f391df2024c102875c83af0e2c0b9c01902ea208c1c289ab02e5027e326864f013d05ce00c838502ea069c056882308b22c7c0ce80a903ae12240b941d7904617249c6826911ae4a3c1bc8ee4834f18f437181a682eb006405486f702ea008443f81d7061e281413741d782ea18f4371875f070a00620bac97f003202a400083a302ea075c137817f02f6297c136940310fe046c3db82bf0ad2252c00083a30b0e119c28c840884db00041d180a9003225fc0ba826f14be05ec0bf81d704da1f6428c426d84da1bdc1878ae91eaa0f541e241d78c8a1bdc2e28b23237a1864532869d2ce2235c1fd826f10fe06740bf830f15d2075a137c6f719860c44158417592fe0064054817504de05fc240426f870a191431e86bd04d20cf4a0142699f3600041d186f70b8a2cbc18a824d188d05d600083a319821bac32285c5164646f430c8a650d3a0fec0ce967111ae21fc0ba817f03ae40c457441d79d96024c26141a7870a1d7a056c0ed0806256200cc0a9003202b4010817f02f6159c0d38269196a1164376826f1096117406c8001007617244a588bb0232075c18b922d015509be37180d9004254cc50083cf0492476c22e813b1cbe0a9c71d426992fe0364010813380020e8c2e4936b04d209bc0e981f926c6212c099426f8c7a191436086f7140228dc18787fb0492468c09d8abe84d318f432286c1000254cc5008a37049204ec7b28f831c76284c75e41a7815a055637185c523b6186209dc5c5054a32ac5038b56815b0064054800107461914326864f0c7a17240bf817b04d602b465a85192aaa))) (q (ReplayFast.packedGroup 6 0x8a42c18d27036233c407d970b1822055c03741b18cb61c243a8890911721da425485070e3a5a5c65386cf065e17d468e80d392fa1cb41e183d709d6047c06940158a9615642b292b7229a0a942b08be32f1a15ac0ab890b12125c2c0cb819923ba221c09582a7002a06c4156815902b60ac41504015af1a242c5f1856106de103432d8bc3192e28d4340822902b2056c46985710b82170c00a42adaf1a24245f1840d036205640ad82ad056322e43b4888706de12a487785070e3a5a5c65397fb1b0208349a39464855b2fb43408229088237f20d8c36f0e1212a420689b1199a06c465380c90c5d0a9e04f8047021a37f48778d90854b10342a585590aca4adc8a6865b190e2ed4b1e822902aa1d44485858b1ab50a8662f837319990a5e0b3819722d24dd4bb542938b064bec92485b709160e2c1c682b300850a463a681672d0245a41b6838b071a1bbc37c82e50ca2069c0c0427393b634cc0738d2e83634b4448488b9110e242c46689030cce17f443386cf273e5ca436a95d32d6e126c0d881ff0a1611ec13992f084df1a04318426d842e1d52135c4a50a8d01d6b55807505b509a62fa85fd1c0109662c1841b06c90936826930c80eb128424f8b588003000403a424980020c0a123c0011735080e00089ac83d7000412c41d7800207aa0e9c0012bb9070600084688353000422f41a780020c02081c0010205067600086fa832b0d1c1a4895c83230d1c1a4875482eb08a496c40e19172196c384867d2d6e219c36797290bfa07f4025850b0d4603844b041739d6a219a0aac6ff0e1235b20a3c67f0d06380a09dc32f2e5104e643c847e805300a4017842111f504ce12381de822f470c23840e78dfe43ac48488b91216233432d86cf10ce1b54b5b9729009607f423d80e68217103432d873f21d624f49b3890a820f12b407140ef8dfe43ac48488b91216233432d873f0cfa17f436788670daa5adcb94836b0a1207fcb7e40e38e36038a073c1470c8d038e33e8b6e81b316fc2fe846a815f510447840ab831243aa054c60129650286b758542813f0cf404b40939c265b046b740718ada14ea037c37319e501b6343863a80cb1c3c5a7405382622bfa028c5a71969013e2a891cb244a1b2420686d32f7614ca023c70d102901162b289d080431a4c2c8401f828a14d200ec0530d6d0066036892080270fec2b9400787ca26ea002c669097d000e386899c80031714001800700a60154037800117ce296a000c007000617143b1800700de0144751804f1cbe04dc02980051f22015458f8013008a000401d94111c76028491640078006001400083a30b92001c00c801d0896100c59b9555003e4d8c2918e651576074c0a984cb1dc20c4c2fd8f7b182d007e002801d00020e8c59b80070896100c00c80030b92007c9b1852303a6054c18995490cde250a00fc09300024d8c2918abb029a3a0475184cb2b150076001801d0b8a1e5200ec019000e000c00286e30a324d4c9b18abb003a3e0c03b91430d22498200ec001085e2ac200cc005000e000c2e2936315761e547c84007800617143ca8007000a000c000803b1f223b847c5809307d613140a28d4713d6235400c8a6128de48b42e481f90382074c77c4019800a360a003c00500020e8c2e286190cde0014001800708a22a82003c0050006001c0aa8a9e800f000c0028ab1113217142e38edd1f0e3e04049814502aa001cad083fb244e1354532957f1e1a25b43454007800a0004001812901823b747c381451ef2001c287889510c656e2003c003025203040028d4f0002351c1d28edd1f0e05147bc94e7086238dc3808419020e48ec9658d388007011c00180070c8a0154326804f0b4211da003c06f00aa014400280010dc637540328007093200844878cc50032154c1d785131515006600f801d12be280c2fc89f4800f0194002806f00aa014c028800107461bac3228019000e294c0508071127e27cc26293dd132101c658f8013000200ec7c58ea30fde3df2032cdd500de01540298051000a17147c88f0d1ef210643b240478982000a010c05500a201bc6ea890f198a014c2e289cd138e01c428393dc8007000c002878d1345000e0328003008e008404f85ad0c7a191435f80ad0806251c37586f72465027e0028001074618f491785ad0b42193437a80050a8202a2032c0030b8a186431e80470b5a2c8c9284021808e000c2d680208007011c002800100760e8c322863d0b8a171c225800300ca4dac04f8c8f07f2376406c8517002629240558ee11daa3a1c057842f08fa012436088c9056a21f40728e6b0f52256409c40ab800a00041d1844b1492004c9b5803b0c8a18f405580af0d82232415a8d0101ca39ac40e8959027248b2055c00107464dac7c18ea3085e1faa04fd53500ca191431e80470b461af4001800500020e8c225809f015302bc50c4065808e2c8c5284003800a011c2e285c71dba3e0404980651f2202a4a9a8c8f1bb2135474f8137034204dc00083e9012617143f4800310d2278c23f40a9800a168c7ca4065800200147c083e9012600ec2e28619080e1a74abf830d1e6e07e410a81431e1a012c8fb404780ca1e3c02340718b8a5492023c065000a0004375864d0dea171430c8071008e02ac2d2854101520cac22d84d509fa12140a480af0eaa3b847c581f90126) (q (ReplayFast.packedGroup 6 0x9b6a77879082bf53bc6a8867f2c12057c6a7947506aa0d7448188dd04d9057ea778d51059a04a438287191ba2057cbd18b1b175222e409d426d84522ea4111867f2c1244a48fe924b1a9104ee06088a928d25fbc6a5813b1a9105a666e8cd700aa180466a85650f1a5f8c08b912b0c86300458593b108c6318a02accd52ffa336a014c97d00aa0aea002cce5000a33bc3c68029000a33bc67285650b06032c8b7826080532e4c0148ceb04da300c6768169229a31920b4d4ef19e200146778ce506fe37440b4426d800a33bcbff8ce482d311d45864029800a33bcbfe8ce4800b33942c18ce5000a1e3c34b8cf1137245349d28c6514e233b46018b550e3208fc15c8b92800b33b46728697229a31940028ce319d626e437f802902d214141368c03013e334408684a90a9e19ac267426d99d6339434b914d18ca00a4678865b13721a9c5c996772436058c12c4169802a16c2014cce50d2e33c433f865b08f205a460183730d4e283c0148b9282d333944dc87bf067a0e1c1368294805317d42fe944119d10016a778cf10b1e10743a589b902d2501401497c709760d942a5855f172633bc343837f000a1c945868c0319ce1794674833d052a1a4c0f58386841f1cb4107426baf92156425d8369023a5de206cc71b01b109363e293ca838319a43a941b98e4220d42b684ab14d506c65f08be917d63f7c5f741738c96190c2b1922f29ca160c96d41178f1a5d02077c6ff2985034e203829d0c69031689482a6813b2dac57b837315c5026ebf2819680b31a5c00ac5590aca4adc00a914d00b2373c6e38ca30cfe15642b2856319fa350c2a5809b1af6027408b8bce813715fc07d981b11da04c4397970b186e026c25286f9129e13ec1968dcb0e220b341e181db03e61c64ac08dc0813b0dfc25387211b961c0ca7685071232245c8238f5f23ba23344438927268e23ac87782d329b901662b2801500b2359c25485631a4210348a68cc71c22152c04e80fb01a65c2c62c8ac302ae150c38882cd0a721c64b6c409d8aca005402c8d67229a331c2b18d211c2236742b689a50e421e7c48d8987022e2fa202cc1170ac6159402c857f303623b4098872f2e16192404d86f10df2253c27d817d065a06e422d81b50b6e0e1413286790381016602c914d002a158c2b2854b018a02746398ba119de34941bf856d0a0e43b42cf90f0813b103432e80ef092a28cc5178c9517823684114870329da5ef4b7089191b2e05640ad97510e5a3604766850b0a1a0274349827e81df19fc9868c9506fe2f02062ccdf1a6a10341264059802a158c2b28d291ade384c3d18dfe802b031400a85591b92016464f856319f234fc0778bcb022f045c069c57f01a623b208bc583036103be1bf8543022e5e32062c015229a0312069c6f90e5e04c49ca82a4818b15642b1854b018a03bc38490eb1216240c8db912901a615fcc0d88ed02621cbcb85809b0df2253c27d832d0786076c0f881f30bce0bac4788bc906fe4722069c54b0ac61564077870921d6240c894890911721da40b980d319c633ec4d394ed0ad60dfc0d88b9481a7152c38490eb120644a448488b90ed2156406982731af209ac56942738a961c2487589032252269c135c56b03634924149812b0b56096490d40d381a635e42ad8bb681a7129c39089a7239215ac1bf8bcd0a0e1fc42fe96970bea034c5e4417398ce32242538721134e15ac65085070fe217f4b4b85f511e2034e19780d281df196c6698c7901de34ac2bf80fb303623b4098872f2e16304c04d86f9129e0cb435381f1174d03be4f089e50e4205cc5d38d4101de08dc69e417386fe5ed448a879d03aa43aa062c5590ac6152c67f8d450e125e3448488b9018a15fcc0d88ed02621cbcb85809b0df2253c1968dcd02e607cc6e140c58ab2158c67f8d452ff235f4bc6890911721da42c18dcd0a0e1c743f896970bfa17d419780d31b8501662b182910b3e0a5a00ac5630a96453400a80c504d6336c63784a9036233ac2bf80fb303623b4098872f2e16302c04d86f9065a055c1b9868f00b20d840f88b9c84d709ac40b8be302ae5c2c64882732cee2ef2139c7090952199c1bf854317c610b438c83530c5909ae1358d3103631b6c2a140c59a46199c2068d69199206c40628d9e836303ecb85896718b5031669186671ad21c242548aaf15663324bc68be30a8624240ac815b0a0e1c743f8888711723604877873b058a4a9a00ad14d002a06c432d854b0ac603143848751120644a448591b7102e09ccc0e865b0a961d4448488b9121623342b1823719da4c0467442738cb609cc2bf80fb303623b4098872f2e16026c37c894f09f60cb41e181db03e6179c5a88c0884e72e4c632837f29da33b2062c58319ba1b6c668981b0c9252ac06283d116b106c600a854b0cfe453420689b703622f8c0ab978d120644a4485865b2e1609cc153967705410a9e1bf97510da24722150cbbf157a2eea139cc93157a32320d8c67f136e09ac1398237036109ae07d88ed2e16062413541b18cb631dc5d28d3306fe1bfc9a194ec802b158c2a58015054233842c193951a4e06c467888ed02621cbc37c82a5929e07c419642a1a31e196c2a58a0d02aa35b43a8890311420a8469b80e711da04c41948d62854310349f68040802b152c2b1914d0cb600546708ba318ea) (ReplayFast.packedGroup 6 0x75619f81cf0f81040e081811c82d317d401440e381c653bc67040e399ba038c5c881d526e2318c0ee90310e5a336407d8cd1067a1c6402a97ef02d22c2c66f83750611077666e80e317221c643a0805503b607d466c9737118a245c34d939715a62c2c2b5865f061d075660080e31722075403a981d00aa33440b48a5d19be24543ce95c72b96318a0eac0e30fbe2e42071c0e300aa33743008cd681c7038c16a81d518c60dfc02a869d19ba1c64a76891719ae58ec4d041d5aeca038e66e8055180207540718c630d3a1c64a7687050c4608fc48c82ef2506335cb1d85d081c701544498b0b0cbe0a6c541871919b901ce38f837f2f6a246446691b70cb61a9c37f85fd01c65cdcb5b83130c46077414f83e512c1015602a807283ab0dfc1a2407399b601cc0ea8b9104a2338466f828505822c2c12e8345a29a318a142c78f0719094666d858500e5075666d980900e5045e1ba822704a101d61a28117229a31e403981d5050a01d208bc35d229a31e48748d411a7634fc3008073022e1e34609912b08c62c621aec073229a31e42b286971a8a01d41a6c78f08550d16a778d44850b1e3c69f8d41068a1c643c68d430dfe1d9c14287370a0a00543c78d3f0f1a350c6a086ff068a0a1438c865b0cfe0d2c1a68d3d28d21cb40fa8b1920622dac0e095c5121615ac4669380850b196c47e88f7119a1e7414295c705325b14609434d8e321bfc32d87390e6e0cbc98085bf0dfe1d0446f88dd11b623143ce91292e6e1a64a768ad303b60d3426b8323026234aa1a2c5f50bfa510469e407583aa350c03a8d3f0cb64e9460982cd0e160dcc8f08b19044e4fb421d407583aa350c1ae8d412a12334c1b9912f1212209cb558075065e19c44608d3b038a2c620eacd43174e0d141bf878f1a7e35040ea865b29da1a9c48c8c1325060a540de96ad1a750d161a28d3f0cb61a9c1aed3a518250d161bf8d4108e2097448a8b1906ba0d1460944378af6107a122c371048910ae2cf84218b5616a417f441daaca4d943544329845201ba17fc32905fd01d6194807484b30ca412c4195865206520c8c329032101661948058802b0ca400a40ad865202b2008c329002100c6194803085730ca415c441b8652125a20cc32916b110261948b9687f30ca4b3d43f786522882010c32900410f56194875487a30ca44cc43cf865231221e2c32909a10f06194877287770ca422443b1865237d21d5c32912f50de619486fc86db0ca44b8436b865225a21b4c32912c50d9619484b686c30ca44ac4355865225521a9c32912a50d1e194912686770ca44a742b786520ada15fc329057d0cce1948944865b0ca44a0432b86524652043c087065304ec2c19684862319645d541838622060a135c66304d50c9e434847e862f559ca0d87c2820b19640824315830e529c0c543138e3252c4a76431181d602da149c29311e10c3e24188c511be032c18796b7044643d2187c5bf0cfa17f424188c3118a234446f840b06650c363889756860715740ce40c5825203141818c5c84d712a42069318818b03141358c352a5a04a2135c3110252307440b8c290afe0c341358c0c861b03142bb426b983a205c4c5898f2f1a057c62540c58efa03141868c5c818b0c3c1ba8aef018a09ac61a855102524fe460640c5818a0c46a778c5e818b0c3c1ba8aef04d630d49cb8b7502524fe43c78c0d0a86103433380ab12160314481430f82521e3c3c38c5f061e150c32d842d2cee2dd2187c15702521e1c3c78c5f0a86196c2168b75061e5a84606430f84d630d45f18c1c84d709ac094430d8f1a04a2181c63f2fc50c06218851c85ff01642d84071881a01c2175c66714dd0b961cd824885b7490c3bd42a18fba1f4c44f87e305421872169d45315490aee09b93e4856b101449a42b3aaf200bca8242b1856234ec2a98db8856315448e7416b85ca05ac97a42ad8aa61d6a153c66703121d62152c48f0b5d0a8603081a0853b0dcc1ba8acc852717f42fb8cb684ff09fc4ca837706e62bea13fcca3167e0dc461b4273880616b4291426d81e2132c08a42518cd20704b17825082bf2424443890b23ba4a0c25485530cce1c241d793bb234e228caed93b7099a081c1f8857882771dac039c073229a31ea039c073182a0b5409d833d238a4e941c3829902be34b46a5960913da53bc6a880110f2219fc142855f11b6260469c415f8276352c6a38601025104eeb03813b00e63054b0481290dfe1c643df8295037a057c5d4837f04ba5ed458d8919122a0b040e792830f3a351c8f785d5267e16f42fa87952ea25ec4344832708562774af5849d19a9057e03990c3182904ee6a780732fee3052039c13b02be35441368d4b00e6353c4548ba906fe351c5389629163501ce0af813b069658244f5874f06e62cb4a3a91e100e509b60af813b1aa219fcb04812907161c1438c832f1a8e0e343008a4e82bf4e4409dc13b29de0d2cb0489eb0f16353c1b99475165a057c039cb1b00e6351a0afc2e72c8104eea778d511a96057c1b88b1b02521c6409d912923920dfcba9413ba9de057c1b98d4f02521c141b88b1b1a963544b0488b511ea04ec5d4837f1a8e188430094b682bf53bc6a88d4b059a057c1bf8ba904da04a43828273116a23d409d8b1b07a6351a139d12922ee2b4c2b5914702ae0d8c11393971635))))) (q (q (q (ReplayFast.packedGroup 6 0xdc416681c50cca1c3c17c82d702b6029a046c6071a4d01ae1b8808d08220d12032d14d00b612a402e80150e1e103433183af0a9a090403581c5097a1f2c4488cbf000622f401a80a30ad6141443a888b087205040328479038d019659e8ccf15920b3403280f509ba0742035d14d00b615341d78663081a017400a870f129225340588b3d00d62d92058c05d04822d8c2fa860116be1e34336928880d71d64175890b12124a0c8ee8887277610fcaed8141038602341f880db24d9017602e8ce100d6196400a870f016222d448193ab162a07d4bcf8d288163017403580150162453463a40b199c212a434e870f0b7a1d0c16680b110a506b60ed83c48163349c38d871d1a3a33c48fd83db275e08549d694aa80bb01ac00a870f0b7a1d0c20680b1095218a41d7854d113a15248d387f5116a22f4450888b2dae228c046810f00ba141c26d84dd0fda214c16682cf1582603a02ec0b10a9a0054387840d00ba11e4035869d09521fd428285490ad606b417f80c0835b12a42a4854d0fea1c3c206805d07de469c45e888b0282057628897d9112902c60358015030635bc2a888af164e103434e8893272e321c5da83732c7a08a4220406b802a05746b480e3035a35bc2a888af164e02c41b98c8700d61eaa058c551115e2c9c16086710cc61c3c3ac890b250647bc0de826711b25b7c11180b1176a17cc6b182ab081106b60ae8183a29a07d402d415d8306057469181ad002a34a42a788af29462c520d6d7fd1a45060e685815d8952005438785bd0e8610342a6889d0a92469c3fa805d116a22f41f788a111165b5c4518141011a043c0d6818311361f8430e84dd123a05720d6c015234e22f4445889d0a9a12a43878141116224242a487f5081a017423c83ef0a0a15ac06d8035035a06bc9bb81c7159247da0e3c78d261506be8d3889d116a2284b6b854d09521c3c3fa840d00ba0fbc06d81ae835b00548d3889d116a2284b6b854d09521fd4206870f00ba0fbc06d81ad035f555c3dd888308fd06b63a185bd095210341d78663113a152400a870f0a9a01748d388b5117a1fd41f7888b11425b5c04688a3021e060c3f081c303f222c4484856b01b6090c9bb81d9035a47cc33d83990a9a42042b283ef1c26141c09c41adadae089c0ae418381b60c9a00acc11184210342a6865709520d3c1b5856b002a22748d387f500ba036c45a88bd0a0a0fbc23c88a111165b5c45181412e5e1f34434847f01131a7417f401598220d3c1b5856b184212a432b86630a9a0ebc2068993132e16f43a181ad1112229c45184cd02825b5c08680f30a0a0fcc0ab972f0f8e1f343e887f7113e08f421c887111624eec103824f0d3a5c0428881f709ae0e540d78793038e022400a82ff0486060a127cc11069e316c61081ad12165e34bfe8c60847b3084608834f035a229cb6b88891146195c0a0972f0f9a21a43e483af0952153426683f31326265c11e87a50c0a11fa11ec479184230441a781ad121617d423d8c5b0d1a0d720d6c5f51842198c2a683af081a4a0c8ee93bb08724edc10380db07e2093c047823d285606b2127cc21075e198c8ee93b7081a153421c80db08f24a0c9dd86571326265c2de882b0d4a19ec62d847f23ee0d5c43d8c61246a0504442888711422424b438759049e555a0a0c4a90a9a0ebc451814109990dae3318c210a9a0ebc2068993132e16f445b854925fe32fc45388a50f3e17d410383f323ba221c4868439276e228c23c80db02821e943f981ad10561a9433d8c5b06bb0d5c0f48c6086af1e3433686bc835b06b411e81c6869f308406080c4868b12a411382cd05f20d8c41d883d25061e7c89b84cb0a710c2e38c87410c022a6c1a7430187d20c02092c7030e0a1c0460b402b9706008e5be802b00462e340928b7f17160c2c5bd85532f1a242444390ef021a027a185c023171a0c2c5c483450a9e53445c043458cb62e2c0928b7f0a0e1c74077860117090c2e0118b8d061623e45bd430b971604945bf85070615008e0158023171604945bf871d0f1a5fdc96f8b8916fa2e1425c8b7a86170d5c5c242a5ad2e4bcc4d2402b80561e1c3c68b8f171a0a941858b80854b00ac3c7857508425022015c5830055087e2a786da805704945bf821f00562e042b694ef171d00ae1b585590b6600acb4a9778843f2d9c10f82a517190c2e0928b7f102e2df2152cb7d054a158c2ac8b7b0ac22e02152c12516fe2e2c2d9826102a20a94a9696bd17024b345bd42a5959e0ddc872421f824a15940fa97fd0b66545c18a89ff0ba60e42092c125171a087c5c7872717061e042be8cbd0eed087e0928b8d06160d145c1866d2cce1e24944821f054a10dca2a4345824a2e342b28b8286172e0c185843711e10c2e5c18b8916fa04945c684b3170215ec5c5870306161414a5583c3020e0cbc324430b97161c0c2fe85bf0e321cdc47188f703b659e41659208824b2e0c5be8b8b068a1c641858b890cb61bfc26a92931702153c3a88909120622e4450912929da03ec098970b07022d9c0ab884d10924decb6b87d70fc62dec09281a30ac6405a1a2d213171d0c2e5c1857b17061e3c5c284d5171652045be8b7b061617d42fc8b868627153ca384309895615b4276423184625afa177c70d25a6133214fccbb112d09462ca841e83eb19d40eed7e30275) (ReplayFast.packedGroup 6 0xcae58ccf0a9e33249b68b09115e17d42fb80ae808f00fc8a68bfe807f0054001805b007e316c02e8af318c2153c0238b792d423112023c359018900fe02d80150952195c2de8743059a00fc5af8857156619941b8822700ca38442a78759115e05bc482806b121624241d6820d10a620344138733141229e417e403f80b6000c046962100061964166834b002a195c2de8b3d008e2d942a787591212240c30b9177007e055c03e970b166901f638e8b62808f0b3425484250b7a1d0c113807d22ee214c1b18157008e5c2c6d2871d1c25011e32c854f0eb222bc023890b0bea17dc553880d2882006c4b5408d80b60d2c00a865700ca2cf46f58b4b14ea153c023407d844e071432c82cd116a202441292a310224eac50482fd1592180c302811101450196001805d8ce6077202dc1f500b637ac9fc800280b7000c00a805b18b64db45bc805d121607a202ec681002a153c00180b50cae4a0c02e91ef2efa475202ec6010189016e00a854f0cc2000c32b82cd06e61d644819177007e055c02d96e31bc9016e00a8661059a0dcc32b854f0eb2240c8bb803f02ae242441388871216233400180b509520604086805a807f5c0c01f405b8cee134c17e83a30b9a06f4bc5826508f21892023c6590eb22424413890b101a4a0c16681c5044e22bc48283d314120bf4301860514f10056053914d00b6000c00a80b50582011a00acd69229a016c00180b526da2ed4b1e80150532011e02b808500fa102200ad14d190e30841b98d6d0c02275a001c01500ca000c4498c86802b0194023816b046607d4046854d081a12a402e85f5002a0b7497a815702da5b5c45380a52d5e19c4014884f1c21023e6558e08808f01940fa808d0006333c07e808d002a12a42a6806503ea000c66780a52dae055c1d7870f09a6011c43891dd1162242c04793ba808f153402340a5875e1c3c45388a50f3e4a0c443890d2776134c047c2f5054d02360018c7511260192001c06500ba005438785250006172c0468903011e33840fa8d292ec60dcc3ac408f811a240c442886f00ba000c2e680150386172c01c82cd00ca090c387840d0162029c254854d276e228c0a084cd0872036c17a83f301e61e9491a9557014a023c41f40f383ea2b22046c05d0006173400a81bf0b9600e403282431142023420680f3142203d4053855106e602c4211926b121605640ad84af022903d60798a11002a01740328003011a45dc2e681bf0b9600e416682430e1e16f43a180f501ee214c25784b10a5a149c053840d059a0dcc0588363121608b408ad1dd0f2e10e421f87b501b6029207bca11081a228436980a70aa202c429c890b02b2056c8ee8439087e0fc406d80f72aad03d60798a11002a01740328003011a103445085cd037e172c01c82cd04861c3c2de87430956029c42985510162138c29c890b0f5e05640ad91dd0f2e10e421f87b501b6555a079c01500ba0194001808d081a22842e681bf0b9600e416682430e1e16f43a184a90a9a22dcb6b885302b2056c07980f509c613743d7826b099a222444391dd12124edc05880db2aae2b243d840f581e6005402e80650006023445096d702b60564166870f0b7a1d0c25488530a9a10342e681bf0b9600e412180f504d613341f88889110e477448493b70162036caab8ac901ef1ed442887970f5e17741e540f5802a0174166800300ca023445088b70e1e16f43a184a910a603cc398805d07e60054387815d0282221c48480b11c2503ce0fa8064811b07d4166870f0b7a1d0c67084a910a617342e585251a525d8c1b987591212221c26687311a4d000e00a82cd00ca1c3c29280030c5608a40468ce1174607d4694976306e61d6448488272fe20bda046c08d1142000c115822d0c6e18ac00a82cd00ca090c02e870f01ea284450680a70aa20dcc058890b12124a0c41385d505fa0bdc1d2813f022a03dc0798538822b1e64a9140f58b7a1d0c25483af0a9a204c9dd8891197e214c17788bd09ba1cc443a888b0872050406d829f0c81000e00a80030952038c08a890301e9045600184a901c6198c2068a0d142212c42578015059a017438785bd0e8645dc8f980a70aa20dcc16c875906c624240ad882711820bf4106813f022a1f1c3fe87930f5a176c13e81e480070054166870f0b7a1d0c046800310a502360328015116a240c04693bb01eb029c058c55106e60a9a046cce100d607d4694406b859a0dcc9514003802a019402e806b0e2e01742de8743081a198c8f985d9011a029c1d7854d2776224465f8003117a0fcc26e88750872036c34f8138814f060c6b7408d8cc61d0c2de840d23e619ec00a88a1059a01742fa870f0aa20dcc153853904a6242c484815902b64a0c41393bb0baa0bf417b8a111ac60e9409f81150bde1f1c0ed81b30f2501ae166870f0a4a33840fa8d290cc25d8c1b987591212209c058406580ba005438785bd0e86453402d84a900ca27644ea8b1518ea19940e282cd06e2089c04681af2576282412b820b014601ac05381110f6a0bf417c8801105220940ac928322ee214c2ea948b074e1e5c3d6827501e906be1b882cd038a12a4387880b104e2194058c2f70e66349a051c22706e20b340e2866509521c3c3d487b5014602c412b880b104e219417b873314f103d62ef81e4816301ac05340a3844e)) (q (ReplayFast.packedGroup 6 0x5c1f08f4308b62d3472740018d1a385406e80d11e2a393c35984570001005e0098e910092016c52580171e29014676485c10b7a00e41f483b3086238a40078e6f13d2132c7a780df00263a440be8ead0ef61f8c3e982ba801f00e42e085bd02a2003c7a983ed0766012c021401782ee3d5a007c1510076003c00b8f4706a63c540288f2b1d9208240098e9101ba5612028c0171e8e17042de8039001e0ecc0a883bb00a203ac7a784351c51012e1398f56802f16f42e08039001e005c1d940439e8e005e218842f1c5205fc7a7400f80ce0fa41f08f471e86005c0a883531e2a101c0098e9100860ec449a8f2b001e3c02021c5c30b7e03ac71480431e0209dc12681e0808717ac24983b680733b2442c87d300263a4401c8e6f0096010c15d8eac80973b2442d87e50026588c74840399d9200e47a5885b0fca1dec76488610fa2217c3fc80131d22016c02f80dd01ae037c78a8e291e8e02b4089826d1e560b9c7a780a3088e009c77640399d9221843e880131d2200e473780f10992586a021c0d702f238a201cc03b10b23b2401c8ead1d92216c3f280131d2205e44928e2880731f4c0098e910092170c2e08aa501f2262427087931ea23d0c04884671c9d005e22d8e4e8027016c01c8f0100f2052c79e80631e7e004c0fc820103fa3d4c78a834701ca03a47648e4f1c5209ec11d401380d239bc01b80631e7e01e40a580391e02012c0098f4b00b6170c2e085bf03c6201c402886d002e08640328f1500863d1c1f787a7019a0fd4035404387fa03b4021406580f2005c10c85c30b7e00e478081e30ffa1f8c0348e6f006e018c79f804b00263d2c02d95fb1e8e0ff40218ec901d61e1471440178b8616fc01c8f0103c61ffc3f980631e7e01e40a580131e9616f477681c9048601941f783f31e8e3d4c1a982211e2a005c1258e2880cb170c2df80391e02078c3ff87f30b7a3bb40e4807900d2201c46588051cde00dc0318f3f0296012c02d87a7019a0f3c7a9860f05460192034c07900723c042e185bf0b7a03fc8d1945705ce3bb40fd941e80c701e401c8f0100c639bc07f807d03f6515c776406380263d2c1f58f3d00723c0402d85c30b7e1324034885f10c220143e881e704f6393c0c6806280f300e478080131e96170c2df8f2b03fe078c3ff885b011a39bc03c8f3f012f0fac03440799e5600e478081ff0b8616fc0f187ff0fe6023473780a31dda025c0098f4b100e232c03c82b31ea5028e2e185bd05e6072a046c0131e963cac2e185bf00723c040ff81e3100e232c03c8f531c2a01f479f91a308021f04172821b2b4901f62e185bf00723c040f187ff10b61ff402580131e96016c2e085bd00760fac3cd83b5098a3d3c0bf8ec901ae38a203cc5bf0b7a1cd410683f30c2101ae1e38f4280730c6c79580131e96016c2df85bd00723d4c39a820d07e618444658833067101a62e085bd09920ed201cc31b1e560c8418f8e150b8616f4035807906420c7c70a86e5011a01f401c8f1500d60c6c7958ec901ba01a41cd8f3e811b00e478a806b06363cac0098f4b00b617042df84d509ee3d0c02683e5079221ac431883123120b9c8d18e6f017a3b2201cc13100d60c6c7958321063e38542e185bd007201e60ce82470aba468c7768e6f05e604cc0e5403986420c7c70a86e5021201e401c807d9e860fec1ce407980f23d1c06f8ec880f3033409382b48073004c7a583e5009a01ac18d8f2b00b638542e185bd00d23cfc10187c11dda468c01c8e6f0f4a0bcc4fc406980263d2c1f2804d00b617042df85bd0076558c034882f10da21841e483b50a0e132419b8e751cdd01ae18d8f2b1c2a01ac102820902123bb478a81b5051204c48be81eb06f20e7a009c14d002601e4780831b1e5601ac10684ef2b3a3d4a03cc0131c2a07fc0fd820100f23cac7768f530e5e13bc27a840703ad01e60ff82011e56567c7a940139d92170c2df80131e02078c3fe924c80bb100ca1940139d92004c18d80971e5639bc0a6807d011a3cfc1ff80a30ef61f8c3f38863105a077c776805d00f1028e0a6851e811b05340098e6f006e04c4046804d29c23d0a046c07d00b6567491683ed1ea501f606f80dd1e8e3c5410883c080f35dcc7a9406b9c2a07fc1028f011dda0c7c190830280cb3c541c28f5680c7509c756405d8b8216fc26a84f51e860f9c1e440138026018c764401380ba3cac0a68e1503f208240ff820d040a3c547808f531dda0f0418f832123460b9420382491e8e3cfc043893b09de03a472780131c522a647a14063a3460174795805b05ce0cd441687e7034501760a6805b063604c48d18f0107be0cfc182804b00fe3cfc2cb8eed2b3e57e401d81fb1e8e01e4764405b8b8616fc0318ec9027a050c09b8e6f1e563a4418d91a31e0250742e185bd05ce0c140e58eec808f58e41bf86d70d961b4436c9662807f19f4a52401b8006005447c8240802b017438a805b008e00fc00a800300ca006c6678b8f199a153c340860106b22a74a598b09053206f4bf6401b912601ac7098b6317da153c1bb93772c5e006a035c60127620db4035899b16ca329c59a406b97de329c5e14065807e019202ec05b008e00fc02e8065a29a332202ec1f50cb245345c78ccd16121a5485f405ba29a000c02d8673007e0054bf180c11999016e023803f002a) (q (ReplayFast.packedGroup 6 0x486a046d00b05ea41ea045c5bf0d061c7c1ad88d280fb20e429783628037372400d8df880f3203c83582f5216501de2a7855101c501ae954896500d3053cb6d40678aa201962a980748007000c68a40638f22001a030c6650e0d017e24296f680b715fc01a40518b4e0162025c373000d004e05a801280871964185403b8e8a267a01cd81d04b1008616f8020806f049440140218e5a008200fcdff0036373a00bc1cd0ef1004e33b832d17ae4cc2007c0b504ca1b3405983fd057d003614a833d1881001e01b901f000e401c09a80f1001a437400b90450026003c1c482a12a25005e00690dd006e407c0039007002e433400f87d72871007e0039007006e407c09a87e70342411200bc00d21ba001c8038017003e131c871979d2b36109422190d507de517c01b901f000e401c3eb88e0803f00dc80f8007284a401a00bc037203e001c8039423001a43742838129001a437401b901f09c2433400390072f3a131c472959a801b00348228013003d003600690d5208a037c00f400d806e407c0039007026a00348178039208a06042238017169a3f8201cc00d000e0612006c51909aa001c8038037203e4114a128039001a3edc0be844521c6132c864400d806e407c003900701e2003201cc51909aa00dc80f8007200e03c409a81230fa61f8c822803900761e147db403b82fa02648714039a55241149a98077017e05f47db80d7003f00dc80f800705b6401a006d5130fa61f8c3c24007806e407c8228007205e04ec009956a800f04ec0bd9045002600340038037203e04dc2dc845d1fc206843f1924702f256447db400d803e43241ff813b208a004c0a88037203e003401c902e801b007c86483ff0276054428f80070b4243542cd90e302f23edc219904500261354006401f800e04ec2d090d50b36438c822842f07d200dc3f5901e800f001c09d400d806e407c09b81a124ea2aac81781791f6d001e8228013000e054401b901f21ca04dc0d087e30fca1f4c91a801f09aa1394866956b024240bc006817b02f2438c2da8fb72b0e16ec864401f806e407c00f9044800f00dc80f90450712001c00fc013033d001e01b838921ba411401b901f026e0a84552902f02f605e48718fb7124a035c555801f084a10d41f98007219255d487340378276010c86e94e10086437401b805121aa16d486683e3009a4114009814d0262147cb0c84072192439c01d8393009648b40a1813d216e401c18d909d2e0a158c0bf85e11f6e1bcc2188a3c80970834100804a80a3010c86e814d026257e2025c051216d004e06f801321a9010e01b8505027616dc2d9848f00b1004e06e80d701a2429c7db8fe1090a004a01bc037219a53848228043031e40bc8628037219a003c86e814503421f8c92384671fc20244abb80508087411485b8143006e4334007818f205e06843f1924708ce4f8c7f0403780b642dc021818f205e012c8039045027a00dc0a6804d001e5cb40d0929d0fc61f9c92383070a36439c86a840704360f8cb0f808714963f8407290a680b7010c0259007208a04f401b8595001e06843f4959f21ce04b4028c31b2139012e0c7902f0b2a064c8628fe100960c6c8d183df213a0b9c18290c904f6567c83c90e70b9a0c5a025d0450f7a42da021d045001e43740a280430292063c0c990c5205e06847f087e30fce02ec923882d04f209ecb0f90a7213a435418d8353216e57cc8734043a1ba41140a2800f200e063c81781a10fca1f249ed90e321ba0f94822800f21ba05140d087e910d204ec021805921aa1a7423f40498d3a0162021c59d027500d602c85b2802f0e34009d3fb1eb6096c13181a8801f037c06890d508ba3f82003c3e507d643341cb90c88003004c748800f1cde03c400b8f4b00023cfc02185bf000e3d0c02895e11c51005e02180171c9e016c7a180131d22003c73785c10b7e11747a884e5079a21b43ee88e0802f012c71480131d22003c73780f1006a012400b405b809638a4028c0131d22003c73780f1006a010c024845b1c9e005e067808b002d012e02180012c4a3cfa007c00f02a2012c021400f9e96003c02d8e28801f014402180011e7e004c74895e102f23d0c7648ead07ca0b4c007405b9d9201440098e9101ae067a028c04300263a4426f84e11ea211647a1403580023cfc02180371cde00d471480511e9603ac22285bf04720ff40098e912bc224bc0b0948f1e860cac3948f5309c23cac39a8a2880a303ac1fe8151125e021a01cc03924e9010e7a38ec900023cfc06f805b1ae61fa443480431e860e5cacd84252e8a55e47a940439e8e3b2402d8d730fc6218c2e085bf07c60f1a01cc4d50a3d005e2e185c10c65003e2e085bf09c20f22000c5c10b7a00e40008f4b07d6025c1d98e6f008600e40008f4b012e39bc2e085bd07d60ed42628f4f1d92004c748817b1d5a03e42df80071e86116c22c8e4f1ea2137c9ff40019d9201447a380131d22003c73780f1007217042de80010b4e3d3c26595e900c20ed2000c0511e8e100c00091751e5500060078e6f00263a44000852b1e9d00062e085bd007200047148017084a0ecc1f08f4300a23d1c0078e6f00263a44078805e802f035c0288f4700263a440078e6f01e200ec00b83e11e86017e22d8e4f07522ab2000c0511e8e100c01d805b02fa51342238ead0002) (ReplayFast.packedGroup 6 0x563c7802d06aa37340d39371002a37f20d3c78f0a86012c4498b62811b0234003408b9216022c48441958afe065a0b8d59b0e5e13ec1ff8a9081ef485417091cb01c503b62b580cf8cce1c2425480ce81cb5e3420a807481b704ec4d483310a3e160c0048059006a03b41ea8485070a27dc10b87c10dba2592004c0d30b060bfc4d483310a3e11bc072800909ce0ba2069c0db02760b1c34685830f1e029406983610715036e247813a8133153407b407d82e21d340b39681030a1bbc37c81a68097090ca77804b229a06543a0868105361a740ee80c5041e036c12a809906fe522ca05883b00fa2064ac98282813345340ec8c83013200cc40b812982520866bae8ca081330a6c340914d03b244f448589032252206410780db04aa1d04112825102621cbc47885bf247a01f42b5959330364e2c140809903b65c1a06dc20f1012203406d890b227a0762107c37706e207620eec33d05aa03ec14a87bf274a0e1c04b81f5069a0cc42e980870a3e061c07685b1031e083cae44195a9de012c14d81a9229a33340ee819505290776a7781a900960314b198dfc832b05540de81168097012c0afd14d0055012ea778bed035e0dd4113804b120644a4485880d0cbe0184062806f02ae04a4b85803314ba5d745e64061867a454414a404b835e44f4062976517625f74015403383ba453464994ef1b4600cc12e8bbf046e36546c694ef1b461c7c8a68c930066077402585430cfe09745df866902be4a847e48cab00c2242c205856b119a0a3c90d404b83ba00cca778da3229a324c12e8bbf02be3634950890b12064a0c894804b1b2a48f42b582b8809702f4a20881b018900ce59894ef1b46057c8a68c9303ba00cc0628545032a150c32d95c7085a242c5df9283119a012ca34936d03ea00141a68d950a86057c6c68619195606dea3d8311085e43820cad14d192653bc6d181dd02be3634330842d2c822efa0afd14d192607741b9837502bd012e8a68c9303ba00cc02580c482bf00cc06240db84520dfc34391ae80672cc40ee80db0a8634cc09493a50856057c01982bd070a1edc05680051b1a1f040c8c1bd0585057e69981dd0a9e154c6bc8c9d000900ce09481dd1a661c245168a2921d6242c6c6928323ba0644a2d8033000a469c1d7815f0d4235e485685752cba0efa0c8c1dd1a661c24875890b23ba363423c8191032a1edc0588004806700cc0028195875e0b0c1dc81bd2f1100ce05a92172fda00cc0de83a317bd036e59882c101b606dc09481950721036e06d81b78f1e04a206dcb310582036a099cc9f059a30ca020c40d0aa20aa4020412f836e319c0978c6f29de31d4099856b0ada0014634848f083e1e3c1d580a5071e2ada099cc6701c612a4099854f29de31d49a28c70825f038ca778c75026604bc002881718ce06debae8c68825f04cc0db854b0a9e04ba0dbc1330e1253bc63a865b21d6242c8db88cd18d210dc47891ff303a00ac2278c70825f450c6334013a29a0cf43e081bd02b232941c587bf0f6e01d41c387090532045c5a081cd07ee0b046dd82c319fe004c016c34d03e900960168025025e0a1a032cc3f00ca33ea053c0e5042e097c0db80a6815f101c0a98086807b00f40574063807a018a10ac03d2481007e01e801e842300f4158420d807a09fa0d8c03d0361051e01e8146814300f40504093807a024a105c03d1585082601e8a14840f00f450e4205807a28c2101c03d142d080601e8b3c83ff00f4b9241fd807a59220fdc03d24c107e601e93ee83ef00f495a41f5807a1e420f8c03d1bfd07ae01e89d283d300f45e741e7807a2f920f2c03d16ed078e01e8bc083c300f45b041df807a34920eec03d1b41076601e8cca83af00f46f141d5807a32520e9c03d17f9074601e8dca839700f465141c9807a35ea0e3c03d1b81071601e8c58838700f46b741bf807a2eca0dac03d1bd506ce01e8e06835f00f45f541a9807a384a0d0c03d1a11067e01e8bee833b00f46cb4193807a36920c1c03d199d05fe01e8e0a82f300f46ce4177807a37da0b7c03d17d105b601e8d2882d700f47084161807a2d920aec03d198d056601e8dce82a300f46e3414f807a380a0a5c03d18c1052601e8c2a828b00f461b4143807a2bc20a0c03d18a504f601e8d20827300f45d04137807a33f209ac03d181d04ce01e8c72825b00f468d4123807a273a090c03d1625045601e8adc822700f45994111807a2c1a084c03d1b7103fe01e8be081fb00f468940f9807a32e207bc03d1ad503d601e8d5881e700f46b340f1807a3582075c03d1a6903a601e8c1e81bf00f4642407980f229ea063d20903e20cec0b280c722d502be4788437192901f6112880d08520952035c7450b7e1c7c3d084ed11d601f2022c74122524d74429403f8e3600fa01ec13b0f1a1594b7b81f50aca1e34b10806b007a061c8fa94d9008901aeba0838d00d60e2a01fc5fd007d008e2fa85fd015e008a06ec227059a5cec1b140db8d1a59ba06bc28508560e32068c299022d033e206843d17c5033628a8517010d03061c58a4d071902fe2cd8058817b0cf416a872d2df502ee12f85d281670b3438288ea81630754056d6d30cee02d41b4823107f1029e16481d327f5029629482fe81470b341e9822706e242e204cc0c90061025e10e898481230d4481a40398072)))) (q (q (ReplayFast.packedGroup 6 0x3f20a8c4ab059a1c14059817508c2374a090c14f000a5d7409b856d229a04bc39087670242054409c8245026a4e9406d80a082a3053c00287210e82077c11b80cd0b061a6c0968207061d053e8a6812f303a04e41bf80fb026a04f409881df032a156c0ab8147922a20dc0ba413d803602841c64133830220840c24097812e50f208bd4490899042ebb1806701c5040e0ab914681e733ec40b81de81ab15340e840878036021a04cc1890ea1019603281d10132077a069c0d514b901f634e807c81771a7405d401b81a6006a06dc69d03b900d634e803480c71a7403140d9a946006a02dc69d00b50336c04801a81871a7414840c18d3a06c205bc41b003502c634e89a8815f1a740ff40a78d3a457a050c78f0035021e362801a80f31c1437f81e480bf012c56d4059aec60852012c72f004901562a8810a80a3197446340218e8a036200dc01b0e56160c0b3920d02e60a5a00dc01b1902006c0288d69004202842a1871901f6607460d8b99175d008600d8c810142150c37f80510e56008400d8d691a62608c02a93f92d422232028c6970e55008600d80752eba1caa00dc13b003601f434b80a10a9e152c384975d2d3a327c6e48543004230cc1b982d12d422f2a010c0a1052a0cf40de83870f6e0a6405881171675006e02c813b00fa00842c1975d00a210ac34b80a1001a055c060924900361efc02f837326de430448186b122ee2f8cbf38bca80bf02846058be31865006e2c1842b001a03043b0924902ca014434b80c30b6202dc00d833d002d006e34b8583001a0594060876102c6055cbae854301420c5400d8343015e1064014851500be348c67c821f0009017e050978d17c624246bb81332eb236f200dc11d03361d8492480a1070e2a5c19180a7010e01e4627801b1816017c61940b7816e077418a40c38b06066c3b092490916499422d8409057e13ec06d40c18b06049c098818d017e122c2488409057e0adc06d40bfadd216c2006c199032e061c0c293fb001a468a02cc13b00fa008402c8050811715fcc0d8b1d0c92030c0664059a9a21a5cb5093f90116240c02c81dd0035022e2a180a1277a077407940598a861c6434b80a1225245dcbf58ad9179607741ba821f16e603745de40518856150c34b80a10e121cfc664871900a2534464f84a9043e324490c938327f214144788b030b7e4df4484934701f62fe2028c543025e1a5c66480a10e125d7464f84a9043e24f4b9d8c90804304ec2a1807d01425d74010871900a2327c10f9337192215ac02d851700b1017e25487090e7e5e34333893d081a022a028c13b00fa160c02891f50ac6150cbae8021274a160c01a80590142001c1c58373065e30cc61382a518150166c0d85150181014682e81a30fc61f4c8fa826109aa04c443b902680435d7434b8cc90d2e4e9462d82cd01420dcc2a187090e7e3724254805f0ac602fc02880591a460bac156815712125c2c0cb939f00fe04ac09394e11c0a0084199933c80bf150c34b80a100be055cb858d9f0e3a24ac2b58261006a05340cb405f8d2e0284175805f1a4501f63a697652d02224cae5816705221b9c377920d085601f41c383671352040a079cbd506e60dd457640a183ae02842bd80f280a715fc02940f38142150c34b816b027a0544c0e80fb229a107c10581c502ba053c07982cd2dc904f689980a08173160c0cb40a183ae05e4a77816b0e4202840ed813d02de07bc8a6815d0416261c4838915053220dc05c815702ea5b140e240b982f2075ca77816b0e4207bc09e816f0142076c8a6815d11e602e48eb40a1840a05e405081ef03ad02860bc8721027a05bc0a39765067a05740798987094e028448b876909d2047c1914147838a051c09e816f02f205548a6815c82ab1c843a08987059a055448b414782f21c8409e816f029e1cb481881c5229a05744c3891702ee219425380f2827b05e40d3833d017a053c39193a501e653bc0b581f5028e07bc370815123d25a8409e41a7a29a05740e282cd29de05ac1078237029e032c0bc8309034e45240a8420f838a1c440794205a9de05aa0f7c56d2eba05420e6c1cb03d2083411f8144818f031c10780c4818f081406240bb842e02ea029c2d500a604c43979209018e084c1a0819b0a0613f4061859683831a740fa402d8d3a00b2043c1ef03e600a40438333080a00720dbc72f05d9069e2c7823702a20c240a74155861a03ca080c11315f20dcc572408f83aa044c1b8814880df1cb42f64061835201845b18375002a001a030d1e1002b06a400a8ccd0f1e00b40aa8d6d0202069c693978d12164a0c466806116c60abca348387067a03141b9808e80c3005466681a906ea089c6b681a71a4e5e34485880d02021e3c2a1865b00c201bc06241a782024db45b18015199a06a40d380c50f1e150c32d822700df4fb403741a7802a33340d4810126da2d8c1ba81550382242c406878f0a86196c0d48375044e0182080c1a90f1e150c32d802d002a33345f6804b16c6069c69396bd016a061c0ab8101065202c406241a78f1e150c00a8bed0d0233341148d6d0352196cbc6890b036e20ac0d38dcc836f16f46fe41a7834e03143c7854300962d8c0e683d0834f35b40d4978d12161e3c2a1801517da1a0466682290cb60dcc000882b2eba3732047cdfd0a86382430c808f036d) (q (ReplayFast.packedGroup 6 0x8c4b5d811b0232003c1fc8305039e02dc0b3c161071501dea778076808353bc0204011a9de0042085d4ef0215018ea778062805b53bc0164161a9de070200ad4ef00290576a77842680c353bc03040dba9de036a009d4ef0025007ea77801e818353bc0604093a9de024a0acd4ef0d290556a77884682a753bc1004151a9de4f620a7d4ef132d0536a778b08829753bc0f84143a9de325a09cd4ef1b3104dea778bc2826b53bc6164133a9de3332097d4ef16f104b6a778ca4824f53bc61c4123a9de2f42090d4ef1af90436a778dc2820353bc0e140fda9de06a207bd4ef033d03cea77819281c753bc0c140d9a9de052a066d4ef18a9032ea778bfe818753bc57940aba9de2d8a054d4ef15bd029ea778b40813753bc59a4095a9de2d6a048d4ef1841023ea778b26811b53bc6434087a9de34da03fd4ef176901f60f2829b028501c6113822902290196047810106ee0dd45f9401d8a32160c00e80cb249227fc03f814d137a57e4439401d8a32009c032838b0b5216b4026801d006f014c0c68016803b00dc28c807d004e01941c593f9000600142d48235070e021c0ab816300e20074203808c803b1464013807d00ca0e2c2d485ad010e00dc9fc8003000a055c0388163070e08d42c1801d014e023633f865d053200a40fb82092d4e2a0c1bf80f8810f105c05c40658a32009c02ec38b070e16b4004401dad0607cc199801c809b160c05f819a806f5d7428c4027804e00dc0508518806f009c0a9959f2bf2021a013c1532b3e128c032805d29be29b401696190006009c0bd817d0ca6068c1ee87e310c6491c01b90111f860b6cac89025031a3f9a01bc3dd12021ab401b8fc11f7e3e8c0268393145617fc1e34037886227bc8078fe505b6063481040278a32128c032802d2b3e054ca6f859b0186065c18d831d0be2009c82f904b207640a482885e11392001a013c4a300ca00b40a994df0a32567c2cd80c3274a065c18d831d0be229b4001865d0ab2147c2a5832f03461f94420809501ae4e940cb831b0256468c18c81990532001c04d8133004e096c121808d037600dc19986350cf602a4104809106f502a61b9829323a902560628125071a0a6401f8c5502823064612821f1861019619e806480df205c10c406582a657e4032851f07fe5a7ca6f84a32b3e14148a6806f012a02a40c981a90296060c0e1817f094e0082054c15329be57e4032851f07fe11b404a815329be567cafc80650a3e0ffcb4f806f03ee19fc8a68455016a146419785050ad6168c3b68007122e031c45c81250e9102560a9851f229a019422a80b507fe537cafc8519065e14140c4809508da15ac2d18007018e1d249e78ad2812b054ca6f95f900ca147c1ff914d08aa02d428c84a30402001c2d1846c80cb054cacf832f0a0a000c28c807f2bf2537c06685a3070a5d7419e8315229a00340ab809500ca06ac37481a30fc61f944568841151e02a40558909120622e4450912901b215bc243857081b306243a48033018a29741b98ca08153090c8a68003000a0df41bd82cd272e25f403881f717ba44ecbf54065a29a000c197850500ce01940028719024a19fc39d86b9272e23d4038912906fe02a2066c1532bf25bdc28c407183c601c40f440bb80e2000a059d3f9000502a60e5883503a901de1b78a0c808b2f2421688f08083196cb5080030aa21d5c481840d0e7e0114b3b8237303a088c0ab95d300823662022c583008a59da02cc479090a01dc55c4045a492584c0b1803903da049c1ea4005a9de06d40228681000a067a022c00329de06d402280592e16070c0c1819f04525d740ac865d02ae1e0c2df843702fd0166a7781b52eba05640c984ab0006070c0d4809300b25ddc0f840738b8617045e98ebe80db170c2e08eb9034a3b6a029d3a5067a0a541a683870176061a022d4ef036a001600280532cee53bc0e181932eba05640018157008a5b5a002d4ef036a53bc00193ed2eba056432e80052dae070a022c8a5110e53bc001865d000a027c0e181a9021a0164877400591561dbc0c1814b000a0584100934c800b229445c88a7119a4784a34801502fe1c149804003800a000ca77816c800753bc00180051a15000e34b8045000a5d7467f82e7000501160028c111a4e0cf414a838b037a028468a800501525d740854005a29a04ec036833d0716028433f8295037a038c16a80452eba0e1c8e28299000a1c84079881719ea2914054406d827602cc097804500e603341b982cd00da2e7cbae8719172a4cdc07140cd82760334039812f01662da4022837f0d0e03da039c045016604ec097975d01fa30140628b6912e625bc2b6825d000a2b8421b80d900e6302207ec13b2eba02cc097804506e60b3400380010142196cae3842d12122e545cf87190c2e038a059c13b2cee032c2c18163033600e4093828d07a9004619e93a501f6004401680b2819b5d746024045808a0682059c01b070d01160a780050e425d7409b856d095603f40ef80b315a6011448b81350ed222e416a840f01c6082448940b3819a03f2022c1df0e0a453409782cd01fa0484117814f000a5d7409b84ab0ada1c843a0867f15a60114276891711b604b40598627249503f609c814f000a1c84bae81370ada45340978987122a20dc48b837f03d6048c3a081df02a204d49d280a1020a) (ReplayFast.packedGroup 6 0xa540798093037a1c74280814a800304ec01b800102765d740049397005500060088009000e04ecbae914d002a003c481865b27f2042c001840d002e00ec0098000802f0044003813b2eba453400a800f1212221c48591dd00d20232009c01102765d7400493f90006103400a80770d02001c8a6800f12061bfc32d822900760dcc02a8091029e055c00c80568023001c09d975d229a0054007890b119a1bfc48488b90cb60024980812d00260434093946906e6048c000832902ae1b7c090871d02a20b12004c00702765d748a68015001e240c8bb89090dfe1cfc00b8153001204b409380a7059a0374090871d02a2000447540098276453400a801702a6001cbae800f12162334484873f0022023401180cb029a153c254815902be09bc14584790b060024134808901ae050c2828f210e3a4d1a008c0150276453400b8153000e5d74007890322ee242c32d8027002201fc04780910d020ca406e8531010e1c7400082c48023009c00b800702765d748a68015001e242437f865b0e7e12a42c180110152030c1668329273e055c04a86df0172066404d812b019205a465340118276160c2a78027002a01dc8a6801702a6001cbae800f120645dc48588cd121200a4008841f01ba038406640118276160c013914d002a005c0a980072eba003c48588cd0cb604dc09a80110d020a2c19496b700b217d40ab8139011202e4a70897c805312a42a7813b229a005400b8153000e5d74007890322ee242445c8769110e242c40686ff0cb61cfc38e8ca70a0e22fc87796970c1a5fec09f8035025e0b349a6948b058a043c230815b005100d612a830104dd009e09d914d002a005c0a98040802f001c09d975d229a005400789091172242c46686ff0cb60cf414a802701b64c041c381bd0046034404a400f8cb627f429f800f02a6004c189815c801f003c00b80030aa204b4a3a81268053170c23283828047005409d914d2eba04b404696a12cee36d40014019805a01ca00ac015120644a40268a5d000e00d42fe86010bea0064a2090bc803304ec01b8007002a240c89480190ab604ecbae802b000e005448191290032156c0268a5d006a17f42fa802315a24ebc56b4023827600544819177000e44a456980190ab60a7401a85fd0bea15ac01180dd2e164e2c5b881650051008e0038015120644a42ad804d14ba00d4306860b29da45dc48488b91216233438c867f229a196c0aa8ba512ae256c166934d0a9e4dec30b8157083a3b8c016806c8033001c01a85fd0bea04ec8a688f10072001c00a813b120644a4569856b0cfe196c48588cd229a00d401185f5009a29742fe8b0105361aa423c808911e21cb41b2869312fa4c441eb8018809b001c01a8601002a240c89494ed02764534bae804d178e0dfc64d404d800e00d42fe86010bea04ecbae94411b6500d60038015120644a4569856b121222e448588cd0e3219fc09d86ff0cb64e042a58034807308d40148163025602e201ac007002a240c8948ad30ad6242445c890b119a1c6433f813b0dfe196c07780612701009e05e80da802b001c29f813b2eba00540338002802b001c29f80170a9627f409d914d2eba121400a820d0a9e027200ad6a10012160c0448413070e013408b8027287a0d2428a86aa8023026c14d8136800f004401c8007018a00540b093a4802b00542c1838b004e00d2003c011229a04cc1b9804f002a001a027c011229a04cc1b980628073004401c914d0266018c1b9805e807300448a6801500a6016c02585170a2a02ac15f838c8023013c09d975d002219fc32d806f006f0b5404b809f02324e94016833d0f7e160c1ea804d011200e401b805c80df00cc3908189018a1a9c166947506e62424363856d00ea2f34bac82371b7d013e09d975d0022196c027939701f60314353802a809f013c02fc0fb0189013e008865b0d4e607402f4011827601e40088003229a2c14b50804a802345346418011031201e4063869912062284582804b01023284037804e810301e458287df009500460088c8280df15ac65081032dad004607d801100de00ca03cc8930102320c03c8003052a064465b407980f2224c040848d22ba328430d80fb0065020609d865b00f20264484888712164774449975d19424fe40018069190501e644980170006154409440618a0a012202bd78d120622844848887121647742a980ed116d014e0308132808b5d7403a402ba29a00ac029865b03124fe4001806701ca242c48491dd119a221c45c805700ea2db45e6812306e61c649808001008a0b1421b84a7176d015e2c18189229a00ac17d8057304601a45d88ba501ce107c5d640698b062f8c0678157009200b436f80270715015e03f812f019e0dcc016800680a7453401581af03ca06fc0f48079059a02cc25481af01ee1c6433f914d00561d142a6840d23d2155c2b581e3083e1b7c0f38157273e5ae200dc14729d9005e05a80170a960204042800f057a006c08e818a803719dc05a8a3f077a114a00bc0b50a96005c0c3818b00364fe4007806902cd005e05a8057001f152c05b80172da65aec0078119039e02b200bc0b711265e1c0018067052a0cf40de8211071607f405080050cfe005c23c86150c0203540574017816e152c19e838b01425fbc0298017031e063405f40b7af0e152c0fd80b50cee))) (q (ReplayFast.packedGroup 5 0x2cbf7838703d20a641bf96470211002e09d803702764534000975d000e072c0058009065e001438c8145039a022c0e48507094e0052003c00b00120cbc00287190276453433f8001001a247c283856d14ba17d430091e9122e000c3b49771023e0c8c0ed93f901f2001c104890728820302006c0190016002419780050e3204ec8a6975d0cfe000400797ef00564fe41c3838b00060af4016865d0a9a10348f4856b001a055c02381d5007a175c0db400f801e006400584a90e060024197813b229a001400080110026022c0ea811300ca0b3432f822700d608dc0ce40138276001400081e302be0454098872f0afe1a1416680710cbe0dc425a806b0a060f640f3401180160024197914d000a000400881d50222471414d82cb008603e2008c271001e00640058009000a1c6409d914d059a0dfc2ad8011122e0bc4032861700265c2cb6d8e72801f0064004832f02760004007814902621cbc2bf8685004a60840178030801f000409d914d0032074c00580050e3219fc48f85070ada17d42fe81b923d205041e1800328825c149fc81e503b601f4483400b800a00040058017008a04ea005c01d00120cbc09d80010036022c0df400980020064007800901e204940054009846e0022007c00f00120004381800b046e60740ce400b801200142fe967f020e0b8c0ed83c30ad6002a00cc0370275003e09d800f006e0492007c13b006e04ecbae800103f200248a68005001e037c03a80e9059a15b427682e32e7e03c2007c13b2eba00040fc8009229a141c00781cb028a00560108237038d002609d975d0012005400d801f003201d200dc13b229a001400080fb2e1603a406f815706fe006a00fc009003b000407540198012001400080178ada041407a4015801200040df400982765d74000800902be07a400781e301f65c2c0f2802b02ae045405180fe801f034c00240098e0604ec8a680050cfe003c06d800906fe1ae4282850700220194098857f0eea066c22d80a4802300142ad8915106e0dfc09d800111ce0c94b9d81488013003c00487030276453400081110022197c14d803f11e2160c21b8485003a0292009c08300f602c4204400f801204ec00793f900231c0c00287190276453433f800100060a948f481d50ad604c40b8803d30420e840d6967e801f0024381813b000a19fc1bf855b04521ae448c8505009202cc32e882b0a9a3d82004c703000a04ec8a6975d0cfe00040e5837f0c461ae42fe8507038e10dc0e44007800217d410486012882080a002c001000e03648a680e3059a1d1400280fd029618040a585bd0202007c52a835f01e5001e00080fd01f6) (q (ReplayFast.packedGroup 2 0x1409d975d229a001c0ec81d10012002c0f0800d035e0dfc114858327f2000c20697bd036610dc019856d1ec60142006c001000e002c9cb81e080170004003813b2eba0744002804b303a59dcb50803302ae02ea004c13b0002001c32e865f00064fe40f04007800a04ec8a6975d0002002419780070396) (ReplayFast.packedGroup 0 0x204f409d40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38009 : (runProg 6 (evenMask 217) (s38009,get4 s38009 0) p38009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38009 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7127 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),(R (R Z4578 u106 106) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5353 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2677,(R Z5863 u124 124),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z171 68),Z3694,Z7542,(R u68 Z171 68)⟩,⟨Z1152,(R Z4680 u114 114),Z1152,Z1152⟩,⟨(R Z2056 u48 48),(R Z5547 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2810 53),Z6162,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,Z7810,(R u65 Z418 65)⟩,⟨Z1317,Z5110,Z1317,Z1317⟩,⟨Z2240,(R (R Z5687 u48 48) u114 114),Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R Z6409 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R Z4287 u48 48),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5227,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u103 Z2435 103),(R Z5797 u48 48),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3293,Z6658,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3548,(R Z7271 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z4602,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),(R Z5381 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2717 u124 124),Z5974,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z228,Z3733,Z7641,Z228⟩,⟨Z1195,Z4703,Z1195,Z1195⟩,⟨Z2076,(R Z5563 u124 124),Z2076,Z2076⟩,⟨Z2878,Z6222,Z2878,Z2878⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3954,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u91 Z1387 91),(R Z5153 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2293 u124 124),Z5703,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3011 57),Z6477,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4394 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1706,Z5256,Z1706,Z1706⟩,⟨Z2485,(R Z5814 u124 124),Z2485,Z2485⟩,⟨Z3339,Z6745,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3599,(R (R Z7449 u80 80) u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z4634,Z1070,Z1070⟩,⟨Z1950,(R (R Z5400 u48 48) u124 124),Z1950,Z1950⟩,⟨(R u117 Z2740 117),Z6034,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3784,(R (R Z7737 u94 94) u95 95),(R (R Z307 u15 15) u39 39)⟩,⟨(R u96 Z1223 96),(R Z4727 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2140,Z5579,Z2140,Z2140⟩,⟨Z2908,(R Z6294 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),Z4174,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1423 91),Z5171,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2342,(R (R Z5765 u106 106) u124 124),Z2342,Z2342⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6538 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z877,(R Z4491 u114 114),Z877,Z877⟩,⟨(R (R Z1764 u106 106) u114 114),Z5283,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5830,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3385,(R Z6868 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3641,(R Z7500 u64 64),(R u4 Z154 4)⟩,⟨Z1115,(R Z4659 u48 48),Z1115,Z1115⟩,⟨(R u103 Z2014 103),Z5417,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2758 53),(R Z6098 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3829,(R Z7764 u94 94),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5076,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,(R Z5671 u106 106),Z2198,Z2198⟩,⟨(R u121 Z2931 121),(R Z6342 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4233,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1471,(R Z5190 u124 124),Z1471,Z1471⟩,⟨Z2388,(R Z5781 u106 106),Z2388,Z2388⟩,⟨(R Z3207 u94 94),(R Z6585 u95 95),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z940,(R Z4557 u106 106),Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z5301 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2623,(R (R Z5847 u48 48) u124 124),Z2623,Z2623⟩,⟨Z3446,(R (R Z7000 u64 64) u94 94),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3527,(R Z7140 u95 95),(R u1 Z10 1)⟩,⟨(R u4 Z987 4),(R Z4583 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,Z5358,Z1865,Z1865⟩,⟨Z2681,(R Z5867 u124 124),Z2681,Z2681⟩⟩,⟨⟨Z175,Z3712,Z7552,Z175⟩,⟨Z1162,(R Z4686 u114 114),Z1162,Z1162⟩,⟨(R u103 Z2060 103),Z5551,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2833 117),Z6178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R Z7816 u64 64),(R u65 Z428 65)⟩,⟨Z1330,Z5114,Z1330,Z1330⟩,⟨Z2252,(R Z5691 u48 48),Z2252,Z2252⟩,⟨(R u57 Z2952 57),Z6426,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4298,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z5231,(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,⟨Z2439,(R Z5802 u114 114),Z2439,Z2439⟩,⟨Z3304,Z6678,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R (R Z7306 u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4609 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1928,(R Z5387 u124 124),Z1928,Z1928⟩,⟨(R u53 Z2724 53),(R Z5989 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3739,(R Z7656 u95 95),Z251⟩,⟨(R Z1206 u32 32),(R Z4710 u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 Z2089 57),(R Z5567 u48 48),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2883 u64 64),Z6242,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4135,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1391 91),Z5157,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2297,Z5707,Z2297,Z2297⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6490 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4406,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1723,(R (R Z5270 u48 48) u106 106),Z1723,Z1723⟩,⟨Z2492,(R Z5818 u48 48),Z2492,Z2492⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3606,(R (R Z7458 u80 80) u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z4642,Z1087,Z1087⟩,⟨Z1968,(R Z5404 u114 114),Z1968,Z1968⟩,⟨(R u117 Z2744 117),Z6050,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3795,(R (R Z7747 u64 64) u94 94),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1231,Z4731,Z1231,Z1231⟩,⟨Z2151,Z5583,Z2151,Z2151⟩,⟨(R u57 Z2914 57),(R (R Z6309 u80 80) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4185,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),(R Z5176 u48 48),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,(R (R Z5769 u48 48) u106 106),Z2347,Z2347⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6546 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,Z4498,Z887,Z887⟩,⟨Z1789,Z5287,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5834,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,Z6876,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,(R Z7512 u94 94),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z4664 u48 48) u124 124),Z1125,Z1125⟩,⟨(R u103 Z2022 103),(R Z5525 u48 48),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2762 53),Z6118,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3835,(R Z7782 u95 95),(R u68 Z372 68)⟩,⟨Z1290,(R Z5081 u48 48),Z1290,Z1290⟩,⟨Z2212,Z5675,Z2212,Z2212⟩,⟨(R u121 Z2935 121),Z6354,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4250,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5196,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2395 u106 106),(R Z5785 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3230,Z6606,Z3230,Z3230⟩⟩,⟨⟨(R u91 Z945 91),(R (R Z4562 u48 48) u106 106),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1831 4),Z5308,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2646,(R (R Z5851 u48 48) u124 124),Z2646,Z2646⟩,⟨Z3472,(R Z7033 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3534,(R Z7162 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R Z4587 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),Z5362,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2690,Z5871,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z186 1),Z3718,Z7558,(R u1 Z186 1)⟩,⟨Z1178,Z4693,Z1178,Z1178⟩,⟨(R u103 Z2065 103),Z5555,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2843 117),(R Z6193 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z456,Z3880,Z7833,Z456⟩,⟨(R Z1337 u94 94),(R Z5135 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2267 u48 48),(R (R Z5695 u114 114) u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z2956 57),(R Z6446 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4306,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z5248 u106 106),(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R u79 Z2443 79),(R Z5806 u114 114),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3311 u124 124),Z6694,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,(R Z7365 u95 95),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z4614,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z5392,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6002,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3757,(R Z7692 u94 94),(R u78 Z268 78)⟩,⟨Z1212,Z4718,Z1212,Z1212⟩,⟨(R u57 Z2102 57),(R Z5571 u48 48),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2900,Z6262,Z2900,Z2900⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4158,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1409,(R Z5162 u124 124),Z1409,Z1409⟩,⟨Z2313,(R Z5757 u106 106),Z2313,Z2313⟩,⟨Z3060,Z6506,Z3060,Z3060⟩⟩,⟨⟨(R u1 Z825 1),Z4419,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,(R (R Z5274 u106 106) u124 124),Z1734,Z1734⟩,⟨(R Z2502 u80 80),(R Z5822 u48 48),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3372,(R Z6805 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R (R Z7473 u64 64) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z4649 u48 48) u114 114),Z1098,Z1098⟩,⟨Z1974,(R Z5409 u124 124),Z1974,Z1974⟩,⟨(R u117 Z2749 117),(R Z6062 u94 94),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3803,(R Z7755 u94 94),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z5064,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2160,(R Z5663 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2920 57),(R Z6318 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4198,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,(R (R Z5180 u114 114) u124 124),Z1450,Z1450⟩,⟨Z2356,(R (R Z5773 u48 48) u106 106),Z2356,Z2356⟩,⟨(R Z3179 u64 64),(R Z6557 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z911,Z4506,Z911,Z911⟩,⟨(R u103 Z1796 103),Z5291,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2582,(R (R Z5838 u48 48) u114 114),Z2582,Z2582⟩,⟨Z3420,(R Z6883 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3674,(R Z7523 u94 94),(R u68 Z163 68)⟩,⟨Z1129,(R Z4669 u48 48),Z1129,Z1129⟩,⟨(R u103 Z2026 103),(R Z5529 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2783 117),(R Z6130 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3841,(R (R Z7790 u64 64) u95 95),(R u1 Z389 1)⟩,⟨Z1300,Z5086,Z1300,Z1300⟩,⟨Z2220,Z5679,Z2220,Z2220⟩,⟨(R u121 Z2940 121),Z6370,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4266,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1505,Z5203,Z1505,Z1505⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),(R Z5789 u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨(R Z3234 u64 64),Z6622,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z4566 u106 106) u114 114),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1837 4),(R Z5330 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,(R Z5855 u114 114),Z2663,Z2663⟩,⟨Z3488,Z7091,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7205 u94 94),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4595 u48 48),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),(R Z5377 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2713 u114 114) u124 124),Z5958,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3727,Z7576,(R u65 Z208 65)⟩,⟨Z1182,(R Z4698 u124 124),Z1182,Z1182⟩,⟨Z2070,(R Z5559 u48 48),Z2070,Z2070⟩,⟨(R u117 Z2847 117),Z6206,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3884,(R Z7845 u64 64),(R u78 Z472 78)⟩,⟨(R u91 Z1370 91),(R Z5149 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5699 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3000 57),Z6462,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z4374,(R (R (R u79 Z755 79) u80 80) u95 95),(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R u65 Z1692 65),(R Z5252 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z5810,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3323,Z6702,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,(R (R Z7410 u64 64) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4626 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z5396,Z1945,Z1945⟩,⟨(R u53 Z2736 53),Z6018,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z281,Z3778,(R Z7700 u95 95),Z281⟩,⟨(R u96 Z1217 96),(R Z4722 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2126 121),(R Z5575 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2904,Z6277,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R Z4167 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5166 u114 114),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2320,(R (R Z5761 u48 48) u106 106),Z2320,Z2320⟩,⟨(R Z3074 u64 64),Z6526,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4480,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1739,(R Z5278 u48 48),Z1739,Z1739⟩,⟨(R Z2506 u80 80),(R Z5826 u114 114),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3378,(R (R Z6855 u64 64) u95 95),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3632,(R Z7483 u80 80),(R u4 Z144 4)⟩,⟨Z1103,(R Z4653 u48 48),Z1103,Z1103⟩,⟨(R u103 Z2008 103),Z5413,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2754 53),Z6082,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3823,(R Z7760 u94 94),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5069,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2191,(R Z5667 u106 106),Z2191,Z2191⟩,⟨(R u57 Z2927 57),(R Z6330 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z618,Z4218,Z618,Z618⟩,⟨Z1461,(R Z5184 u124 124),Z1461,Z1461⟩,⟨(R u78 Z2378 78),(R (R Z5777 u106 106) u114 114),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3183,(R (R Z6566 u64 64) u94 94),Z3183,Z3183⟩⟩,⟨⟨(R Z916 u114 114),Z4511,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1805,(R Z5296 u48 48),Z1805,Z1805⟩,⟨Z2618,(R Z5843 u48 48),Z2618,Z2618⟩,⟨Z3427,(R Z6995 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3689,(R (R Z7530 u64 64) u94 94),(R u68 Z167 68)⟩,⟨Z1137,(R Z4674 u114 114),Z1137,Z1137⟩,⟨Z2030,(R Z5543 u106 106),Z2030,Z2030⟩,⟨(R Z2805 u114 114),Z6146,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3860,Z7803,(R u1 Z398 1)⟩,⟨Z1311,Z5106,Z1311,Z1311⟩,⟨Z2236,Z5683,Z2236,Z2236⟩,⟨(R u121 Z2944 121),Z6394,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4278,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5207,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u79 Z2431 79),(R Z5793 u124 124),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3259 u95 95),Z6638,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨Z970,(R Z4570 u106 106),Z970,Z970⟩,⟨(R u68 Z1853 68),Z5336,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z5859 u114 114),Z2668,Z2668⟩,⟨Z3495,Z7113,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7133 u94 94),(R u1 Z5 1)⟩,⟨(R u4 Z982 4),(R (R Z4580 u106 106) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z5354,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,Z5864,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z172 68),Z3696,Z7543,(R u68 Z172 68)⟩,⟨Z1153,(R (R Z4682 u114 114) u124 124),Z1153,Z1153⟩,⟨(R u103 Z2057 103),(R (R Z5548 u106 106) u124 124),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2817 53),(R Z6166 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,(R Z7811 u64 64),(R u65 Z421 65)⟩,⟨Z1322,Z5111,Z1322,Z1322⟩,⟨Z2241,(R Z5688 u48 48),Z2241,Z2241⟩,⟨(R u57 Z2949 57),(R Z6410 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4290 u114 114),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5228 u48 48),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u103 (R u79 Z2436 79) 103),(R (R Z5799 u48 48) u124 124),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨(R u96 Z3294 96),Z6666,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,Z7274,(R u65 Z27 65)⟩,⟨Z1023,Z4604,Z1023,Z1023⟩,⟨(R u117 Z1917 117),(R Z5383 u48 48),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R Z2718 u114 114) u124 124),Z5978,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨Z244,Z3735,(R Z7648 u94 94),Z244⟩,⟨Z1198,Z4705,Z1198,Z1198⟩,⟨Z2082,Z5564,Z2082,Z2082⟩,⟨(R Z2880 u64 64),Z6226,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4122,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5154 u106 106) u124 124),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5704,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z3013 57),Z6478,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4398 u114 114),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1712,Z5257,Z1712,Z1712⟩,⟨Z2486,(R Z5815 u124 124),Z2486,Z2486⟩,⟨Z3341,(R Z6747 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3601,(R (R Z7450 u80 80) u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z4638 u124 124),Z1076,Z1076⟩,⟨Z1961,(R Z5401 u48 48),Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z6038,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z315 79),Z3786,(R (R Z7738 u94 94) u95 95),(R u79 Z315 79)⟩,⟨Z1224,(R Z4728 u124 124),Z1224,Z1224⟩,⟨Z2145,Z5580,Z2145,Z2145⟩,⟨Z2909,(R Z6298 u80 80),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z563 4),Z4175,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5172 u48 48) u114 114),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2344,(R Z5766 u106 106),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6541 u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z879,Z4493,Z879,Z879⟩,⟨Z1765,Z5284,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5831,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3386,(R Z6873 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3642,Z7501,(R u4 Z155 4)⟩,⟨Z1118,(R (R Z4661 u48 48) u124 124),Z1118,Z1118⟩,⟨(R u103 Z2016 103),(R Z5522 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2759 53),Z6102,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R (R Z7765 u64 64) u94 94),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5078 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2206,Z5672,Z2206,Z2206⟩,⟨(R u121 Z2932 121),(R (R Z6345 u64 64) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4238,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1472,(R Z5191 u124 124),Z1472,Z1472⟩,⟨(R u78 Z2389 78),(R Z5782 u106 106),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3208 u94 94),(R Z6589 u95 95),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4558 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1825 4),(R Z5302 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2634,(R Z5848 u48 48),Z2634,Z2634⟩,⟨Z3469,(R Z7005 u95 95),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3530,(R (R Z7144 u64 64) u95 95),(R u1 Z11 1)⟩,⟨(R u4 Z989 4),(R Z4584 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5359,Z1871,Z1871⟩,⟨Z2683,Z5868,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z176 1),Z3713,Z7553,(R u1 Z176 1)⟩,⟨Z1167,(R Z4688 u114 114),Z1167,Z1167⟩,⟨(R u103 Z2061 103),(R Z5552 u48 48),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2834 117),Z6182,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,Z3877,(R Z7817 u64 64),Z436⟩,⟨Z1334,(R Z5128 u106 106),Z1334,Z1334⟩,⟨Z2256,(R Z5692 u48 48),Z2256,Z2256⟩,⟨(R u57 Z2953 57),Z6430,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R Z4301 u124 124),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R Z5232 u124 124),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96)⟩,⟨(R u79 Z2440 79),(R Z5803 u114 114),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u96 Z3305 96),Z6682,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R Z7357 u94 94),(R u65 Z31 65)⟩,⟨(R u53 Z1041 53),(R Z4610 u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1929,Z5388,Z1929,Z1929⟩,⟨(R u53 Z2725 53),(R Z5990 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3741,(R Z7657 u95 95),(R Z254 u14 14)⟩,⟨(R Z1207 u32 32),(R Z4712 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2095 57),(R Z5568 u48 48),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2884 u64 64),Z6246,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4142,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z5158 u48 48),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2299,(R Z5753 u106 106),Z2299,Z2299⟩,⟨(R u121 Z3039 121),(R Z6493 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4410 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R (R Z5271 u106 106) u114 114),Z1724,Z1724⟩,⟨Z2494,(R Z5819 u48 48),Z2494,Z2494⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3608,(R (R (R Z7460 u64 64) u80 80) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z4644,Z1088,Z1088⟩,⟨Z1971,(R (R Z5405 u114 114) u124 124),Z1971,Z1971⟩,⟨(R u117 Z2745 117),Z6054,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3799,(R Z7750 u94 94),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1235,Z4732,Z1235,Z1235⟩,⟨Z2154,(R Z5584 u124 124),Z2154,Z2154⟩,⟨(R u57 Z2916 57),(R (R Z6310 u80 80) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4186,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5177 u48 48),Z1447,Z1447⟩,⟨Z2348,(R (R Z5770 u48 48) u106 106),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6549 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,(R Z4502 u124 124),Z888,Z888⟩,⟨(R Z1790 u39 39),Z5288,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2573,(R Z5835 u124 124),Z2573,Z2573⟩,⟨Z3415,(R Z6877 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3649,Z7518,(R u68 Z160 68)⟩,⟨(R Z1126 u94 94),(R Z4665 u48 48),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u103 Z2023 103),(R Z5526 u114 114),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2763 53),Z6122,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3837,(R Z7787 u95 95),(R u68 Z373 68)⟩,⟨Z1291,(R Z5082 u114 114),Z1291,Z1291⟩,⟨Z2213,Z5676,Z2213,Z2213⟩,⟨(R u121 Z2936 121),Z6358,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4251,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5199,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2401,(R (R Z5786 u106 106) u124 124),Z2401,Z2401⟩,⟨Z3231,Z6610,Z3231,Z3231⟩⟩,⟨⟨Z947,(R (R Z4563 u48 48) u106 106),Z947,Z947⟩,⟨(R u4 Z1833 4),(R Z5310 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,(R Z5852 u48 48),Z2649,Z2649⟩,⟨Z3475,(R Z7085 u94 94),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3536,Z7167,(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R Z4588 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5374 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2691,(R Z5872 u124 124),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z202 65),Z3719,Z7561,(R u65 Z202 65)⟩,⟨(R Z1179 u95 95),Z4694,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u103 Z2066 103),(R Z5556 u124 124),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6194 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3881,Z7837,(R Z461 u14 14)⟩,⟨Z1338,Z5136,Z1338,Z1338⟩,⟨(R Z2268 u48 48),(R Z5696 u114 114),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u121 Z2979 121),Z6450,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4309,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u1 Z1663 1),Z5249,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2444 103),Z5807,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3317,(R Z6697 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3587,(R Z7394 u64 64),Z35⟩,⟨(R u117 Z1058 117),Z4615,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z5393,Z1939,Z1939⟩,⟨(R u53 Z2731 53),Z6006,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3763,(R Z7693 u94 94),(R u78 Z269 78)⟩,⟨(R u96 Z1213 96),Z4719,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2121 121),(R Z5572 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2901,Z6270,Z2901,Z2901⟩⟩,⟨⟨Z546,(R Z4162 u48 48),Z546,Z546⟩,⟨Z1410,Z5163,Z1410,Z1410⟩,⟨Z2316,(R (R Z5758 u106 106) u124 124),Z2316,Z2316⟩,⟨Z3061,Z6510,Z3061,Z3061⟩⟩,⟨⟨Z833,(R Z4474 u106 106),Z833,Z833⟩,⟨Z1735,(R Z5275 u106 106),Z1735,Z1735⟩,⟨(R Z2503 u80 80),(R Z5823 u114 114),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3373,(R Z6844 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3621,(R Z7475 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,(R (R Z4650 u48 48) u114 114),Z1099,Z1099⟩,⟨Z1975,Z5410,Z1975,Z1975⟩,⟨(R u117 Z2751 117),Z6070,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3805,(R Z7756 u94 94),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),(R Z5066 u48 48),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2161,(R Z5664 u106 106),Z2161,Z2161⟩,⟨(R u57 Z2921 57),(R Z6322 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4206,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1453,(R Z5181 u114 114),Z1453,Z1453⟩,⟨Z2365,(R (R Z5774 u106 106) u114 114),Z2365,Z2365⟩,⟨(R Z3180 u64 64),(R Z6561 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z913 u114 114),Z4507,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u103 Z1797 103),(R (R Z5292 u48 48) u114 114),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2584,(R (R Z5839 u48 48) u114 114),Z2584,Z2584⟩,⟨Z3422,(R Z6958 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3675,(R Z7526 u94 94),(R u68 Z164 68)⟩,⟨Z1130,(R Z4670 u48 48),Z1130,Z1130⟩,⟨(R u103 Z2027 103),Z5530,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2787 117),(R Z6133 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R (R Z7793 u64 64) u95 95),(R u1 Z392 1)⟩,⟨Z1302,Z5087,Z1302,Z1302⟩,⟨Z2222,(R Z5680 u48 48),Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6374,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4267,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1507,Z5204,Z1507,Z1507⟩,⟨Z2428,(R Z5790 u114 114),Z2428,Z2428⟩,⟨(R Z3235 u64 64),(R Z6626 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4567 u106 106) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1838 4),Z5331,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z5856 u114 114),Z2665,Z2665⟩,⟨Z3489,Z7092,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R Z7214 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z4596 u48 48),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5378 u106 106),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R (R Z2714 u114 114) u124 124),Z5962,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3729,Z7586,(R u65 Z212 65)⟩,⟨Z1186,(R Z4700 u124 124),Z1186,Z1186⟩,⟨Z2071,(R Z5560 u114 114),Z2071,Z2071⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6210,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3885,Z7849,(R u78 Z478 78)⟩,⟨(R u91 Z1375 91),(R (R Z5150 u48 48) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2290 u106 106),Z5700,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),Z6466,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),(R Z4382 u106 106),(R (R (R u79 Z756 79) u80 80) u95 95),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨(R u65 Z1694 65),Z5253,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2481,(R Z5811 u124 124),Z2481,Z2481⟩,⟨Z3327,(R Z6710 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,(R (R Z7422 u64 64) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4628 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1946,(R (R Z5397 u48 48) u114 114),Z1946,Z1946⟩,⟨(R u117 Z2737 117),Z6022,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3780,(R Z7702 u95 95),(R (R Z303 u15 15) u39 39)⟩,⟨Z1218,(R Z4723 u124 124),Z1218,Z1218⟩,⟨(R u121 Z2128 121),(R Z5576 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2905,Z6278,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z555 4),(R Z4168 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u32 32),Z5168,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2321,(R (R Z5762 u106 106) u114 114),Z2321,Z2321⟩,⟨(R Z3075 u64 64),(R Z6530 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z859,Z4482,Z859,Z859⟩,⟨(R Z1760 u106 106),(R Z5279 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2507,(R Z5827 u114 114),Z2507,Z2507⟩,⟨Z3380,Z6858,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3633,(R Z7484 u80 80),(R u4 Z145 4)⟩,⟨Z1105,(R Z4656 u48 48),Z1105,Z1105⟩,⟨(R u103 Z2010 103),Z5414,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2755 53),Z6086,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3826,(R Z7761 u94 94),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z5070 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z5668 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2928 57),(R Z6333 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z619,Z4219,Z619,Z619⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨Z2382,(R (R Z5778 u106 106) u114 114),Z2382,Z2382⟩,⟨(R Z3184 u64 64),(R (R Z6568 u64 64) u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z917,(R Z4553 u106 106),Z917,Z917⟩,⟨(R u103 Z1808 103),(R Z5297 u48 48),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2620,(R (R Z5844 u48 48) u124 124),Z2620,Z2620⟩,⟨Z3428,(R Z6997 u94 94),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3690,(R (R Z7538 u64 64) u95 95),(R u68 Z168 68)⟩,⟨Z1146,(R Z4676 u114 114),Z1146,Z1146⟩,⟨Z2046,(R (R Z5544 u48 48) u106 106),Z2046,Z2046⟩,⟨Z2806,Z6150,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z401 1),Z3861,Z7805,(R u1 Z401 1)⟩,⟨Z1312,Z5107,Z1312,Z1312⟩,⟨Z2237,(R Z5684 u124 124),Z2237,Z2237⟩,⟨(R u121 Z2945 121),(R Z6398 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4282,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5223,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u103 Z2432 103),Z5794,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3260 u95 95),Z6642,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4571 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z5337 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2669,(R (R Z5860 u114 114) u124 124),Z2669,Z2669⟩,⟨Z3496,Z7116,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7135 u94 94),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z4581 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z5355,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2679,Z5865,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z173 68),Z3707,Z7544,(R u68 Z173 68)⟩,⟨Z1155,(R (R Z4683 u114 114) u124 124),Z1155,Z1155⟩,⟨(R u103 Z2058 103),(R Z5549 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2819 53),Z6170,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,Z7812,(R u65 Z422 65)⟩,⟨Z1328,(R Z5112 u124 124),Z1328,Z1328⟩,⟨Z2242,(R Z5689 u48 48),Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z6418,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4293,(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u96 Z1650 96),(R Z5229 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u79 Z2437 79),(R Z5800 u48 48),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u96 Z3299 96),(R Z6670 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3563,(R Z7282 u64 64),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z4606,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,Z5385,Z1924,Z1924⟩,⟨(R u53 Z2721 53),Z5982,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3737,(R Z7649 u94 94),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),Z4706,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2083,Z5565,Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R Z6234 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z4126,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5155 u106 106),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2295,(R Z5705 u124 124),Z2295,Z2295⟩,⟨(R u121 Z3036 121),Z6482,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z4402,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1718,(R Z5268 u106 106),Z1718,Z1718⟩,⟨Z2488,Z5816,Z2488,Z2488⟩,⟨Z3351,(R (R Z6792 u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3602,(R (R (R Z7452 u64 64) u80 80) u94 94),Z88⟩,⟨Z1077,(R Z4639 u124 124),Z1077,Z1077⟩,⟨Z1963,(R Z5402 u48 48),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z6042 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3787,(R (R (R Z7740 u64 64) u94 94) u95 95),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u96 Z1226 96),Z4729,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2147,(R Z5581 u124 124),Z2147,Z2147⟩,⟨Z2910,(R Z6302 u80 80),Z2910,Z2910⟩⟩,⟨⟨(R u4 Z564 4),(R Z4178 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5174 u48 48),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2345,(R Z5767 u106 106),Z2345,Z2345⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6542 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,Z4494,Z882,Z882⟩,⟨(R Z1787 u39 39),(R Z5285 u48 48),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5832 u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3388,Z6874,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3644,(R Z7502 u94 94),(R u4 Z156 4)⟩,⟨(R Z1123 u94 94),(R (R Z4662 u48 48) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2018 103),Z5523,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2760 53),(R Z6110 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3832,(R (R Z7767 u64 64) u94 94),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5079,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z5673 u48 48),Z2207,Z2207⟩,⟨(R u121 Z2933 121),(R (R Z6346 u64 64) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4242 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1473,Z5192,Z1473,Z1473⟩,⟨(R u78 Z2390 78),(R (R Z5783 u106 106) u124 124),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3209 u94 94),(R Z6594 u95 95),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4559 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1827 4),Z5305,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2635,(R Z5849 u48 48),Z2635,Z2635⟩,⟨Z3470,(R Z7015 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z7149,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R Z4585 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R Z5360 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2684,(R Z5869 u124 124),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z180 1),Z3715,Z7554,(R u1 Z180 1)⟩,⟨(R Z1176 u95 95),(R Z4690 u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u103 Z2062 103),(R Z5553 u114 114),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6186,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z440,Z3878,(R Z7822 u64 64),Z440⟩,⟨(R Z1335 u94 94),Z5129,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2258,(R Z5693 u114 114),Z2258,Z2258⟩,⟨(R u57 Z2954 57),Z6434,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4302 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96),Z5233,(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96)⟩,⟨(R u103 Z2441 103),(R (R Z5804 u114 114) u124 124),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u96 Z3306 96),(R Z6686 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,(R Z7358 u94 94),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),(R Z4611 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1931,Z5389,Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R Z5994 u95 95),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3750,Z7663,(R u78 Z262 78)⟩,⟨(R Z1208 u32 32),Z4714,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2097 57),(R (R Z5569 u48 48) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2885 u64 64),(R Z6253 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4150 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5159 u114 114),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2308,(R (R Z5754 u48 48) u106 106),Z2308,Z2308⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6494 u94 94),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4414,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R Z5272 u106 106),Z1726,Z1726⟩,⟨Z2497,(R (R Z5820 u48 48) u124 124),Z2497,Z2497⟩,⟨Z3357,Z6802,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3609,(R Z7464 u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z4646,Z1090,Z1090⟩,⟨Z1972,(R Z5407 u114 114),Z1972,Z1972⟩,⟨(R u117 Z2747 117),Z6058,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,Z3800,(R (R Z7753 u64 64) u94 94),Z334⟩,⟨(R u57 Z1242 57),Z5057,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2157,(R Z5585 u124 124),Z2157,Z2157⟩,⟨(R u57 Z2917 57),(R (R Z6313 u80 80) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4187,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1448,(R Z5178 u114 114),Z1448,Z1448⟩,⟨Z2353,(R (R (R Z5771 u48 48) u106 106) u124 124),Z2353,Z2353⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6550 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z895,(R Z4504 u124 124),Z895,Z895⟩,⟨(R Z1791 u39 39),(R Z5289 u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2576,(R Z5836 u124 124),Z2576,Z2576⟩,⟨Z3417,Z6878,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3651,Z7520,(R u68 Z161 68)⟩,⟨(R Z1127 u94 94),(R Z4666 u48 48),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u103 Z2024 103),Z5527,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2781 117),Z6126,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3839,(R Z7788 u95 95),(R u68 Z379 68)⟩,⟨Z1296,Z5084,Z1296,Z1296⟩,⟨Z2215,(R Z5677 u124 124),Z2215,Z2215⟩,⟨(R u121 Z2937 121),(R Z6361 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4258,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5200,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2413,(R (R Z5787 u106 106) u124 124),Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z6614,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R (R Z4564 u48 48) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1834 4),(R Z5311 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,(R Z5853 u114 114),Z2660,Z2660⟩,⟨Z3477,Z7087,Z3477,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z7169 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4590,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),(R (R Z5375 u48 48) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2698,(R Z5914 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z206 65),Z3725,Z7567,(R u65 Z206 65)⟩,⟨(R Z1180 u95 95),Z4696,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2067,Z5557,Z2067,Z2067⟩,⟨(R u117 Z2845 117),(R Z6197 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3882,(R Z7842 u64 64),(R Z462 u14 14)⟩,⟨(R Z1339 u94 94),Z5137,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2273,(R Z5697 u114 114),Z2273,Z2273⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z6453 u94 94),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4310,(R (R (R u79 Z752 79) u80 80) u95 95),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨Z1680,Z5250,Z1680,Z1680⟩,⟨(R u103 (R u79 Z2445 79) 103),(R Z5808 u124 124),(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3319,(R Z6698 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,(R Z7397 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4619,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,(R Z5394 u124 124),Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z6010,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3775,(R Z7695 u94 94),(R u78 Z274 78)⟩,⟨Z1215,Z4720,Z1215,Z1215⟩,⟨(R u121 Z2123 121),(R Z5573 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2902,Z6273,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z548 4),(R Z4165 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5164,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2318,(R Z5759 u106 106),Z2318,Z2318⟩,⟨Z3072,Z6514,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R Z4475 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1736,(R Z5276 u106 106),Z1736,Z1736⟩,⟨(R Z2504 u80 80),(R Z5824 u114 114),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3375,(R Z6845 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3625,(R (R Z7478 u64 64) u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R (R Z4651 u48 48) u114 114),Z1100,Z1100⟩,⟨Z1976,Z5411,Z1976,Z1976⟩,⟨(R u117 Z2752 117),Z6074,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3806,(R (R Z7758 u64 64) u94 94),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5067 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2189,(R (R Z5665 u48 48) u106 106),Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R Z6326 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4214 u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1458,(R Z5182 u114 114),Z1458,Z1458⟩,⟨Z2376,(R (R Z5775 u106 106) u114 114),Z2376,Z2376⟩,⟨(R Z3181 u64 64),(R Z6562 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z914 u114 114),Z4509,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u103 Z1802 103),(R Z5294 u48 48),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2585,(R (R (R Z5840 u48 48) u114 114) u124 124),Z2585,Z2585⟩,⟨Z3424,Z6967,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3677,(R Z7527 u94 94),(R u68 Z165 68)⟩,⟨Z1134,(R Z4671 u48 48),Z1134,Z1134⟩,⟨(R u103 Z2028 103),Z5531,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2788 117),Z6138,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3858,(R Z7794 u95 95),(R u1 Z395 1)⟩,⟨Z1305,Z5103,Z1305,Z1305⟩,⟨Z2224,(R Z5681 u114 114),Z2224,Z2224⟩,⟨(R u121 Z2942 121),Z6378,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4274 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1509,(R Z5205 u124 124),Z1509,Z1509⟩,⟨(R u103 Z2429 103),Z5791,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3237,Z6630,Z3237,Z3237⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z4568 u106 106) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1848 68),Z5332,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R (R Z5857 u114 114) u124 124),Z2666,Z2666⟩,⟨Z3491,Z7093,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7253 u94 94),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z4598 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R (R Z5379 u106 106) u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R Z2715 u114 114),Z5966,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3730,(R (R Z7596 u64 64) u94 94),(R u65 Z213 65)⟩,⟨Z1189,Z4701,Z1189,Z1189⟩,⟨Z2072,Z5561,Z2072,Z2072⟩,⟨Z2859,Z6214,Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),Z3886,(R Z7850 u64 64),(R Z490 u106 106)⟩,⟨(R u91 Z1377 91),(R (R Z5151 u106 106) u114 114),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5701,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3002 57),Z6470,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4386,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u65 Z1700 65),Z5254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,Z5812,Z2482,Z2482⟩,⟨Z3331,Z6734,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,(R Z7430 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z4629,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,(R Z5398 u48 48),Z1948,Z1948⟩,⟨(R u117 Z2738 117),(R Z6026 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3782,Z7725,(R Z304 u39 39)⟩,⟨(R u96 Z1219 96),(R Z4724 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2131 u106 106),Z5577,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2906,Z6286,Z2906,Z2906⟩⟩,⟨⟨(R u4 Z557 4),Z4169,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5169 u124 124),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2325,(R Z5763 u106 106),Z2325,Z2325⟩,⟨(R Z3078 u64 64),(R (R Z6533 u94 94) u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z864,(R Z4486 u48 48),Z864,Z864⟩,⟨(R (R Z1762 u106 106) u114 114),Z5281,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5828,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,Z6860,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3637,(R (R Z7485 u64 64) u80 80),(R u4 Z152 4)⟩,⟨Z1108,(R Z4657 u48 48),Z1108,Z1108⟩,⟨(R u103 Z2012 103),(R Z5415 u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2756 53),Z6090,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3827,(R (R Z7762 u64 64) u94 94),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5071,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2195,(R (R Z5669 u106 106) u124 124),Z2195,Z2195⟩,⟨(R u57 Z2929 57),(R Z6334 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4222,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1469,(R Z5187 u124 124),Z1469,Z1469⟩,⟨(R u78 Z2383 78),(R Z5779 u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3205,(R Z6570 u95 95),Z3205,Z3205⟩⟩,⟨⟨Z924,(R Z4554 u106 106),Z924,Z924⟩,⟨Z1815,(R Z5298 u114 114),Z1815,Z1815⟩,⟨Z2621,(R Z5845 u48 48),Z2621,Z2621⟩,⟨Z3430,(R Z6998 u94 94),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,Z7540,(R u68 Z169 68)⟩,⟨Z1147,(R Z4678 u114 114),Z1147,Z1147⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z5545 u106 106) u114 114),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u53 Z2807 53),Z6154,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3862,Z7808,(R u1 Z404 1)⟩,⟨Z1313,(R Z5108 u48 48),Z1313,Z1313⟩,⟨Z2238,Z5685,Z2238,Z2238⟩,⟨Z2946,Z6402,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z687 78),(R Z4285 u48 48),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5225 u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2433,Z5795,Z2433,Z2433⟩,⟨(R Z3261 u95 95),Z6646,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4572 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z5338,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2671,(R (R Z5861 u114 114) u124 124),Z2671,Z2671⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R (R Z7136 u64 64) u94 94),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z4582 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z5356 u48 48),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,(R Z5866 u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z174 68),Z3710,(R Z7545 u64 64),(R u68 Z174 68)⟩,⟨Z1161,(R (R Z4684 u114 114) u124 124),Z1161,Z1161⟩,⟨(R u103 Z2059 103),(R Z5550 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2821 53),(R Z6174 u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R Z7814 u64 64),(R u65 Z424 65)⟩,⟨Z1329,Z5113,Z1329,Z1329⟩,⟨Z2245,(R (R Z5690 u48 48) u124 124),Z2245,Z2245⟩,⟨(R u57 Z2951 57),Z6422,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4294,(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96),Z5230,(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u94 94) u95 95) 96)⟩,⟨(R u103 Z2438 103),(R Z5801 u48 48),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u96 Z3300 96),Z6674,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7289 u64 64),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4608,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1925,Z5386,Z1925,Z1925⟩,⟨(R u53 Z2722 53),Z5986,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3738,(R (R Z7651 u64 64) u94 94),(R Z250 u14 14)⟩,⟨Z1205,Z4707,Z1205,Z1205⟩,⟨(R u57 Z2086 57),(R (R Z5566 u48 48) u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z6238,Z2882,Z2882⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4134,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5156 u106 106),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2296,(R Z5706 u124 124),Z2296,Z2296⟩,⟨(R u121 Z3037 121),Z6486,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z4404,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1720,(R Z5269 u106 106),Z1720,Z1720⟩,⟨Z2491,(R (R Z5817 u48 48) u114 114),Z2491,Z2491⟩,⟨Z3352,Z6798,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3603,(R (R Z7456 u80 80) u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,(R Z4640 u124 124),Z1082,Z1082⟩,⟨Z1965,(R Z5403 u114 114),Z1965,Z1965⟩,⟨(R u117 Z2743 117),Z6046,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z321 79),Z3789,(R Z7746 u94 94),(R u79 Z321 79)⟩,⟨(R u96 Z1228 96),Z4730,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2149,Z5582,Z2149,Z2149⟩,⟨Z2911,(R Z6306 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z566 4),Z4182,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),(R (R Z5175 u48 48) u124 124),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2346,(R (R (R Z5768 u48 48) u106 106) u114 114),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6545 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,Z4496,Z885,Z885⟩,⟨(R Z1788 u39 39),(R Z5286 u114 114),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5833,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z6875,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3645,Z7510,(R u4 Z157 4)⟩,⟨(R Z1124 u94 94),(R (R Z4663 u48 48) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2021 103),Z5524,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2761 53),Z6114,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R (R Z7768 u64 64) u94 94),(R u68 Z367 68)⟩,⟨Z1288,Z5080,Z1288,Z1288⟩,⟨Z2210,(R Z5674 u114 114),Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6350,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4246,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1490,Z5194,Z1490,Z1490⟩,⟨(R u78 Z2394 78),(R Z5784 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,Z6602,Z3211,Z3211⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z4561 u48 48) u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u4 Z1828 4),(R Z5307 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2639,(R (R Z5850 u48 48) u124 124),Z2639,Z2639⟩,⟨Z3471,(R Z7026 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3533,(R Z7151 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z4586 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z5361,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2689,(R Z5870 u124 124),Z2689,Z2689⟩⟩,⟨⟨(R u1 Z181 1),Z3716,Z7557,(R u1 Z181 1)⟩,⟨(R Z1177 u95 95),(R Z4692 u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u103 Z2064 103),Z5554,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2836 117),Z6190,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z450,Z3879,(R Z7832 u64 64),Z450⟩,⟨(R Z1336 u94 94),(R Z5132 u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2264 u48 48),(R Z5694 u114 114),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z2955 57),Z6442,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4303 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5234,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),(R Z5805 u114 114),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨(R u96 Z3310 96),Z6690,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R (R Z7361 u64 64) u94 94),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4613,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,(R Z5390 u48 48),Z1935,Z1935⟩,⟨(R u53 Z2728 53),Z5998,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3756,Z7682,(R u78 Z263 78)⟩,⟨(R u96 Z1210 96),Z4717,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2100 57),(R Z5570 u48 48),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2894,(R Z6254 u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z535 91),Z4154,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1394,Z5161,Z1394,Z1394⟩,⟨Z2310,(R Z5756 u106 106),Z2310,Z2310⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6502,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4418,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1729,(R Z5273 u106 106),Z1729,Z1729⟩,⟨Z2501,(R Z5821 u48 48),Z2501,Z2501⟩,⟨Z3359,Z6803,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3613,(R (R Z7467 u64 64) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z4648,Z1093,Z1093⟩,⟨Z1973,Z5408,Z1973,Z1973⟩,⟨(R u117 Z2748 117),(R Z6061 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3801,(R Z7754 u94 94),(R u4 Z335 4)⟩,⟨(R u57 Z1244 57),Z5059,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2159,Z5586,Z2159,Z2159⟩,⟨(R u57 Z2918 57),(R (R Z6314 u80 80) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4190,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1449,(R Z5179 u114 114),Z1449,Z1449⟩,⟨Z2354,(R (R Z5772 u48 48) u106 106),Z2354,Z2354⟩,⟨Z3158,(R Z6553 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z901,Z4505,Z901,Z901⟩,⟨(R u103 Z1792 103),Z5290,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2581,Z5837,Z2581,Z2581⟩,⟨Z3418,(R Z6882 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3671,(R Z7521 u64 64),(R u68 Z162 68)⟩,⟨(R Z1128 u94 94),(R Z4667 u48 48),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u103 Z2025 103),Z5528,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2782 117),(R Z6129 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z387,Z3840,(R Z7789 u95 95),Z387⟩,⟨Z1299,(R Z5085 u124 124),Z1299,Z1299⟩,⟨Z2219,Z5678,Z2219,Z2219⟩,⟨(R u121 Z2938 121),(R Z6362 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4265,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1498 u94 94),(R Z5201 u48 48),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),(R Z5788 u106 106),(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨(R Z3233 u64 64),Z6618,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4565 u106 106) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1836 4),Z5312,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,(R (R Z5854 u114 114) u124 124),Z2661,Z2661⟩,⟨Z3483,Z7089,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R Z7198 u80 80),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4594 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),(R (R Z5376 u106 106) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2699,Z5954,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z207 65),Z3726,Z7574,(R u65 Z207 65)⟩,⟨(R Z1181 u95 95),(R Z4697 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2068,Z5558,Z2068,Z2068⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6202,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3883,Z7843,(R Z466 u14 14)⟩,⟨(R Z1340 u94 94),(R Z5148 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2275,Z5698,Z2275,Z2275⟩,⟨Z2999,(R Z6454 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4311,(R (R (R u79 Z754 79) u80 80) u95 95),(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u65 Z1689 65),(R Z5251 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2446 79),Z5809,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3321,(R Z6700 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,(R (R Z7401 u80 80) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4622 u48 48),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1943,Z5395,Z1943,Z1943⟩,⟨(R u53 Z2735 53),Z6014,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z277,Z3776,(R (R Z7696 u64 64) u94 94),Z277⟩,⟨(R u96 Z1216 96),(R Z4721 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2125 121),(R (R Z5574 u114 114) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2903,Z6274,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z551 4),(R Z4166 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1418 u27 27),(R Z5165 u48 48),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2319,(R Z5760 u106 106),Z2319,Z2319⟩,⟨(R Z3073 u64 64),Z6518,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4478,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1738,Z5277,Z1738,Z1738⟩,⟨(R Z2505 u80 80),(R (R Z5825 u114 114) u124 124),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3376,(R (R Z6847 u64 64) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3629,(R Z7481 u80 80),(R u4 Z143 4)⟩,⟨Z1101,(R (R Z4652 u48 48) u114 114),Z1101,Z1101⟩,⟨(R u103 Z2007 103),(R Z5412 u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2753,Z6078,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),Z3808,(R Z7759 u94 94),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5068,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2190,(R (R Z5666 u106 106) u114 114),Z2190,Z2190⟩,⟨(R u57 Z2926 57),(R Z6329 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,Z4217,Z599,Z599⟩,⟨Z1459,Z5183,Z1459,Z1459⟩,⟨Z2377,(R (R (R Z5776 u106 106) u114 114) u124 124),Z2377,Z2377⟩,⟨(R Z3182 u64 64),(R (R Z6565 u64 64) u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z915 u114 114),Z4510,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u103 Z1803 103),(R (R Z5295 u48 48) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2613,(R (R Z5842 u48 48) u114 114),Z2613,Z2613⟩,⟨Z3425,Z6978,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3679,(R Z7528 u94 94),(R u68 Z166 68)⟩,⟨Z1135,(R Z4673 u114 114),Z1135,Z1135⟩,⟨(R u103 Z2029 103),(R Z5542 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2789 117),Z6142,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3859,Z7801,(R u1 Z396 1)⟩,⟨Z1310,(R Z5105 u106 106),Z1310,Z1310⟩,⟨Z2230,Z5682,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z6382,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4275 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1518,Z5206,Z1518,Z1518⟩,⟨Z2430,Z5792,Z2430,Z2430⟩,⟨Z3258,Z6634,Z3258,Z3258⟩⟩,⟨⟨Z966,(R Z4569 u106 106),Z966,Z966⟩,⟨(R u68 Z1851 68),(R Z5333 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R Z5858 u114 114),Z2667,Z2667⟩,⟨Z3493,(R Z7094 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R (R Z7256 u64 64) u94 94),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z4600 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5380 u106 106),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z5970 u80 80),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z225,Z3732,(R Z7601 u95 95),Z225⟩,⟨Z1192,Z4702,Z1192,Z1192⟩,⟨Z2073,Z5562,Z2073,Z2073⟩,⟨Z2865,Z6218,Z2865,Z2865⟩⟩,⟨⟨Z493,Z3907,Z493,Z493⟩,⟨(R u91 Z1381 91),(R Z5152 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5702 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3010 57),Z6474,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4390,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1703 65),(R Z5255 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2483,Z5813,Z2483,Z2483⟩,⟨Z3337,Z6743,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,(R (R Z7448 u80 80) u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z4630,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R Z5399 u48 48),Z1949,Z1949⟩,⟨(R u117 Z2739 117),Z6030,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3783,(R (R Z7736 u94 94) u95 95),(R (R Z306 u15 15) u39 39)⟩,⟨(R u96 Z1222 96),(R Z4726 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2138,(R Z5578 u124 124),Z2138,Z2138⟩,⟨Z2907,(R Z6289 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z560 4),Z4170,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1422 91),Z5170,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2332,(R Z5764 u106 106),Z2332,Z2332⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6537 u94 94),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z873,(R Z4490 u114 114),Z873,Z873⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5282 u124 124),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5829 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z6862 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3639,(R (R Z7488 u64 64) u80 80),(R u4 Z153 4)⟩,⟨Z1114,(R Z4658 u48 48),Z1114,Z1114⟩,⟨(R u103 Z2013 103),(R Z5416 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2757 53),Z6094,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3828,(R Z7763 u94 94),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5072,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,(R Z5670 u106 106),Z2196,Z2196⟩,⟨(R u121 Z2930 121),(R Z6338 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4230 u114 114),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨(R u78 Z2384 78),(R (R Z5780 u106 106) u124 124),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3206 u94 94),(R Z6581 u95 95),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4556 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1818,(R Z5299 u114 114),Z1818,Z1818⟩,⟨Z2622,(R Z5846 u48 48),Z2622,Z2622⟩,⟨Z3443,(R Z6999 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3692,Z7541,(R u68 Z170 68)⟩,⟨Z1151,(R Z4679 u114 114),Z1151,Z1151⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z5546 u106 106),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u53 Z2808 53),Z6158,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,Z7809,(R u65 Z415 65)⟩,⟨Z1316,(R Z5109 u114 114),Z1316,Z1316⟩,⟨Z2239,Z5686,Z2239,Z2239⟩,⟨(R u57 Z2947 57),Z6406,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4286 u48 48),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1568,Z5226,Z1568,Z1568⟩,⟨(R u79 Z2434 79),(R (R Z5796 u48 48) u114 114),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3263 u95 95),Z6654,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4574 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z5339,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,(R Z5862 u114 114),Z2673,Z2673⟩,⟨Z3500,Z7126,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38009 ok38009)
