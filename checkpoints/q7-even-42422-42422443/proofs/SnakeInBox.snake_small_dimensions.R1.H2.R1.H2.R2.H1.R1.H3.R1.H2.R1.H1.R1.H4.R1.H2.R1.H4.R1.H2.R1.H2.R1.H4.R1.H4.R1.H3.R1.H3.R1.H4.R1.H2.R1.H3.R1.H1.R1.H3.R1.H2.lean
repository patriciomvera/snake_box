import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s23959 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 9371873825534146887724) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1022399588180606988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 6493929535256949604372) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 1144008872278605868) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 9150422829054728552500) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191291231262545068174) (lf 1022424877887946778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056419) (lf 8560081966206000955414) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 1144031962022789206) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9150566947541339553850) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962077846) (lf 1022425979681292348) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523817073) (lf 7305793446681575456800) (lf 8523817073) (lf 8523817073))) (node (node (lf 1269909) (lf 918821192918990878) (lf 1269909) (lf 1269909)) (node (lf 1548469) (lf 9372062995410194464846) (lf 1548469) (lf 1548469)) (node (lf 140202699514015) (lf 8191201122429109239820) (lf 140202699514015) (lf 140202699514015)) (node (lf 3522861) (lf 8191246185913173721150) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 810742502202318980) (lf 1135001672419672108) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028805) (lf 1044959917515800588) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 7674566191972782178324) (lf 7315693645) (lf 7315693645))) (node (node (lf 81604190059559036492267526) (lf 1144013269854748679) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 6936768500368374268044) (lf 954862084565925940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912791199888) (lf 1022424878290599968) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852433461) (lf 7305631313796454940698) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830836371475) (lf 126452897808486) (lf 47830836371475) (lf 47830836371475)) (node (lf 846776247694688404) (lf 9372080998813587701818) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232909840411) (lf 1130525565414785092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7010609514903689986084) (lf 3383707) (lf 3383707))) (node (node (lf 34636831121435) (lf 963857189192777758) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325103) (lf 9298276022413756923988) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 7010438366023221690382) (lf 843875) (lf 843875)) (lf 3309881))) (node (node (node (lf 1613957) (lf 3473789) (lf 1613957) (lf 1613957)) (node (lf 3288670247) (lf 9297996778346138517550) (lf 3288670247) (lf 3288670247)) (node (lf 14698504387) (lf 936826796073680910) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 1044916484390191124) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 1117004866700378188) (lf 1187857) (lf 1187857)) (node (lf 105015240155303) (lf 9150620987438333214772) (lf 105015240155303) (lf 105015240155303)) (node (lf 8043744303020015894674) (lf 1022425978070679588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 7674737332057157451802) (lf 8121032761) (lf 8121032761))) (node (node (lf 5972893717) (lf 1144050653720461432) (lf 5972893717) (lf 5972893717)) (node (lf 11511308765289616048152) (lf 1035940071327170636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 2072781) (lf 1130531064717836382) (lf 2072781) (lf 2072781)) (node (lf 3326223) (lf 936845484885475376) (lf 3326223) (lf 3326223))) (node (node (lf 52231030431767) (lf 9371981904228622581790) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819341489) (lf 119854284439642) (lf 12819341489) (lf 12819341489)) (node (lf 128108608413863) (lf 6051252710184853962766) (lf 128108608413863) (lf 128108608413863)) (lf 3162439))) (node (node (node (lf 1187975) (lf 981871589245796382) (lf 1187975) (lf 1187975)) (node (lf 3154485291) (lf 1035923578652753966) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1130525562193559572) (lf 44535523106831) (lf 44535523106831)) (node (lf 7583965233) (lf 6493974572352735019030) (lf 7583965233) (lf 7583965233))) (node (node (lf 11879456909) (lf 1135020364721520718) (lf 11879456909) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 8043708259921224646714) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232641372183) (lf 1022425978875985968) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056411) (lf 7674638256163890004000) (lf 2056411) (lf 2056411))) (node (node (lf 10671579283) (lf 9297942726354516951070) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 8043744299713359953998) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 7674539165976971395084) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473695) (lf 8560289146082511536176) (lf 3473695) (lf 3473695))) (node (node (lf 122608365592719) (lf 9297969755648862617644) (lf 122608365592719) (lf 122608365592719)) (node (lf 46734412128323) (lf 139646433362020) (lf 46734412128323) (lf 46734412128323)) (node (lf 16644907176) (lf 7674638246268285353998) (lf 16644907176) (lf 16644907176)) (lf 3424597)))) (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 9150539918246993887276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1022407284762116108) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 7674521155976508391444) (lf 1859787) (lf 1859787))) (node (node (lf 7453250302387237781643) (lf 1116988374025961518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 8043699249423435006004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092016033906830) (lf 1130517866014703642) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 7674692293861860409366) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 1117012563281772634) (lf 1220629) (lf 1220629)) (node (lf 33538661834789) (lf 102262098395194) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882133) (lf 1022439173821022268) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024121) (lf 7969930276531855818784) (lf 1024121) (lf 1024121))) (node (node (lf 10805747853) (lf 8486430102297896402974) (lf 10805747853) (lf 10805747853)) (node (lf 2072765) (lf 9371909876321398472788) (lf 2072765) (lf 2072765)) (node (lf 1144036915261587614) (lf 5903624714399380570126) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3506479) (lf 8560226103384309628990) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 10846892702916925472774) (lf 1135001672419770412) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302231115) (lf 1130488178395004942) (lf 5302231115) (lf 5302231115)) (node (lf 7315497005) (lf 6936714443421567451156) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431691) (lf 981886982274367546) (lf 113809185431691) (lf 113809185431691)) (node (lf 8707709974640019669132) (lf 963869283820683316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1022431475360464928) (lf 6107603027) (lf 6107603027)) (node (lf 16980549845) (lf 8560009910810986151962) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671562903) (lf 136347495825413) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 9371873843126332932172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388194831515674) (lf 1022439174492110918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 8191201135623248773156) (lf 3260681) (lf 3260681))) (node (node (lf 52229017165847) (lf 981871586896986142) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564831) (lf 9371927891819419615318) (lf 1564831) (lf 1564831)) (node (lf 1859747) (lf 8191029986742780477454) (lf 1859747) (lf 1859747)) (lf 3473723))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 3825541157) (lf 9371864819434403758126) (lf 3825541157) (lf 3825541157)) (node (lf 44535388872717) (lf 1044959917650018318) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8560172037099036901396) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957263) (lf 1144026464464650316) (lf 5435957263) (lf 5435957263)) (node (lf 131403519221903) (lf 1144013269855240244) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544182333624451366932) (lf 1130525563267301412) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905641238745) (lf 6493992592248802672672) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563877015) (lf 1144052852877934716) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 1035940071998275660) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087631) (lf 8559928838321111941132) (lf 6376087631) (lf 6376087631)) (node (lf 3293461) (lf 8191201142220318539824) (lf 3293461) (lf 3293461))) (node (node (lf 88521357582479) (lf 9298275992726942973982) (lf 88521357582479) (lf 88521357582479)) (node (lf 104466222547104) (lf 1117012562409291866) (lf 104466222547104) (lf 104466222547104)) (node (lf 1908841) (lf 7010483402019495477262) (lf 1908841) (lf 1908841)) (lf 3293511))) (node (node (node (lf 1253509) (lf 1134993976442454046) (lf 1253509) (lf 1253509)) (node (lf 11745468587) (lf 1035923579323858990) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929432590) (lf 1022413882503069718) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958515) (lf 7231844335302459260950) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 963886877416013908) (lf 14027202705) (lf 14027202705)) (node (lf 11879686313) (lf 9371873833230728282170) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215052822) (lf 936845487771353136) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980484285) (lf 855771894291824672) (lf 16980484285) (lf 16980484285))) (node (node (lf 12550627475) (lf 810734801056595998) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 981897975981359182) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232641437727) (lf 6936696424625011425292) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244321) (lf 1044938474622779448) (lf 3244321) (lf 3244321))) (node (node (lf 8191210140627843104910) (lf 837764095402262572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 55531042054213) (lf 1117019159479058534) (lf 55531042054213) (lf 55531042054213)) (node (lf 892971) (lf 7674692289463813898254) (lf 892971) (lf 892971)) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 9371909854331165917228) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 1022420478901846028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 6936669407425293664276) (lf 1663147) (lf 1663147))) (node (node (lf 9887797105876965343236) (lf 963869285229969460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460059301) (lf 9371864822732938641460) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465225) (lf 1022407286104293408) (lf 5436465225) (lf 5436465225)) (node (lf 8121131109) (lf 7674737329858134196246) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182981059645284720644) (lf 126452763508836) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 9150620990736868098106) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043093) (lf 1130517868430622782) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 8560289137286418513952) (lf 3195139) (lf 3195139))) (node (node (lf 1548449) (lf 9371873817837565493278) (lf 1548449) (lf 1548449)) (node (lf 16980091053) (lf 116555749556308) (lf 16980091053) (lf 16980091053)) (node (lf 778321) (lf 8191020979543525720078) (lf 778321) (lf 778321)) (node (lf 3309873) (lf 8560226106682844512324) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 11342766243) (lf 9372080991117006307372) (lf 11342766243) (lf 11342766243)) (node (lf 5302214667) (lf 1022408384407977998) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 792714902036152340) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1144016568860000314) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189316623) (lf 9150566944242804670516) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698586323) (lf 1130525562998865952) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 8191147086930162090010) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642899) (lf 138546787516423) (lf 14429642899) (lf 14429642899)) (node (lf 12819161239) (lf 9371900864724097204300) (lf 12819161239) (lf 12819161239)) (node (lf 9224371956382669815962) (lf 1022435876628267088) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195149) (lf 8191327236412815376420) (lf 3195149) (lf 3195149))) (node (node (lf 17044242358287) (lf 9371927861033094037534) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325151) (lf 9371981935014948159574) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 6936669404126758780942) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3350935))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 7046897705) (lf 954858786031042606) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 1022413882368851988) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040714415) (lf 6493947550754970746902) (lf 16040714415) (lf 16040714415))) (node (node (lf 3288604689) (lf 963883579015348302) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 7600977394952135344186) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564368581) (lf 1022424878693253158) (lf 14564368581) (lf 14564368581)) (node (lf 136905574121688) (lf 7674584212968361459744) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 972865490711134356) (lf 7822194193255813709854) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178115550791936065562) (lf 1135019264605814860) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604055) (lf 7231790286609372577804) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 7305793455477668479024) (lf 3227927) (lf 3227927))) (node (node (lf 87421577519247) (lf 7822203208151649861676) (lf 87421577519247) (lf 87421577519247)) (node (lf 12752126112) (lf 9372063002007264231514) (lf 12752126112) (lf 12752126112)) (node (lf 66528037642341) (lf 7969714093854136991758) (lf 66528037642341) (lf 66528037642341)) (lf 3457357))) (node (node (node (lf 1384601) (lf 918828890909671468) (lf 1384601) (lf 1384601)) (node (lf 11745452195) (lf 1135002771931398190) (lf 11745452195) (lf 11745452195)) (node (lf 114912858267791) (lf 1022439171270885398) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 1144030862041055239) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 9150539925943575281722) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748119) (lf 1044959919931719728) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523604031) (lf 1044923081459957792) (lf 8523604031) (lf 8523604031))) (node (node (lf 120409073901723) (lf 9371756724247253647390) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 1117005965339426894) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612375) (lf 8191093036038052151308) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260709) (lf 7674701321951836094524) (lf 3260709) (lf 3260709))) (node (node (lf 2214846489) (lf 7822338316140471222316) (lf 2214846489) (lf 2214846489)) (node (lf 97926681115941660810297348) (lf 9372063008604333998182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 811051) (lf 8191210130727875624974) (lf 811051) (lf 811051)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 9371927868729675431980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 1022431474018287628) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 6493974571253223391252) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758734477) (lf 1116991672560844852) (lf 13758734477) (lf 13758734477)) (node (lf 130304812916909) (lf 7896161325630509187124) (lf 130304812916909) (lf 130304812916909)) (node (lf 7583965257) (lf 124805307629600) (lf 7583965257) (lf 7583965257)) (node (lf 8389566549) (lf 6493974574551758274586) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295670933) (lf 138547391594596) (lf 14295670933) (lf 14295670933)) (node (lf 93091568025198314593337380) (lf 1135009369001164858) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311374647448) (lf 1022425980218163268) (lf 119311374647448) (lf 119311374647448)) (node (lf 3326211) (lf 8191147092427720228900) (lf 3326211) (lf 3326211))) (node (node (lf 846764701211852940) (lf 9298113863140357341214) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705567) (lf 9371981933915436531796) (lf 69823216705567) (lf 69823216705567)) (node (lf 729121) (lf 6124994650483552600078) (lf 729121) (lf 729121)) (node (lf 3178809) (lf 8560289163674697580624) (lf 3178809) (lf 3178809)))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 15503581351) (lf 9371756733043346669614) (lf 15503581351) (lf 15503581351)) (node (lf 14698520779) (lf 1022424877082640398) (lf 14698520779) (lf 14698520779)) (node (lf 7584210991) (lf 8191147083631627206676) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600770206283894702214) (lf 112159112331340) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957880799342247591950) (lf 1116991671688265780) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134467) (lf 124805576065060) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 8191201130125690634266) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 139646433361927) (lf 2214797335) (lf 2214797335)) (node (lf 12752044182) (lf 9371909871923351961676) (lf 12752044182) (lf 12752044182)) (node (lf 1794253) (lf 999917871176597592) (lf 1794253) (lf 1794253)) (node (lf 3162383) (lf 936839987327336486) (lf 3162383) (lf 3162383))) (node (node (lf 52228882915343) (lf 1134993975838277662) (lf 52228882915343) (lf 52228882915343)) (node (lf 140200551866527) (lf 9298276023513268551766) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 7674539167076483022862) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))) (node (node (node (lf 598033) (lf 927828393717252126) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 9150548926545760272430) (lf 11879653541) (lf 11879653541)) (node (lf 14027432077) (lf 1022424877485293588) (lf 14027432077) (lf 14027432077)) (node (lf 7584194609) (lf 7305604289999667413014) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805715087) (lf 1035941172919189582) (lf 10805715087) (lf 10805715087)) (node (lf 62125695688749) (lf 8486421110491804434490) (lf 62125695688749) (lf 62125695688749)) (node (lf 1761367) (lf 1044959919260631078) (lf 1761367) (lf 1761367)) (node (lf 1007707) (lf 7674593220167616217120) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 9150359766565317345310) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 9372081008709192351820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523603999) (lf 7305586270103599759372) (lf 8523603999) (lf 8523603999)) (node (lf 3162395) (lf 7674737344151785357360) (lf 3162395) (lf 3162395))) (node (node (lf 122608365592731) (lf 7527082324569524437036) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624729795) (lf 1135033558256894052) (lf 13624729795) (lf 13624729795)) (node (lf 16644907238) (lf 7674584203072756809742) (lf 16644907238) (lf 16644907238)) (lf 3440975))) (node (node (node (lf 1812045835) (lf 981879285692973100) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 7527109350565335220276) (lf 12550758539) (lf 12550758539)) (node (lf 122609439694991) (lf 1022408385213284378) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056437) (lf 8191093041535610290198) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 117656670568534) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 963872582355566650) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 124809065988152) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204511576254) (lf 7305766425083811184672) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 10805797013) (lf 837756399626174494) (lf 10805797013) (lf 10805797013)) (node (lf 12685107373) (lf 1117005965339525198) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612319) (lf 8191147079233580695564) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 8560226102284798001212) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 9371864818334892130348) (lf 1319065) (lf 1319065)) (node (lf 116561924366468) (lf 1144052852273938544) (lf 116561924366468) (lf 116561924366468)) (node (lf 1941731) (lf 8560181040999756775438) (lf 1941731) (lf 1941731)) (lf 3490139))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 7896161321232462676012) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1022401787203895308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 675621311724306452) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 1144008872412823596) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 9371783757939645825076) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781587041621250719886) (lf 1130511268944838682) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 846759197344727062) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 1144031962157006934) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 9298140900131284402234) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 1022431477239513148) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040505) (lf 8560172043696106668064) (lf 1040505) (lf 1040505))) (node (node (lf 12684845197) (lf 9150503881753393463326) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 9372081009808703979598) (lf 16980091061) (lf 16980091061)) (node (lf 1004422578034032798) (lf 8560226075896518934540) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408175) (lf 8560181067388035842110) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1144008871808630828) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1022398488803180558) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 8191075026037589147668) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370651179753903570950) (lf 918836587491065914) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709976289488486564) (lf 9150539922645040398388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027440272) (lf 1130511269347491872) (lf 14027440272) (lf 14027440272)) (node (lf 16980582645) (lf 7674566195271317061658) (lf 16980582645) (lf 16980582645))) (node (node (lf 10256524826167014998022) (lf 1135033558861054054) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098981675319574692) (lf 927853680135880780) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765696389844703002698) (lf 1044959921273897028) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 7231970443788607258660) (lf 3178761) (lf 3178761))) (node (node (lf 52229017165851) (lf 9150548917749667250206) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325087) (lf 9372062998708729348180) (lf 12819325087) (lf 12819325087)) (node (lf 811043) (lf 7231799294908138962958) (lf 811043) (lf 811043)) (lf 3359035))) (node (node (node (lf 122887) (lf 3506557) (lf 122887) (lf 122887)) (node (lf 3825541159) (lf 9371783754641110941742) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 1022435872199081998) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 7674692292762348781588) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 1117004865827602439) (lf 1140973581) (lf 1140973581)) (node (lf 97318524477583) (lf 9298194940028278063156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1022431475628900388) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 8191291202118238208026) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825475609) (lf 1144050653854679160) (lf 3825475609) (lf 3825475609)) (node (lf 1405189058262794264) (lf 112157703045196) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 138553096569036) (lf 5903597691702104670220) (lf 138553096569036) (lf 138553096569036)) (node (lf 3178773) (lf 1044931877552980016) (lf 3178773) (lf 3178773))) (node (node (lf 52231030431759) (lf 1116979577060458526) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819341473) (lf 1117012562409193562) (lf 12819341473) (lf 12819341473)) (node (lf 1071984270166999238) (lf 6493974567954688507918) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3211591))) (node (node (node (lf 1253511) (lf 86870344990750) (lf 1253511) (lf 1253511)) (node (lf 3959791659) (lf 95665028628526) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 1044959918052671508) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225344864161882050265136) (lf 720658407509721110) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14026940557) (lf 1135020364855738446) (lf 14026940557) (lf 14026940557)) (node (lf 11879702701) (lf 8486430117691059191866) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1130512369932877872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056379) (lf 8191147090228696973344) (lf 2056379) (lf 2056379))) (node (node (lf 10671579275) (lf 9371729702649489375262) (lf 10671579275) (lf 10671579275)) (node (lf 33539064504365) (lf 963883576666538062) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909873183) (lf 8559982881516640485388) (lf 52232909873183) (lf 52232909873183)) (node (lf 3490079) (lf 936852081955274808) (lf 3490079) (lf 3490079))) (node (node (lf 7010483411371519295630) (lf 9371756731943835041836) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55531042021443) (lf 1135043453861691492) (lf 55531042021443) (lf 55531042021443)) (node (lf 893027) (lf 8560081961807954444302) (lf 893027) (lf 893027)) (lf 3473749)))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1022408384273760268) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859755) (lf 8191029990041315360788) (lf 1859755) (lf 1859755))) (node (node (lf 1155085) (lf 1135002772535476270) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 918833287546896436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1022439171539320858) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8191201127926667378710) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 1135026961791287386) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 1116994970223149114) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120901719) (lf 1130525564877914172) (lf 8120901719) (lf 8120901719)) (node (lf 1024113) (lf 8191291205416773091360) (lf 1024113) (lf 1024113))) (node (node (lf 12684894357) (lf 927828392173748254) (lf 12684894357) (lf 12684894357)) (node (lf 12685058221) (lf 981901274516242516) (lf 12685058221) (lf 12685058221)) (node (lf 6376071249) (lf 6493920524759159963662) (lf 6376071249) (lf 6376071249)) (node (lf 3522863) (lf 8191327250706466537534) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1144008871808729132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 1022405085873045518) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 7231862348601457147924) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938927759) (lf 102263507779642) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 9150548929844295155764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1130517866417356832) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 6936714446720102334490) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429659287) (lf 136347495825415) (lf 14429659287) (lf 14429659287)) (node (lf 1098981675319459988) (lf 954875278705459276) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584825607806998102042) (lf 1130525565549002822) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 7674701308757696561188) (lf 3293449) (lf 3293449))) (node (node (lf 34636831121423) (lf 981871587702292510) (lf 34636831121423) (lf 34636831121423)) (node (lf 2089151) (lf 1117010363385938006) (lf 2089151) (lf 2089151)) (node (lf 59930430971973) (lf 8559964868217642598414) (lf 59930430971973) (lf 59930430971973)) (lf 3506491))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 7046766629) (lf 9150512897748741242926) (lf 7046766629) (lf 7046766629)) (node (lf 59928551661581) (lf 1130491477332590612) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 8560226080294565445652) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214731789) (lf 1144026463994478599) (lf 2214731789) (lf 2214731789)) (node (lf 105015105904783) (lf 9298276004821570879540) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063486623764) (lf 1044959919126413348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905574121688) (lf 738678303577374752) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10805780629) (lf 6641602572536254922782) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 9150621000632472748108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604059) (lf 5903624713299868942348) (lf 8523604059) (lf 8523604059)) (node (lf 3326229) (lf 8560136023695180660784) (lf 3326229) (lf 3326229))) (node (node (lf 122606352326807) (lf 9372062969021915398174) (lf 122606352326807) (lf 122606352326807)) (node (lf 12752224432) (lf 1135026961187209306) (lf 12752224432) (lf 12752224432)) (node (lf 62129454243941) (lf 7231844330904412749838) (lf 62129454243941) (lf 62129454243941)) (lf 3342663))) (node (node (node (lf 1384581) (lf 1144001175697211422) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 9150620984139798331438) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644899552838074382) (lf 124804636540950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 7305631311597431685142) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252850316) (lf 116557158842452) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 8043735281518988918842) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038389123694614) (lf 1022435874480783408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1139548161054703804) (lf 936836688792453152) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627467) (lf 810734801861902366) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 9150566958536455831630) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418591) (lf 7674566187574735667212) (lf 69825364418591) (lf 69825364418591)) (node (lf 3277089) (lf 972881979022753848) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843072142) (lf 837764096207568940) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042086981) (lf 1135033558256975974) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 8191201123528620867598) (lf 909387) (lf 909387)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 981879283478380588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442438) (lf 1022421578413490188) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9224444023323630321834) (lf 7305604288900155785236) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81000834017446539126980612) (lf 981883683739484212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 927840486801653812) (lf 103915728511141) (lf 103915728511141)) (node (lf 7583965263) (lf 1022408385615937568) (lf 7583965263) (lf 7583965263)) (node (lf 8121131093) (lf 8191291199919214952470) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876947) (lf 8926396516) (lf 10268876947) (lf 10268876947)) (node (lf 31339638464533) (lf 9298194943326812946490) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043033) (lf 1022439173955239998) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227907) (lf 792723698129174564) (lf 3227907) (lf 3227907))) (node (node (lf 1220749) (lf 954849989132714014) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 1117009263874310228) (lf 1564735) (lf 1564735)) (node (lf 778273) (lf 8559955861018387841038) (lf 778273) (lf 778273)) (node (lf 3375413) (lf 8560289157077627813956) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 11745435815) (lf 7822230230848925761582) (lf 11745435815) (lf 11745435815)) (node (lf 6107521091) (lf 1022413881966198798) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 7231916391796985692180) (lf 7584211047) (lf 7584211047))) (node (node (lf 113810124955787) (lf 927853682350473292) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994319) (lf 9371927873127721943092) (lf 34637904994319) (lf 34637904994319)) (node (lf 14295916739) (lf 1044959918857977888) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 8560081968405024210970) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429708439) (lf 138547525812336) (lf 14429708439) (lf 14429708439)) (node (lf 12752142502) (lf 963882477960216652) (lf 12752142502) (lf 12752142502)) (node (lf 14698586317) (lf 1130522267685158992) (lf 14698586317) (lf 14698586317)) (node (lf 3244301) (lf 8560289139485441769508) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870935) (lf 1035914782559731742) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325103) (lf 1117010363386036310) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 7010456380421731205134) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567))) (node (node (node (lf 139271) (lf 8926396423) (lf 139271) (lf 139271)) (node (lf 11342766245) (lf 9150539919346505515054) (lf 11342766245) (lf 11342766245)) (node (lf 14027432139) (lf 124804502323220) (lf 14027432139) (lf 14027432139)) (node (lf 62129856913489) (lf 6936669408524805292054) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436088337) (lf 981897977390645326) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 7896125300132025040954) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564368533) (lf 1022431475763118118) (lf 14564368533) (lf 14564368533)) (node (lf 16712007896) (lf 7969732118148251156512) (lf 16712007896) (lf 16712007896))) (node (node (lf 1269787) (lf 8043555122140730982430) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 1144026463994773580) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6376054815) (lf 7674512144379207122956) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 7674728336952530599984) (lf 3277079) (lf 3277079))) (node (node (lf 122606218076311) (lf 783720899873718316) (lf 122606218076311) (lf 122606218076311)) (node (lf 12617908384) (lf 9372081016405773746266) (lf 12617908384) (lf 12617908384)) (node (lf 62129454227529) (lf 8191075022739054264334) (lf 62129454227529) (lf 62129454227529)) (lf 3490125))) (node (node (node (lf 756688309946728580) (lf 918828891043889196) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 12550791339) (lf 1144009971320356910) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945487) (lf 1044959918186889238) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 738672806019235862) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 981902375437156438) (lf 1812127763) (lf 1812127763)) (node (lf 1482931) (lf 9371900854828492554298) (lf 1482931) (lf 1482931)) (node (lf 122610110881991) (lf 124807186710584) (lf 122610110881991) (lf 122610110881991)) (node (lf 115457101795695841518534718) (lf 7674692299359418548256) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073868947) (lf 7527109338470707314718) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399665325) (lf 1144027563506303054) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245099679) (lf 7231916387398939181068) (lf 122610245099679) (lf 122610245099679)) (node (lf 3309861) (lf 8560172059089269456956) (lf 3309861) (lf 3309861))) (node (node (lf 2214846481) (lf 8043699245025388494892) (lf 2214846481) (lf 2214846481)) (node (lf 954875284410613892) (lf 9372081023002843512934) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 614443) (lf 8560145012202737745934) (lf 614443) (lf 614443)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 1035922479141126188) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286983) (lf 1022435872064864268) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 720657307998093332) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 1135006071070359604) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 8043735278220454035508) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858316945) (lf 137999447162912) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 6936696432321592819738) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 139646903238756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025196665124454420) (lf 1144016568390123578) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136354006220952) (lf 1022431477776384068) (lf 136354006220952) (lf 136354006220952)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 9371900839435329765406) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 1117009263874408532) (lf 69823216607263) (lf 69823216607263)) (node (lf 663585) (lf 6493929531958414721038) (lf 663585) (lf 663585)) (lf 3211577))) (node (node (node (lf 1155205) (lf 3391869) (lf 1155205) (lf 1155205)) (node (lf 8486285992611741450374) (lf 7527109347266800336942) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1022425976594284558) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 8560081965106489327636) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 112159112429644) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169870) (lf 1135006070466183220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 1022420480512458788) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7969849208440028119066) (lf 2039929) (lf 2039929))) (node (node (lf 3825410071) (lf 139647037456496) (lf 3825410071) (lf 3825410071)) (node (lf 104465551376534) (lf 981896876469731404) (lf 104465551376534) (lf 104465551376534)) (node (lf 2072795) (lf 1130525566756962392) (lf 2072795) (lf 2072795)) (node (lf 3211535) (lf 1044926379994841126) (lf 3211535) (lf 3211535))) (node (node (lf 52231030431771) (lf 1144001175227236382) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 9372062999808240975958) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798918) (lf 7969687072256372719630) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260741))) (node (node (node (lf 598041) (lf 954849991347306526) (lf 598041) (lf 598041)) (node (lf 15637749925) (lf 9371909855430677545006) (lf 15637749925) (lf 15637749925)) (node (lf 13758931085) (lf 1022425976996937748) (lf 13758931085) (lf 13758931085)) (node (lf 7584161873) (lf 7674539171474529533974) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456911) (lf 113258624057422) (lf 11879456911) (lf 11879456911)) (node (lf 62125695672361) (lf 918836586081779770) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 124806381371440) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007675) (lf 792721499105919008) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 9297933719155262193694) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 954876378217087054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 7674521151578461880332) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277083) (lf 8191246178216592326704) (lf 3277083) (lf 3277083))) (node (node (lf 105014031999119) (lf 7822230229749414133804) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161633475) (lf 1144040757645852772) (lf 14161633475) (lf 14161633475)) (node (lf 15638249640) (lf 8191093037137563779086) (lf 15638249640) (lf 15638249640)) (lf 3457359))) (node (node (node (lf 1812062219) (lf 94566926385196) (lf 1812062219) (lf 1812062219)) (node (lf 6862972516324592599178) (lf 7822257255745224917044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122609439662223) (lf 1130500273828397082) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007267) (lf 7305658333195195957270) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 117656804786262) (lf 14161191059) (lf 14161191059)) (node (lf 1532083) (lf 9371909862027747311674) (lf 1532083) (lf 1532083)) (node (lf 999917878962176198) (lf 138003608223800) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1148555359906676926) (lf 7674701306558673305632) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1319067) (lf 9150422816960100646942) (lf 1319067) (lf 1319067)) (node (lf 139100906021037) (lf 1135020364117442638) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579599) (lf 8560081960708442816524) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375405) (lf 8560262131081817030716) (lf 3375405) (lf 3375405))) (node (node (lf 1319057) (lf 927836087949836332) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 8191291195521168441358) (lf 2056429) (lf 2056429)) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3391845) (lf 90119) (lf 90119)) (node (lf 12013838499) (lf 954857685714108460) (lf 12013838499) (lf 12013838499)) (node (lf 118211393151171) (lf 1022405085738827788) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958091) (lf 6936651393026784149524) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 918829990421299246) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 7822338320538517733428) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297806) (lf 1022425977399590938) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056371) (lf 936831191234314262) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 119855693725786) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9371927876426256826426) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130517868296405052) (lf 1777753) (lf 1777753)) (node (lf 1040497) (lf 7674737335355692335136) (lf 1040497) (lf 1040497))) (node (node (lf 1269901) (lf 9371864810638310735902) (lf 1269901) (lf 1269901)) (node (lf 1548461) (lf 963886876006727764) (lf 1548461) (lf 1548461)) (node (lf 1144036915530088606) (lf 8560289126291302236172) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3440943) (lf 7969930293024530235454) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 1035922479812231212) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047094345) (lf 1022399588314824718) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 8560009907512451268628) (lf 8389501005) (lf 8389501005))) (node (node (lf 81605370723237347941498886) (lf 954865384510095418) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707655931444491223180) (lf 9298113875234985246772) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027423888) (lf 1022425977802244128) (lf 14027423888) (lf 14027423888)) (node (lf 16712114389) (lf 7969714100451206758426) (lf 16712114389) (lf 16712114389))) (node (node (lf 84023517438318590189256710) (lf 1144040758115811430) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098981675319574676) (lf 927853680941187148) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12765696389844703002650) (lf 1130531062973005892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 7674692301558441803812) (lf 3211529) (lf 3211529))) (node (node (lf 18144022421519) (lf 9298122870339612098590) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114325179) (lf 9372081013107238862932) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 7305586271203111387150) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 918829989012013102) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1022439170734014478) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 7969840197942238478356) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 1135019265209892940) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221927) (lf 1116991671688364084) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 1022435873675477028) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 8560226083593100328986) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 1144052852743716988) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1117004865827799116) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1826911) (lf 6493893502061884063756) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7674692308155511570480) (lf 3195157) (lf 3195157))) (node (node (lf 86441664369572614550798350) (lf 1134993975838375966) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819243169) (lf 1144034160576069722) (lf 12819243169) (lf 12819243169)) (node (lf 1071984270166999206) (lf 720654009463209998) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227975))) (node (node (node (lf 1384583) (lf 86870479208478) (lf 1384583) (lf 1384583)) (node (lf 3959808043) (lf 1116988373153382446) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 1022401787874983958) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 6936696430122569564182) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 1144027563976278094) (lf 11879587985) (lf 11879587985)) (node (lf 11879702697) (lf 927843785336537146) (lf 11879702697) (lf 11879702697)) (node (lf 103366625961301253300994070) (lf 936845486160740400) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 8560081971703559094304) (lf 2072701) (lf 2072701))) (node (node (lf 12550660251) (lf 6862999530218191224862) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860085) (lf 963883577471844430) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 6493974566855176880140) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 972880879511109688) (lf 3178785) (lf 3178785))) (node (node (lf 8191075032088930599054) (lf 7527109346167288709164) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 1144050653250650212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007725) (lf 846754799298215950) (lf 1007725) (lf 1007725)) (lf 3490133)))) (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 55528357404707) (lf 963864884968865836) (lf 55528357404707) (lf 55528357404707)) (node (lf 963883583311200390) (lf 1022413881831981068) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2056395) (lf 8559964871516177481748) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 918833288956182580) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 9150503893848021368884) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 1130525562596212762) (lf 5436465229) (lf 5436465229)) (node (lf 1126034062429536434) (lf 8191210135125922136086) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 10182836929063844724740) (lf 1144034161046044762) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 29140480991253) (lf 1144016568390025274) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401625) (lf 1044959920737026108) (lf 5973401625) (lf 5973401625)) (node (lf 991345) (lf 8560226086891635212320) (lf 991345) (lf 991345))) (node (node (lf 1319061) (lf 9150512888952648220702) (lf 1319061) (lf 1319061)) (node (lf 139100905971885) (lf 9150566961834990714964) (lf 139100905971885) (lf 139100905971885)) (node (lf 778329) (lf 6936642382528994508814) (lf 778329) (lf 778329)) (node (lf 3244337) (lf 8560262132181328658494) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 10847144904496058220550) (lf 9298276000423524368428) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214723) (lf 1130491476929937422) (lf 5302214723) (lf 5302214723)) (node (lf 16980484269) (lf 7674584206371291693076) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 1116994971095728186) (lf 113810124972175) (lf 113810124972175)) (node (lf 1433647) (lf 9371909858729212428340) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 1022435873407041568) (lf 5839151123) (lf 5839151123)) (node (lf 16443416757) (lf 7674584209669826576410) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671546515) (lf 138546787516421) (lf 10671546515) (lf 10671546515)) (node (lf 12819259559) (lf 9150539935839179931724) (lf 12819259559) (lf 12819259559)) (node (lf 14967070923) (lf 1044959921408114758) (lf 14967070923) (lf 14967070923)) (node (lf 3326217) (lf 7674728330355460833316) (lf 3326217) (lf 3326217))) (node (node (lf 52229017165839) (lf 9150566932148176764958) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 1144031961552814166) (lf 12819226783) (lf 12819226783)) (node (lf 57731139018789) (lf 5903651735997144842254) (lf 57731139018789) (lf 57731139018789)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 3825606697) (lf 9371873826633658515502) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 1022407285298987028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 8560289130689348747284) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473613) (lf 1144026464598868044) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 9372062981116543303732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308434414017740820) (lf 1022413883576811558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712106216) (lf 6936714450018637217824) (lf 16712106216) (lf 16712106216))) (node (node (lf 14563877013) (lf 6862963501421172195358) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 9371981929517390020684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087583) (lf 6051198665889813790732) (lf 6376087583) (lf 6376087583)) (node (lf 3162391) (lf 7305766433879904206896) (lf 3162391) (lf 3162391))) (node (node (lf 105014166282383) (lf 9372080983420424912926) (lf 105014166282383) (lf 105014166282383)) (node (lf 12752224416) (lf 1144034160576168026) (lf 12752224416) (lf 12752224416)) (node (lf 66527500755045) (lf 7305631307199385174030) (lf 66527500755045) (lf 66527500755045)) (lf 3375437))) (node (node (node (lf 1253521) (lf 1144001175831429150) (lf 1253521) (lf 1253521)) (node (lf 12550774955) (lf 9371981913024715604014) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 1022424877619511318) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 116557158940756) (lf 1204243) (lf 1204243)) (node (lf 797232803100295312) (lf 8486457139288823463994) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110882003) (lf 1022439173015715888) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089087) (lf 972865486348288032) (lf 2089087) (lf 2089087))) (node (node (lf 14698111115) (lf 9150395795362336374814) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 9298140911126400680014) (lf 12685107373) (lf 12685107373)) (node (lf 69825364353055) (lf 8560009903114404757516) (lf 69825364353055) (lf 69825364353055)) (node (lf 3359011) (lf 1044939574134423608) (lf 3359011) (lf 3359011))) (node (node (lf 8191210140077751713934) (lf 9371783753541599313964) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 1144040757645934694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909355) (lf 7674701296663068655630) (lf 909355) (lf 909355)) (lf 3473751)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 981879284283686956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 1022424876948422668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 7674539170375017906196) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483268) (lf 1035926879268028468) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 9150512901047276126260) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 1022413883174158368) (lf 5436465169) (lf 5436465169)) (node (lf 8121131061) (lf 8560226081394077073430) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147925139) (lf 9060614244) (lf 12147925139) (lf 12147925139)) (node (lf 33538661720085) (lf 9371981919621785370682) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762026649) (lf 1130525565012131902) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260675) (lf 6936768495413189017636) (lf 3260675) (lf 3260675))) (node (node (lf 1548437) (lf 954849989938020382) (lf 1548437) (lf 1548437)) (node (lf 34638576082975) (lf 1144030862041186388) (lf 34638576082975) (lf 34638576082975)) (node (lf 729169) (lf 5682272792713718054926) (lf 729169) (lf 729169)) (node (lf 3424565) (lf 8560289158177139441734) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 810743597954924590) (lf 11745419427) (lf 11745419427)) (node (lf 6107521035) (lf 124804099670030) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 7305703368091958116372) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198828687) (lf 963882479369502796) (lf 113811198828687) (lf 113811198828687)) (node (lf 34637770711055) (lf 1035926877187637300) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 1022408385884373028) (lf 14295916691) (lf 14295916691)) (node (lf 8523800679) (lf 846761396367982618) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 139646433361925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12752142486) (lf 9150548943038434689100) (lf 12752142486) (lf 12752142486)) (node (lf 16980336853) (lf 1130525566220091472) (lf 16980336853) (lf 16980336853)) (node (lf 3260685) (lf 792724797640802342) (lf 3260685) (lf 3260685))) (node (node (lf 52228882915351) (lf 86868935606302) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325087) (lf 1135024762163953750) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 7231817309306648477710) (lf 1892455) (lf 1892455)) (lf 3178821))) (node (node (node (lf 204817) (lf 136348368306183) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 9371900848231422787630) (lf 11879653543) (lf 11879653543)) (node (lf 14027432133) (lf 137998641856532) (lf 14027432133) (lf 14027432133)) (node (lf 62129856913457) (lf 7010456384819777716246) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5436219409) (lf 981897977524863054) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 8043699252721969889338) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 1022439172344627238) (lf 16443416725) (lf 16443416725)) (node (lf 1024123) (lf 8191093047033168429088) (lf 1024123) (lf 1024123))) (node (node (lf 32437673615379) (lf 774706004037566494) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015911276699) (lf 9298276018015710412876) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 8559955859918876213260) (lf 8523604047) (lf 8523604047)) (node (lf 3293463) (lf 8191237171017337569328) (lf 3293463) (lf 3293463))) (node (node (lf 105014032031887) (lf 783720900679024684) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 126451354222692) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227497) (lf 8560009904213916385294) (lf 62129454227497) (lf 62129454227497)) (lf 3359055))) (node (node (node (lf 1138699) (lf 954857687928700972) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 9298276001523035996206) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 1130491477735243802) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 6936714444521079078934) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 117656670470230) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8043744288718243676218) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 124807723647032) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204511707358) (lf 7969840204539308245024) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 120409073868939) (lf 8043618172535514284062) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107381) (lf 1035941171509903438) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612367) (lf 7305703363693911605260) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162407) (lf 7969930291925018607676) (lf 3162407) (lf 3162407))) (node (node (lf 1297054836638023696) (lf 918828889500385324) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 112163408068740) (lf 1135043453861691504) (lf 112163408068740) (lf 112163408068740)) (node (lf 109412288176133264657432618) (lf 7674728318260832927758) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (node (lf 810740302977712260) (lf 94565517000748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 1022439170599796748) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 6936696429023057936404) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 1144013269854748677) (lf 1171471) (lf 1171471)) (node (lf 103915460010125) (lf 954862083760619572) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027440332) (lf 1022420480244023328) (lf 14027440332) (lf 14027440332)) (node (lf 7852564565) (lf 7010483408616565243930) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 139647037456484) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 9298276008120105762874) (lf 103915996995749) (lf 103915996995749)) (node (lf 136354006204568) (lf 1022435875822960708) (lf 136354006204568) (lf 136354006204568)) (node (lf 3514795) (lf 936838887815708708) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454295) (lf 8043744273325080887326) (lf 18144022454295) (lf 18144022454295)) (node (lf 1432213954964602910) (lf 1135023662652325972) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1585318751787155488) (lf 675618013189423118) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3227961))) (node (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 837765195719196718) (lf 1384489) (lf 1384489)) (node (lf 14698537163) (lf 936826794463068174) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 936830091722686484) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842271574581174406) (lf 112159246647372) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943849737030778894) (lf 1144013269855141940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569923) (lf 1022421580024102948) (lf 14698569923) (lf 14698569923)) (node (lf 66528440295481) (lf 8191210137324945391642) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214797333) (lf 1135043454465704056) (lf 2214797333) (lf 2214797333)) (node (lf 1405154423310975000) (lf 9150566957436944203852) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1745101) (lf 1044959922616074328) (lf 1745101) (lf 1745101)) (node (lf 3244303) (lf 8560181054193896308774) (lf 3244303) (lf 3244303))) (node (node (lf 34636696838159) (lf 1035914783230836766) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 9372081014206750490710) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 8191048001141289992206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293509))) (node (node (node (lf 598057) (lf 963857190736281630) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 981880383795314734) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1022431474555158548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161841) (lf 8191048005539336503318) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940559) (lf 113258758275150) (lf 14026940559) (lf 14026940559)) (node (lf 11215841098488869093392) (lf 9150503897146556252218) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1022420481317765168) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072827) (lf 7231916398394055458848) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707979) (lf 9371720695450234617886) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224218816401005428890) (lf 9150539936938691559502) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 8559964867118130970636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408159) (lf 8560181059691454447664) (lf 3408159) (lf 3408159))) (node (node (lf 122606218043535) (lf 8043591158634331406380) (lf 122606218043535) (lf 122606218043535)) (node (lf 8338874188302428700867) (lf 136347495825508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355080093864) (lf 7231916388498450808846) (lf 136355080093864) (lf 136355080093864)) (lf 3490127))) (node (node (node (lf 9597722763) (lf 1116987274514333740) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 837768493448773684) (lf 1417261) (lf 1417261)) (node (lf 131406606491791) (lf 1022421579353014298) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007251) (lf 7674638250666331865110) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1135024762768031830) (lf 10403111059) (lf 10403111059)) (node (lf 1466531) (lf 8486484160886587736122) (lf 1466531) (lf 1466531)) (node (lf 999917878962176150) (lf 127558583386168) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8523849841) (lf 7969849211738563002400) (lf 8523849841) (lf 8523849841))) (node (node (lf 10403094669) (lf 9297996769550045495326) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 1144027563506401358) (lf 16980091067) (lf 16980091067)) (node (lf 122609976598687) (lf 936825693676175372) (lf 122609976598687) (lf 122609976598687)) (node (lf 3440941) (lf 8560172060188781084734) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 927836088755142700) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1022395190134030348) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 8560289127390813863950) (lf 1941707) (lf 1941707)) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 954857686519414828) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 1130491476795719692) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 7305586274501646270484) (lf 1958059) (lf 1958059))) (node (node (lf 13624369291) (lf 95666438012974) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 7896125296833490157620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125265038) (lf 1130512368456482842) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 999881586957025302) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 119855693824090) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 1035930175722520634) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973401685) (lf 1022435875286089788) (lf 5973401685) (lf 5973401685)) (node (lf 8389599345) (lf 8560181050895361425440) (lf 8389599345) (lf 8389599345))) (node (node (lf 1548443) (lf 8043708244528061857822) (lf 1548443) (lf 1548443)) (node (lf 16980091053) (lf 9150548947436481200212) (lf 16980091053) (lf 16980091053)) (node (lf 1144036915530023070) (lf 5534689832924518449166) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3457327) (lf 8191291221909447508030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 56628003266595) (lf 1116987273641852972) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047159881) (lf 1022401787338113038) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 738671706507608084) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 963872583764852794) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707709976289488486540) (lf 9371900851529957670964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1130512368859136032) (lf 5839167571) (lf 5839167571)) (node (lf 16712114357) (lf 8191075029336124031002) (lf 16712114357) (lf 16712114357))) (node (node (lf 10256777027746147745798) (lf 1144040758250029158) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1098977826827436180) (lf 9150512914241415659596) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765696389844702937114) (lf 1022431477910601798) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 7969840206738331500580) (lf 3227913) (lf 3227913))) (node (node (lf 34636831121431) (lf 9371909846634584522782) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564847) (lf 981902374027870294) (lf 1564847) (lf 1564847)) (node (lf 1859779) (lf 7674521152677973508110) (lf 1859779) (lf 1859779)) (lf 3440955))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 3288670245) (lf 9150503890549486485550) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 1130525561790906382) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 8191201126827155750932) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 1144026463994478597) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 1135006070466281524) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308436063486623812) (lf 1022439172210409508) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 113643491687329514818043960) (lf 8560289133987883630618) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780631) (lf 1144052852273938439) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1144026463994675276) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 7674485122781442850828) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 7969840213335401267248) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614550765582) (lf 1144001175227334686) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685025441) (lf 1035947768579670106) (lf 12685025441) (lf 12685025441)) (node (lf 1071983720075411622) (lf 6936696425724523053070) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260743))) (node (node (node (lf 1187973) (lf 1116979577932939294) (lf 1187973) (lf 1187973)) (node (lf 3959775267) (lf 1144009971320258606) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465358) (lf 1022405086409916438) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 7010483406417541988374) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 1144027564110495822) (lf 14027071633) (lf 14027071633)) (node (lf 11879702673) (lf 9298086856935755857978) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215151126) (lf 1022431476434206768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 846764694902865952) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698143899) (lf 7527082316872943042590) (lf 14698143899) (lf 14698143899)) (node (lf 68723570860077) (lf 9371909873022863589454) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 720652909951582220) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 999902477677985848) (lf 3211553) (lf 3211553))) (node (node (lf 8191210140627843104918) (lf 7822257251347178405932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55530505183301) (lf 1144052852273938532) (lf 55530505183301) (lf 55530505183301)) (node (lf 893003) (lf 999877188910514190) (lf 893003) (lf 893003)) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3408231) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 963864885774172204) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 124803965452300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056363) (lf 6493947549655459119124) (lf 2056363) (lf 2056363))) (node (node (lf 9887652990688889487364) (lf 954862085975212084) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 9298077846437966217268) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1044959918455324698) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 7674728322658879438870) (lf 2007157) (lf 2007157))) (node (node (lf 10182981044251920580612) (lf 1144034161180262490) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 33538930286629) (lf 1035930176393625658) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901717) (lf 1022424880303865918) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 8191327234213792120864) (lf 3162371) (lf 3162371))) (node (node (lf 1319053) (lf 9298086841542593069086) (lf 1319053) (lf 1319053)) (node (lf 16980091061) (lf 9298140914424935563348) (lf 16980091061) (lf 16980091061)) (node (lf 6376071201) (lf 7674512145478718750734) (lf 6376071201) (lf 6376071201)) (node (lf 3260721) (lf 8560181070686570725444) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253702) (lf 9372062976718496792620) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107553867) (lf 1022407284896333838) (lf 6107553867) (lf 6107553867)) (node (lf 15906480301) (lf 8191093040436098662420) (lf 15906480301) (lf 15906480301))) (node (node (lf 113811198713999) (lf 1135009369605242938) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637904994343) (lf 981883682330198068) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430150867) (lf 1022439171941974048) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 7674638252865355120666) (lf 8523817079) (lf 8523817079))) (node (node (lf 118208171532435) (lf 138547391594608) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819259543) (lf 9298113888429124780108) (lf 12819259543) (lf 12819259543)) (node (lf 14967070875) (lf 1130531063107223622) (lf 14967070875) (lf 14967070875)) (node (lf 3178765) (lf 8191291207615796346916) (lf 3178765) (lf 3178765))) (node (node (lf 52231030448159) (lf 9298140884738121613342) (lf 52231030448159) (lf 52231030448159)) (node (lf 17114325167) (lf 1035945569556414550) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 6493947546356924235790) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309887))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 7046832169) (lf 7896161322331974303790) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531386380) (lf 1022408384810631188) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718383) (lf 5903651740395191353366) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957261) (lf 963883578881130574) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 9372080995515052818484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486509076) (lf 1022420480646676518) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16712106200) (lf 7010501426313609642016) (lf 16712106200) (lf 16712106200))) (node (node (lf 14563942553) (lf 7527046288075924013086) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 1117004865827897420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376054863) (lf 6493920523659648335884) (lf 6376054863) (lf 6376054863)) (node (lf 3211543) (lf 8560145030894435418160) (lf 3211543) (lf 3211543))) (node (node (lf 122606352326799) (lf 7527055302971760164908) (lf 122606352326799) (lf 122606352326799)) (node (lf 104466222547104) (lf 9298276025712291807322) (lf 104466222547104) (lf 104466222547104)) (node (lf 66528037642343) (lf 7674566188674247294990) (lf 66528037642343) (lf 66528037642343)) (lf 3391821))) (node (node (node (lf 1384593) (lf 810742494416699399) (lf 1384593) (lf 1384593)) (node (lf 11611234443) (lf 1116988373153480750) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945543) (lf 1130517865746268182) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 1144030862511161428) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 954865383100809274) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1130525564072607792) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800687) (lf 999887084515164192) (lf 8523800687) (lf 8523800687))) (node (node (lf 14698373275) (lf 9297969747952281223198) (lf 14698373275) (lf 14698373275)) (node (lf 1548475) (lf 9371927887421373104206) (lf 1548475) (lf 1548475)) (node (lf 122610245099727) (lf 7674584201973245181964) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 972891874627551288) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 7600977387255553949740) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 9298276032309361573990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811083) (lf 7969849201842958352398) (lf 811083) (lf 811083)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 9150566939844758159404) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1022425976460066828) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 6051252713483388846100) (lf 7584194661) (lf 7584194661))) (node (node (lf 11610988683) (lf 98964972896308) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 9371873829932193398836) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 1130500274231050272) (lf 7583965261) (lf 7583965261)) (node (lf 8389566565) (lf 8560289131788860375062) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 136348368306276) (lf 12147957909) (lf 12147957909)) (node (lf 64324987297813) (lf 1116994970223247418) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221012) (lf 1044959920871243838) (lf 136354006221012) (lf 136354006221012)) (node (lf 3293443) (lf 7674638258362913259556) (lf 3293443) (lf 3293443))) (node (node (lf 1548429) (lf 9150539910550412492830) (lf 1548429) (lf 1548429)) (node (lf 69823216705583) (lf 1035944470044786772) (lf 69823216705583) (lf 69823216705583)) (node (lf 5973352481) (lf 5903633721598635327502) (lf 5973352481) (lf 5973352481)) (node (lf 3473717) (lf 8191327260602071187536) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 9150395804158429397038) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 1022421578547707918) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 7674638249566820237332) (lf 7584211023) (lf 7584211023))) (node (node (lf 6420178585566483398790) (lf 981896877879017548) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122169894) (lf 98963563511860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698602707) (lf 1022413883442593828) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 936833390257569818) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910037) (lf 139646903238768) (lf 1677910037) (lf 1677910037)) (node (lf 11946737814) (lf 9298122895628379537484) (lf 11946737814) (lf 11946737814)) (node (lf 1794261) (lf 1044959922079203408) (lf 1794261) (lf 1794261)) (node (lf 3293453) (lf 8560081975002093977638) (lf 3293453) (lf 3293453))) (node (node (lf 34636696870927) (lf 1116979577060360222) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1144031961552912470) (lf 17114325179) (lf 17114325179)) (node (lf 65427989127207) (lf 7305604285601620901902) (lf 65427989127207) (lf 65427989127207)) (lf 3195205))) (node (node (node (lf 335889) (lf 927828389891653637) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 8043744282121173909550) (lf 15637749927) (lf 15637749927)) (node (lf 15906513101) (lf 1022420479438716948) (lf 15906513101) (lf 15906513101)) (node (lf 7584210993) (lf 7231817313704694988822) (lf 7584210993) (lf 7584210993))) (node (node (lf 9731956877) (lf 113258623959118) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 918836585276473402) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 1130525563401519142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 6494001599448057430048) (lf 1040507) (lf 1040507))) (node (node (lf 32437673615371) (lf 774706004842872862) (lf 32437673615371) (lf 32437673615371)) (node (lf 9224227824150620029098) (lf 9372062994310682837068) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6375989279) (lf 6493929530858903093260) (lf 6375989279) (lf 6375989279)) (node (lf 3326231) (lf 8560172052492199690288) (lf 3326231) (lf 3326231))) (node (node (lf 122606218076303) (lf 9371729710346070769708) (lf 122606218076303) (lf 122606218076303)) (node (lf 13356277955) (lf 1117019159478976612) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915945) (lf 6936714440123032567822) (lf 136904835915945) (lf 136904835915945)) (lf 3408207))) (node (node (node (lf 1006739467) (lf 963864887183458348) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 9372080992216517935150) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 1022407285701640218) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 7674584207470803320854) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 1035945570965700694) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 8486466146488078221370) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 124808529051704) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204511707326) (lf 8191201133424225517600) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 8043618172539877081226) (lf 8486340030305348829214) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139100906021045) (lf 9371981930616901648462) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245034143) (lf 7674638245168773726220) (lf 122610245034143) (lf 122610245034143)) (node (lf 3227943) (lf 8191291220809935880252) (lf 3227943) (lf 3227943))) (node (node (lf 1319071) (lf 9150503889449974857772) (lf 1319071) (lf 1319071)) (node (lf 116561454579844) (lf 1144050653250650224) (lf 116561454579844) (lf 116561454579844)) (node (lf 1958125) (lf 8560172033800502018062) (lf 1958125) (lf 1958125)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 1116987273641754668) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436416069) (lf 1130525561656688652) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 7010483405318030360596) (lf 8389501029) (lf 8389501029))) (node (node (lf 43433863667727) (lf 1144013270325116980) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 8486457135990288580660) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912791199888) (lf 1130507970812559392) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852564533) (lf 7231844337501482516506) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836387863) (lf 126452763590758) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 9372062984415078187066) (lf 103915996995733) (lf 103915996995733)) (node (lf 1794139) (lf 1022439174357893188) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 999889283538419748) (lf 3547567) (lf 3547567))) (node (node (lf 18144022454287) (lf 963857188387471390) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564859) (lf 1144030862041284692) (lf 1564859) (lf 1564859)) (node (lf 827491) (lf 6936651389728249266190) (lf 827491) (lf 827491)) (lf 3277113))) (node (node (node (lf 1351813) (lf 3441021) (lf 1351813) (lf 1351813)) (node (lf 2751782949) (lf 9150422825756193669166) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 1022431474152505358) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 999880487445397524) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842271574514024582) (lf 1117004865827602437) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 1035926877858742324) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569875) (lf 1022424878559035428) (lf 14698569875) (lf 14698569875)) (node (lf 8121032793) (lf 7674728324857902694426) (lf 8121032793) (lf 8121032793))) (node (node (lf 3825410069) (lf 1135043454599921784) (lf 3825410069) (lf 3825410069)) (node (lf 1405189058262892584) (lf 9371927886321861476428) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 2072789) (lf 1044959923018727518) (lf 2072789) (lf 2072789)) (node (lf 3260687) (lf 8560289140584953397286) (lf 3260687) (lf 3260687))) (node (node (lf 52228882882575) (lf 9298194927933650157598) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551768223) (lf 1035947767908565082) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563297027211302) (lf 8559982882616152113166) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661))) (node (node (node (lf 79791760605869320014184452) (lf 981871589111578654) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 9150566940944269787182) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1022439171136667668) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 8559982887014198624278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715085) (lf 1117005966212005966) (lf 10805715085) (lf 10805715085)) (node (lf 91882494582086001678942224) (lf 9371864826031473524794) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 47834326425623) (lf 1022424879364341808) (lf 47834326425623) (lf 47834326425623)) (node (lf 2089211) (lf 7305703374689027883040) (lf 2089211) (lf 2089211))) (node (node (lf 10404368998033136959498) (lf 783713204097630238) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227823600260169882) (lf 9371900865823608832078) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938719) (lf 6493947545257412608012) (lf 52232909938719) (lf 52232909938719)) (node (lf 3440927) (lf 8191291214212866113584) (lf 3440927) (lf 3440927))) (node (node (lf 122608365592727) (lf 810742498443296812) (lf 122608365592727) (lf 122608365592727)) (node (lf 1613893) (lf 138546787516516) (lf 1613893) (lf 1613893)) (node (lf 136355080093864) (lf 7305703364793423233038) (lf 136355080093864) (lf 136355080093864)) (lf 3375445))) (node (node (node (lf 10403029131) (lf 1135001673023848492) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 837768494254080052) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781650092566125297862) (lf 1130507970409906202) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007219) (lf 8191147084731138834454) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 1135024762902249558) (lf 12013723795) (lf 12013723795)) (node (lf 1466515) (lf 981886980865081402) (lf 1466515) (lf 1466515)) (node (lf 972895731106496662) (lf 1022424880169648188) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1040509) (lf 8191210140623480274976) (lf 1040509) (lf 1040509))) (node (node (lf 12684845205) (lf 9371783745845017919518) (lf 12684845205) (lf 12684845205)) (node (lf 12685058221) (lf 9298276019115222040654) (lf 12685058221) (lf 12685058221)) (node (lf 140202699579551) (lf 7674692288364302270476) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457325) (lf 7674737351848366751806) (lf 3457325) (lf 3457325))) (node (node (lf 87650737709102135901454371) (lf 9150512896649229615148) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98530627489893313900199942) (lf 1022398488668962828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 5903633724897170210836) (lf 1941675) (lf 1941675)) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p23959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16942e245c38b4a170a10cc03f0431088601f8220843b00fc10e421f807e087a1fac04107e90fce02083f287ef01041fb43f980820fe21abc6e306ad0d66371835886b71b8c1ad435d8dc60d72375c6dd0dd54236025908c96071b545814021807e008240ac04f102942661b39096902f205c2fa509782b21e8c7cf470f8e1e004a84ac6d30d9a1a9428c5093816e020c0428612a1231a34083908e9eeb182c13c82770d1a12ee25c84bb005d3bd67ba8ef30b2a3bd27bac59b0b323dd2847c60b0c120224804508d81ba11b484543d987b2103a845c08501712c0e36c86db160542263118211050d421e2ac854b135d42162d4860b043a0a92841c429091a119a840c6a50a2a1b3a83fc12b066d3bee0958efaa0fb13f483dc67d0d9d41e635285110d9d2db62aa854b16d941de21f80b301113e060a486ce9df7144c28044b18d4a12c43464ef99daa388c1898eee80430194010821c9d3f37c47c384611f0139a677c8dc908c23bea6e5cdcb1cd206c474f507582520cd23bfc84105ae208c3bf82869fc304fc7f050738cfa13c436750718b3e200c2d885c90d9941be34b861f0daa20e4373506d8f2e41ae411877e9f5709947d550698956157429247db90461f6a833c319101320244118796a0cb201c419877ca0bf1a9c82f50639df6165477e50619b8a0c4c6c4505f807a00fc1798326a0bb08fc66c5045a08a017a82dc39f066541661d48332a0af0ea41e850559fe21132408c81110661f62829c823101141461cb8d108e4f20bc393805ea09f0e04192504d900e20cc41f504b858208ea824c4f309ee07aa3a6c8350e99209e41e88270ced1d1641b8744a08f278c1b289eca08b1cc4392504381de0492820c6df20822d9e2a385490a962d9a820c6e10dbe2d865b08ba90a9e2dba5b0c5510aaa2d8281fc04d009e0cea81ec69f105320cc41486768e7320d439c45bb8d72138c7ff85ba8e6320dc398503b829e039403950398e6220dc3a74b638aba15845b1503781ba01ca7d9c1cb07a11fae1318367069d1eb60b28fb28ec31eb43d987fa8ebf1d8423485950b3613a40e387eb10661d7a3b0c7d90fb620cc41187eb0ec213a42cc81c6a06b1b7c32386f6a06720cc3f550318c6e123c2fa881708c91f7640087dca05f03a4039502d8f661eb2815c2e305a1204e41188129ff317d47fc87a8a0533ef441c50278956151c29150258db605642a68526a04703a4252502186de05bc1d047d5908e1f52800c5a12001407e06d80b8a03b0ff42dd501b8dc60bec1cf835ea0171b8c1cf82fb06b11d6641a875890771dac394c72900bd1e76417879c896b0dbc25a4817902e20f43eb47a18ffa1e8240cc8190be90c0e371868b06020c0c80585308e371c6c41d43a18dc609cc1d0835aa03302d424244b582ca12d23f8c8470fe1405e2058f9ca02b141c27344b58dc60bec1da8358896712cc25a802ea00f1b8c0b89006a02704cc19d5011887e10ec01745bf8b4216fa807c5a50c92102c2e348158b4a16a411d47218e4220542fa47f98bea20e442388148e3b1c743fc500d907a1fca805c441005d3eee7dd87f2810f021c1ed8105005d40262d385a9005d401e25b85730a611f4641187d0a00b04cc19a478b8d16140a38fc71f0f15400e41988109f473e8c2fa500187fa16fa7ffc81310461fb27fec6070c060e7c1ab4fe58de63f9415b4ffb8bea1fdc7fcc82310313fde25384e29feb12dc2b981330a053fce291844f1fe31fc442387cc9fdf198432d8f609fdb12dc2814feb8e0a2b127f4c7f1108e20e23c3c8230f0d3f9e36b8265072e0af43798fe58f0e208c4264fe381ea046a37ec9df13c61bf44f04fe18686017c3cf8729903e1ca2195c03f04a6080410e4321864219fc1954fdf8e8a20dc3b340fb819607d207cc0fb01f21a327eec2f506ad3f6e17983349fb313b43464fd78402086a7eac25b0bb93f4e02883d9086e1032135c04f04d209ac11d4fd184aa094c1514f019e023c1c20b8f029e0310742108f009f9f192421b86129f9b01440394f0d8cba19847864fcb8b4a1b7c346476f906e1dba000c00f000a000402f83ff0e461f0641a87c09f931b7c7e447a38daa1e8c3d587210e3a20e43fc85250a4e199c2f386e69f93193c1d786f6838b0e5404f81c49f8f0e9c1e64fc58bc61b9c41c87210f4620941a585f10ced178e2f185e90cee0d2c41488330f4d3f0e03685189f831f4c2fa871d10353efe32884889f7b211c3d1423185fa08c41994fbb8e3621227dcc48d0852113a25ec4bd0a613ede3718fb384da0db41ad4fa98b3e1a7c3118fa89f5f1b8c1b883a30dd617fc1ab4fa585ea0ca25eac7f109520fac39087df098d2f1e36e862d07221a8c3754b9797da2f1c3908bd517d61b743818be90d460e245cb4bd58dfe2fb25e3cbed1f5e2fb43f886d70a762f1c2a58fa4972f1bac5ea862b169218543ef87cd0a7e14ec5cb8bc70d3a12a41f5842b089a16542634fa58a7e3e947d94fb582b20d4a7d9c53b0a822f1c5a4842b0a453ec637084b70ade10f42984faf8dfe2faa7d6c8490f4b20f43d24fab85e20d2a7d4c2110b653e9e0ac82650a4a19d41a94fa589522e5a7d1c83d102d3e8636c84a90a453e7e36c8159069d21164238844897f046419244bd897a12fc0174f9d8b4a192c11c85c69f37153c21483fd08c9) (q (ReplayFast.packedGroup 6 0x19248bac2370b8d45ce08691718e8a1d3a8b7c39b22db190c379516b836237228b4c6ab06ee0bd437585ff06b9459e1b8900aa22f1a6488b50b78d3242da8abc2fb076e455c8ac51238c42448a8b2c7350e8d11462158450970b458c5c2850f1765458e285850717354586316837b0dd5457e11c833aa2bb03f409a515b84c244228acc3b70ded455e303835e9f3f09947cf51558c5a1baa8a9c2fb0d1945462ca844ca1b3141486c4387870e1baa8a4c6a1229120de3218836a2934524550514f85f60e7c1ab514d8c92102c2e1435985f60e7c1ac514b84221a7c2d851498d3a2ada8a3c5f306a5451633786f2a2870bcc8595141873e0bec1b7835986b205ec1e650e986da43a289fc6ab0dd543e61d2837121ee43e4375513d8d461b3a89dc6b1105144e635583830dd544de17e823a897f0bcc3568381097d44d61ca8265104544ce2f486e6a2630bcc191512f84d20b4204ac0cb012944b60ac8350a257084418c510f8c4a443a894c6a50d9d449e30f8627143944962548524a2470fac2d951218e361b9a88fc42f0c8a11aa88ec42b2049439632490e48bdf17bc291510d8d36189c886511b80fa00ba88cc2e3079d445e31286e6a22b189485c51138d4e1b3a888c6ff1799443e31389f4a21b0da4373510b8e121bfc5fb44818c8a1202884c09f0c8a0aea883c0990c5e09a417182a6907720ec0fa510580e21472881c09f0c8a420a80ac4a7202944063b08526a1ff12ac2548b84a1fb10bc04f864508cd43ee3d1834ca1f317dc37b50f78cfe1bdc3038356a1eb29bc3848a70a1e7053c28e50f180da1292877c2f50649431e1bc90c6853f0a7c30950ed80da1472875c14f0a3543a61368356a1cf020c05f4fdd84da3f72872c40b08fd438e1b58fdca1c3191c37a50df8d4220a286ec36f0741436e36585c30a0a0fec27150d98b921b2a86bc71d0a4943561028218a1a71884283869d094e1fbe1f584c7089a1f443f146778fde19da868c2570bc1029e13a80a705a1433e1f687b100bd433636b839905e21bcc4138848a1970fac85d50c9810202da863c26d06b9431627190330fe9430e1398356a18342e429350bf8422211a85ec5cd1fcf18847f350bba0623e6a85ccfe90dcd42de31386e6a16b0fac28384a70d3a131a859c6a7064942c603885130bb61b4a857c081017142b617382e500e542ae2158800a1530ebc32786faa14f0bc41a950a58b5e428e26387e51015207e246881ea143037405e509f8c561baa84ec4ab213310ac2914307860e132a849c259044141c635186cca0d309742ed505b8952412e2178522a0870bac1748072a063131c813c7e10fe940761b286e720522072170c7250f220b827f9c0d900e53f9e1f585ae9fcb187c3734fc584ca0d4a7dac25d0bbd3eae32686f48fb31f6481984e29f4f036c05e448184c21ff2090c6050901047e08f81210e1e1c627cdc42b1f41211e34f90708ebf155c3af483d885240c241bc6d71fc920d636c8ff290670e547d3482f8daa3f12416c2632131179602590928b7716842dd44bd8dc212f22f1c5e50bc520ae35c901c904b190c7f348238db63ed240fc63d1f3512c637084b0903b1b6c7d5481b808a410a40cc04f2095201e17d905a900b1b5c83447eb8db61faa400c6d9204d0d3e36d834e8b5f167c2d7410d806a043210ac0370429084e01b821287df00e41f743ed80720fb21f8c03907e1024e0198092811f00cc04740918066024204ac0330129049e0228126824b01140924123808a048a050c0430141029602180a48147010c051422b808e08aa116c047045908a60238228822300d4088422f808e08ba087c035021d100602484008807012420143ff80920ffa2dec5a10b791f3e41e87ce8fcf20f4402472d908e1cb20ffc84703fd1f1e42387e68e2b207c38a47bb903e1eea3b8c81f0ee11cd640f87348f1f207c3c7473f903e1cfa3e2c81f0f8d1c4e41787128f7320bc3dc4777905e1dda3a8c82f0ea11ece41787c48f031ecc3c047ef90021fba3f2c8010fc91f4e40087d28ec720043b147fd904620623cac8330f291f8641987e08f7f20cc40347b18f621efa3e5c7b10f951ebe3fe87ae8f231ff43c847798ffa1de23b9c7fd0ee51c4641b87108f6f20dc3db470f906a1c3a3bac8350ee919de41686768edb20ac33b472d904a19da2fac81d0be91cae40d85f483ff1db40ff405f8e5a017a392c72b00bd1c8e392805e8e331c8c02f40138e32004a38ac71500251c5e38b80128e271c4c00947118e22004a84dc8510de51fce2b2839902b20d3433a86d7069e17cc33785ed0de6212441e87f30a550d2e36d834a86a71b6c1a9434d8db60d321a8c6db06a11b9e36a86e68de71b5c37945278db2149a295c6d90a55148e36c85228a4b1b6429245298db214a22d8c59f0b6116ce2cf85b287b301441ec508b8096422a80fc04b203d1eb637187ac9ffb0bec7fe4fe3807a3f8a7eec6e31fb93f5e1298fd68477013c11d441180a2104220ac0510829103e028840e881b0144206441380a2104a37cc6df0df11bde36f86f68deb1b7c37a46fb8dbe1bea10dc03f04350d7e371835e8a631b8429842098b5208221eec5a707b902ee02580ba817f012c05f45c78b4a171a09ac04d026902f602580bc816f012c05b40b9809602e204dc03b0135046e01e811a8b8b) (ReplayFast.packedGroup 6 0x449a883c385220d206e09b881a9033095440c40d781ae4a3294cc3bd23ed3f5e01f8fd6a52f194405a82d49bcf06940d48de6a52b0edc8f050fd8ac643f2949c76106a13eee7dd86f28433096410c529184ba1782947c42301aa1c62946c07d0172194405b450183ba42821f6c57d0a01075e06e847303ae42ba004c0390f721c9c00483eca517036c86452898c0e184424452878ece07d213dc445093d044623984a2820b04140884207840e09ea942c25d205d4a0e07384a4a50300b410d527f8c4a10ac226527d82d605a4804527b81b617928f2c429089941ce17991e485a7140483984fa859b0b4c30382cc857718e415d51f384d20b8c8f982a6a4f30bec1cf90e8a4ef0bec1cf8334a1870bec86152758b4e0fda2ddc3fd0b9616ea939c3fd0b9a16ea936c5790df1043e077810ea34f04dc8d352138f921de411751c180ee030c048504583ba484a155c079019e41149364105a3820d12081c10502050a8615085ff0555487e8df84028227044c03951ab898a0f548d5921f07e10bfe17f868ca4e3442c5fa526f829e1462936c0cf08920242935c07901211d5609d825102460d0c3d08754a4d3270c38489c4821f04dc08752678c9a1bda932c3a7016d028e03b80c30145498e239923381ba128a8e6d1cd0269043e08787430e9a48ca197c32f0d1921b6436886b00e546ce02491b2803f005c00f8072803b005400e8072a4b7074c92d51a38e62468a930d1cd249916fe413880f0b7d497e02483d5219d238e47188e12075497609e919ea4b713d492a5259829213d428c51878362461a8cec0352339495e1ea85b9080107560ea90c8a4ab05248ae40df8076037c039446d88da11d4309457b8c9a1bea164c57b1f550afe15f82c90c25494e0e9915ca4a303c4189810ca49f090c19e524d829213d409a422d8ef208b2925c23b004a02da11fc23f03fa0852924c4af0a221a9426b43878c5a19ec1c3524789ba31ca3f3c7e7101d49160409008a483182c9205243809a013c8c94c4d989a32e4679831518a530fe0628c3ea4830aa48c882a6a47f0c4409f810ca46703bc0914ab58b4a2ad455c85cf156d10962128d23083e34da82ed23320ba332a91ec0d700fa02da91dc03f00760aa291cc0cb246f01e404751918b52464291ac14d09a61472914d2291581313691a8c57061e313291ac311062632ea919c24b048a32d2212c4250842346a918c0cb01a63062917c7270e461ccc8d1c74523450b7e32f82de999b3334678824119b133361278245199948b63fe87a906a148ae1588c48a453172c56252279f7a1e4a912c471081d488e2d68ca0a44304e4092521f8f761d4a90ec0d105c1486e34385a50b4e13fc27e846f081d33e690d86bf0d8233e290dccfd0d8634f2698c0ad090932a66988ca8a43317cc29452178b52485612d821ca04f149481384caa14b18841f590a4a42711cc05c52118a8e12ac292520f8b3634da842c5a709a20fda656c06700de038c0749084995332a42ca8caca41b16942d384f308210b7e15882de9a6316642cd8d30a4171cc404751ff807a47fa904cccb18c60c4c67e52078b4a01942ed51b981c646e2902cd370cc233c2901c32b059d480612a823aa3ff03dc03f9008a3fb16948fdc0710bb547e63fd902d069947de32685810df547d62a88af4a3e717dc2ff82d09fc705147f1518b8956462a8f8c21d0656096c2e24357860209dc1ab51ef8c5e0aa27a4c0e701d20f3a6c0cd811e520a047a441ed809a012c0f643038d160c0a8f6c61104ee09e425e51eb87d647728b0c6a322c144fe0ec8586a22b0ddc89f509da22a4272415c5a110550c0e2988443060547a62148464a3cf0dc48a74fcf8b4a3f3a8f2c37f0645478e11d833285f30be42d851e185f60d5a3b6c7fd0ed9477e82987f6a3bb16bc22691db8fa6202a8ecc25b0441475e3ed84649063098c1a542f98fce20c208ac2f9022a0c928eac101029204d4278832f23a1474e24e84a501ba1222080c0ff02024746364868ca39f0c4c10951cd820203fc346474187fe1f2c3a051cb8c960b3a8e4c14909ee04d28e3c5f70c0a11728e2c5c70bb5470e086833d23831e843a4474b882e0f54087874b07d908ae2dc822aa33b467439151bf8f961d5a243c1090626131426b83271539048609084868e4b191c37d42df8e4a1e4416f45df8bbe46f6038851aa37701b428d51b988b212923d8c6a50d990efe32783bf0df51d2e3d8874aa36f01bc25151b58b960fba8d9c41d0e4d46c607484a2a35f0bcc199478b82661e2c80951ad8c9608e42e251ab828203bc26e8126a35311c405d481390261db2081c1030d19469e077810ea34b0bcc3464773840a087202ec05b00b2017410987730e921cdc8d1c10d0016023a8d0c4d90a31467e078810ea33b1d14087519b801602428ccc7730e910f5e1eb83f68e7701dc39d5171821a45c4092519785fe00ba8cac67f0669029603b80a48e77028c39d8731012102e603e80d70171464e3448336a323096410e518f808201ca8c6c69d0d3e1a44551518b8d66142c2a384e2a313342c2c58d04a30f01ec05147518ea2048a8c2d185159a1a845d151858d261a54553518387ee11728c0c295043545fe6318315199545f61b7900aa2f709b48bd9160a2a71b8c8a9517b8cfe0d728bcc4a709953fce7f982d0a2ef))) (q (ReplayFast.packedGroup 6 0xeac9a04b0f961e14fc3858b12962b10f49c04b11962217dc5878705260e2c52588d3ab16221c3458753aba74e4ea63519360a74f2c4c3858b0ea5af09c496b534d826615f405a83bb03d64d349d38233275213f43458334a753053c03953a7877615f43c59013252e101413a9196a69b02d432880e701ca4d329d2c2c916294e8e03b80a0a6d744341b4821126d620fa9d0c16f1f6143be1ba81190d5a43ba9cfc4ab0ab6412a9cec0ef23394e6e21587fca673188c99c53178db24c5a1f7c42107dd4b5e37092d6852f1adc14b5333874e4cca891c69d22453f9e34e8fe6a5cf15dc973514b8c46452a9ccc38505c60f4a9cbc1f70791419e311914b0422419a98cd31901b607aa9cac62126fd4e4e1d886f8a2330e1488c5391817e37ea9c7c38514614e3613189e2a717096c190538986c628c29c3c25907a54e1624c883aa7070ec481a537f87d64dfa9c0c0b51f7d1eb621487aca6ff12348f2529384c64a4a40bc429102d4df62a08a90a2e303bc8b8537b84ca0d2a9bcc54b1795451e3d2900d228d4dde2498b50a3d312348f45147a28e14aa9bac6db04c618743fe4851a05a21443d5871d0956157437985eb0a554dce2058502852f19042b386f2851b0a3414b8612a2b70b648ad5321813e15b46f85309a6424c229b8c26526df0d2c9b6d0290dcd4dae3ca8318a057193c81553698bfe1baa9b3c06d05d94d9620283dca6c7013402581e2a6c30e2437545ef907e20e441487f10bdd44ce3d2871b22660d2a947c70f251d442e35d87072215486690c835286b70df40b2835a9c4710a471150bd8d2642f29afc6230e554d767eb8336a6b7185c16c914b26b34194844535787564c529aac2d707a12026108914b10120c6a913c2f104c608441a8922706354d4e1cc8830a6a30ea4802534f83ee0ea41e7534da0321844168534b86a24d267de8802a68f0ef4985534584ea0b529a1c36f25291fae1b387eb216d4bbe21792eea6831bdc37c864d0b054cfe0bd8fb0a67b181c1534235846a0cca99dc68b232e1104298416d82da110c298512f846a4a9a05cc2e3054e02e489752dd8b424b7299cc5cd22953e2e1cd8f8aa66f0e041e6435787660d5c11d533582de45f2999c26905c6472a998c6170ff94cbe7de912ca65b0394995c25505d94ca67fd92c09f3f0e547cf5327896e04cc2b984fca32f0bf48cb438d8d5618b41c686eaa643181499047eba0521faa3fcc5a10c7a1fe2992c31d0d194c8e0c3853087b30f642815321896e15c4298531f807e00f4194529f828a4a7a98ec71d1f354c6e2b0905aa63307ac0f380810175024e03b80c301254c5e2d0842f25b94c562b886f8a62715d47d55311877a49b2987c54521c14c362a28faaa61715fc37c53098ae21bd2983c3bd0ded4c163b09124a607054c89251e1886e11721bdc37b23c1048e077813702454c0650e85cd14494bfe1be83b2a5a74b4c28e4fc185e6045c19247ad9f8247921dcc3b90f594bf62a4905aa19712a486544e387fa138a97dc5a10c7a10bc3fe513b8b4244ea97cc6090d194bde32485c2a5eb1a6436a84a7259d4a8e387872e8413009417e8209046a080c302843d254d0fbe2d683ee82e305c495152f38a0a4b92978d29916f14bbe32287fca5db013c02885c6a5d7158c82d52cb89524b2a1bcc37923c145ce100823a824745cc09152c182b24b02967c5a1259d4ba624791e4a5cf10f480c465387d61a742cf842b0c36414c3e887fd1fce194c22651318d4e44c2972c10909954b8e7eb8320a5c31d841a752df896e1a3296ec63d0e414b6e09981e6a5b317cc1a852d78ca210f430952d584720cca969c0710bc14b4694992b8a59f1ae44144fdd895218e413286db0c364ae47ee866b0ce617c22e2c6470b894b3607b811a8be31b6c3fa87fb105240b42f88352a59710bc2944fdd88563f72964c5fd0c220aa2963c03f00760a82962c7a5069d4b0e01581768137038404d4fdd9ff64ae2743cee31d3206d47304e238c521ff26f5cdc71cca06fc77b4de79bce3a2c0d68d9e9bcf06a40d28dea9b3b36747778e63037e37126cecde71d0e06b46ce4d899bfe388c0df8d8886e70dcc7ee52c18952158c217852aa57f158c7cd4303a3da0c0c1ae52bd97be17345f552bb8ba22fba861c69d07d6430c95cc4a9085614a295bc72d1005430e8ef85b287670ecc86152b5829a046a959cffb0a514ac62e58bf2a55f052409a52ad9bc6118c7ae51cb8472472a5edc5cf17b54aae2548528a553013402581ea87b70f6c26052a7859e407c16a52a5816a07a2951c2fb076a0d7a80cc65120314a860568120a53f03d409a420984e208d410445b18c3e1a5c2d8529d85ea431a916c6db24594a6e1309088a52b45643039294a3c309b48f0440d881a3e72860c42b21814a3631c8643173d497e54d842b150920c617883631061047e022811e8b7f16842df51c3882e497a8d5c13f23853dd63718f74907b186c41e4835885620d2419c6db10650bfe40a82fe8837106c8d551f58a9647d285dc4a92175432e34e90caa4a304fc92852578842495a39dc0c30e7508ae122822aa39f09248e7514989864522881c5572205168e385910a83ff168c0ff450188e61402656c5f9195949062fc9240905718f4415517b86f645ea052c0c30149460612c9180a21f186488751278c32) (q (ReplayFast.packedGroup 6 0x2c5c0ac89c307620d5a839c57f0b022ecc9cf8b7886e72fd42d18bf520e60e4c1b98b1706ae4f165d08395138541ce8398b1706e647de1d285a2a0e747dc5a7842b0a4e1fdc82984bf20e62e6a8fbc38b23ee441c5378bdd0b3e4f142928527095610bc37f93cb97662de41648bf6a78b099436c87f70ff6499c8168b79069e168c94c82c927894f262a08b4ea28f451c37351f78c3e2f72839c14120e647dc5ee53c7875241d29e2c365158a050417986ad253e0c926f8c19f1be1451e34b8bdc90a315742558851228e0d4c42493c38bda1bca9e0c2f10d364dba9dfc6b70ad61bca800c6b920014be637092f90a614ef635a86f2a777465c34650df8952437a059c43f01661222998c59f266120be33886650cd619cc41745dd8b4a17729dcc84120a6452a9dbd03504754ed61d5838d02820e0c8d78fd706454d7e2cf86db04c64d7a9d9c59f0c4210a439553b184b6086a9d7c19f1bc9381670281a51b194eb66f281a51d0521163f888450a4e14942f5866d8cda1bca800c63d20014ca61b783b2a5bf095c19c407f80fe00ba95fc6e125bd47de1059122a053079c04081ea9f77050401f803d064d34c624d8d308d570bcc9a84509a0520d420bcc3ab0df105060a0851f02f213648fb8b13257d05060a086ab26524ebc95f9313265214240a086ab0e1a2dea356c3ab1fb514260a0870902f24afc35586ad02823eec284870d094e153c93983ab206a2faa939c63d24e547de9d6814102f21acc35692bf0d560ec48fb93b10a8a3f6c08e90150fd24034384870d16f64bf45e553b18df24afa9d6d311257d1a9e2cf86a6902f1b6c40b417982f24eb49d881410e120504355870d17694ec699492bf02821aac98a93af8e1a2f2a9d6c3ab257d05e695f83ab257e3f240a0870d0e123eec355867f0dee40d4496893114e219340bc93ad16f62c6424089c4a75b4d445da46ad82821c24356521d82b244b433a8524902f158c0ac842f24ce1ea43fb852b8a5644d2240c55709011ab635586ad02821c345ce475d8b3e188440b908289030e540ac842f038a12043d487f7275914ae33a852a890307c404f8645085e0e5413286db0b3e1e1c3ed92670902442415e90fd0c2e0904248921c838b056421781c50eba40343d293ad8a5619d47e252bf82821c2495f53ab8e1a2fe295fd2bf0d564eac5fc44818b3e12028edc62123b63f9a9d5c70d02814e9e0cb845ca74b0a0490e53978aae2dba9bfc3ab20694ca63848140a61b0a2c0668286a5d703540678288906f0e5c41b44818c46120241bc265106d4ba631a864314a14afe3818140a4ff0eb49cb51dba3b64dfa8bcc50722f145de9b9840b21ca45dc098901088ef184423b82d48f5b0fac3d6526784ca4bba2f8c5f10a551a9e1f586210d4d074e0e98198a1ef129c87b514589520fac26650f78a0e131a871c5c923591ff636b864108521ff43d4884d228a0d2a353c48d0f5905060a086ff02821a9c355870517e91f5630b83eb08563e6c24b905489c70ea41ab414182821f5435384e30e162de2271d3a50756499c9d241418faa138c35381410e16270a0a0c1410d4e438c58b90f72749438e38587d49f23172c41541418faa1a9c35693a70faa1c2c9d286a702822e867e48a6e82831a9c0a093a50c8a027c1ca8265075646bc11182bd0f064034975853917911f560a093a509c61a9c3558bf50faa14e45e747d59f76185c35386ab13921ab45d0859f0db21f345bf8637085e3f2453a87d5074a2c7413293288fab185c2cf86370926438a3e6c64d08a30eac37b4141a74a138c7dd86a70d561ab40a08ba117ea27245aa861707d61f3453a864f08a22dfc24784290faa2f3c95f8ff125d11f5637a857121a62ee2228c45108564c4c5e7445197ea0b2422847cd8d561a9c356814117423eec5aa83eb09c627249d2868f0f9a2dfc7d582c9262615145dc8bcf0a0e42ea3e6cbf517422d541f586170f9a440a3e7c5cb1f211f363eb87cf25d111465dc849721a505060a086ad0d4e4e9a0a0c70b02824e9427186a713862d3c5e48fbb0c3e1a9c9898b7926fe1f347e487d5220629ba0a0cfbb0c3e4e9427186a7060a1a3c254870b138624a44958b4f07d64c343fb87f50e3a414c3e887e11086448c7f3927f08a2133426386e7084e092c0678141050a48ba986d2eb1f364c345bc53a58d4e1aac5fdc5a317f545467f3904d0dcd138e7dd859f0d4e1aac35684e317f62e845fa83b123ee185c5bf86370926438c9368bcea1c71b6421792fd0a921fdc3ed87fd08ce097c04e90e3163a09941318a75205628b2271c6a70d5a45449d293a70d5a1a9c1d891f7275612a43858b790a924bf43fa9033268e40d45d98be922c61ae427153ab8e162f229d3c70b17354e9635385a2a2a31a9c98885a29f773eec35391510e162f7296ac7f11f7a20ca4c9c15913252c4633f92d486af07dc99b417986d60e7c80591af06ae2c4412a817907914b8e2028502a1ef0e941b590f6a2a31c247ddc6a70d562f8c3868bde96230dac93c92e2900b15747dd8804961f258416c895a95fb18dc31c8a4c95db173c2e58be292ef25dc9d34ad984222b8a4bbc5410a762b644bb8b0f15da2bf45838af79f361fdc3e8842b07d618848a890ca95c73e6c8ef912292ef2c444bb85570aa6156457193a515ed4c1e0c684d69627) (ReplayFast.packedGroup 6 0x87c665830f071234323afc92b19fa10541828b4f0d121d7c199832b19962de418783851a191d7e5a78be7082a029c1d3839f14ee2c844e583610ebe4e3a4e5cb4f128a24ac67e8415060a490c34485a90b4e3434188830f06c6318c6658a310656490419b8097139524ae20a8305169e029c3448a6f242e24ac19983a71736313457c8fe297370d841c2838914622f9c3af8a76882b169420a8b9b20d2490c3448fbb0c1617e42d4867b07020c8c08a93b12012025c1534b9b969e17e433d8b9a882b10541c48415169e0e045674b9ba6c22b3a5bccbe7042228c25a7c70b014d2c5e344867b209d2be653785a50bb21a24495907920b24a7a4e1c6cd13850dfe1bf93b094df1a2419a9193074e29ba572c2f106ca0c62562cc51098a337a537c2571029289e2d28832939703d401743798b4a0de24e1c5a5138617442e58bf0938716945ed8be4935b1a2416382c30665203e2d482930fdb096410d44e9842228aa0c4c25b0bb5029e0c480a7082b17e433d86eb0d9a13aa0c4c189014e169483483d2814f16945f686010c121a242d3867b014e17648fe84e9074e0e7c1d48a731636271c49586cf066e176c03787ed101e04c45db8411082a2df4241848924b21614299c5330949203e4e386010c124724926848916fa027c2ab8c448fdb271c05e80b703aa008c09a924d1f622f342a68159191513a6053868912560cca053c0a709d116f69078cb289d319ec3688cf9023d02ae07e9244814f24ec49b85a517da180430586890b52169c28285bd0fda088c40a83a7066a04740a48073215a029c168802f015602bc09889c716fa2edc2b486b920020ff47ff84e88fdb16f40c48be1127624dc2d28bed0d1219ec1998337074e0f040a48a730d9a01cc08f85cd196633c43f680dd241d16f61b0818917c216945f686890cf601bc4d683a7073e0ea41e08a731636271c366863f04ca047c35885cd196633c42de83370fda075405b8c8f0046068c9268d3e8b7b0e4c11183310b7a31cc407819d258926b60c486890666237612a83d083132f8449d89370b4a2fb430586890cf606241e183c7066a0ccc0a3892b0d9a047c2e68d17135a01bc1198a7311ba072486489c706be0e5458d49ad8c02182c7f9881492571694257c2570bb5062630586890b4a19ec8a784af1636047c49589ad03120c8c10b85da8313485c5649241031231324d6c5c917c216a451593b10c4644c4564869f189a0bc41b18109101124ae257811f125319ec36644af8bf219ec37584ae91bb312468b82b319e120ce03785da882b16942d3845f013e0ff420a8c3a8fdb48ac66c47a7874e0f423b1d0ed09451d7e130935a8e4b250438489448ceb19d408f870b15da2fba33ac7090e1a4af22cbcb9f174617445ca457b8196143609e81f489d72fec257d10b275512b6382811e892b00b411b840e892302b495080e703d511ae25786a922a510b625b846886e7176c36643038c8e4bb2112c411270105ce3828b0482e30dcc216822502e205cc181855117690c0e1be816f0a8a154447c88fb060505c60b881738a762fe20b8c171087a401c2ac89c5087a401c7d8817310c605d44329009096e0dd4351915282e311ac803861102e111ae2ac8555131511a602680510a0510c646e88db005d08961b9842d0dfe151449d8937044910b61b98b1b0a761bfc58c43758e06047a1b9c37307620dd44bc85530aae2be41648ae486f3169c2074375876e0dce2a286f886af0afc2f2434b8afa079a113c227135a15645e842278a9615344e5422582de0dbc181411f823e450458b41c7823e2c5c1a58bc9038e05bc7db41c786962f2429d811f162e47dc5fa411f823e0d2c29d8bc8823f49c45d0811f26fe2fa208fc35713860e54132834b179224a431f931316f2155c04f8373044a089c1ba8bb3038e1ae41fe87ed0fb611a42358491092a10c4216811f0ebd071e1ab89c306962f249898b7904ca0e541b98225044e071c3c49109013e155c31f85a10db624ac4948bb30d720ff41bc87d709d612b45a784291f46189429a8bf489d72e6c8b18ff6895b0d2c2998bc886f3155c234846b09221254218842d023e13ac27484ad0a1a4a3a0e3c9c306962f249898b79013e155c31f89290ec61f741ba8bb30d720ff4234846b09221254218842d023e071c2cb84e886eb0d2c9ab8bc886e7270c1a58bc926262de404f863f057a1e14801900126ae2eca1abc34b26222f221a5c34b0a822d3c29f8b9b06ae2fdc2a58af717b90d5e1b9834b27922e6c5ee835715ed0dce29f834a86af15242a3835686970d2c2a585490a8e4f2a1abcb7905922eca1a5cbf506962b141b98a270b460d5c1b2837486af0d5c1bacb17074a0de21abc69b05e20d5c4e1815921f61e8c1ca912d14de17a488390c1169d0d5e178869b0db207dc1d89347223240d45d98a6f17d212ac96787a70fea0d5a1b9c34b158a2fd488688391f7a1fc42d18ba106af0d5c4e183b1268e41cc5d986fb273e19345bc435790664d0c58b434b97ea0d2c58b8375252a168a1a5c373144e2fd41a583930af62fdc1cc8357138515ee5fa8373144e0d2c9e28bf506e6289c1a5839306ce098c313914710721fc4839872517d24c5c2bd8b7886970d9c1318627105a270c2d1914710721fc47de834b0cea412c978437397ea168c1b98153253a)))) (q (q (ReplayFast.packedGroup 6 0x1e07a805d09ea001a07bc5a50ce903d60018c5901ea4a7c003cc6d000631640c0818d190232840c5800681eb01740018c59007a182430580f7009a051407a925303ba40240c9808881ef31b407b8213190103de02e800318b200f434480f702c6076481f90088427000c62c818d04250a76025911a842732840cd8007827203cc0018c59032a064c67f8c15000e48e43a8873283a3053428d418b800631640ce81a51902004461c414b81ea402202ecd1f000631640c68593194100460258cd8801716942d38410800f09f41428283197e1fb466f4003800633d4084824d0492337c8258cbe8007000c68d8cf5027e001c63680ef0022305402e810d001603543af8cde80bb33d42d4830506260c4465f8cff053a087a008c00718da03bc02280031a3633d409f8109006a16a4067800b021a0c141898cbf2096485c10f8cdf1a46109413e865f05c1002e07780451a3633d409f80350b4a169c3a187470e9a1ca420c8d190822136409340078006346c67a813f006a0134005805d0e8e052c0038c3900861c8c3b7818b197e0c4c928810d190203b4008821300fe3054142818719fd01fe2d485a7007601fa0c5c0031a36052c0058cf5027e001c61c805d0e8e0424344867b03160c14192810d01e2061c640418b8212412c66f804319ea04fc01a85a90656485c10f8cd11a4609f416f40078006346c0a5805d0e8e002c0268cf5027e00d42d481d119be001c65f803f01563204078810d060a0c441959217043e33fc6688d2304fa0a740c58c150e62023a003c05d0e8e074466f80031a36052c005804d19ea04fc01a831324a204346408007002202ac391803b0ede3054140821283a333d4084904b197e494464081d1135a4a2a0a5c0c101aa032406780d319be30e460a8ca1029601f40e48cd1058602da02ec00306820172114c2550586205202ec0350006346c0058cf5027e1ca40218c39009234642d285a7081e272c23d8d1d0b16347a005c4230832413c68e4003800632040788cf500ba0c1400591aa830713d428d405d800632040788cf5027e017408687490f42002c19e408f80f20334047405d8006320467a800b027e042401a86870d121a042d285a90b4e19ec1898311197e33fc01f904b242e008410f832b053a337c691827d19a230540668047246e1ccc39391b3084e346491290908007000c0bd8ca0800733d409f81090006034406580c519be305461c904b0076060c02581d70156313468f8c6d045206a48b8400399ea002c2d48003060a0c4c1888cbf19fe00fc010821f06560a7413e8cd1182a01740478075201203f47ff8c6c80bb1ccc39b879117d9002e2d2823d04a2176c691400399ea04fc1a281f50eea343c0cd85a50b521da4399878d0016017440c8cd100060ab49458c39035a069468f8c6d24b6329202ec1090d1219ec1938cbf19ea04fc66f82a300ba061460a405d806a0a0404791a310de003402e87228547182c2fc82a503060a8a005c1090b52412c66f800b043e0cac13e8cad19a20b7415682b1219230e2005c10919ea04fc01a86890b5219ec192833d23561e7c003800b01de1ca40c18c6d084e3054691808f04fa4ec23b4ccf5027e1e7419e434599ea04fc08485a50ed21dac3ce878f16f232fc8258cdf049a2fb418283450d761b047ea8d2297db33d4084904b19be093409f80350b4a16a42d39217043e0cac691827d19a246cc16e8d190562103c2388c3896f31da43ce813f04920c4c19e4775835e06ac68f81d71871075616381d486870c5408643419a36033c0698c15031e3282114c4d90b4a169c27084111a31062e02382450e45052e111868916f1000e1218223008e16a4823803d17da401c8398343194203940a5818b06821e643cf87750452000c0fe8729197e09648c08c15018630e402580728687088c839900717da090c02385a906861e643cf87750452000c0fe8729197e032c8c08c14a0e71a240a18b7919412fb68238223232600f433d804d028a109c6918bed250a41cc3675047a096411a839c9cb1a36106468c4427884e1074827c9cb1a31412e344867b101e0c948c8504798b204fc1218cbf03fa0c4c11487750f320cf20c5c305232232fc189830f18b2062c67f50078d764a443608d229fff088c08e91929fe71bec378c6f1014d3ede06280d11865349e2e685cb023d33e62d2867b20d21b3266cc03d0b52169c04080f7005d186630c861f17c133060ac854d21f5211e131936e8e733ef442340a181421ce465ac76503e92f6e5ed8b2127122b3a654c70b14ed32962cc8d1c9927324c6934bfb97f63292649cd370b72334a5fdcc930b7232ca213c421084e34725fbcd190b5a33025facc15183613145ff4387870e32ca5d9c69d17652b165628cea89d32f842748ac89733182c3448b9897e3452c9a4883097db09742ee47ed8b521fb25f4ccc31812112465f4bdd832232a204ac73101292f6e823836906ce2a0a5e4cc1119fe11246814bb38c3e45425d0cc05192a0a046484b9b84ae08ea5ccd27d06b92de61e28332969f1c245664af98492093465b44d787be135a537c67b0d9d272e2d285a709ee10424e1ccb50b5a3342495cb990b9a2e8a3afc6890b4a16a419a881923250e1e9118c90814f19ec05383870b92270a20ad2b117cd0e1e2d48415060a24ac67e875f070e) (q (ReplayFast.packedGroup 6 0x151400183d507f6001c60286010336079c16e8bfd039a1bec2aa80a6802300346008011183203546068bff01de001c6028057078e412c6078c4d2355004660e801117fa03040884011801a30040088007180a031c6068bff00aa05ec0c88c0318220a8c8b88305062a464460440118192031c606818b1842001c6028bff01de000c1ea805500b2136426e84df1836053c28c84c302f6300c151807b234e1d2c3a187470eb21eec0af83f10b5620d2006c007031a3012003c0590182000c06580c5084e001c9188bfd031608a46108c0b023a305c1ea85b9001a30040088c0301e606740098403237e4882009c11d182e13840888c1c8023000c08e8c1707aa00440eb8bff183a06a4270921f103500360658007084e48c40c58c21018a2ff41148c0b023a305c2dc8013009602ac00640138006169401f80531221003600380cb084e03145fe8229181648c40c58c21023a305c2dc804b0006182c34485a51806003401e8145002630441ae89770692304c16381db0a02307481b81a304b226cc029c5ad1811004e006803d0296001c0658427018a2ff41148c0b2462062c610811d182e16e4001880f181216b41e08c030c02182c34485a518260d7c0d089771366077405886fb00fe2982006c0cb000e300c21380c517fa08a460592310316308408e8c170b72012c06080030b4a00344078c090b5a004c488878f2012304c0d0812d1365004e00380cb084e03145fe8229181630240fe80032462062c61085ad17fe03c408e8c170b720f5402980590072169403a807d18260684009871513661f2c3ad81dd24ae100c0af855b183901f6001818b184230242d68bff0d1219ec16381db0a023074607832703460c4c4b4400d83de0662003c42701a601542d4803b2302001c21281971986012c03e82291a06402466980ed030a00340a5812f18ba1d2418a87a1249e33da006c0d3000e109c00185a92302330c00685ad1a6e0974212804b007601f480480c10d0e1a240898106825f340c01d814b06863172006c00701a6109c212822919a6065c68185a92302330c02a805719ee0c3c11f876f0f360cf2003c5a9084e460406280030b4a19ec0c5800d189230bc2d6812f187608541158c4304f6013c40c8c3706f2001c61386d1186a08b40d086c516e226dc1fe813317550de661b8c43187607bc0018687184a13fc26e841b034e308c4cf91ff03c509ee062800d0456310c0978c3b0006109c0c58c490b52460461785ad0b4a19ec61885b904f61b2c5eb427b83161afc624422d988631242d2867b0da230d43628bd68457109c3af821500060314006812f18760f54213818b189216a48c08c2f00760304026814900e6095461885b904561ef413d83ee845707f402b822c842b000c062800d025e30ec1ea8427031631242d49181185e16b401d805901821804304845f09120854026822b24b20524261807307e209543da8c310f82495a115c0c5001a310c0018427031631242d49181185e16b41ef86870d1219ec61a84870326308a10ac75f084d079e02a80590ed104be213875f018a00341bc846f188a272c2c78c42823b11c41bc400d830a012c01d807d2012109c2d491810182079c80f80bb058e1dd4822800d077e331c3788cbc801b000c08e85ad00fa03040f380bb084e407c025803b201208a434386890b4a19ec0a59045025e4be41df800b014e003462f8c4f042a316a006c07d203e030405d83bf014e1a2433d868725f2000c2d6819b009600ec80480ed045216940068315032e34246678d01042b2d8c2dc8bbe801b015402b810d0e861d1c3ac8771047e085463c8cd5001a2d8c0af411d884e01f406081e701760b1c80f811d031631cc68b9045077e1bc469f41e7823a012c01d807d201203b4213818b0b524604060860108be11cc238871103ce31cc3c786fb0de2345a0f3c5a9084e46040c5807d009600ec80480ed023a117c23984710e22030411581a303cd08ae11480030c02182c34485a518f231dc6328c8524ae07f43c785b90f921bec1af8c7d12ee1de405383970455079e2d484272302062c03e804b00764024076811d08be11cc23887110d1219ec34392f90452015c060800307be18043ba878f0df6079c05380b7055a1e444e18bf724ae16e490947918a9626a23c7c1db058e02da3bac6870d121dd20f3c07d009600ec804847303de04b40f347118d1219ec34392f9084e08a402980c1000600e430585a519aa331c6458c711a5234fc0fe878f07aa16b42dc925713662efc3e181db0e220d7c0ae8b068f1f066c0d080b7058e344a08ec07d009600ec80486870d1204743ba47698ed204923c6c3d507fd1da63a987c507fd109e06880d30d0e1a247db842719ce012c03e803b20121da408e81850eeb064c083476998d241142c98cec8ea3032c92e8675a2ca49aa20cc4190e51075606d81d48cbf03c48ce414b809a052a213c0d101963032212c0d3187d108e69e92471a590d062d28ab50682349c2e88abe87eb196c90243459f9202f21a0c5a524522ad2170c601078a1bda16fc38b04350b7660b846318390ac609b939c854706dc1e28c128317169483440038316000a109c3670dcd062e2d383f50a7a49d207ac5a50bb101fe1cb80a6800f013407e807e8007000c62c80071a3a06342cc8ca080bb1a1c026805109fd) (ReplayFast.packedGroup 6 0xd7e1798fba86bb023429f815e868725043868936867b1c2c4a241078b3e40f2046c08d1f9214fc083894485bb0a0c78c41079f92041a16ac2f102b24a4c81242d1a04a17cc90e42a3837206c4737429d9ba606d46cb427b9d960c5477342739d3a45ac733408d9f92023211fc1871f6108568fc8524811b051404688ef00fa220448d889f042224dc48d8067007e01042a088c9094a0fac24b8f2c828b2514083c70b126d023682f808c8157128c8e3408d9f9202341c48724811b01ac03480671f92014c477808d113e041c44087250a8214ec48d88c915b2243203ac3fd1fed0166313884680a71514854805900e601d41dd8053047e02d405588ef042a051429992e6828b15148548145120102ae02c807300ea014c11f827b053a02aa112c0b50ca20eec16882cd0c2208e411240ab816a006c2a280ab047210441128121086e12920ebc59f0e421dec84440ab816a0eec00d854521524a5c166825f0c2209a413982d7044a47d48d692910b92417c05582a3039e075c43b42a38aa223d214ed2e70a661544474427b80ea08fc05a83bb0a8a085211fc05900e609ec11f805900e6006c03a83bb053a04cc7fa80ed081d0a7613d805900e615542a888ce84f7016403985452152239402988ef0a9214dc486423f8a961554469422d8d3a4292115c40f0a05085609982148453188410890c28157227c2a5889280a7014c03a81330776151405580b5042b07dc0f541dd8cfe1b32055c05900e601d402981330776006c076840f015503b611c8338815704cc1dd85450a061a2c802405380b201cc03a80ab00a60eec00d8545215203b446488b90aba159c45b88b3162a02d420891ad047217242f09297059a417c12f826904e60b5c4468871039e228a076c05900e601d405580530986151485481dd01d907b649b85cb124903b62a880ec83bb01d402c80730036151421b82250a3246b411c85e120b2076e33f86ce83af154444040538776006c2a290a9116a23d402991ad047210342e485e1252e02d482f825f04d209cc166889110ee229c16b81cfa2960d8c9ac40538036151402984370449014e029890082bf1bfc0a5c92f0e0224f20a2c547121902ae03a805900e6151485480ab028a052c2a8854b11e5052e2a2805900e601d4055801b08222c540a588f507d623dc47a88cf088a010425085db11f2123c3e7414b8a8a42a402c807300ea02ac0a2801b082201042b384a711b2235c1f5869d11b6176c2e58f8f09b642920a2c01b082215144808547121a2c54076c54f11c902ae22283bb003615143258f9d0472103423b80b52032408c166407580b201cc2a290a900ea02ac436853b0dfe21a2055c07500b201cc05580ec82230bc43508625022104be0a082f3257d044e1f58fa881571564055411186ca4db41a640ab8a8a42a4055843d0aa624047d8853b096e42a44a28699022214e44644111a15225140a9862502de4c8c458808d113e0bc41b286e710723ef41a882631102041e17192c681db01d402c8073007a01042a290a90ab223bc29a85531202492439240ab8ab2155c472407f871e023203ec39100fd01d602c80730a8a42a403a807c811b0504179931e80eb0164039854b00e901fe134862d247501d62a290a900e901f6486855910bd01d62a6886a80b31514854804b00a201d402c88e71f7e10f403d890f07761534436405980a215148548075009e016443683bb0f16153c481407b809e012c308860505a901d62a2807500f601f41dd81ed0aaa23442ae816711a901f603e885d0ace216203ec56b0ada234203dc051009e01342a285030d1612dc19d83bb00f615942b688d480f721642b0886080eb0144027804b0a8a19447df843d25120b541dd85590a96218202cc051009a15142b18569121e3fb4481405787aa017c8e187cb098646841ff405581b64caa009d1cf23324942008c255078a0ce2006c62123d5002e00581930016061400580070d0e1a24083800d002630ac06380108027063c005400d807616a42d3829c8017001c02a800307be1a1c30585f90cf60034066801300ae486c005875f19c232546348ceb09ba4c1c0c6819118a22b1415380ef0e96023450140138026015e00680cf019a1d7c67340538aaa233a009c0c10946000c3af800d019a030c619811d19c20f546348013029e0164343845f08e6140c676851909c2130c1ff87c30e8a469c2698c5080270034066800700231d7c64a400d801a305c0038c050022004c90681cf17fa032460c921b0015004e0088007180a014c5fe80c7181a0f1460e86010025014e60e8007180a18040e680139fe6304a008c007180a06340068c170016000c1ef800d182e004460e920d17ea2ffc60084d901de001c6028055234e1d0c3a68125002605ec6014013818206cc0d88c1317fa047423d8c19017a03541638c0c80232ffc0068c171802001c60280550d0e1a242d285a90b4e151400584d909fa053c2078fab014e0044261851d02f606446018c11216606d49209171043e0c54604401197fe03bc8d387430e9a1564092400d9802000c34383fb07aa00345ff80ef0022151427085030026014c02b8bfd037e118c0f3405789c2000c1ea805500b20304857845f07fe1f2c3ab812680a7004c270854500060f5434386890cf6300c97c81b503ce15244ce401389c2))) (q (ReplayFast.packedGroup 6 0x121e34e914488ef194423b440d86c6103223dc6212185002609b800881e303c491f446f882e1e32020c14100810156161805488cf0bcc9da444b89724d92218c63515f9109e06193a2802f0ebc00b442582823f0208ac14102290c8e0a0832286530504194432582820c9220dc141242910660a686d2817309a405c44118db217ba207c39b2641103634f922687ff1b64977410d8db2194a00bc2692055003e00a825d20750026077810c800b1124004873301220014007801687e3034c20c43e785c649fa1dcc7030dd61a8c08f437792661c0449f436d8e1625221afc5f70bfa120a0fecf9b23be3f9a009c1fd00250cf623e84790c250c9e0a083268677050426a8fe2862f3e9c23e927a84fb00548cb9012811f0a0c047426d8aaa15244d8414b833a04920a2c4fb09fe04cc2c340bb87fa462a055c81108c9023619c9137066901fe065926a80d700d40198d4a80cf2e54108869f0c460c1413e88f105e2098c1b180672296073c40490671006203409f824d1f7a1e041a8930d051603c48cf919d0e8e1cd4935844507ce0fe40358389011a2e92035cf2323b23dca033c067172a23c45d2910d06c6098c17882110d3e188c420883f1072414c83587951f7a3ea4143930d15ca0c6c1a88421049a04fc32f40678b2e1724838405381ba46a2020c3771f4900f62678667099100ee00a807304ba1b3200dc015250a1b3200cc69921724aaa00bc0390892107c867401586be00f40298015002e221200ac0410029005e055807f067a00ea00ac33d003601fc0559035081e006403580530476051401e801500ce02ec19d801711c2231449189190bb6172c136887f029622bc1598869261623f41fe8f3d1bf20ad47c142b3813e0e546f940ab875601fa020c70b028900fe34d803e8077019c01d804101561bda0a2c017125e244c30f833b0d360cf40298887007a22ec03f80670076010425191c70dee45641c9901d115500fe1b29370807b00f419e88db002e1c2c470403d807a014c443801700a61c2c445403d802e05141f8803d00ce014c035814505da0cf422284a100fe005405d833b00360984870840f062e00fc04f83b905663d7c2318f58807f00ec01f8d471bb20a046f043178c5210a419d8017091e24bc48f86d50d360da43fc86e6807b12342a2806700a601ac0a282ed0c8a10a419e844509420cec01f804106da027c1dc83ff04c20acc6748f1719ca388c4208f53050a00fc033833d088a128478b833b007a38dc18b8ce9002e112c0eb86e712310ace03f803f05660b64140886307623caa1ffc01707e321ec385887e877300f401d803f1aa635bc1898d7c86db019c029806b028a0bb43228429067a1114250801501760cec00b803d007600fc0208df51a8e37646c78de108ce112c1408315062e1f5c890887e828b19142148067067a1114250801500a602ec19d8017007a00ec01f8041091a05146208df51a8e37646c78c3d08960c5418b8de90772151423387d70e363e8c373826506da22ba1dcc17900fd051603f809f028a0ee49c9801707e10ee600b83b907e31c2c43443b980fe005c2bf85790e1623f448590ab0fee0ec43ed9035103e248a0a2c09f00fe0cec00b892f10c61a6c0a285450afe15e447c8907213a0d941dc88aa828b027c431939300ff005c03f8144877f0b6494d433d80fe1f3449b801706790e3e3858709023d0de61898ec88677225c00b870b113507b641882110e71005e00b81ed071200c635186eb0bee114200bc38903da014c0338031002e005400c801b00d643e41d590350df21bdc11d85f70c0e1934375923b0cfe0bb419d83cf039614ec1bc870d1156214c44389130862218c240890686f3014c018888910aa245c45688df10ce120448443438d3e44aa136c05300ce00fc035827d05b208441768f1a83db01fc1a1807f03da14fc47741ed80fe07b429d890c83db01fc0f68541119107b6254807f12361a74351862107d610ac136909903da1724852858b23b907b603f842b12361a8c13688011202071c47284a90d3a4534365850503da4292136c3eb09521a743fb87f520a61f847f390d9098d071e9ca8ff125f901fe37f8705125e1c1403f415f885e3fec97e407f80fe21ec5e38703038d01fe0af89130a7e23b41f5854100ce00fc020807f112e129429d82111e5a241c2c88ae282bf150445d414b807600fc136836d23dd02363df883f221901a61f582b080a7014c0af808c80a7014c351814b098601a400a806b07121bac2fb85ff227a0e9c3668fc70a32176c0fb901704724a9a1aec1410d990ac6886904d1f51074e38e935e82bf1bfc382892e829702340a5870511d9052e046853f0dfe24bc382808c821f3e7411c833706660eec8e4407d808a0ac2029c053011a1b940af4053811a052c02983790a822302029c38f06ba0efc03f888f00fa21d497f88a506c623ac108806b00d2019c029808d007a00ec01f83a707123c847948e290732216c08781f703a639d21dfc06b00d2019c029808d0a7601fc1df807d25fe0ffc380891300d601a403380531f361fd43f087f720a612a4349808d0d5e1b5c2cf83eb0c422b8c85e85af228a20a42e4830d07e10ffe01f80411126241443c88a907d608441b183891e450fc68d68894877f245c44c890915c6084403e887c871f24f41bcc7030119) (q (ReplayFast.packedGroup 6 0x479c7fe91670766097c308827704f2054c10f83090b3e0844311847b0a8223345ab8a4902d20594287802f130a0be42a68b4d0a4a1fdc82983ff22962ca42e484070b850be631182110b3e1a8435885cd26720be4401880b0e5a1f9418343098766299c2a08be50a1e247426181530d422d1c0b4818102ca4ae401789bb0fee1fd42a687db2176440c1ef8b7308962eb42c285170d660c2469c84d48d5343e4511859f266a28641b891e722ce0ecc12f815313ae1aa42a089f90c4210ac34b863914551aa605384ab095228442358a0a8d2f1b64959468b8a9a1492325d36923cd0dce3868be0861b28ac3868a2e815b40d41b94097812e09bc056430b8e162b22184c30b06120c34723430b9c5e0c2c794462b870242ca303c2f1020d17ae8c68ab90d422e4a2f0c281247116e6061923689674bdc40c44a18b420ff441e449185f61a8c2c791e687b7043c2a590d68773043c2a5931c86b307f486c90ca86472afc191870d15810c8e2fb8abf0e164ea456142ff85e60c8a10ac39722d9043e17f834f0d460854382810f07124da41ac43b58d4641c4367800f07990d6629f91e715dd043e1a7854b109e089438286ed05fe2e5c5e386a3042a1eac1c486eb0c560d6429f8b2b140e2e44215826306c64d7c55092e92226045413a899510460bbc08743598e0a0bfc1c482150f561fcc29f847713290d3e38184ac85ff1c0c382811f042a1c1417f86ff173a41e45da42ff869e08542a5884f0e0a202c35b84ab0de617ac31886430dfe20043fa9033173a1a9486d8a710b924ccc11c83a717be28a48d7914b158d09d61d681f7079908562a5884f094208541ac86ff0e0a12441dc862b0bfe08943768b970e06047c379863125da09d432181530f56459c1ed815910620ed417984e3084a0bfc2cb895e894308541ac86ff0922054c2a587050f561b5c33583b90dde09d430a862b22ce0f6c0ac826310621cac1da842b09c62602248c70502a6402c58c8159138a11de0fb83a907990d6621886ff068e0e2438287ab08120e041c28ac7106228a210ac21506b210c61b7838908131bfc3828b1886b3085437f870506b22c641ac821507b71c142a583b9161218ac57b8ada869f213c2a582250dda1c145cb42258c764ef210ac54b108a1f7c254884f0f5608541b082250bda18d41a9866905de0bc437f870309520f6c08f834f158d0f6e38184a90a960ee408f862b069e0ed655b8af715150d3e88992f321650bfe17f90b3031a0f4a17fc2ff14690896254854b109e1eac10a83610dda1bcc37f866f0d6a1c141a98fc504c62e5c13a822485ff0e9c8e542758e0a152c1dc862d0c56287457b89f4844b29c49998a28842b08541a7866f2785075e97092ca810f151404390e10a8a021c2a4854d1f564e4c4c440878a9215342a585470a8a021c5d889c116ee0ea4099892726a21a2c28184050b7207dc81440b184a645ca043c0b1010e152c2a48b670a9a26445be81d716521c2c2a08b8283af0ab421886ab152e12d457482650db210ac30d822514020b641b181d716e508961128bc70e1a2e02112c70b1705021e058854b0a8e151405a8bb7010e2844385870d177a2f1c5dd40878a8a15342a3854b016a269c04383a905b21c2c3868bbd177641c42e485c1235e201c5d68aad039e2bea0b1c2d9039d02ce81485b8815b058c83b4087810e4bdc32485c704ae02cc97680ad086e128423f8073278e16e422a83dc815b0ab405a808725ee19242e3825722ea4bb40568b89044a09d430682ff0ab909d68e9847e844b1a9435484ea815b02d404392f70c92171c12b80b322ea4bb413a80ad094a11fc21d85b9044909d659c8bb704ae0ab424481210c1a157409682ff094a1a3c073849103ca0e4c1da81531fba2bea043c649016645d405a92ed0a3e12cc13a84890242021c1ed8437025a4a0c0f242758d1602b497b86490b8e095c9768225a78e01ca05ac64925da403c205914d046e095c05a84bb087e439424480dd00e63bec2f040b5a29a403c12b823708161924976860709f64dcc09881490aba005424440b18a9215342a585470a8a1a5c058864925da02d452d8963201e102c0998237016612ec28140b58c924bb48d68f9d0472405c20389a70776089405a929708ee121413a85a70b724f1a058c5490a9a152c5b3899111ce29341dd81331f3a08e4325915f081216e405893448d2f29b45d88927138217bc5bb42f98d220be436346678db24e6a22dc033006e00e401a8d4d08b638aa070c0e105d903e607c92b48c7b00dc01c869f0b65156e18d906d0515119635c83fd0c7a156c21784ab0fb2119200ac015206d194e00a8b988ca300549dd4607802a45da2f7c015269916e600a91968b5f005499d45ab802a47b22d3c015250912ee00a84ba8b2f0054856458f802a3dd22b6c015212115a600a908e8acf00548214087802a021a2b0c0152075157600a90108967005425944bd802a12f229ac0151f9900be00a802e80e7005403945338c861322280c241049a3ce2270c28304fe35ba02bc41700ad137e34b8fe48477193c323823a89bb3f249db44db802a40ba1f8c04907e1135636c90de807f0bc401f44d386ca4f02267c6b710a107161ca81c489931adc40244b98db2499a245c69b26d5073e13181ce87eb122c1fa42138c4e084a250c4371a61) (ReplayFast.packedGroup 6 0xed4351909f052e1c14545411385ee0ed435186eb0bee427c0208297152229e437b81590762259a086c10d05ee0ed435186eb0bee427c14b84511521043617b83b50d46427c14b810d07b614442548a84821b2a2c0898a8681031a745ea92b880630d54040913d02a60bdc1da86a3213e00c42a5810f07b61c7425584a90a4e11ec2158511150d00c604082f70d46427c0188ac9152201041aa808105ee1a8c37585f7178e14fc0a98451157a019c54192b90fee4e34086435581020bdc35186eb0bee2abc382830188a22aca102c04100cd044e31a84c88207081410f408188ee0dc408982f7076a1a8c3758615178e05ec081808104534e1c11041038a9615644a9897503da26a2040c0810302040c0b5cf291c8e0c4c7b34103810206040818e2f06223c7a081c30f062a38fa040c1130dda1a8c84f913d07f21bac2fe85f90dba02041ad85870b0a13cc2258fd902060d54180816b0c2200bc025835e81031a8c37585f90dba040c351909f02f6044c376913d0dd617f42fb84770b0e16140bb84f30102120c81183d28227054c35186eb0bee14fc2288041076a1a8c84f829705ee2f1c03383ff04520d8c13188310f52414c17892d102262f12114cb0d04522c121d1c3a907451abe38e810e8bff1c1450344e189c217fa354c4ef16a62f84274816887ff2f1c05582f70d461bac30a909f0082019c1ff89f914320fac95c842b20a913be34e86a115790b766c082dd04fe0a146bc42dd85ba35c2260c59b0b323e5a23dd25f0a4e2a6a17bc53f22621a8c3668bc70d460bdc192818d08f600b41e982591fae045429d86eb0bf217dc36e913d23a2130427791c48d2f1c145e042f785ee4ec4838464b850a16b62d680aa8c5718ac330865d1d8918ae757865b1d6518467a484a48bff3c941408d7e8b9b19747af449196122bfc8a489eb14fe2b6c108816880cf2a9c505806715e511ae23585590aa615345d4446b88d626c42a389a688d715442a5899c876b1a8c1c986eb0bee0ed436683a304ba4bb42ed441388263ddc2c98ef2882716442cd8ef6876b0e4c1e54297978e0a5c42487a5076a20c443982f108260e8c1d483a7129e273c89a85cc88272f1c41889f505e20d849bd89cf1f9217fa1dacbc7076a18444fa43b5852e213482986a30d9a0dc42e4914b15ad0a5e23583b500820a5c209937f15bd104e35188311f7a104c9bf8b46852f0ed414b849100821f3456f449188d61a8c4188fbd09222d2430e90bf168112461da829709221f345a9449188d60ed414b87cd168e172c5f843b588d60ed44188fbd0d461c145a184138c4642fa1b8c6a306e2192a1dac70515b60dc438283b515b50a5e24e846b0d460a5c4188fbd08262c9430e90bf1645104e235849d052e1a8c20987050d9a17245f88b42882720c43d5871d0826124429d8b3a89234bf429f8b2a882720c47de849d0d46187485f8b4706c6124c1d583891ee10a5e315829700822b6c56f849309222b4c1d59035082625dc1fe8f7e89233f2451d8adb09264d1c4b9915b0f121f7487e935715a90a5e14b8705117a2b6c2488b328c572c9426a8ad088d72f1c4fa846b0c23279426ac705008111ae5e389f50d460bc423583610dd617dc382845113f111ae5e389f508d627bc26a85ff8e0a27e226acbc71f92273c9bd87ab0e3a13542e6c53b13e513565e392fd0a7e27c2235c7050f9a27e2232cbf10b921b4a203cb6716c10fe626883f886e73ba476783131c3d0c1e83185990b363e1217ac5550a9615644c342cb9cba06946de42bd80e2146201ec3eb10161f9401e42b385964234309421b8856149a056c2f7043502ae0558a230e0a2872055c0ab05ea27a2055c3ab0dee19344fd86010bee40d450d8a1d1f9205e436f80ab143e17642e780ad268e49b45068a130926142c23240ad93f6274c4aa83950566428418b8f890cc23d3a055c3ab0dee18040bc86df0156088c19983390cfe1b3c36680ad24c209747d940ab87561bdc32689fb0c6240d450d8a1d1f92274c0bc8545057a25549a3926d141a284c24983fd200210bc05542bd84ca05e41ca809f057a1e143c19003201a4004506857120f2284c9608a0485eb1bb40208a210e1628720b2c5cb2295010687c816500824df487c804102ca4cd41b88ac90e1a2b3435186eb0bfe0c1c222853f04f1010699a90f902820bd48b48541222a3ebc30a853f0302101c0208373041613542e686910e1a11ac0b48bcc8b9b2e8c5e8822715ed13565a9870d16ad0dce1b98be488f74e1c10d446ba1f21c345cf440782ca4cd487c827905ea45a40c0862a84f32acc4b88aa7157a2b2413c8a9087ff28ac24b89f882cb0dc40b283b58d46192a1d1c3b507950d6e35186eb0bfe0c1a184c6390e410c1e1d1835a85f328ac4fc895d04f315343ea4165a4f24cd487c816517a243e499a870d179905a6254842b07d6448c57181691016162c13bc7d30899059635490f906e2059433884ab095209dc29f8b8923ce459c1d984b504be054c52a899b0a9a09e43fb85270856150459842798c46414c1ff914b16be17248a6892a84ef029c5ca846b1759059687c816504ee14fc5ca427782ca150487c82770a7e2cc213bd16702a6479c12f837107661aa4311859f21f210ac34b853f251a29520b4c3eb2146448a0b2c6d90d520c1499a90f906e2))))) (q (q (q (ReplayFast.packedGroup 6 0x63c0c8853d054e307c6858283089227d20e4c0d90392073213cc6df0dba08161a784ea839305ec0c68349080a102427b818f06c2072413c868308d21b8436f86850dc61b74192840701ca159c0398bdb04b2095417a8205183e33ec6468c6119ae0a140094409831e072434184690d0a13ec20383c50ac20954199440582660d261a481c9031a063c202840786c2183c2fd82a70dc21b7c34286e30dba0c945ed81f705ea307c6778cfb18c21bfc141831113c1101606c818f031a0d241b0868309fa072413c84690dbe1a1430785fb0dc619e436e80e50ac200ec12c832521e60aa45ed853d0e0613221a4c0d9039b06442c88d0a83931a143068603090a07240e642798d06051c0a784fc839b036437086dd04f2164437f8705039a27145e5817b02b2323213cc5fb0c06183423f84050dc21b7c36e84eb20f2063c8c1854284db273438589c6839b1b8c36e840881b334d406c85510a9609b469a86e10dbe183430186e308d6101c8fa9019090a295c0e6905084db34d406c86e10c1a180c36e826d090a197a136c6e10d0a1b740e486ff210d07260e6900481b334d437086df0d0a1b8c0e48279160a15342a4897f15d204cc06c8334839307246888d3501b20d241d4826c86931b8436f869681b334d437086df0c1a180c23f8485039a036423585ff0dbe1a14341860f0bf61b8c36e84fd029e14d41e183371a0a3f4412982ff17b50726342860d0c060e4c33684850692072419a43498c1a180c336847f07261a1419a8d350dc21b7c23584f71a6605ec0c88c8906924622336cd350dc21b7c336826d0d2f15349cb426d8dc21b7c136466d9a6a410434283932009197e37f8b6c8bff13dc2c68d3284db09b44c8441f883e166c2ff441f9a6a164c65542ab883e0aaa30ac6df0dc21612308c5f90c1211722ffc5911961026e14a809a848b17fc122824f04823cea122c5ff1e6a09147a145ff848609441268f368beb1c1427541e787aa079a2c7c2fb0b1d171625483da8993047c24b8493164d073e9aa81ce8923197472f447b8cba36fa227cdc71d3606c4732444d9caa3a740d28db2865f0cbc0db81a10366365a197c273033e06746d042a389e20cba14ec1bf054606740d18da8837f06fc151829c837f36b472781bf1d4d100619691c487ff2c9459592fd1675001620f800487f31cf4051430984ca0c221dad0e112ed0e8e25590c5273d0e868928fe9216d0dc60a09324802b012c00a435f87aa1ecc3dc91b508010d6e304860109050d6601a922e86ab11143a842a3833e0a8a038c07126cd0c066d78e99034a394217cc59f05e21b6c35c92b702c90bde108908920ca448a15bc5a10d72141c25383fd104e1fa47fb42979cfa3a447478e0901a2012420b865e84f32bec2a38b0484eb036c03942059e5e165479841018a2a040409a41ed83da3bb42ca8eea83db166c2cc8f6e80630e24018417381b2036c1e841138a9a0564982912c821b013c12b8072806314ec018810d0d461bac2fb811308a22f12089c0310d2e04360f680310226043417b83b5178e1a7c108853f040a45040b9420584220d8c131883117e21ea4829906b2246422432e8b8a82e71a8c3758615213e0a5c57583eb2246202c3e987e5272a43dc5708af5059205ca0f6cbc70062285435186eb0bee1c142288a18806307b4020854b178e07b40208031021a0ed413c4031840a167c01886a30dd607b41d08041021a0ed430a827506b20adc29f870514a10ade215864304c2199c3fb884d0cda148a13ac1ed0a960102102c1ed008204341da853f0e0a0ee45c841ed8d461bac2fb81ed040a09d42288b0c84eb09d41da811310621eac38e87a90fa208140f6810d085600c417b86a30dd618542fc85f7178e1b7429f82b700ce2f8481290ab092e3e6c4dd8bad089e15140fb808b03323f8c07c907c856f10ac37b86f5076215147cd89930a4d08160f682f70d461bac2fb8bc7056e14fc2288204856f09d408982110d3e043435186eb0c2a05a20f6c27505ee1a8c3758615213e2f1c0f6853f0e0a0a5e2488aee83db14fc1da8113021a1a8c375861507721c140f68b9084eb0ed408682750a962f1c13cc53f0d5e3e6c2ff4275978e02ac08686a30dd617dc13a89ed0dea15141ac853f13cd09d6086842b02261a8c37585f7178e0bc413a8a2b1f921bdc37a83b113aa15144ab913502b2440213ac53f178e02ac13a86a3213e282c17c8bc711060e8a13acbc70156043421581130d461bac2fb8fc90dee1bd41d8854506b209d431c853f13a109d61788bc70156167c35186eb0c2a14fc36c89d112a2099413c4113821a0bdc35186eb0bee2f1c08989dd04ea11444f142799ff244d213ac2f7178e0ed429f83b913b5044e13a82f702261c14557427585ee044c35186eb0bee0c02089c3710a7e043417b83b50d461bac30a85f7213e2f1c0898aa1156e0ee435486f50a8a0d62089c53f021a0bdc1da86a30dd617dc0898a7d14f60ee43ea8a830a8a1bd2089c70505ee1a8c37585f70226114455e41138a7e1a8c84f810d092e10ac36c82f7076a1bac30a85f702260a5c7e4827504f10a5e51c8a330dea15143ea41138b3e098c16c863926be17d439087d30e3e208422682b70cc60fac11185c90b962a9c2e28a9e821b44f417b83b50d46427c086829715110436086811305ee) (q (ReplayFast.packedGroup 6 0x185c30e80aa815b02b4110402b86ba4ad401583f68bcb19fc19b44919e2237542318f0685670acc2f2447f8d8e1bca064c4911ca1031e06380c88487090c23f47158cc23862121c6611dae3b6c6b282431db9007e00f817889a3069c74344799bd2069474441d988f239f200fc3ab03b2007c2ba9340803f076400f852f0b05076626891bd003e496c0ec86968cb7196c3308f4a8e231c2c4b746a3870a01c2268c3ab0d45113617684d083a3028422681d08d471a8c00f925b0d5340d496f841e8d470eac3d882bd003e496c34bd0350bbd0de61bc866109d519b60de83c1052d07461bc8696803f007c0e8853916250ef64b7894b06ce25920e8c1d1077a19b234bce6102463862336c2bd206a14640a4841e8adb01fc398928688ff198474c44058cf61a24343856c818f034406341d18a7a007e9bf801f08fe0af433681d1080919b623f926e880b10142efc3ab083d1016926802901fe0eac20245c78d46455226ecdd51d5206c4738447f803e14dc58981f703a30ec41e64105889218ac0ce8105039b198423f4105889216b432e86a881d703ac32e81cc803f04140e8801e88f3197474a441f9f920232202c4dd0665007e00f8105070a11e200fc1050a2e14fc082841f0a2e14dc0c88197003e1014589450da06a3f2c19685c6880b034c28b84c30336078481a85df0c56112428681c8803f0644082841f237a46ec336801f080919b60c8866d03be0f42336c1910762078a23ccfc90d2d0d5e23c8356883f43c428d4405852e12120e4c41f0cba0722176c70b161d0aae6e5866d033e06746d1429786020aac38d8735080904160828fc3057a0bb47e482968d531c44315401fa49a052400f42ed820a49bc1d583d0855719841804297870a0bb2126c0310a85090e12182aa820b1aa438a93131625011605080d3008a1984280824d1c2a3adc0828eac849b067414b404583ea01141264735833e06743308da68e37198438d430186021cd40cf819d1b351cd66e181b11cc11c9606d803a8e3f08445f44013802635aa38dce6d1b9e06c475147158d5214dc2c14711833a3a52354c3bd0e21134635484d08e231c4428a86a503ee4d8c01d90568e2340d435288330d991c062eb807287eb48141fa865d19cd11267868448863b0c7486a4437887a10dc2a1401380261bee1408ed0864314bc2a140ad864a02b419046f39ce23c440da8ea88477080411d41a7834e06a40ce8eb08abb17e430582a889fb0a3c14d8612869317dc99e40a1814213f214fc3491cd90a46148829e8407098c91641778406087a00ec01f003a05da241c55d09051bc64a6836512b51bbe4b6897b06c62562357d2ad1ec109ee13d8e171c360c3c70e450d8a1a3f7c92e43f18d5e0fc472183131e490f261c28567079113ae2758e2086f338641bc8eda8da33c2c6e784631e091abe1f88311061e38b2354ce371e820c4c78b468d86e63be40e190611b81178657692bb17b113ae77583131da1004e0098e2087e33c7471e83151ec5092601286ae843b0e141e44033806a00e40198d5081ab08743b9824881a7034c06a424d8d5200dc3b3876b0e621d1434686d109d6354c2f08e2c808b028401b81f50ed601141f8824d048e39ca1f8c0a1006e0fc424b8e591c0e1d446ac4045814207d43b38745008a469c9c286d1849a091c71344fd89fa37fc09d8e1a81a7034406940d581a603540668d6a806f00d401b80331a991b2e01392c28d8f1b1c0ce81a31d2d1b1e72f81a91d8d1b167518f0b036a39b21c3c387174202aa24cc0030542303466e8cf10c9632da226c4990926215c41d41bd889a06f2357c02902ed1aa609c81431d091a5e038851a8d1b49748d38e5a865f0cbc0ce81a31d25010e02280428cdb36d40d28e5680273b647758ea300263b42230c1ad1b290cbe76181a91cb5011e022804684e73a440ce8ec0837b09cc1978dad037a393a0d3ce51034639fa07dc19d034e06a475e40a1827a118203bc077034a03ec050876705b2482a20ec41d1eae105c7ae441d884210747a846338182129406941038206087c124c5a90d19041612483130209011e02480471cf5010e02380431b3116ee31985ba8cbf013c12a80728bff17fc73983151d0509ee13d831106263b322ffc311062639d22d6cee11d5e067473e44c18b2613022b0c70b0e1a29d2242c70b09090c5e7e486f90dee17dc18b44fd827e04f409b8e6289a3134471b44fb98c6196c62e4275809609d2226c32f089a06ac0d38d9489d738541f88e1289a3048c73e44858e1a272223fc65b1d0103ae6bd865b1aed034e07580cb01a635da075cd65019e3b82064c0eb1b86030c6b240c5818a11fc06780c91a8511fe6b580c31b9d031606580d3018a351a230c1430272380a224cee10cb63b9220fce3b0cb638da204ce391b16118c71a40eb819603146a240af815e03aa203c3d3029e07ec0394105827e0412202cdb9034a396a1a4cd5b1cee178472d4127850216b2063c0c7019a350a077c0ef024d0bd60d681a51c150a160ce8e8484f3037425240e381c612920e6c6611b0507263308e4a81b3107c0e480d9039a16442ca926f1a75073606c859104f2073407280d90b2a34ec0a786df0c1a180c33c86dd007601940258051090a311c695846111ce1bfc47141cd81b2165469d84d11a42183c2fd8cef0cc2) (ReplayFast.packedGroup 6 0x24021c4f501b20a8c1e84009832a000412d8257047a065c0698541030e002414b80430de60b247e4838505da074422640098002095c12d806f0a82061c0cb8195088a029405183790192198438a8e611aca3a6433a80088193004c2d640a38002150403780a5032a096c22d85d7047a14e422285130a22061c03b84f309da0654050819701a60f4405183f70192117c2cd827300ae0302064c3450455030675f819d1d1d029637982c90689028e013926480ef0cbc03b4095812a32c463a81b91859025604a8c8d035a30a204ac19f0346311a049c2c909360db4039407789a21984362406b865e3f642cd810480b71b8495f837121a9000602d8077093a0b2403580010a7e17d203bc53d00d7016c000805fa1da12943b182c90a8217d202dc19100b613d42e685930891016e0cb80eb030e0644069862a80030644289851109b201dc27884f509ee0004224805b032a11248dc844508ae114c22a8f0100be01ac6b28ee51dc63b7c76e8dc308c60d7c39991c080d703cc32e8f071e063754248846f0f861ecc398873d01260b64052405f889248cc00a847508be017c64b8ee51dbe3b7423683d508de1f0c3db83ef1d920dc4148817680bf08f403580f3019a19747128f071e06015c09f8ef080031444060800100b7127483881a6800303048dc807709ee13d40ca84d9088a115c22a803300b6025420e80a30002031c3668141019e072402f8f61035a378a02fc0cb00921c8c02f87b70f960322067cf55035a3772065c24b04a209141958f12800313dc20e8513002a08f4919845f09ea13dc05184d903e207cc024803300021c8c02b8731012235ca051c19b19c63d6c0d681af1bbe04947a64095806613dc27a84f10a261364068865d012a079c05180cb019e03740e68241048e155c7998f3f1a820dc419541cd819e105c02480d10e4e1ccc8e085571bf90376068823e819f36140d68d4881973e4c0d68df6814748cc00a847508be08f402b80dd033634947c982b3035e3df204ac19b1a5e3e540d681af1bf204947c1405b888a03048dc807709ee13d40ca805b012a028c6bd80cb03b21abc39d8de28147065403b84f509ee03048dc844500b6025422a841d09b2028c06380cf027a353c71984091b160d7c1fc40cf819e07d43b287670f821cc43db91c101923772051c4f7083a00cc27a8513002a08f406780a3039304f40a18e30819f164c6bc40a38092032c41d40958b263d6a02dc455088a46e427b84f50a261364068865d0392076404a805b027a35547248d931c9a0f5423187410145025632e8033012a164c6c24095809219740e682db082e02546c984631c9902562bd80cf012a1d9a16dcf9308c637da0e6c65d01a2073411fc46f00ae1f0c04ac2db0129076622a8445237213d42899233002a117c11e81d903cf04f40a18e4083b300cc0e680578092015a0e6c5931f2507262c98f94834f08fc2a14125a466037423a82b2819f034441d40c987aa46d420140c180ee13d42c985cc80ef061c0ca84d900ee112406480c1019e1974180926309a1033e23f926309b9030622491b9019e359474c8e1910361d3c3a987310e7e1f1409280c1018e18cc251845508be11c476e846f1dbd04969358445094a127406e845f230e370a067c0cf0cba3aa2067c0f3019a033a079c65d1ad9033e32e8d6d1c4a206c3a787530e621cfc9359237088a0b64252842701ba3752064ce710cba398203bc195019e01dc0cd8125019206740d481a508f648cc06e926308ea129407d8c8d08ae0aca064c1250192067c32e80f2824b0c0493181a681e711fc9318daa80ef065406791b909b201dc06080cb01a2031c25184a50e96357c22f847108aa03cc6ba81e71ae501de0ca80cf2372136403b8125088a0722092c75b03b204e40fa87650ece1d34398919b02490726252849d01ba15f40f240cf8392033c0cb80d2819f073426c80cf10361d343b2813903e901de26c80770eb5076606481d90ad91d6e3a581390eb61d7c6af475b8ed219746b1474b9aae19746ae407789b21dac09c80770ed2383c3ad881a80ef04e426c876900ee1dbc3a5847a8edf1da409c807708f6037425285410de51dae28880c903b215b42228735893a3ec412641d9827a380432e8e0c839b07340ec462b88921364067862b0e6a07643b4c1390ebf03cc092875b8e9a32d239ac1cd027203cc09284970e691d663b287670e9a1cc40a5807f1cb6206c70a414b9ac2356c079814a8b5f05b42d74603a09204821eec4f109ee0f7430147478e8e32c463a81bb193d1d5e16c89ec8ea30eac2fa474b859248ca37dc7050e162d62225cd6b0df63b82197c4d10cc20cba082cc6f033a3222067c4490c5604140d184f50b990016067800487cf379c6f5429d82a60a72129c6d925f507161c283e6829704e40a541378ac60712077c13701dd08ee129823a887710ec22542d18a9a0b423a4c705014d1d1e3a381a3035e31fa3a3cd15034232323a2c70b15cd1d0e3858b2081f31c2c3828a30805703e4015422b8b0e08aa328c59b1f0d180e02684f10ca1122609981ea81f31b2407c431f8c06183424440f9a3a20c7c07c47398e0a32a239ad03900fd1c6e0f184f503d119d60678674821b0434366436d8e0a0db22e6cfef0b9a3e62379c70b0e0a2732056c259015900d601a8fe08d8f))) (q (ReplayFast.packedGroup 6 0x2fe405283da81b31a6406c40dd89be187c25c884081b312a481892fc81a73f240188511000203461b08381070a0dbc0688187261103469a382c90196443c06880d314a22d6c4ca8aef102e0e5441740d3a21e0b2434c86e7075620e437c87f10a8a3e6c1ff40d195fe26ac5578a5d072a00fa065c0cb173902be05783ab019f06441e840cb94e2271458c8b7b179609941ca815903ad031e7d68214815f02bc06380a98a22000437f80a88193152c4d540a986de0e141c0803106c22c645638a2916a202a40d38b7b0aaa0312054c031015207dc82b40c7815e0e141c080310a2200045648bf9173e28ac5a9806980d22f8205ec6ff173902be05e86ff0002144429c836f070a0e041b08191015d02f61b78385070200c4288800106c22b245fc8b1b14561a6c1788059072614e405e81f707a10316320862904c620c43fe902d0cd6426a060c1c7015502f65e68b1b138e05645648bf916362e7c515826305e2142485b40af80622c645638b9d14522f2c13182f10226415c4e240a996320e644e240a596320e5c53840a19636271c1ca8a72812b2fe458d8b9f0fd628aa044c93b01071bfc499402b94e62b245fc8b1b1456189c01f4001800200ac30083c10dee1d2202bc2590639011e84582be80570e24015403b80961c92015c02b00760e14000805505920f040b9804b0bea144c023403b800200ac02b83c7078200ec164808909ea020a044c0010056015c1e383c100760b2409084f7030e01ac379403b8afa180a015c001078200ec015405f896e4c8a015c36f005600041e083c700ae017c27a8089012a40d498a8fc90a86144424281bd0492480400083c109ea0ce204ac08900be13d400083c1078e17d43798511064206f2044c00107820f1c0c3871a80bf00041e083c70df217d437d836d0112144c24785970e72017c379809f1bf637b40d78dce80bf00041e083c7091100ae00083c1005600ee01d86df268e0c5a01dc173009617d4289803b0b2e19fc9a880bc8057061c000805f09da025436f8381070a0f0437b86050bee015c9d39093268e13d422283c709b206f424287110a22029401583c1078e06f40cb80a0814b1c2c4c740a1818a0284052849309d502960fa859b0eb1025602f80950a72161a04ac05f09ea00041e083c7030e078a044c70b0e0a2e0a02fc00107821be402b805f0111024e25b84392645022600083c7078207ac00083c701071bcc0c3866c80bf000402b84f70a7204cc1e086f9029201342cb836f07020f1c1b081870de61ce4382805f0e8a2a5c178808280bf027c02f86d10b22374a02fc59300bd020e3a28b8316de01de1ca8cc080bf027c74f81a11b79016e289801a80af00048118541000246c4164805b00ae00041e080e90cbe0ce202dc5130be9015e1c480010782052402680e90cbe46c416485f5008f00ec022c67f0665010e0dc8dc880274e9c2a14001830e004c000804307ea46e43408195008a017c29e84a504f2018420240458002010c49440338d0e1a2433d92f90066150a021c187000216942ec80310a22010c2a193090e91010e0ca8001210a481c2fc8013006618249d392070d0246e401bd263080900ce30486870d0217e42818195032e4e9c08e84048027000430084f50dea1d22000c191000100262fd860d08b900061e88009000214fc3a8400180024b4c004d057030e0004364801309ea13c40048511049a01342d792be802700242888735002500560ac85c48027065c00086c90a2600cc00a829700ee012c27684f300e6004c36e86e90a760df41c88fd9006e032c2c34037867a02bc05482068027005403b84f309da000414b8033032e065400486c90a221aec1b084d90a864afc7d8857105de1bec1c2836f07a2016c196804700ae010c009859b0b59004e330801304e6140432b8047006e186c06980a1018201141f083e50e4e1ca438c87330ea61f04382870b053e052c2018b211462067422385a10405015e1f98027074e02fa00ac009002900ce004851100de005414b80310065010e01b80a104860322019c5431f621e9c05e40158a2200c42a193090de5002600480010a26061c2a08033002a010c27a805707a202548ea40438012144c01980150002176c29c8541030e1b240498057037a01ac27684f30b0e010c7e540578bb61b2437986df21c240d432384f308023f62021c647080100ce0048455000246e40ca80330a82061c2298457088a1b24289806f047a096c8db845f0592010c27a84f70106183c18f82a5014a022464b8c4b194e301c6518c9b019a04fc02b40898066022409e814318a9022604481a318f6320c64380d100ad022660f8cef19920a0407c408389ee13d41ee808325120222041c46d01060f72021c009236e0b2422f823d08aa46e40ca80330a82061c22b84450a26028402180c70de60aac02b806b09e6033c6e68e6b03623a82067c0cf1b6e069472c40cf833e06746d2406b853a06fc16581a908c1010e8db806f24c611d423885030d060acc1e8400980021b2402180010012176c29c8541030e065c0ca86c901b201dc27684f30196161c807806b07020e141e880a306f2033c37e8fd90896198464b40cb8196176a035c18700021b241e880cf00d5036637990e10c8e13b4279850c819f0cb480740cb8c8e1432051cfd707160caa004c0010d92) (q (ReplayFast.packedGroup 6 0x29a01bc2df0ca6050c537867b006e003c3664037828606340c785a90c1617e41538689064a087c01b8c4d02e6180433d86eb03ee0f2c06c8393064e144429b835f014e1bd400f8545158e277c53f882d155d0c9e2fc867b0dd606342d4818f0c160a9c3448325043e31340b9817b0c121a1c2a1926f064e14c42b886ff014d0c9e0018aa5151e0fac55d40378d120c94920817300060f7c66e8c57197630445e4803719e50b7e0c8814399f2050a141c3451241050e0a183d284ff09fc1418c08828706540a140d58d0e1a042d4867b05be03520a1c67b0d9a29bc0a18013031316942ed8a27094a14f415e41438cf60624366413d827a050c6294189864e16940c4432799f21a241938a6f00060f7c304860b0bf247f40098519032e4e9c29f82a507a20d7c1d580a686bf000c1ef86ff0e0a2d445148ac70e3e2f7a197c55d065e000a093c003182232ec0938d0c865b166468340cd8d0e1a2433d8543093a15d497c4007800e32540668c04848f0cb457c824719710d16649859b17f50cbe6488c9d180a192c659432d95f2336a18fc31f0e121bfc4a1431f86ee252209dc0650bb904e609c8c990276319a09cc139028631aa0efc1df253d0c7605484f91fb50c5e23990a086031bdc10242ed85b61b0c7b442db8d821afc7b242d3a75a3b9a165ce53034a36c20a3c14701fd0afe35f86c31ed90006000801e856b121493440ff826a00a407f91e285671c0c4e342ab8cb63de432e8f448547004c3674279892a09e2044c36d01110a7e29a82d2853b15542a58b6a852f1d5c5214291a0f613fa144cbd10a922e0213cc5c1173500be01784bb25c509d62898072849b09347b242738b9e1744530424d9c8a0c4c793424b8422188c14540758d7201d2122c49d01e1090e13186db25b909063818040839f073c5f8423f891a4dda11ec42f273e0e8c3fb859523ad08ae25585470821073611586ff039908ae5a78ace843308140208b1b0e1a2c7a103c6ff1769080e37f8ac683eb1bfc3828ac683e72e7c5a9808117c107c62d0863f0ccd073e1c981ce83cf187416c826105110766131826513a9075e2cf87ac83a30ad488f41cd8e062b2a06ec59f01b9072611d8326838310bc7fd939e837f17448a5407b8886110403d802e83731a7400641b585e2133a0d9c6bf0d823daa0d5c4a71025031e1cb80c7103902ce95480b2834f19f436640f99d3606d473240d181a203e477f41a181363a740e08e4e82ef19ec34384d7000505ce00183df0c210416082850f0a0e2aaa082ca990a162a8a078c10501e1052e1349202820b130408240f189823c3c2c88f0881d703ac77e80eb1d4a06dc6e8408f81e2459404740d981b20ef2068c0f901a104fe2f286ce824b0bcc1924121824206846f841219d7a06ac6de40f981f203ec72e81af1ca904162ca858d1e15026e0da81bb1ccd0096182827b01360a5401282188207142c2838b2c81f306840ce8e8c81e7067c0ce8d9e81d703ac75d819f1bdd03ae0d081ab1b750366378836306d225f2069c2f51b21030e6e280c31acd034675381b31cdd032e6ed8e79034a3b52064c3971f8902f621c843d093902be1b18b08815305048d240a18142143c2838a588143294c2858a4e812b0c3c76940938db6181a041c2f326ba44c202fc3ab206a107c46e833880732d4c2468b7c806f0c4c14089d8806704cc1dd83388057000c21084171a5900761788ac6802700c400e80130c12017c2b880a719f214e40544013870a007467c8511003a49d430485f90cf600040098fc901a20b2436693a7144e128a009c01d0d0e1a0433d8381020600ac28892750002029c02d803309ea020c30486810bf206540c38197006e004a019c01d0d0e11a42889275000206540c88187032e00cc4e5803880b715640644039800600e46768cc718be34a46578c1d048e04f40248417274900ae00e868926a100761b780310056007436f80af0a2200041b08505078e0f040698fc905920c5c37b86f9262a46c42fb860509ea032c9d3818707be06f44ca898b01b226aa015d347003b00c405785130a220004015801d017900ae0448596803b00042888513015e016c1e383c1003a024c279856f23623e9c04a86ff1276159c015409597f227140528a7116f6027c734859b1bd9024e00085110a2602bc02d83c707820074216856701261bfc015c0a1025e00aa049c3c1078e03ac04981a6803b025417382e50b2e007413a804d037a219204ac0f30dfe24ec58d89c7179a02842b38159012903ce5fc8b1917962714052801480b71444000805b017b02f45cf405b815e016c2b9842d0a260f1c1e0859701f203ca075cbf9014a03aa07cc5110a72069a075d1b116f615543288efe80b7000402d8bcd0dfe2f2a02dc0af0a2600041b083c70782016c2a284f50afa03e4499859701d503e628980f902a61c6c06d803b0cbe179207cc3a10dfe24ec2b38a2a81d72fe40528b7b021e1c7498d405b815e0f041e382d70a2600041b085052552159c07c810501d61a6402d8141224e1b9c420883920d61fc47d086ff0be628ac08ec4e9050d016e95485130076016c30140eb8a260f041e392a90b2e12a4075815325b5041695484a90a962fe45158699216e20fc3f084c707be10ec09980b381660cd207cc0af0a260f041e392a90b2e03ce099931881d7) (ReplayFast.packedGroup 6 0x7ca0a1c37b028645ea120c03106ea0102093c53f0062047c093824115dd049e29f89950a820a44018811f072218b4381911d173e1fec00b902d071a29440938aa085232cac148870b165d0a460188b2d0e1a2caa0d5c29103562e3a0c4c1410dc60e7c0c4842500ba3f6a148c031171a1c345c541af86c6031a026c04d035d0626026818881f3013407c4061809a0182146c04d09050a0e026870084eb013413a402f809a00ba140c04d079109fe026840684fb013413e4273809a136a007c04d001d006e026801a848f01342f740df809a037a10fc04d0b4d0876026918e83eb013425d41e1809a165a06ac04d0acd01ce02680728113088c15c40658c420352026c04d00ca24ec044803106e9019602687050e1a02240188942809b0c0c02680650bbd07462c3900f0b0907361c082fe83932c645638363145104e632193be820b440c1ca87d70f4a3f1205fc45f017e103a05cc54d25a90206132813880eb02e4540838f159601d44b68ab90a7e2a8c7f58acd0a7615045588a8d02b202040e3810505922a5203ac1c9156201d41c78acb03922ac42158541151907261c7853b159501d603a9393095a2b3203ac38f159614fc55184a90a8a148c3fa9033095a2b342bf85811556041454a807527062b0206ac4a908561fba05cc0b9156214ec0b79157039902e61b780b9252a2b3205cc6ed0172073429f854115460ee454640b986de12d44b6839b076628da00bc6df0c9e0ebc00b82690172035485441c39d16067477b41bb86760662054d29f1fc613c4054414b85420d240a541438726050a0dbcf9b0fea1f845718315090d06ce0958290835f4e2c03941ab8e162e2a0d1c50b023d06861b182f6832f05642b1842f0a5506463868a3c83173e0402e41898282163c1b5914e82f70bec8634177803e444a0b9c1f7043904e635c813882d30ea40fb83850799040e29d853f02d204ec28b81030e1a2d5c5968b3d094e151c5a287cd093a13245938f970b76160c9c18b4a82d300c41a7414382a6171209ec6ad075611448d782f3253e072209dc13b00622cd43868b3282772cdc3858b32810b439c04280be8227098c1788363022504e61fe85a10db612ac21788270b7e1db43eb81d10bc504be2d086b9035620aa093c2f12269048e2a384ab202a141c09184ca824318dc3904117822e349c53485d114d5045e532827314c503465cf8b1b02022b22024c381024900ae0688049005503161b180c4822b027c3c387db21fa198415d410182b21a6417883650dce006441c85f3265d0216042808e81f7099489a86730ccd03e62d5901a8007000c18e40f780064b5a07ac00309f902a600180a881cf000c1ab40d98006040206ac0030679034e001828c819b000c09740a780064afa051c00324c1026e00184b0811f000c309407d84ca429a037c6350c762faa031cbef07fa2ee2030c027005a110425e405d8006473202bc2bf03663e32028c2db05da3dea027c0d31b11011e7d3800301b6011a025c0f9034606a4729402b81a200ac0d080fb1ca901260d781a08087010c02481bb035e070c6d640498086048475381b71ba5010e024804b00863a72025c1a3035a36ca024c1211dfd00de4c2899b13762ecc4e6402b8346026a010c29300ad002e34f82f8800f1a740b440058c8e0c8a001c03700160014879853f0006002c002803721d643cc030853d0042000c0058687000a00dc8758469032243cc29b818d00a2012c300835b000e0f1437b81f70b0d001601580048017002c015c5f90cf64d82005c003006e018c00292350a36147429e803700c2002c010c49f05920c7a005c4c3006e04ec028802b009a002c027804909f612fc010905d00fa03dc6394049806e04ec028804f0b4a0a0a002c00300ba00dc09d8051009a001407b870b084623fa002c05d006e04ec028804d0b4a23ec48a89211a4e108a001c0030bf219ec00286eb0712001601b86010dea0812001c005011e00140378037009248d40c981950302062c1e6800323221fb408a82e3014615a2001c0030aba0cbc19685991a7a306c3258cc4809300148258b17006e17e433d8049189a1bac1e683ab0399028e0f0831680df0014037808f831a064417085f90cf61bac8258c4d0d120c94053406f8bf219ec02486eb00920014037808f23221fb408b8566811f0014024806f0326062c197803701ee483a037c18b20962c5c6268037068216f2024c389000a00dc30083c106010016002818d07a60654002c0050bf219ec3758389000b001402480078c1617e40c782a7006e1a242d285d9000e0ca424c812704fe00dc2d285d901ee0e3c8bf89e08093064400240078d1216a4192821e800b00141e783ab006e0812002c08f01b2065c9068037000e028c06a8ccd00de46f488284f5098614f409c84a501ee0012003c5f9000e00ac01b800307be182c12382a5070e03dc09e8c6319e2332c6969209184201241408358811f033401b85f90cf61bac06c80f71a7a318c6788d0d0b3232cc0bd818f191e30840478cfc819b03645ee8197030e06441c48177006e000c07b82051a7a318c6108c8f19660334262835481b300dc07a4005800634dc0028c20806f490c01b405986ce016201bc143031a0b7c2d48689064a063c920821f189a29bc01b80e70bf219ec37586cd0946062416480a783ea)))) (q (q (ReplayFast.packedGroup 6 0x2274450866f00b244b403c839312e2054c0ad815d03ee01dc219852100661c5c3cc872f0f5e021c51c870703ce0cfc045807f01223bbc97580c308e63baa043c2ad073901de3f886d90a460c242a292a51471019636c842f0241014e13186170b6219741434035805a00dc25484ef0b3e1b641788053145613a449c862306c6098c0178bf90dce09bc158848b00ca210441f83e904a21cb483587950d7a4c3401a831a80a700b41a3803709de0034222802f17b6014c033c70b1461014e17884a90422098c08980530fe23ef43e392fd06a2056c033877d20d61efc3ca884122963ea40df816506860c6c85b85c9082a13145c186490b8645343aa83fb177a021c272406780a63ef441882630422185c12583bf261a09ac39b87af0739014e13182110c2e0bc4401877b0f2641bc31e914b261a0c6c4a385d30baa042c10b402f8a820032016c00d002e00dc2cf807700ce024c5fc8617220e0e140fb8a7704ca00b43c384b9170600bc0a980530f561c7489292110a8a2ef41d483cf026602d4174808c80a7005c8838a7704ca07dc1c28acf05e20d4c1c983cc805f005c5fc910714ee18e40fb8385013206647f183a9079e078c16b8339013a0222016c037002e07dc1c2800d220e2b3c17880990c5e12a427787a90fc61fdc97e8b83012e00b40cc81091fc645e426684cb177a0f7c282857d23c20fb402981e4805b025c00b838502a6058490892190a4a2ef41c98545016a04cc017802d046207cc13e4093861600dc30f800d00ee019c04c84ef0b3e0bc41b286e7108220fc41c87e11f7a01e40a9870b220e0e140fb8a73033212e401f81091fc62df41c9917906962eda03cd2d9003101de00b8347006e003403c910700ed01e65fc861f01a101de0ac801709521c2c5678a7705e244d43d5871d0d15019e00b826c806f00dc8a08af3154e019c006807900ee441c52a407786ca0bc403b4079933645040b48066806710cc21a870e801b003400b803280cb0d94837403785262e92006c00d00ca1a7c2cf86d9006e019c25481c51196231c4fc8adf0c460844178836304c607f40499089261a0a2c127821700f202440858733063610343bb87970f26056c8298fbd0e5a16cc41883e30e2607fc157822e81270d8c17882110952172434f877d20d61e54049884106321af48868b5720e22d6210bc26306c60bc4108862309521a7c3938733042e09ac145877d0f2a024c18c86bd006908be2db822e84d701e4048421784c60d8c17882110c461a7c206855b02ba02420fec5d316a501e61b18079086a09aa0e2c03700ce019434f81c50422001e3108006838b282c0bdc2770b222bda01bc0410067147c2a1400d801a07f403280331006452c4fc80170df500ce00681fd00ca00cc56f824116b209bc93c89f8806700cc2178b29166212a430b869f0b3e1b64178872d006e00c45ac826f020227e40b48984806f2d5c35886b3169a085c59c40338fe22cc425486170d3e167c36c803716ae05ec56f82f106121cb452486b10d662d3459c8239202e00cc59492c1130905ee120870716b100de598803715be05ec0188b5882f71fc413792ab13f2054c0bd40379662185c2cf86d9061229240188b5904de0d9408089f9038a00da006c1fd00ca1a7c21582a5092e0032152c1fd05261c2c5d241fd83fa2e7a149c241002e019a0fec1fd16a509be9dc910c83fb12a4032869f085607f4116858b00190196553826f152213bc865859100c909be2c68aa715ee2a42135c4a904c60bc41a887ab0e3a14a2120c4d50481085e80790d12299064634986950d222a72050c191147e28f438580311481023e137843f011d005e3169139002e1c1405041f1a24a149c21582908143010400b870d0142085c0f880310a762f420f8c0a1042e005c29f81f100621c345d141f18a8207c40508217002e14fc018918516ae125c07dc27717c9028629f83910b8e005c2a0853b014206ac14886d9085603ec0f8807505e22e4c7e48a530c72099499887a90fee44d48558997268e2e1a0f8c70d002d03ee3868af08143005c386853b0a820e442e3801700ea028459e8103117e230c56e8fc905924d1c5238b27130612045a240a18d4214ec1c885c7002e125c0508b0108562c2c3ea826b0a8a0ed2050c6a10a7614fc1c885c7002e1b6c0508bc31f92297c31c82650d4e2dac94c82c91625028624b861b04ee07c47e480a10c7203ea0f8d0ab25fa2eac1648b7081f709943fb87fb03e240b45eb80fb270626da13bcaf70b1a019208bc59f07d609dc39540a18856299400681c700ca172408b8a4b229a0282135c5cb0019085e382801683e709ac05882a88287166c1f84127842e0bfa00bc017072211da00bc541024e14fc00b853b0355005e09383910c5a050c87c853b002e2bfc59d8a5d0db62f041328b1308a20b2431886a716d1050e018811f024e14ec3818bcc824f049c5e3811f0a1e07cc2a08143130205e44da85452195050e5e3811f024e0e440a181f30a820a4c349850f095218b42a68159224a1fd43fd902d08ce005c1d59035054a0bc454590cb156d0a9636c913b226a29a2149c50f12f22b6c2a690cb161107ce2a08127178e047c0a1853f03e61c0c58d41f38566143c381815903e5050e0a19161023d050e0a1815322f5050e09381430a1e14fc2a0837b076e) (q (ReplayFast.packedGroup 6 0x4b92006c3a701b1001e03a870d001a001c29f853b02c50036003800d00ea0e0c0728be10a7e2e7c02482ff0a1e0424105803c800f14fc233800d0182005c020807500621c3421580af0a1e02ac003930f219502be5778aa1140e265407d82d4800f147c28784a90156432c003822d02c2084498040ab956e02ac5848113136900c600680c1071200c400b8445008201d494c9347076207dc24e85170df23bd42a2870d170a03ec8658ab7015e02aa07dcaef15420d8c50340c1802e14fc060800d008201d42288fc90a7618c432681ab0e1a2bfc0ec8b690db61a9a060c0750a761c345e0400d801a150403a870d16850036020800d0a8201d43868ada805b0eac06c400d8a8214ec0168b53002e14ec01689f9167e01d406089850a7e0a44018800d0d56040a060c69102b215340608a91097e0a4402484a90a1e0424813402d8a8214fc14880750a1e00b494c93472706039409d8b49167643fc592815d24e500b62a0801716260b247e480e513ea2cec4c08b25148a188c01640e58e1a01d2060c2f1037e098c1b1934a812f41ac829859f04c60d8c7d4914b2112092c32a844726e901d6018811f002e0e240c881a1045200c403a80c10a7614fc2a0809703562cf450b8bc304c60d8c07d82d705ed025e01881a10a7e15043828097022e0a4a04bc0c10062068403a80e506c6098c04b82f10a7614fc2a09299059206a4081842b0271025e01880c10a7614fc00b85410992025a08bc00d17c90396018853f034203942a08017022e27da0d0c0310a7e005c2a09139023e17dc0db81a113ee282405587d50a8a152c37a8a2e836f00c408f853b0e0a119c5e841a18062047c29d853f0a82068427181a882f71a740bd41a99306265c4db842b092e071c86987d5131a268c1648226834300c408f85410342119c3828b56834303040ac853f0a8200c42a681f10e3a047c0c8842b03421f54233933717ca0e4c1dc41a180622e4c9af84670c6a2e8a0c8c031018214fc1c48017031a06440d08a0906c6049403a41a18062150400b853b018206340fb8191034209040d480750dde0d8c4fb8a170a9a06da0d4c18d009106860558363009201d20c8c18d009200c408f838903f2003c29f851d032216543308f46832300c41c4811f001e150400b853f25060aac2ec91d90e0a063c060853b012e3d14270864908a228ba08bca0902f602aa07dc211079e3c541c9865d17e1030629f803104822bc4585869d0a822b7429d817b1601025e36d86c70062025c5938b6b16ba27fc5b8842b04c61f5408b8545032218c437a409780621b1c31b81a1012e285c0608a08812f1b6c13180fb0c6e1b6c0188b930356167c9d980970e3a1c145c3911d17464d1c4cb40fb8c6e00c40eb8bc300ce16843328bd70e0a4dfc07d41a1967a0a444fb8b450a9210bc0e9905a80f701ec2984191853a0a220c4c1190a8505a617e823482c72f3400c8be082c32abc4b5855f0ac62aa41648a9281af0b3406b82ce809f362417a8d870352013a0afc207176d05760ae8b690a8e2d920aec54f0a922e9a0adc8210cc504e68128761225904de13183670a9a05643d182d106a21c7433488430425048e94f915d033104861fe80d18d720342085c1390ad6212c41290330362139a01ec03d22450036261800c82071504081409388fa024a073c3ab235d03960c885ea81b30f2c00783cc81a3152411e40c383ea0f62058c275053d025e36c81c08127036c07340918a22036203cc51500e50146190819880232f9c00c8bd2801f0f1c1e281ef012640d400792951f9211440bc80110bee19340e58079056a02240288147262a0244385870d163a2f3c09b8b7e81230e3c5e58b19026e2dea028c00f01260f141e380911f9205e400884510bee01e404481cb252a40d436f82e904aa097402280a3012e047c028838f0391025e38585e10e1a01d458e8a2d02c62f8a008c3c50022024a007c3c5001e039404b4093878a0394049800f012f07e404b40a184062b2204bc65f0665024e04882d7040a005c2a0853f012e01d408f870504320c345ab8be501262e8a04bc70d0e062b245f0821914562d4c5cf809384c60682048c3c7031a0492008c0110d2d01e600b80790dd5021e043826c811b2f6c37f87050391022e382870b17e502262b090f4801f076c33f800f0d99021e38186ff0e0a047c01889c480ff1c143a140798cfe4cb4199407785863e9a029c013222500a61608819016200a417f92b4806f096c94083f6806b097410e403385864a2a017c36b031100b61ca842f0ac6056440b86710cca19ac33985f0803300d40188019005a49e43a18b1a803300b4017801922820a5c58d40198066014c311802f005a00dc03b8369221a2104835908904be17cc13080190142054c80d4077806a00c401691411641019e36c815e80a728ac006854100cd00d60168218805f00bc019802d001a4ca45908b1b220e27b413785c90b9646b44bb4033805a2b24541870b04822b3a016c037001a00b401a8ac90a82278c1318617068e12a427784450b3e1b645ed8acf0dce210441f883920d61e1c3f090330fe23ef40328a97006620a4177805314720b444b8824702462ab2029c2630c720b647cf81e712e21cec04490588067167c30b826309de1b9c41c8065152e12a4420905320d6014c106820f1f7a) (ReplayFast.packedGroup 6 0x7fc1c7801d036e056c0b08121023a1a5405d402182f200ec03a83c1001e0084043803d00564954054915c8057010c3a380db0316011412a80770586492c02a80b70c920a64047402180760f04007808700560ce419a8fdb004205fc10580331b3a013c34683130b26032a01dc3c1001e0e1401d81eb00aa0ce201dc1870252003c1e081e901b601d432f80450076146c0788209236102c60bf815081531b4c1e086cf23f62c44351407580ea003c054819502560542054c00f01e203a405482e5016200f2054c00f01e21a8c10f86d3007901d6009803c80b7016c1004073a1d6053c28c81fb0d4a04340fb90eb029e146435280730672005c342833280e70eac02ec1f7029e146429b846b0b0a07ec039804d0d4a0634016839f0786003c0c7805d04b61b32033cb9f0dfe028a032cb97044a04da02ec2dd05420172026c3ab007900b60a783c3009a0d72000c0010351007e83f8279036500060df819100c63f24000802d003e0b5c2da83ab028e0f42016cfc90002064432c806303824dfc0cb85a1228200fc0d081ab04ca019a000c0a9032201d416481c509263f240e080010182098430e859f26fe065c2e58065005901d60c8801f038e0004060806302ee044c3e681c5015203840cb8647206a45641c98465034100060c880631f920704000867f0d1e05043528203022606ac05481a10b3e185c1328067038e01d43e681c480eb0bc436d819100ea06fe9bf819680cf06447e481c10c720b240e28067005b4d5c0df40018322084c000802c842706443678062838b0714385898a81e7113c07982ca841f3bac1428eb6841b11640cc420b81421c2c382811484134a6401e40fb894e1adc2b580fa840f02ac19b42058d7208aa0a3c6d30d9e076c19a804504ae051a001cfe300064a7a101c3a521d10806043854d179907fe1c7812e83fb2d4c37f80dc83cb1bfc38580051635070e0f2813d0dfe29ca045c14d04e5012e02581c31d71001e003808a82bf001c0af4189800e0622046c007011901fe003807e8143001c0504011800e0042044c007011101460038050810f001c04341f5800e10da0e4c007039101be003806e83e3001c11f41e7800e1052052c00701490076003801c83cb001c39c41e3800e0c820ecc00717b5075e003937883a7001c58141cd800e24b20e5c00717cd071e00389a4838b001c4c741c1800e25820dfc007135d06de0038ac6836b001c5d241ab800e26620d4c00713990686003897c832f001c4df4191800e27120b2c0071779058e0038b2082c3001c5da415d800e2f7a0adc00716f504f60038a708277001c5c14139800e2d6209bc00717f104c60038a30825f001c58c4127800e2f4a090c007179504760038bea822f001c4984115800e2b3a089c00712dd039e003854281bb001c5a840c1800e256a05cc007145102a600389b88147001c5ce4091a53e1444054407b826212dc298820900f50206003912900210176003808d02d61bf200bc14900b90016156838f000a066c00b83ab206a036401f80810da61b3400982bd232a052407f4081875640d40bc86df0d52020436784af0089020636480a2807f0eac36f8090802f00141ca870b0dfe1b9400b80a10c3200fa00bc005071e1c2c37f91130a0a020483c80cd00a62e7c5e691430d3212a405c801681030e3c889835d05e60504002819b0e161bfc372815f01022f34370809b031614640e68337029a08041bf8124810300142a9838f22260e5438586ff04ca425c09b83611456049c21280c0800b1c2c37f808101ba00142718ac8800b1c2c22893110f9a4d1c31880e71526001455781211551039e22880e70476073206ec9c712d61b7c1d58179000604f2040c70b0dfe0994182869b05e20d9404080dd022e04740898115138e1f344c5411d871e1c2c37f811d26220ea45db80d900264c9a08ec9c726ae268208bc70b0dfe04549bf89c6822b1c2c37f931107522f8430c80d903ee0e1426f9057145613a43bf41138dc20e3c38586ff0daa044c9888b97020614dc5cf4113938e26f41d58103132a024689487b101221aa2081c54f056d037638586ff179a26ac1d580d903ee0e1482b8a1505ae4434420906b21122f02040c36505e20c1438586ff04ca020406e87cd138e0ea406c81f7070a415c51582d70c4e4434420906b0239037634d870b0dfe2df44c583ab268e40d406c8b6516ea0e1435c89fd04564432040c3650e161bfc2a480dd17c20d9421780dd075640d406c808102064d1c4da4103975e0e145078627221a090c41c408186ca1914178869b01024e7c38e83851086443451240f785e20e641a640bb89561acc2d086770175034607b8271225d02be031811e80cb18dc032815a80eb172c09740638e161c3403a8063163a4d0c081406380c6040c38680750c72044a031c1030e1a01d40579299268e0ec45bf8bb9003e40d45f7806303ee03445e785790a720912057c6db02061c3403a89c9022a05e42288fc90a8a19343238a7516fe2fbc13280af179e15c45dc84a10a722d5208ac39502273f2453a41038e1a01d42fa40fb8d424332072c39901c705640da40e19f221f9c0b240c181aa09fa057c0af0f521fdc0cb40af84ca0452055d29f0249010614a825901c100f6003820480630a3c14d84a301c63f3c834400780ea1c0c00340178fbe))) (q (q (ReplayFast.packedGroup 6 0x35c0a5401d9f9204dc0058191003e04bc00e8161003606dc11c811d00de168407d85370145007e810801d82c2002c0c88fc9026e006c0db812101ca4ca4097401b874e036400bc3050039002e1d381f7000d00261d483ab007a005c005814107820e9c038812505fe1b3c36682f3003e010400d9079014e00dc04180910012062200fc0ab0105005e005814107560f0401e86cf002e0492005c3a90015004e0218012802b07940e1400b809a0f04007800b0046008400f83ab041609ec0958026801700541e0800f003e066401080fd00160eac09a92af073e0cc48948f810da6082c8fd80250a7211ac0e88249083605aa012c1e32046104a011c03b004606b401080150782003c00f819900160eac105859902560094013c0d521250096126925b02d5008e00a83c1001e007c0cc81d5001600841d58d8d1bca04ac06a80ad004a082a010c0150782003c00f819903aa002c01d83ab07ce14bc89f820b0b0a00a426c907904b20cac028900f088a42c413980210b3611e2010ce1d1ad2371c73291c1207203ba00fc00b00760eac1e0800f004e007c0c080f30096036c1638317016e16140118537256a3bd200fd079004e002c01d83c1001e0e9c00f811b259a008c02280f2803f01b40a684192162076c00f4015801600ec1e0800f004200540be80f3004f3f8c83c929e802b0eac105800b0076009c01083c1001e09ec0c2801500560c4c6c6819f1c2100ae6eb819f1d5500a613d82d31c0a0c4c2ff81a51bad009e1d38040804b0c4c6eb4015a75e3ad2005c39f00160bac17182e900760eac1e0800f04160054013807904ea00940ee81a7006200d42c4805303be00ac19b92f7005100d60b6804f016e14d40918035008d00c61d5800b05d6082c04c84a5006100d6966806a8063026414a83c1001e00d2012c3ab0dc2082c175803b0782003c00b80d5009e014c14a803101320092029c53900a1009e00582e305d6076c369802720d2007e00f8282806b064c012c1430049009e1d5800b0da600541e0800f0a72408c36791290dc2082c01d9069004e16240f1852d0c92034c07a81bb006a166c0f68595012900d6107830f1d5a39dc0ce8ed0804f14e481180f0802b0eac00582e305d60ba401d83c1001e005402981db0d9e44a4369803523f6007c2c280e70c5e026402a802707ee11748e392c922ea47c2013c0270d9602dc0dd806a80ab0f5c7e9845c803f06cc205801e806b41ec1418535006a01540a280e703ea18bc04c845c80ab039c317809903e6048c09f40538756082c00582eb05d200ec1e0800f04ea161402780d4808f0cdc023924b046e12cc7d3404f8292053402381d50042066200ac3ab0416002c17582e900760f04007827321e200540a482750116161410681d5008f3674188804e802b002c174827307564204105803b0726005404083650025005602183650e0a019c00a812080170eac0468047068e002a023c3ab073e0762022c0db016d00ee1d580868057053429a4021858e48f200bc14d01a9001e00380d88023036400080ce80174504021400780020f42001c67f07a2076c151807280030d8416b800f078200840008007033600441b7802b008e004c001839503860b9c171800b002e082c009803b026e04c40e581e7039d00ee3858a2b04c64434420906b21122f8200bcfdb0282014c00b9112802701fc58d40038002003c1e0802b070a0084003801305ca000400783c100560e0410583850042001c0cd804700760784110804500aa000c1b98599030e03aa02ac0b1037901160a480548027066c038804501d20c1c00985190a6e1612001c0912252000a022c0710336011c32f804480ab061c0de403b800e066c000802100aa00ec023803c80ab000401e85fb070a001c0cd83c100aa011602283390546062a023c67905461852008c0110861010e38286ff025d00ee049804680670e1405c401d870206da008c6ff000e000416b8361003a004413193530f5241ac844870502b900ae000803c803b1bfc1c28705017100461c0820a800f000401e8007003a0f04008801303b64012008c70500020e1437f80b90dae00842a283c102be1adc1c0820b06de04bc0d782f1027a0b9417381690016047400881dd0d9a1ec483a8333066a1a3c03382730a6a0154162812d02060a340ad4011801e17240e7815c801746b40768b111f020a0a003c01d0002001c385838502620e0400081cb001e0b5c1b0820b04220dbc0b18263039e42242e4877d0f621efc0da8011224614e409c4007800e0004007813717c20e14515838104160dbc0f28b1b0386438c0e740078702001c0008385145604dc36a8b970042082c34d836f1636098c178800b179a15cc2bb8bb716fa040c29b8066801704dc34d8627221a21041298b7d0afa08145db400780020084003870b070a0dbc1c0816304161b6c178802b024e002c83c801080171c2c09881650956002c0e5402b8e1615cc2bb8165027614dc0da86a10205007604380018dda007401580330e120002019cfc9004200ac35d83c1206a003c02f806301120e141b7807103fe3ed41ca818300ad00ae7e480af003a0f0481a800f0056004c02f9035029200fc15e80fe805741a4369401da68e0e141e09035003a3f240389069212900761b780210af24d1c94c83c1206a074c1c08063023e) (ReplayFast.packedGroup 6 0x6c09340038006006c0b18063001600340038009000a0e040988115012e072a003c0730a22001c0da400d8016414c031801b000644a436981b50b923f9c0e5400b80160d84004800d0ffe1fdc00d8003092e058c0f781f700464474093933f0276155c00785050b39003e001801b001a058c3fb81f700464474093933f027610a40318497000641e436981b5039617240dc400d80160d843f180630036000c0b280d90012072c02e90b5225206d2005c0630036002c0da800d20f244a40398008801b006c0b1800b036a12fc08a87a9070a0032005c7a90036058c0058381070a0454006c13110620e4c008400b80061f8c00d81cb02f642d409381650012003c99f813b093a476c2e482aa800f1f4482981cb1fce4e542e481e7229a04ea001c0070006006c09c40078e0a0002002c3850011000e3858001801a00040058013071d0006000800500ce002c00a800706ce0d9400180a10232007c01e401580160054050836924f2000a00ac00521de019a009c01d007d001e00b8b1a8007005c5154001802e00145cf800b0006001c0cd80010a3e016c00b8005173e002c5db8013213a14f40fe4013800a005c5cf800b0d3612fc564400980120362003c023003a12d40fb80070015000e83c85a280030004005801b2221000600d800d0002004c00a800a8003003400583a7071e036404d80010005004e17d8020801b001400d8066800b001400e800b0dfe001400684b5163500360058347000a07dc003c1e503860eb400340058016006c0098347000a0e040f2800d0385007e1c081e503864e6406c911303f600b2002c0170036002c009802315920014539801f179a00941c98027145600a429c8b528053002c00b801b00d1009e1c282e304d20f3c0a581f901ae08cc06f4025802e006c005801300460014539801f179a0bc41b28939126a1a6489980590fae28ac8838b530c4a445c08884d3108220fc0a9815502ae17b413387d1004a2edc7d88b7d0072155c8f490831f7247941ea92a30b71009600b801b0016004c0028a7305e24bd49998b968047006c04340138036008c005801324f200bc00b8ac91456443441c87f1266a45f49818bcc804705c402d400980120f4a009c01b0025007e0ac810106ca0bc42f485e706a21d84955401d8762004200bc6ff001705740118191003a04bc00b81210016073408b8025026e3f2409e8481003d00960088393002e048400e812f004606440ac85c501461bb400590790079008e1d48010803b4d0c09b801702420dbc25a81910046043c38e801d22fa054c2e2821b014614f406e402387360ecc09e401d802e048400e819103ae152409b929902b5007600b81210016158c2b2801f026d005e0118137003a005c0c8800b0aae007a011c01d002e15640c8401da28214e406e8023026e002c00e856f02b6190400b8191025e009409e8399019a06dc06280b9004e21343ed9083013a0e9c01982e323e6063c1e74027826e0e649998064804b002c00b8191004604dc097801d0ade056c32086d7013e099429c80dd0eba057200ec02502b6008c09b80170322009c09e801d025e03e40ba839f017d007600580cd036e0bc400b8191004a056c013813d013e12dc014853102a6041400e40298dc217f43028439017a02140f88dfa804f002c06681b7004604dc012815b002e064425b80270a62437421c812f01ba0e6406280b9096e14c422186050bfa0e9c999807b01a2030a013c00b019a06dc0118137004a056c00b8191004e02e40b7812f0732031400e4027a4f2005c0c88023026e04bc1cc8153001603340db83a705c64ccc08e822510921e9407b8361005100960118137002e06440058fb1016a054c08e8025027a009c0978399044a21243d280cd036e03dc1b081c9074e0b8c014c1850295009e9d0800a804b002c7d88153002e06440118137016a047435a916f10921e94012816f025d00960118137002e06441cd800b00fa03340db402380160b2400b800b0ae242a409e8191096e056c04f853902da12740f89390803f0b240ad401782ce002c2b9806103ee0ea409980b28017058400d81370d6e005c111800b027a154400f8121266a04bc052821504ca20dc412884b10920b5c81987a5004606dc0d790a700664d3c09b81610aa21adc0c88537036240540514023803604dc005813d02c21adc2a8801f02424cd4097821510921e9442587e1002e088c05284bf0092138c05181090322129c283810b019219a48bc4021813600f200fc161003e141428381a32252028a00fc01f036e147c00d813702c2154435b80170446002c09e8021025e06bc41b80e501720b5c0c883a902e5008600d813702c21544005813d073e12d48be92770322161492a8f8a803f138c0b084ab003604dc35b80170446002c09e8191005e0e6c097810b0a65007629c80dc802f005c09b801b8756004200bc1610aa2058435b800b027a005c1d491af036e12d409780c7039207dc1d4833902520a0200bc01b05e6005c103401b900e04bc005813d03220e6c0b081b701c6048429b81b70322002c09e8161100e04bc35b82f122de212c36b80a3094e041c0ae400b82c20e9c0058191003606dc7e48137003e04bc1cc801d0042047499991ad017217245f8815c804306441cc856b036e089442487a526a602e4019826905c6)) (q (ReplayFast.packedGroup 1 0x1e3858705001600340079141000d003e382870b068e14f4001400b8e161c14005400980920634004400d80360062005c01b0395001e00d8162800b) (ReplayFast.packedGroup 0 0x400183810011000e8a0870b0e0a001c00285390005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23959 : (runProg 6 (evenMask 217) (s23959,get4 s23959 0) p23959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h92 h96 h100 h110 h112 h114 h120 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23959 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z5147,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5962,Z1788,Z1788⟩,⟨(R u117 Z2742 117),Z7041,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4186,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,Z5337,Z1088,Z1088⟩,⟨Z2025,Z6262,Z2025,Z2025⟩,⟨(R u121 Z2939 121),Z7236,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4618,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2240 u123 123),Z6542,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u64 Z3269 64),Z7461,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4998 u120 120),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5751,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2447,Z6845,Z2447,Z2447⟩,⟨Z3534,Z7779,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z916 u114 114),(R Z5181 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1834 4),Z6022,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z7076,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z302,Z4311,Z302,Z302⟩,⟨Z1123,(R Z5378 u120 120),Z1123,Z1123⟩,⟨(R (R Z2079 u100 100) u120 120),Z6318,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2956 57),Z7300,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z506,(R Z4696 u120 120),Z506,Z506⟩,⟨(R Z1335 u92 92),Z5586,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2310,Z6620,Z2310,Z2310⟩,⟨Z3341,Z7522,Z3341,Z3341⟩⟩,⟨⟨Z708,(R Z5025 u120 120),Z708,Z708⟩,⟨(R u96 Z1581 96),Z5786,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6908,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z5233,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1914 117),Z6079,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),(R Z7126 u92 92),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,Z4502,Z334,Z334⟩,⟨Z1160,Z5409,Z1160,Z1160⟩,⟨Z2131,Z6374,Z2131,Z2131⟩,⟨(R u64 Z3070 64),Z7377,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4726,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u27 27),(R Z5693 u114 114),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6704,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3390,(R Z7637 u92 92),Z3390,Z3390⟩⟩,⟨⟨Z724,Z5050,Z724,Z724⟩,⟨(R u96 Z1634 96),(R (R Z5824 u114 114) u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2649,Z6932,Z2649,Z2649⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4092,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z5298 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z6160,Z1984,Z1984⟩,⟨(R u64 Z2879 64),Z7190,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4546,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),Z5534,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2207,Z6466,Z2207,Z2207⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7428,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4935,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1500,Z5717,Z1500,Z1500⟩,⟨Z2415,Z6773,Z2415,Z2415⟩,⟨Z3464,Z7685,Z3464,Z3464⟩⟩,⟨⟨Z751,Z5086,Z751,Z751⟩,⟨Z1717,(R (R Z5859 u114 114) u120 120),Z1717,Z1717⟩,⟨(R (R (R Z2718 u100 100) u114 114) u120 120),Z6976,(R (R (R Z2718 u100 100) u114 114) u120 120),(R (R (R Z2718 u100 100) u114 114) u120 120)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,Z5154,Z859,Z859⟩,⟨Z1805,Z5974,Z1805,Z1805⟩,⟨(R u117 Z2747 117),Z7047,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z225,Z4242,Z225,Z225⟩,⟨Z1100,Z5355,Z1100,Z1100⟩,⟨Z2029,Z6272,Z2029,Z2029⟩,⟨(R u121 Z2943 121),Z7251,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z440,Z4638,Z440,Z440⟩,⟨Z1293,(R (R Z5573 u114 114) u120 120),Z1293,Z1293⟩,⟨Z2245,Z6558,Z2245,Z2245⟩,⟨(R u64 (R u48 Z3276 48) 64),Z7474,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩,⟨⟨(R u78 Z689 78),Z5007,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5760,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R Z2452 u112 112),Z6886,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3542,Z7785,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u27 27),(R Z5188 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1874 53),Z6040,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2763 53),Z7085,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z311,Z4390,Z311,Z311⟩,⟨Z1127,(R Z5386 u120 120),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z6326,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2978 121),Z7305,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4709 u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1339,Z5662,Z1339,Z1339⟩,⟨(R Z2320 u46 46),Z6642,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,Z7528,Z3355,Z3355⟩⟩,⟨⟨Z712,(R Z5030 u114 114),Z712,Z712⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5795,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6914,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3882,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z5257,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1937,Z6094,Z1937,Z1937⟩,⟨(R u117 Z2844 117),Z7150,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4510,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1165,(R Z5414 u120 120),Z1165,Z1165⟩,⟨(R Z2158 u46 46),Z6392,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3092,Z7399,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z581 68),Z4732,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,(R Z5698 u120 120),Z1450,Z1450⟩,⟨(R u48 Z2403 48),Z6729,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3418,Z7649,Z3418,Z3418⟩⟩,⟨⟨Z736,Z5054,Z736,Z736⟩,⟨(R u96 (R Z1653 u92 92) 96),(R Z5832 u120 120),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2666,Z6937,Z2666,Z2666⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4114,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z5303 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2002,Z6186,Z2002,Z2002⟩,⟨(R u57 Z2918 57),Z7194,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4554,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1219 96),Z5541,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2214,Z6471,Z2214,Z2214⟩,⟨(R u110 Z3204 110),(R Z7435 u92 92),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4946 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,(R Z5728 u120 120),Z1518,Z1518⟩,⟨Z2419,Z6783,Z2419,Z2419⟩,⟨Z3471,(R Z7695 u92 92),Z3471,Z3471⟩⟩,⟨⟨Z755,(R Z5109 u114 114),Z755,Z755⟩,⟨Z1726,(R Z5863 u120 120),Z1726,Z1726⟩,⟨(R u53 Z2725 53),Z6995,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5164,Z882,Z882⟩,⟨(R Z1815 u100 100),Z5990,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2751 117),Z7058,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4278,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1107,Z5362,Z1107,Z1107⟩,⟨(R u48 Z2035 48),Z6294,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2948 57),Z7272,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4674 u114 114),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1300,Z5578,Z1300,Z1300⟩,⟨Z2271,Z6580,Z2271,Z2271⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5011,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1546 78),(R (R Z5775 u114 114) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6898,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3550,Z7806,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨(R u91 Z945 91),Z5192,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u53 Z1887 53),Z6050,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2806,(R Z7107 u92 92),Z2806,Z2806⟩⟩,⟨⟨Z321,Z4418,Z321,Z321⟩,⟨Z1135,Z5394,Z1135,Z1135⟩,⟨(R u121 Z2115 121),Z6340,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3001 57),Z7340,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4715 u120 120),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1384 91),Z5671,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2347,Z6654,Z2347,Z2347⟩,⟨Z3373,Z7558,Z3373,Z3373⟩⟩,⟨⟨Z716,Z5035,Z716,Z716⟩,⟨(R u96 Z1589 96),Z5810,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2582,Z6922,Z2582,Z2582⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z5273 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),Z6122,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2848 117),Z7176,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4520,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1179,Z5521,Z1179,Z1179⟩,⟨(R u110 Z2173 110),Z6418,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R (R Z3102 u92 92) u123 123),Z7405,(R (R Z3102 u92 92) u123 123),(R (R Z3102 u92 92) u123 123)⟩⟩,⟨⟨(R Z595 u92 92),Z4911,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1472,(R Z5703 u120 120),Z1472,Z1472⟩,⟨(R u48 Z2407 48),Z6740,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,Z7660,Z3425,Z3425⟩⟩,⟨⟨Z742,Z5063,Z742,Z742⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5836,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2677,Z6941,Z2677,Z2677⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4142,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R Z5308 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2010,Z6222,Z2010,Z2010⟩,⟨(R u57 Z2926 57),Z7200,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4587,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5548,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2219,Z6486,Z2219,Z2219⟩,⟨(R u64 Z3221 64),(R Z7442 u92 92),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z641,Z4951,Z641,Z641⟩,⟨(R u96 Z1530 96),(R Z5740 u114 114),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2439,Z6803,Z2439,Z2439⟩,⟨Z3493,Z7735,Z3493,Z3493⟩⟩,⟨⟨(R u48 Z765 48),Z5128,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1736,Z5867,Z1736,Z1736⟩,⟨(R u53 Z2732 53),Z7006,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z5171,Z911,Z911⟩,⟨(R u4 Z1825 4),Z6006,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z7070,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4302,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1117,Z5373,Z1117,Z1117⟩,⟨(R u48 Z2047 48),(R Z6306 u92 92),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2952 57),Z7295,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4686 u114 114),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1310,(R Z5582 u120 120),Z1310,Z1310⟩,⟨(R (R Z2290 u100 100) u112 112),Z6602,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3327,Z7509,Z3327,Z3327⟩⟩,⟨⟨(R u78 Z699 78),Z5019,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1569,Z5782,Z1569,Z1569⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6904,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3581,Z7840,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z961 91),Z5207,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1905 117),Z6070,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2810 53),Z7115,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z329,(R Z4490 u114 114),Z329,Z329⟩,⟨Z1152,(R Z5405 u114 114),Z1152,Z1152⟩,⟨(R u121 Z2123 121),(R Z6358 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7359,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4719 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z5679,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6677,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3382,(R Z7582 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z720,(R Z5045 u114 114),Z720,Z720⟩,⟨Z1595,Z5814,Z1595,Z1595⟩,⟨Z2623,Z6926,Z2623,Z2623⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4080,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),Z5282,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u110 Z1965 110),Z6138,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u64 Z2874 64),Z7181,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4534,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1186,Z5527,Z1186,Z1186⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7417,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z615,Z4918,Z615,Z615⟩,⟨Z1496,Z5707,Z1496,Z1496⟩,⟨(R u48 Z2411 48),Z6757,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3441,Z7667,Z3441,Z3441⟩⟩,⟨⟨Z747,Z5076,Z747,Z747⟩,⟨(R u65 Z1698 65),(R Z5855 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),Z6953,(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4158,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z5328,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2018,Z6242,Z2018,Z2018⟩,⟨(R u121 Z2931 121),Z7212,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4606 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5555 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,(R Z6514 u92 92),Z2228,Z2228⟩,⟨(R (R Z3260 u123 123) u128 128),Z7454,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4975 u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1534 78),(R Z5747 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2443,Z6826,Z2443,Z2443⟩,⟨Z3505,Z7757,Z3505,Z3505⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5137,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5871 u120 120),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u117 Z2738 117),Z7020,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z5148,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5966,Z1789,Z1789⟩,⟨(R u117 Z2743 117),(R Z7042 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4188,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1090,Z5339,Z1090,Z1090⟩,⟨Z2026,Z6264,Z2026,Z2026⟩,⟨(R u121 Z2940 121),(R Z7238 u92 92),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4620,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5564,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2241 u123 123),Z6546,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u64 (R u48 Z3270 48) 64),Z7466,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4999,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u96 Z1539 96),Z5752,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2449 u112 112),Z6872,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3538,Z7780,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5182 u114 114),Z917,Z917⟩,⟨(R u4 Z1836 4),Z6030,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),Z7079,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z303,Z4374,Z303,Z303⟩,⟨Z1124,Z5379,Z1124,Z1124⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6320,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2973 121),Z7301,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z514 u27 27),Z4702,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1336 u92 92),(R Z5657 u114 114),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2316 u46 46),Z6622,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩,⟨⟨Z709,Z5026,Z709,Z709⟩,⟨(R u96 Z1582 96),Z5787,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6909,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3878,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z5234,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1917 117),Z6082,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z7131,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4503,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1161,Z5410,Z1161,Z1161⟩,⟨Z2136,Z6378,Z2136,Z2136⟩,⟨(R u64 Z3071 64),Z7385,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4728,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5694 u114 114) u120 120),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R u110 Z2395 110) u112 112),Z6716,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,⟨Z3412,(R Z7641 u92 92),Z3412,Z3412⟩⟩,⟨⟨Z725,(R Z5051 u120 120),Z725,Z725⟩,⟨(R u96 Z1635 96),(R Z5825 u114 114),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2660 u123 123),Z6934,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4106 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),(R (R Z5299 u114 114) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,Z6162,Z1995,Z1995⟩,⟨Z2882,(R Z7191 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z373 68),Z4548,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1210 96),Z5537,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2210,Z6468,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7431,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4936,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1505,(R Z5719 u114 114),Z1505,Z1505⟩,⟨Z2416,Z6777,Z2416,Z2416⟩,⟨Z3465,(R Z7691 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z752,Z5087,Z752,Z752⟩,⟨Z1720,(R Z5860 u114 114),Z1720,Z1720⟩,⟨(R u53 Z2722 53),Z6980,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5156,Z864,Z864⟩,⟨Z1808,Z5978,Z1808,Z1808⟩,⟨(R u117 Z2748 117),Z7050,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z228,Z4246,Z228,Z228⟩,⟨Z1101,(R Z5359 u120 120),Z1101,Z1101⟩,⟨Z2030,Z6282,Z2030,Z2030⟩,⟨(R u121 Z2944 121),Z7254,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z456,Z4642,Z456,Z456⟩,⟨Z1294,(R Z5574 u114 114),Z1294,Z1294⟩,⟨(R u48 Z2248 48),Z6560,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7476,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5008 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1543 78),(R Z5764 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u48 Z2459 48),Z6889,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3543,Z7788,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R Z5189 u120 120),Z940,Z940⟩,⟨(R u53 Z1879 53),Z6042,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z7087,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z315,(R Z4406 u120 120),Z315,Z315⟩,⟨Z1128,Z5387,Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6328,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2979 121),Z7310,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4711 u120 120),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1340 u92 92),(R Z5668 u120 120),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2321,Z6644,Z2321,Z2321⟩,⟨Z3357,Z7533,Z3357,Z3357⟩⟩,⟨⟨Z713,(R Z5032 u120 120),Z713,Z713⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5804 u114 114),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2572,Z6915,Z2572,Z2572⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z5265,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1943,Z6112,Z1943,Z1943⟩,⟨(R u117 Z2845 117),Z7161,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4511,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1169,Z5415,Z1169,Z1169⟩,⟨(R Z2159 u46 46),Z6394,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7400 u92 92),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4905,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,Z5699,Z1469,Z1469⟩,⟨(R u48 Z2404 48),Z6733,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3420,Z7650,Z3420,Z3420⟩⟩,⟨⟨Z738,Z5055,Z738,Z738⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z5833 u120 120),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2667,Z6938,Z2667,Z2667⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4118,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),Z5304,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2003,(R Z6190 u92 92),Z2003,Z2003⟩,⟨(R u57 Z2920 57),Z7195,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z384,(R Z4566 u114 114),Z384,Z384⟩,⟨(R u96 Z1222 96),Z5543,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2215,Z6474,Z2215,Z2215⟩,⟨(R Z3206 u128 128),(R Z7438 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4948 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1527 96),Z5729,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2420,Z6787,Z2420,Z2420⟩,⟨Z3472,(R Z7700 u92 92),Z3472,Z3472⟩⟩,⟨⟨Z756,(R Z5111 u120 120),Z756,Z756⟩,⟨Z1729,(R Z5864 u120 120),Z1729,Z1729⟩,⟨(R u53 Z2728 53),Z6998,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R Z5166 u114 114),Z885,Z885⟩,⟨(R Z1816 u100 100),Z5994,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u117 Z2752 117),Z7061,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z251,Z4282,Z251,Z251⟩,⟨Z1113,(R Z5369 u120 120),Z1113,Z1113⟩,⟨(R u48 Z2038 48),Z6298,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2949 57),Z7280,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4678 u114 114) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1302,Z5579,Z1302,Z1302⟩,⟨Z2278,Z6590,Z2278,Z2278⟩,⟨Z3321,(R Z7501 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5015 u114 114),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1553,(R Z5776 u114 114),Z1553,Z1553⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6899,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3563,Z7815,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z948 91),Z5198,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1888 53),Z6054,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),Z7110,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z322,Z4470,Z322,Z322⟩,⟨Z1137,Z5396,Z1137,Z1137⟩,⟨(R u121 Z2117 121),Z6342,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3002 57),Z7341,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4716 u120 120),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z5676 u120 120),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨(R u110 Z2379 110),Z6656,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3375,Z7564,Z3375,Z3375⟩⟩,⟨⟨Z717,(R Z5042 u114 114),Z717,Z717⟩,⟨(R u91 Z1590 91),(R Z5811 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,Z6923,Z2585,Z2585⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3959 u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),Z5274,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u110 Z1952 110),(R Z6126 u92 92),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2865,Z7178,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z352 4),Z4522,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1180,Z5523,Z1180,Z1180⟩,⟨(R u110 Z2175 110),Z6426,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R (R Z3103 u92 92) u123 123) u128 128),Z7406,(R (R (R Z3103 u92 92) u123 123) u128 128),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z599,Z4913,Z599,Z599⟩,⟨Z1473,(R Z5704 u120 120),Z1473,Z1473⟩,⟨(R u48 Z2408 48),Z6742,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7661,Z3427,Z3427⟩⟩,⟨⟨Z744,(R Z5067 u114 114),Z744,Z744⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),Z5837,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2678,Z6943,Z2678,Z2678⟩,Z3677⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z4144,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R u117 Z1064 117),(R Z5309 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2012,Z6226,Z2012,Z2012⟩,⟨(R u57 Z2927 57),(R Z7204 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4590,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5550,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2220,(R Z6494 u92 92),Z2220,Z2220⟩,⟨Z3237,Z7447,Z3237,Z3237⟩⟩,⟨⟨Z644,Z4967,Z644,Z644⟩,⟨Z1531,(R Z5742 u114 114),Z1531,Z1531⟩,⟨Z2440,Z6821,Z2440,Z2440⟩,⟨Z3495,Z7746,Z3495,Z3495⟩⟩,⟨⟨(R u48 Z767 48),Z5130,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R Z1760 u100 100),Z5868,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u53 Z2735 53),Z7007,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u114 114),(R Z5178 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1827 4),Z6010,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z7071 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,Z4306,Z277,Z277⟩,⟨Z1118,Z5374,Z1118,Z1118⟩,⟨Z2060,(R Z6308 u92 92),Z2060,Z2060⟩,⟨(R u57 Z2953 57),Z7297,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z490,(R Z4690 u114 114),Z490,Z490⟩,⟨Z1313,(R Z5583 u120 120),Z1313,Z1313⟩,⟨(R (R Z2293 u100 100) u112 112),Z6606,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3331,Z7510,Z3331,Z3331⟩⟩,⟨⟨Z705,Z5020,Z705,Z705⟩,⟨Z1573,(R Z5783 u120 120),Z1573,Z1573⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6905,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,Z5223,Z966,Z966⟩,⟨(R u117 Z1909 117),Z6074,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z7116,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,(R Z4498 u120 120),Z330,Z330⟩,⟨Z1153,(R Z5406 u114 114),Z1153,Z1153⟩,⟨(R u121 Z2125 121),Z6362,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,Z7365,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z554 4),(R Z4720 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5683 u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6680,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3384,(R Z7586 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z721,(R Z5046 u114 114),Z721,Z721⟩,⟨(R u91 Z1596 91),Z5815,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2634,Z6927,Z2634,Z2634⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4082,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),Z5284,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u110 Z1968 110),Z6142,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u64 Z2876 64),Z7182,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4538 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1195,(R Z5528 u120 120),Z1195,Z1195⟩,⟨Z2194,(R Z6450 u92 92),Z2194,Z2194⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7423 u92 92),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z618,Z4919,Z618,Z618⟩,⟨Z1497,(R Z5713 u120 120),Z1497,Z1497⟩,⟨Z2412,Z6758,Z2412,Z2412⟩,⟨Z3446,Z7670,Z3446,Z3446⟩⟩,⟨⟨Z748,Z5078,Z748,Z748⟩,⟨(R u65 Z1703 65),(R Z5856 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u120 120),Z6956,(R (R (R Z2715 u100 100) u114 114) u120 120),(R (R (R Z2715 u100 100) u114 114) u120 120)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4174 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1070,Z5330,Z1070,Z1070⟩,⟨Z2021,Z6248,Z2021,Z2021⟩,⟨(R u121 Z2932 121),Z7220,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4608 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5558,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2236 u123 123),(R Z6524 u92 92),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3263 u123 123),Z7455,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4976,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1535,(R Z5748 u120 120),Z1535,Z1535⟩,⟨Z2444,Z6827,Z2444,Z2444⟩,⟨Z3527,Z7761,Z3527,Z3527⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5142 u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z7024,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3776,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R Z5151 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1802,Z5970,Z1802,Z1802⟩,⟨(R u117 Z2744 117),Z7043,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4206,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,Z5353,Z1093,Z1093⟩,⟨Z2027,Z6266,Z2027,Z2027⟩,⟨(R u121 Z2941 121),(R Z7242 u92 92),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4626 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5565,Z1288,Z1288⟩,⟨Z2242,Z6548,Z2242,Z2242⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7468,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z5001,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5757 u120 120),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2450 u112 112),Z6881,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3539,Z7782,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z5183 u120 120),Z924,Z924⟩,⟨(R u4 Z1837 4),Z6034,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),Z7080,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z304,Z4382,Z304,Z304⟩,⟨Z1125,Z5380,Z1125,Z1125⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6322,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z2975 121),Z7302,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z515,Z4706,Z515,Z515⟩,⟨(R Z1337 u92 92),(R Z5659 u120 120),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2318 u46 46),Z6624,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩,⟨⟨Z710,Z5027,Z710,Z710⟩,⟨(R u96 Z1583 96),Z5788,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6910,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3880,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z5254 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z6090,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z7132,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4506,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1162,(R Z5412 u120 120),Z1162,Z1162⟩,⟨Z2151,Z6382,Z2151,Z2151⟩,⟨Z3072,Z7386,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),Z4730,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z5695 u114 114),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,⟨Z3413,Z7646,Z3413,Z3413⟩⟩,⟨⟨Z729,(R Z5052 u120 120),Z729,Z729⟩,⟨(R u96 Z1640 96),(R Z5827 u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2661 u123 123),(R Z6935 u92 92),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4108 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),(R Z5300 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,Z6170,Z1998,Z1998⟩,⟨(R u57 Z2916 57),Z7192,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4550,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1213 96),(R Z5538 u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2211,Z6469,Z2211,Z2211⟩,⟨Z3158,Z7432,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z628 78),Z4938,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1507,(R Z5721 u120 120),Z1507,Z1507⟩,⟨Z2417,Z6781,Z2417,Z2417⟩,⟨Z3469,(R Z7692 u92 92),Z3469,Z3469⟩⟩,⟨⟨Z753,Z5103,Z753,Z753⟩,⟨Z1723,(R Z5861 u114 114),Z1723,Z1723⟩,⟨(R u53 Z2723 53),(R Z6982 u92 92),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z871,(R Z5159 u114 114),Z871,Z871⟩,⟨(R Z1813 u100 100),Z5982,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u117 Z2749 117),Z7051,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z244,Z4266,Z244,Z244⟩,⟨Z1103,Z5360,Z1103,Z1103⟩,⟨(R u48 Z2032 48),Z6284,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7262,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z461 u14 14),Z4646,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1296,(R Z5576 u114 114),Z1296,Z1296⟩,⟨(R u48 Z2249 48),Z6562,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u64 (R u48 Z3281 48) 64),Z7477,(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5009,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1544,Z5765,Z1544,Z1544⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6891,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3547,Z7789,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u27 27),Z5190,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1883 53),Z6044,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2788 117),Z7089,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z316,Z4410,Z316,Z316⟩,⟨Z1129,Z5389,Z1129,Z1129⟩,⟨(R u57 Z2099 57),Z6330,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2982 121),Z7314,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4713 u120 120),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1378 91),Z5669,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2323 110),Z6646,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3359,Z7540,Z3359,Z3359⟩⟩,⟨⟨Z714,Z5033,Z714,Z714⟩,⟨(R u96 Z1587 96),(R Z5806 u114 114),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2576,Z6917,Z2576,Z2576⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z5267,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),Z6114,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),Z7170,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4512,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,Z5416,Z1176,Z1176⟩,⟨(R Z2161 u46 46),Z6402,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R (R Z3100 u92 92) u123 123) u128 128),Z7401,(R (R (R Z3100 u92 92) u123 123) u128 128),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4907,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5701,Z1470,Z1470⟩,⟨(R u48 Z2405 48),Z6734,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3422,Z7653,Z3422,Z3422⟩⟩,⟨⟨Z739,Z5056,Z739,Z739⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5834 u120 120),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2668,Z6939,Z2668,Z2668⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4120,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),Z5306,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,Z6202,Z2007,Z2007⟩,⟨(R u57 Z2921 57),Z7196,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,(R Z4574 u120 120),Z387,Z387⟩,⟨(R Z1231 u120 120),Z5546,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2216,Z6482,Z2216,Z2216⟩,⟨Z3211,(R Z7439 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z634 78),Z4949,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1528 96),Z5730,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2421,Z6791,Z2421,Z2421⟩,⟨Z3477,(R Z7703 u92 92),Z3477,Z3477⟩⟩,⟨⟨Z757,Z5114,Z757,Z757⟩,⟨Z1734,(R Z5865 u120 120),Z1734,Z1734⟩,⟨(R u53 Z2729 53),Z7003,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,(R Z5168 u120 120),Z888,Z888⟩,⟨Z1817,Z5998,Z1817,Z1817⟩,⟨Z2753,Z7062,Z2753,Z2753⟩⟩,⟨⟨(R Z254 u14 14),Z4294,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1114,Z5370,Z1114,Z1114⟩,⟨(R u48 Z2039 48),Z6302,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2950 57),Z7281,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4680 u114 114) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1305,Z5580,Z1305,Z1305⟩,⟨Z2284,Z6592,Z2284,Z2284⟩,⟨Z3323,Z7502,Z3323,Z3323⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z5017 u120 120),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1567,(R Z5778 u114 114),Z1567,Z1567⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6901,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3566,Z7830,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z954 91),(R Z5204 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1891 53),(R Z6058 u92 92),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),Z7111,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z327,Z4478,Z327,Z327⟩,⟨Z1146,(R Z5403 u114 114),Z1146,Z1146⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3010 57),(R Z7343 u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z541,(R Z4717 u120 120),Z541,Z541⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5677,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨(R u110 Z2380 110),Z6664,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3376,(R Z7567 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z718,(R (R Z5043 u114 114) u120 120),Z718,Z718⟩,⟨(R u91 Z1591 91),(R Z5812 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2613,Z6924,Z2613,Z2613⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3963,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z5276,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u110 Z1961 110),(R Z6128 u92 92),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2866,Z7179,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z353 4),Z4524,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1181,Z5524,Z1181,Z1181⟩,⟨(R u110 Z2181 110),Z6438,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7408,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z611,(R Z4915 u114 114),Z611,Z611⟩,⟨Z1485,Z5705,Z1485,Z1485⟩,⟨(R u48 Z2409 48),Z6746,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3428,Z7664,Z3428,Z3428⟩⟩,⟨⟨Z745,(R Z5069 u120 120),Z745,Z745⟩,⟨(R u1 Z1663 1),(R (R Z5853 u114 114) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2679,Z6944,Z2679,Z2679⟩,Z3680⟩⟩,⟨⟨⟨Z175,Z4150,Z175,Z175⟩,⟨(R u117 Z1065 117),Z5310,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2013,Z6236,Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z7205,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4598 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5551,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,(R Z6502 u92 92),Z2222,Z2222⟩,⟨(R (R Z3258 u123 123) u128 128),Z7448,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z645,Z4971,Z645,Z645⟩,⟨(R u78 Z1532 78),(R Z5743 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2441,Z6822,Z2441,Z2441⟩,⟨Z3498,Z7754,Z3498,Z3498⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5134 u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5869 u120 120),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u53 Z2736 53),Z7010,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u114 114),(R (R Z5179 u114 114) u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1828 4),Z6018,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),Z7072,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z4309,Z281,Z281⟩,⟨Z1119,(R Z5376 u114 114),Z1119,Z1119⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6310,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2954 57),Z7298,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z493,(R Z4692 u114 114),Z493,Z493⟩,⟨Z1319,Z5584,Z1319,Z1319⟩,⟨(R (R Z2294 u100 100) u112 112),Z6610,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3337,(R Z7516 u92 92),Z3337,Z3337⟩⟩,⟨⟨Z706,Z5021,Z706,Z706⟩,⟨(R (R Z1578 u27 27) u32 32),(R Z5784 u120 120),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u48 (R Z2476 u46 46) 48),(R Z6906 u92 92),(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R Z5231 u120 120),Z970,Z970⟩,⟨(R u117 Z1911 117),Z6077,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),(R Z7122 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z332,(R Z4500 u120 120),Z332,Z332⟩,⟨Z1155,(R Z5407 u114 114),Z1155,Z1155⟩,⟨(R u121 Z2126 121),Z6366,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3061,Z7367,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z557 4),Z4722,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5684,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u110 (R u78 Z2392 78) 110),Z6682,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,⟨Z3385,Z7616,Z3385,Z3385⟩⟩,⟨⟨Z722,(R Z5047 u120 120),Z722,Z722⟩,⟨(R u91 Z1598 91),Z5816,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2635,Z6929,Z2635,Z2635⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4088,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z5288 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6146,Z1973,Z1973⟩,⟨(R u64 Z2877 64),Z7185,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4540 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1203 u32 32),Z5529,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2198,Z6454,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7426,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z619,Z4920,Z619,Z619⟩,⟨Z1498,Z5714,Z1498,Z1498⟩,⟨Z2413,Z6762,Z2413,Z2413⟩,⟨Z3462,Z7671,Z3462,Z3462⟩⟩,⟨⟨Z749,Z5080,Z749,Z749⟩,⟨Z1706,(R (R Z5857 u114 114) u120 120),Z1706,Z1706⟩,⟨(R (R Z2716 u100 100) u114 114),Z6974,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4178,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1076,(R Z5334 u114 114),Z1076,Z1076⟩,⟨Z2023,Z6258,Z2023,Z2023⟩,⟨(R u121 Z2933 121),Z7232,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4614,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5561,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2238 u123 123),(R Z6526 u92 92),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 Z3266 64),Z7456,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4977,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1536 78),(R Z5749 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2445,(R Z6833 u92 92),Z2445,Z2445⟩,⟨Z3530,Z7774,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z5144 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5954,Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z7034,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R Z5153 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z5972,Z1803,Z1803⟩,⟨(R u117 Z2745 117),Z7046,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4238 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1098,Z5354,Z1098,Z1098⟩,⟨Z2028,Z6268,Z2028,Z2028⟩,⟨(R u121 Z2942 121),(R Z7245 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z436,(R Z4634 u120 120),Z436,Z436⟩,⟨Z1291,(R Z5572 u114 114),Z1291,Z1291⟩,⟨(R u48 Z2243 48),Z6550,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u64 Z3275 64),Z7472,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z5004,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u96 Z1541 96),Z5758,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2451 u112 112),Z6884,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3540,Z7784,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z930,(R Z5187 u120 120),Z930,Z930⟩,⟨(R u4 Z1838 4),Z6038,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R Z7084 u92 92),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z310,Z4386,Z310,Z310⟩,⟨Z1126,Z5381,Z1126,Z1126⟩,⟨(R u57 Z2086 57),Z6324,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2976 121),Z7304,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4708,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1338 u92 92),Z5660,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2319 u46 46),Z6630,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,Z7526,Z3353,Z3353⟩⟩,⟨⟨Z711,Z5028,Z711,Z711⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5792 u120 120),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6911,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3881,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z5255,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z7134,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4509,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,(R Z5413 u120 120),Z1163,Z1163⟩,⟨(R Z2157 u46 46),Z6390,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3076,Z7395,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z577 68),Z4731,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z5697 u114 114),Z1447,Z1447⟩,⟨(R u48 Z2402 48),Z6725,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,Z7647,Z3417,Z3417⟩⟩,⟨⟨Z730,(R Z5053 u120 120),Z730,Z730⟩,⟨(R u96 Z1646 96),(R Z5828 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2665 u123 123),Z6936,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4110,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),(R Z5302 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2001,Z6174,Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z7193,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4552,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),Z5540,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2212,Z6470,Z2212,Z2212⟩,⟨(R Z3183 u46 46),(R Z7434 u92 92),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z629 78),Z4940,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1509,Z5724,Z1509,Z1509⟩,⟨Z2418,(R Z6782 u92 92),Z2418,Z2418⟩,⟨Z3470,(R Z7694 u92 92),Z3470,Z3470⟩⟩,⟨⟨Z754,Z5105,Z754,Z754⟩,⟨Z1724,(R Z5862 u114 114),Z1724,Z1724⟩,⟨(R u53 Z2724 53),(R Z6989 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3786,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,(R Z5161 u120 120),Z877,Z877⟩,⟨(R Z1814 u100 100),(R Z5986 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2750 117),Z7056,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4274,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1105,Z5361,Z1105,Z1105⟩,⟨Z2033,Z6286,Z2033,Z2033⟩,⟨Z2946,Z7266,Z2946,Z2946⟩⟩,⟨⟨(R Z462 u14 14),Z4648,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1299,(R Z5577 u120 120),Z1299,Z1299⟩,⟨(R u48 Z2254 48),Z6570,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3317,Z7480,Z3317,Z3317⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z5010,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1545 78),Z5766,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2461 48),Z6895,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3548,Z7801,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u27 27),Z5191,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1885 53),Z6046,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2789 117),Z7092,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z317,Z4414,Z317,Z317⟩,⟨Z1134,(R Z5393 u120 120),Z1134,Z1134⟩,⟨(R u121 Z2112 121),Z6338,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3000 57),Z7337,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z532,(R Z4714 u120 120),Z532,Z532⟩,⟨(R u91 Z1379 91),Z5670,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2325 110),Z6648,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3372,Z7554,Z3372,Z3372⟩⟩,⟨⟨Z715,Z5034,Z715,Z715⟩,⟨(R u96 Z1588 96),(R Z5807 u120 120),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2581,Z6920,Z2581,Z2581⟩,Z3611⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z5268,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1948 u46 46),Z6118,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2847 117),Z7173,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4518,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1177,Z5417,Z1177,Z1177⟩,⟨(R Z2162 u46 46),Z6410,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R (R Z3101 u92 92) u123 123) u128 128),Z7402,(R (R (R Z3101 u92 92) u123 123) u128 128),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4909,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,(R Z5702 u120 120),Z1471,Z1471⟩,⟨(R u48 Z2406 48),Z6736,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3424,Z7658,Z3424,Z3424⟩⟩,⟨⟨Z740,Z5061,Z740,Z740⟩,⟨(R (R u96 Z1656 96) u128 128),Z5835,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2671,Z6940,Z2671,Z2671⟩,Z3672⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4127,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),(R Z5307 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2008,Z6212,Z2008,Z2008⟩,⟨(R u57 Z2922 57),Z7199,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4586,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z5547 u120 120),Z1235,Z1235⟩,⟨Z2217,Z6484,Z2217,Z2217⟩,⟨(R u64 Z3216 64),(R Z7441 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4950,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5731,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2438,Z6800,Z2438,Z2438⟩,⟨Z3489,(R Z7718 u92 92),Z3489,Z3489⟩⟩,⟨⟨Z758,Z5127,Z758,Z758⟩,⟨Z1735,Z5866,Z1735,Z1735⟩,⟨(R u53 Z2731 53),Z7004,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z5169,Z901,Z901⟩,⟨(R u4 Z1822 4),Z6002,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z7068,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4298 u120 120),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1115,Z5372,Z1115,Z1115⟩,⟨(R u48 Z2044 48),Z6304,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2951 57),Z7290,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4682 u114 114),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1308,(R Z5581 u120 120),Z1308,Z1308⟩,⟨(R (R Z2289 u100 100) u112 112),Z6594,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3325,Z7506,Z3325,Z3325⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5018,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1568,(R Z5779 u120 120),Z1568,Z1568⟩,⟨(R u48 Z2472 48),Z6902,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3568,Z7834,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z958 91),Z5205,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),Z6066,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),Z7112,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z328,Z4482,Z328,Z328⟩,⟨Z1151,(R (R Z5404 u114 114) u120 120),Z1151,Z1151⟩,⟨(R u121 Z2121 121),Z6354,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z7347 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4718 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z5678,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨(R u110 (R u78 Z2381 78) 110),Z6666,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3378,Z7576,Z3378,Z3378⟩⟩,⟨⟨Z719,(R Z5044 u114 114),Z719,Z719⟩,⟨(R u91 Z1592 91),(R Z5813 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2622,Z6925,Z2622,Z2622⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4077,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),Z5277,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u110 Z1964 110),Z6130,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u64 Z2868 64),Z7180,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4530 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R Z5526 u114 114),Z1182,Z1182⟩,⟨Z2186,Z6440,Z2186,Z2186⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7411,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z613,(R Z4917 u120 120),Z613,Z613⟩,⟨Z1495,Z5706,Z1495,Z1495⟩,⟨(R u48 Z2410 48),Z6752,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3430,Z7665,Z3430,Z3430⟩⟩,⟨⟨Z746,Z5072,Z746,Z746⟩,⟨(R u65 Z1689 65),(R Z5854 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2701,Z6949,Z2701,Z2701⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4154,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z5312,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,Z6238,Z2016,Z2016⟩,⟨(R u57 Z2929 57),Z7209,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5554,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z6510 u92 92),Z2224,Z2224⟩,⟨(R (R Z3259 u123 123) u128 128),Z7450,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z651,Z4974,Z651,Z651⟩,⟨Z1533,Z5746,Z1533,Z1533⟩,⟨Z2442,Z6823,Z2442,Z2442⟩,⟨Z3501,Z7756,Z3501,Z3501⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z5135,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5870 u120 120),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u117 Z2737 117),Z7014,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u114 114),(R Z5180 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1831 4),Z6020,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),Z7073,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z301,Z4310,Z301,Z301⟩,⟨Z1120,Z5377,Z1120,Z1120⟩,⟨(R (R Z2078 u100 100) u112 112),Z6316,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2955 57),Z7299,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z500,(R Z4694 u120 120),Z500,Z500⟩,⟨Z1320,Z5585,Z1320,Z1320⟩,⟨Z2295,Z6618,Z2295,Z2295⟩,⟨Z3339,(R Z7519 u92 92),Z3339,Z3339⟩⟩,⟨⟨Z707,(R Z5023 u114 114),Z707,Z707⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5785 u120 120),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6907,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z5232,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z6078,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R Z7125 u92 92),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z333,Z4501,Z333,Z333⟩,⟨Z1158,(R Z5408 u120 120),Z1158,Z1158⟩,⟨(R u121 Z2128 121),Z6370,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3069 64),Z7371,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4724,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5686,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u110 (R u78 Z2393 78) 110),Z6702,(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3386,Z7630,Z3386,Z3386⟩⟩,⟨⟨Z723,Z5049,Z723,Z723⟩,⟨Z1599,(R Z5823 u114 114),Z1599,Z1599⟩,⟨Z2639,Z6930,Z2639,Z2639⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4090,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1023,Z5289,Z1023,Z1023⟩,⟨Z1977,Z6158,Z1977,Z1977⟩,⟨Z2878,Z7186,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z371 68),Z4542,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1205,Z5531,Z1205,Z1205⟩,⟨Z2204,Z6462,Z2204,Z2204⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7427,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4933 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1499,Z5716,Z1499,Z1499⟩,⟨Z2414,Z6767,Z2414,Z2414⟩,⟨Z3463,Z7675,Z3463,Z3463⟩⟩,⟨⟨Z750,(R Z5084 u120 120),Z750,Z750⟩,⟨Z1712,(R (R Z5858 u114 114) u120 120),Z1712,Z1712⟩,⟨(R (R Z2717 u100 100) u120 120),Z6975,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4182,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R Z5336 u120 120),Z1087,Z1087⟩,⟨Z2024,Z6260,Z2024,Z2024⟩,⟨(R u121 Z2934 121),Z7235,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4616,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5562 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2239 u123 123),Z6538,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7458,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4978,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u96 Z1537 96),Z5750,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2446,Z6842,Z2446,Z2446⟩,⟨Z3531,Z7776,Z3531,Z3531⟩⟩,⟨⟨Z833,Z5145,Z833,Z833⟩,⟨Z1787,Z5958,Z1787,Z1787⟩,⟨(R u117 Z2741 117),Z7038,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23959 ok23959)
