import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s30826 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408231) (lf 8191093041535610290198) (lf 286725)) (node (lf 3825606697) (lf 1144039658134208517) (lf 3825606697) (lf 3825606697)) (node (lf 5167996995) (lf 9371972909123995729972) (lf 5167996995) (lf 5167996995)) (node (lf 15906676941) (lf 1022418281489170468) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 126450682527749) (lf 8191345248612301635616) (lf 1006739467)) (node (lf 97318524477583) (lf 1080962874132037660) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728659) (lf 8855401027962940342330) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 1044959922079203408) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 819754097288069172) (lf 8560280143281303289912) (lf 29139004465171)) (node (lf 1499191) (lf 138546787581980) (lf 1499191) (lf 1499191)) (node (lf 1810637) (lf 139646433427534) (lf 1810637) (lf 1810637)) (node (lf 211114689265776) (lf 8117459182130410602508) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 51129237020685) (lf 112159246368844) (lf 51129237020685) (lf 51129237020685)) (node (lf 12550856879) (lf 7896044228741662457902) (lf 12550856879) (lf 12550856879)) (node (lf 9076870068535266394310) (lf 124803965714444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326257) (lf 8117459183229922230286) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1204363) (lf 3285391) (lf 828744800714293270) (lf 1204363)) (node (lf 3959791659) (lf 131950456012912) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140365) (lf 837769594302578742) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 1044926379995193382) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552868493) (lf 810742499852582956) (lf 7305739406784581795878) (lf 112711552868493)) (node (lf 11879686313) (lf 963872580610506780) (lf 11879686313) (lf 11879686313)) (node (lf 134154513055892) (lf 9371981919621785370682) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 819738705199775878) (lf 1135006071070359604) (lf 1044943972181147718) (lf 819738705199775878)) (node (lf 12282290327) (lf 9297978762848117375020) (lf 12282290327) (lf 12282290327)) (node (lf 17114587355) (lf 9372081014206750490710) (lf 17114587355) (lf 17114587355)) (node (lf 3195149) (lf 666610816082149390) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 117656804573262) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 8855401021365870575662) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 1022425976594284558) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 675621313871790100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8191345243114743496726) (lf 1105927)) (node (lf 59926403915789) (lf 810742494416699420) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 9371909859828724056118) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789224625) (lf 1022431476971077688) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140973581) (lf 94566926450732) (lf 7305757426680649449520) (lf 1140973581)) (node (lf 12148170899) (lf 117653516173340) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 8486484170782192386124) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147481) (lf 8117243009348296425484) (lf 8121147481) (lf 8121147481))) (node (node (lf 10268893333) (lf 1080963975053443126) (lf 10268893333) (lf 10268893333)) (node (lf 12416622745) (lf 1144008871808450604) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 9298194966416557129828) (lf 1876195) (lf 1876195)) (node (lf 3211543) (lf 6936696425724523053070) (lf 3211543) (lf 3211543))) (node (node (lf 99517413531813) (lf 1080981565829988357) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 9371981913024715604014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 614443) (lf 1022439171136667668) (lf 614443) (lf 614443)) (node (lf 3408207) (lf 6789194534027151147028) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1187975) (lf 98959536390151) (lf 828750298272432160) (lf 1187975)) (node (lf 130304812884109) (lf 95662746484764) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396576851988690042896) (lf 918836583800078394) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111830139851395718072385586) (lf 1044959920737026108) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 981880385204600878) (lf 8560280138883256778800) (lf 14026940557)) (node (lf 101716973740181) (lf 1080983764853276700) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967399051474) (lf 117655797940302) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 114852565098911132447113276) (lf 8117315066942334484492) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2214830101) (lf 963872583899070522) (lf 2214830101) (lf 2214830101)) (node (lf 11658900734477227950124) (lf 1080958476622889004) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9003074085041039229092) (lf 1144052852273938552) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 7674638246268285353998) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 1135026961187028997) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 8855274923874838855732) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 1022407286104293408) (lf 1941613) (lf 1941613)) (node (lf 3342681) (lf 8560226080294565445652) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3539303) (lf 747680007421476886) (lf 155659)) (node (lf 11879653543) (lf 1080990363466727526) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 1080962874669400116) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 1022425978070679588) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 131950321729564) (lf 6789194542823244169252) (lf 11476770955)) (node (lf 16040452239) (lf 837769590141796380) (lf 16040452239) (lf 16040452239)) (node (lf 14698569923) (lf 8486484160886587736122) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 1022439175968505948) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182836931263069331460) (lf 963869282075574277) (lf 8117459208518689669180) (lf 10182836931263069331460)) (node (lf 11437512781245968597014) (lf 8043564137036567134252) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 9298140915524447191126) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 990868890010189836) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 1026932874152804428) (lf 778273) (lf 778273)) (node (lf 1548449) (lf 837765196256067630) (lf 1548449) (lf 1548449)) (node (lf 1908841) (lf 1044959917515800588) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8117504219226196017166) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3424627) (lf 7305757412386998288406) (lf 1597587)) (node (lf 12550774955) (lf 1144046255673950320) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114947084) (lf 8043699250522946633782) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 1022420481317765168) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 918828887084204039) (lf 8560118003799113007142) (lf 918828891447050372)) (node (lf 132503030833297) (lf 1080966172666970140) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 1135009369001230394) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 7674512144379207122956) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870385950048390) (lf 1144013270459334708) (lf 999913472794493008) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 7896044227642150830124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967087313) (lf 9371972930014716657754) (lf 14967087313) (lf 14967087313)) (node (lf 3326221) (lf 6493929531958414721038) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 126452897726542) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8486484154289517969454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388457) (lf 1130525561790906382) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424579) (lf 6789122476433113088020) (lf 3424579) (lf 3424579)))) (node (node (node (lf 581639) (lf 3441023) (lf 6789140497428692369440) (lf 581639)) (node (lf 90673421238057828838834188) (lf 94563234840604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 9371927874227233570870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919390896) (lf 1022424880169648188) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731789) (lf 1135001672419213319) (lf 8191201142220318539824) (lf 2214731789)) (node (lf 12550824083) (lf 131948912164892) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 8486529206778466173004) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8120901689) (lf 6493974566855176880140) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416393365) (lf 100064484589622) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450858) (lf 8855419034664868462636) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876069) (lf 1135032458745413732) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 720654011610693646) (lf 3211553) (lf 3211553))) (node (node (lf 6641602578041397330052) (lf 117656804851798) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 1135002771931463726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056429) (lf 792716004433461270) (lf 2056429) (lf 2056429)) (node (lf 3211601) (lf 8560081965106489327636) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1187973) (lf 102258473926661) (lf 7674692299359418548256) (lf 1187973)) (node (lf 8707709976289488486540) (lf 1080959575597105180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432081) (lf 8486421110491804434490) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 1022438074846249028) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252850316) (lf 1035923580733145134) (lf 846777890921480248) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 1035953265466703900) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 1035947767908483150) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 8191147079233580695564) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1946329101) (lf 1026922978548154426) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 1144008871808794668) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 1022399588180606988) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 6936804512115580141582) (lf 3457325) (lf 3457325))) (node (node (lf 8486285992611741450374) (lf 1144034161180262490) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 7896125296833490157620) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 846764697520144416) (lf 7584194605) (lf 7584194605)) (node (lf 3473755) (lf 6493974572352735019030) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 6936768487716607623190) (lf 1138821)) (node (lf 12416524453) (lf 126452897874022) (lf 12416524453) (lf 12416524453)) (node (lf 981896882577490058) (lf 1144013269855305780) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584211023) (lf 1044959919126413348) (lf 7584211023) (lf 7584211023))) (node (node (lf 909820592747806859) (lf 8926461980) (lf 8117396144929766834212) (lf 909820592747806859)) (node (lf 62125695688745) (lf 981884780365135900) (lf 62125695688745) (lf 62125695688745)) (node (lf 14161584277) (lf 9371927876426256826426) (lf 14161584277) (lf 14161584277)) (node (lf 2072821) (lf 5460875833932270125068) (lf 2072821) (lf 2072821))) (node (node (lf 1237015) (lf 1035926877187244037) (lf 8560226102284798001212) (lf 1237015)) (node (lf 12416639143) (lf 8855247897879028072492) (lf 12416639143) (lf 12416639143)) (node (lf 69825364451407) (lf 8855473100950141190230) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 8560280119092047478796) (lf 3383707) (lf 3383707))) (node (node (lf 188431) (lf 1080976069681348684) (lf 188431) (lf 188431)) (node (lf 12685090993) (lf 8043699246124900122670) (lf 12685090993) (lf 12685090993)) (node (lf 57731273498665) (lf 1022405085873045518) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277113) (lf 999877188910776334) (lf 3277113) (lf 3277113)))) (node (node (node (lf 106501) (lf 3449251) (lf 8191201127926667378710) (lf 106501)) (node (lf 12550758563) (lf 138546787581959) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 9371864823832450269238) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 1022431476434206768) (lf 7584161841) (lf 7584161841))) (node (node (lf 5301739535) (lf 981879285827190828) (lf 1044926379995103270) (lf 5301739535)) (node (lf 1466419) (lf 112155421147164) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1135019264605536332) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 8559955859918876213260) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 918834388602028086) (lf 999920069864292440) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8855274919476792344620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14899970256) (lf 9371981937213971415130) (lf 14899970256) (lf 14899970256)) (node (lf 3293455) (lf 7674521152677973508110) (lf 3293455) (lf 3293455))) (node (node (lf 29140078338083) (lf 9060679758) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940559313576148996) (lf 9371927869829187059758) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 1022408384810631188) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342661) (lf 8117288049742616723476) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3244417) (lf 8560036935707285307424) (lf 1630343)) (node (lf 95119232770189) (lf 1035922479140667420) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 1035927977907241014) (lf 52232238784527) (lf 52232238784527)) (node (lf 958563) (lf 1022431477239513148) (lf 958563) (lf 958563))) (node (node (lf 5436088337) (lf 810743599364210734) (lf 7674737344151785357360) (lf 5436088337)) (node (lf 33538930286613) (lf 981902372551442460) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549287205854838808) (lf 1035940072535146572) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007707) (lf 720652912099065868) (lf 1007707) (lf 1007707))) (node (node (lf 745501) (lf 1135007170716205110) (lf 745501) (lf 745501)) (node (lf 68723570860085) (lf 8486529189186280128556) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598382910851810972958756) (lf 9298240003512342544486) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195173) (lf 6125057700878335901710) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855876) (lf 1026940570734198874) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 8855256909476329340980) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056431) (lf 1022424877619511318) (lf 2056431) (lf 2056431)) (node (lf 3424599) (lf 8560117993903508357140) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 9060335644) (lf 8560136014899087638560) (lf 1253521)) (node (lf 26941189349415) (lf 819754091852234780) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080978823225868432) (lf 9371864826031473524794) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023635) (lf 124807858028614) (lf 2023635) (lf 2023635))) (node (node (lf 188435) (lf 95665565057029) (lf 891813887195267128) (lf 188435)) (node (lf 103915996881045) (lf 1144039658134208540) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725718491165) (lf 1144034160575987790) (lf 68725718491165) (lf 68725718491165)) (node (lf 17114783983) (lf 8117396131735627300876) (lf 17114783983) (lf 17114783983))) (node (node (lf 6241361933) (lf 1080966174210916410) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971885) (lf 9371756733043346669614) (lf 139100905971885) (lf 139100905971885)) (node (lf 108203214782563297027211302) (lf 1022408384273760268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408175) (lf 8191183109130111352846) (lf 3408175) (lf 3408175))) (node (node (lf 1384489) (lf 1080989262411497479) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 98964100202548) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1022431475360464928) (lf 8389501005) (lf 8389501005)) (node (lf 3318163) (lf 7305631311597431685142) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 8560081966206000955414) (lf 1138823)) (node (lf 15637881001) (lf 1144040757645852677) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 7896044233139708969014) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927727) (lf 1022424878693253158) (lf 7449927727) (lf 7449927727))) (node (node (lf 80999653353768227677749252) (lf 138547525812252) (lf 7674638259462424887334) (lf 80999653353768227677749252)) (node (lf 11216124826914660876304) (lf 1135007169977434140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16443285653) (lf 9371972912422530613306) (lf 16443285653) (lf 16443285653)) (node (lf 2007221) (lf 6936615359831718608908) (lf 2007221) (lf 2007221))) (node (node (lf 100615582834835) (lf 1080962875676033076) (lf 8191345264005464424508) (lf 100615582834835)) (node (lf 135802102669479) (lf 6863008545114027376684) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054863) (lf 9298239994716249522262) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 6789068429939049660430) (lf 3260681) (lf 3260681))) (node (node (lf 1288081172622131214) (lf 112159246712908) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 103366442483872) (lf 95665565319214) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500754985) (lf 846754801915494414) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 5903633724897170210836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155205) (lf 3391869) (lf 8191291199919214952470) (lf 1155205)) (node (lf 24741897609229) (lf 139647037456504) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1144014369366589494) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 846777891659677752) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174434898054) (lf 1035922481355735084) (lf 8117396151526836600880) (lf 79174434898054)) (node (lf 3691405347) (lf 1080976068271767580) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038389123694614) (lf 8855401037858544992332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 6789077436038792790028) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893717) (lf 981884783385329718) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974313) (lf 7896125292435443646508) (lf 101717107974313) (lf 101717107974313)) (node (lf 827491) (lf 1135026961187274842) (lf 827491) (lf 827491)) (node (lf 3277077) (lf 8559964868217642598414) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414891845003001860) (lf 981902375571374166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369543875) (lf 9371972905825460846638) (lf 15369543875) (lf 15369543875)) (node (lf 1007725) (lf 1022424877485293588) (lf 1007725) (lf 1007725)) (node (lf 3375437) (lf 6789140490831622602772) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335897) (lf 94567060045852) (lf 8117360113933724549152) (lf 335897)) (node (lf 130304007577765) (lf 1144008871808172060) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 9372026953419035902006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974899) (lf 1130524465366270012) (lf 974899) (lf 974899))) (node (node (lf 11879456911) (lf 918829990421299246) (lf 8560226095687728234544) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 1135024762163740700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486395928) (lf 1135019264605880396) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2056411) (lf 6789140486433576091660) (lf 2056411) (lf 2056411))) (node (node (lf 483347) (lf 102259816349701) (lf 483347) (lf 483347)) (node (lf 33538661785629) (lf 9371972904725949218860) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644037) (lf 9372081023002843512934) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162407) (lf 7305658328797149446158) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 1080983766262743130) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 7527109350565335220276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859755) (lf 1022438071759241238) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 8191201126827155750932) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1646745) (lf 119852807454727) (lf 8560226086891635212320) (lf 1646745)) (node (lf 11142328842871013425166) (lf 963869282075574300) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 6107586627) (lf 1080966172667134010) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 1044943973456347206) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1135002772669693998) (lf 8560226100085774745656) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1144040757645852700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980353243) (lf 131949449314382) (lf 16980353243) (lf 16980353243)) (node (lf 8523849849) (lf 846753701665669132) (lf 8523849849) (lf 8523849849))) (node (node (lf 33537319477261) (lf 1135009369605242938) (lf 33537319477261) (lf 33537319477261)) (node (lf 2089147) (lf 819750797746552878) (lf 2089147) (lf 2089147)) (node (lf 135805324288167) (lf 1022420478901846028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522863) (lf 8117414147233648443406) (lf 3522863) (lf 3522863))) (node (node (lf 7046766631) (lf 125352379449351) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 981883682867068980) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 1130525562998865952) (lf 16980517101) (lf 16980517101)) (node (lf 3424613) (lf 8191075027137100775446) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 6494001593950499291158) (lf 90119)) (node (lf 7046832169) (lf 1144039658604183652) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 8855473082258443518004) (lf 6107537483) (lf 6107537483)) (node (lf 15906676909) (lf 846766896543399972) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 126450682527751) (lf 8560289137286418513952) (lf 106507)) (node (lf 11879702671) (lf 98964099989532) (lf 11879702671) (lf 11879702671)) (node (lf 14698602707) (lf 963872582892437562) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 124809334456408) (lf 8389599349) (lf 8389599349))) (node (node (lf 83417800140907063963435012) (lf 837768490630152197) (lf 8560289150480558047288) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 139646433427484) (lf 31339772698647) (lf 31339772698647)) (node (lf 2072797) (lf 1144052852273938510) (lf 2072797) (lf 2072797)) (node (lf 211114689233008) (lf 8117504218126684389388) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 51131384569869) (lf 963882479503720524) (lf 51131384569869) (lf 51131384569869)) (node (lf 139650460467374) (lf 8043618181331607306286) (lf 139650460467374) (lf 139650460467374)) (node (lf 9076870068535266394278) (lf 1022438071088152588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 8191246159524894654478) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8117396137233185439766) (lf 1335435)) (node (lf 3959808043) (lf 1135039056419192944) (lf 3959808043) (lf 3959808043)) (node (lf 51132458639373) (lf 9297996782744185028662) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114734831) (lf 1044959919260631078) (lf 17114734831) (lf 17114734831))) (node (node (lf 774698310208405636) (lf 819749699107340332) (lf 7674674288259443916838) (lf 774698310208405636)) (node (lf 132503030833321) (lf 981886979388424220) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098999269451923604) (lf 1080966173204283450) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147447) (lf 6493920523659648335884) (lf 8121147447) (lf 8121147447))) (node (node (lf 963853893275631750) (lf 1144013269854748677) (lf 8191345269503022563398) (lf 963853893275631750)) (node (lf 16577388711) (lf 9371765739143089799212) (lf 16577388711) (lf 16577388711)) (node (lf 17114587351) (lf 8855464095949909688410) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 8117234003248553295886) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 119855827861582) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 963865985822670894) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 1022431474152505358) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244349) (lf 8191029990041315360788) (lf 3244349) (lf 3244349)))) (node (node (node (lf 122887) (lf 3359103) (lf 8560289131788860375062) (lf 122887)) (node (lf 90671650296583557193433100) (lf 819749693805658140) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 8855419040162426601526) (lf 130306960629901) (lf 130306960629901)) (node (lf 1085498367919587536) (lf 124806918504504) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214731791) (lf 94566053412871) (lf 7674692308155511570480) (lf 2214731791)) (node (lf 12550856883) (lf 119852807864348) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 981896877006602316) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147449) (lf 8191029985643268849676) (lf 8121147449) (lf 8121147449))) (node (node (lf 10805780631) (lf 1080963973643681799) (lf 10805780631) (lf 10805780631)) (node (lf 833265998702641304) (lf 8412679162496524402732) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 9371981942711529554020) (lf 1892579) (lf 1892579)) (node (lf 3277079) (lf 7231844330904412749838) (lf 3277079) (lf 3277079))) (node (node (lf 125905692598437) (lf 1080981567373705302) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1080959576134516782) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 1044959918052671508) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440975) (lf 6936768486617095995412) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1253511) (lf 98965106622492) (lf 8117396142730743578656) (lf 1253511)) (node (lf 6936768500368374268044) (lf 963865983540641820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226540187664) (lf 7896125300132025040954) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023669) (lf 1022425980218163268) (lf 2023669) (lf 2023669))) (node (node (lf 11879587985) (lf 981880385338818606) (lf 8560289146082511536176) (lf 11879587985)) (node (lf 103915996995749) (lf 119854821228572) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126021967399051466) (lf 1135024762163740750) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1139548161054703836) (lf 6936768482219049484300) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214830093) (lf 981886982274367546) (lf 2214830093) (lf 2214830093)) (node (lf 12685107381) (lf 9298239971626505338924) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 138001326563388) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326247) (lf 8117360104038119899150) (lf 3326247) (lf 3326247))) (node (node (lf 127005875298467) (lf 1135026961791287386) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 837768494790950964) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 1022408385615937568) (lf 7584194661) (lf 7584194661)) (node (lf 3359067) (lf 999880487445659668) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3178857) (lf 8191102048734865047574) (lf 286731)) (node (lf 12416524455) (lf 126451891093509) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 9298239976024551850036) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1022431475628900388) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 131948911755271) (lf 6936768495413189017636) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 918834384642424860) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 8855419042361449857082) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 1130525567025397852) (lf 8389566517) (lf 8389566517))) (node (node (lf 12147925139) (lf 963869285229969460) (lf 8191246184813662093372) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 8412499018511429255212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909938767) (lf 9371927891819419615318) (lf 52232909938767) (lf 52232909938767)) (node (lf 3416479) (lf 999876089399148556) (lf 3416479) (lf 3416479))) (node (node (lf 2214780943) (lf 1026932871938015239) (lf 2214780943) (lf 2214780943)) (node (lf 1515697) (lf 9297996778346138517550) (lf 1515697) (lf 1515697)) (node (lf 62129454243941) (lf 1022398488803180558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473719) (lf 8191291195521168441358) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597603) (lf 3473779) (lf 7674692293861860409366) (lf 1597603)) (node (lf 11611234443) (lf 1144046255808168048) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 8855355989767643299894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 1130506872374657072) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401540) (lf 918828891043889196) (lf 8117414160427787976742) (lf 918828891648401540)) (node (lf 16174686377) (lf 102262634922012) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1144016568390189114) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 666609716570521612) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 837769595174993974) (lf 1044949469739286608) (lf 1253401)) (node (lf 1515577) (lf 8043618180232095678508) (lf 1515577) (lf 1515577)) (node (lf 14967087265) (lf 8855473103149164445786) (lf 14967087265) (lf 14967087265)) (node (lf 3162383) (lf 6789077437138304417806) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 131950321729614) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 8855419035764380090414) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 1044959917650018318) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178821) (lf 6936696429023057936404) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171591) (lf 3473791) (lf 6789149504627947126816) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 963864884028997660) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 8855464076158700388406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367650955440) (lf 891816086956720188) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3288473613) (lf 1135001673158066220) (lf 8560136023695180660784) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 8053702684) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108003719927611542) (lf 8855464088253328293964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66527500640313) (lf 6789122472035066576908) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416458905) (lf 100063611633671) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 981879284820557868) (lf 1548349) (lf 1548349)) (node (lf 57731139018789) (lf 1144039658134372452) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 8117288046444081840142) (lf 3244321) (lf 3244321))) (node (node (lf 8412490009117514285188) (lf 1135024762768031830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1144009971320422446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 1022418280549646358) (lf 1941707) (lf 1941707)) (node (lf 3244369) (lf 6936804515414115024916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1253509) (lf 102263507337244) (lf 846764696781946912) (lf 1253509)) (node (lf 8707709974640019669132) (lf 95665565057052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579089) (lf 8855355991966666555450) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 1022439174357893188) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1035923580867362862) (lf 8117414170323392626744) (lf 1204243)) (node (lf 103916265447573) (lf 1080989262411497500) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605901) (lf 1080983764853276750) (lf 68725718605901) (lf 68725718605901)) (node (lf 9335178535360133824700) (lf 8560081960708442816524) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4093878293) (lf 1026922978682372154) (lf 4093878293) (lf 4093878293)) (node (lf 12685058221) (lf 9372080991117006307372) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 1022405085738827788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 7305739393590442262542) (lf 3506477) (lf 3506477))) (node (node (lf 8486322021408760414342) (lf 1035953265466703877) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 8855355988668131672116) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 1022420480244023328) (lf 8389501029) (lf 8389501029)) (node (lf 3490139) (lf 6789122477532624715798) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 7674638250666331865110) (lf 1204357)) (node (lf 15637749925) (lf 1135033558256893957) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 1022413883576811558) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 8053293063) (lf 8117414159328276348964) (lf 1155085)) (node (lf 62125695688721) (lf 1035927976698888220) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443482309) (lf 8855464078357723643962) (lf 16443482309) (lf 16443482309)) (node (lf 16980549813) (lf 5903597691702104670220) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 1035926879268028468) (lf 990895278289256508) (lf 5838675991)) (node (lf 12416639127) (lf 810742498980167724) (lf 12416639127) (lf 12416639127)) (node (lf 6376087631) (lf 1035945570093285462) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 5534689832924518449166) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 1080976068271767559) (lf 778263) (lf 778263)) (node (lf 12685090977) (lf 8486421103894734667822) (lf 12685090977) (lf 12685090977)) (node (lf 66528037642343) (lf 1022407284896333838) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 1044913185855569934) (lf 3309881) (lf 3309881)))) (node (node (node (lf 172037) (lf 3187075) (lf 8191237156723686408214) (lf 172037)) (node (lf 12550758539) (lf 138547525812344) (lf 12550758539) (lf 12550758539)) (node (lf 121509793849485) (lf 981884780365332534) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 124806381633584) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5301985295) (lf 1026915281966759980) (lf 6936804530807277813808) (lf 5301985295)) (node (lf 3691421747) (lf 963882476215304220) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 8043744298613848326220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 5903633720499123699724) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 963870384741597238) (lf 1044956066809086040) (lf 5972893719)) (node (lf 11511308765289750265880) (lf 837764096744439852) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14899970208) (lf 1080983765390327898) (lf 14899970208) (lf 14899970208)) (node (lf 3178773) (lf 675618015336906766) (lf 3178773) (lf 3178773))) (node (node (lf 55528357437477) (lf 138547391594574) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940561512800755716) (lf 8486529190285791756334) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1080992019110232232) (lf 1022418280415428628) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3162439) (lf 8191075026037589147668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204817) (lf 3342721) (lf 6789194540624220913696) (lf 204817)) (node (lf 103915460059277) (lf 1080958476085461020) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 9298194941127789690934) (lf 52232104501263) (lf 52232104501263)) (node (lf 958515) (lf 103360737509436) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 819750798618968110) (lf 8560181059691454447664) (lf 5436219409)) (node (lf 31339638464533) (lf 1035945568885194780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248486510616) (lf 1080976068808933452) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1007675) (lf 8117288045344570212364) (lf 1007675) (lf 1007675))) (node (node (lf 3959660555) (lf 1144014369836744758) (lf 3959660555) (lf 3959660555)) (node (lf 33539064438813) (lf 8855464070661142249516) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076771388835266596) (lf 9372026979807314968678) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 7674584203072756809742) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 1026940570868416602) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 819754096281436212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958091) (lf 1022425977131155478) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 7674692292762348781588) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1384593) (lf 117656804573212) (lf 8117459193125526880288) (lf 1384593)) (node (lf 26941189316623) (lf 837768490630152220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 963872580610670650) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 1022438074980466758) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 95666438078510) (lf 8191246182614638837816) (lf 10134659219)) (node (lf 134702322458773) (lf 1080990361923141660) (lf 134702322458773) (lf 134702322458773)) (node (lf 1567320846287601692) (lf 1080989262411497550) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 17114783967) (lf 8191183108030599725068) (lf 17114783967) (lf 17114783967))) (node (node (lf 6241624093) (lf 102262634921989) (lf 6241624093) (lf 6241624093)) (node (lf 1135011022429913260) (lf 6863008546213539004462) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407277777095) (lf 1022413881831981068) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440943) (lf 7305757407988951777294) (lf 3440943) (lf 3440943))) (node (node (lf 2751782949) (lf 1080989263955099748) (lf 2751782949) (lf 2751782949)) (node (lf 14027399367) (lf 8855401024664405458996) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 124805307891744) (lf 8389500973) (lf 8389500973)) (node (lf 3514795) (lf 7674566193072293806102) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 6936804516513626652694) (lf 1204359)) (node (lf 8560118009301034123428) (lf 131949449314309) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132458688525) (lf 8412553067204515938358) (lf 51132458688525) (lf 51132458688525)) (node (lf 8523735119) (lf 1022425978204897318) (lf 8523735119) (lf 8523735119))) (node (node (lf 81000833945388945089052676) (lf 139646903238684) (lf 8191147093527231856678) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 1144014369366392860) (lf 11879702701) (lf 11879702701)) (node (lf 134155184259268) (lf 8855473085556978401338) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023543) (lf 8190993956846249820172) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879251) (lf 98964099989509) (lf 8560280145480326545468) (lf 118207768879251)) (node (lf 135802102669463) (lf 8043600165833586163756) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604055) (lf 9372026971011221946454) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 6936642382528994508814) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1135019265209892940) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1135002771931119662) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 1022420479036063758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 6789077440436839301140) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3416479) (lf 8560226081394077073430) (lf 1220741)) (node (lf 26941055082509) (lf 1144052852743716988) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 8855401025763917086774) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856721) (lf 1022420481854636088) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95667176464518) (lf 1080958477495304236) (lf 8191183127821809025072) (lf 95667176464518)) (node (lf 12282405043) (lf 112158239719452) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 963882478497087564) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 6936651388628737638412) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825475609) (lf 1026920779524898870) (lf 3825475609) (lf 3825475609)) (node (lf 12416639145) (lf 8043699245025388494892) (lf 12416639145) (lf 12416639145)) (node (lf 843875) (lf 1144034160576233562) (lf 843875) (lf 843875)) (node (lf 3293461) (lf 6125039686479826386958) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608580) (lf 1026938369496236037) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13758963909) (lf 8855473078959908634670) (lf 13758963909) (lf 13758963909)) (node (lf 892971) (lf 1022425976996937748) (lf 892971) (lf 892971)) (node (lf 3440973) (lf 6936714443421567451156) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598041) (lf 95666571690012) (lf 8560081971703559094304) (lf 598041)) (node (lf 103915728511117) (lf 810743593928343580) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 1135007169977974838) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811091) (lf 999902478013808700) (lf 811091) (lf 811091))) (node (node (lf 14026940559) (lf 918829990555516974) (lf 999895880608448560) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 1144031961552699420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1794139) (lf 1144026463994839116) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 6936714439023520940044) (lf 2056379) (lf 2056379))) (node (node (lf 483339) (lf 102263507501114) (lf 483339) (lf 483339)) (node (lf 68723570810925) (lf 8855473077860397006892) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 1135039055815180400) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211559) (lf 8117315068041846112270) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 119854821228549) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 837768491972378676) (lf 1646665) (lf 1646665)) (node (lf 2056363) (lf 1022439171270885398) (lf 2056363) (lf 2056363)) (node (lf 3227993) (lf 8560136008302017871892) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646761) (lf 125351036682245) (lf 990879885126467616) (lf 1646761)) (node (lf 11142328842320922066958) (lf 981883680853491740) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1761491) (lf 102262635085882) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 124808529117264) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1144009971790233646) (lf 990893079266000952) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 131949449314332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853197) (lf 1135039055815114830) (lf 14832853197) (lf 14832853197)) (node (lf 8523849841) (lf 8117414146134136815628) (lf 8523849841) (lf 8523849841))) (node (node (lf 51129505521677) (lf 1135009369739460666) (lf 51129505521677) (lf 51129505521677)) (node (lf 1499311) (lf 9297978763947629002798) (lf 1499311) (lf 1499311)) (node (lf 128108608413863) (lf 1022424876948422668) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211569) (lf 8191201123528620867598) (lf 3211569) (lf 3211569))) (node (node (lf 3288670245) (lf 125353386246244) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 9371927873127721943092) (lf 15638077641) (lf 15638077641)) (node (lf 16175177933) (lf 1044959918857977888) (lf 16175177933) (lf 16175177933)) (node (lf 3457381) (lf 8560009908611962896406) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 6789149499130388987926) (lf 155655)) (node (lf 7046897705) (lf 1144039658738401380) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 9298194940028278063156) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 1022420480512458788) (lf 16980484301) (lf 16980484301))) (node (node (lf 122891) (lf 126452897726492) (lf 6936723459416915230756) (lf 122891)) (node (lf 131403519221903) (lf 1135006070465789980) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 9298122885732774887482) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 124809468690520) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182728842672787832836) (lf 837768495663366196) (lf 8191237177614407335996) (lf 10182728842672787832836)) (node (lf 11437512781245968695334) (lf 1144052852273938460) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16980353229) (lf 8855419057754612645974) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 8191291194421656813580) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 981896877879017548) (lf 270359) (lf 270359)) (node (lf 1548473) (lf 8412553062806469427246) (lf 1548473) (lf 1548473)) (node (lf 8781695141208057757862) (lf 1130524462145044492) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473717) (lf 8560181040999756775438) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3359091) (lf 8191183113528157863958) (lf 1597579)) (node (lf 11745468587) (lf 1135039056553410672) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 9371783759039157452854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 1022418282294476848) (lf 16175194287) (lf 16175194287))) (node (node (lf 918813498284261508) (lf 819749699241558060) (lf 828753596807315494) (lf 918813498284261508)) (node (lf 11879686289) (lf 1026922976333217820) (lf 11879686289) (lf 11879686289)) (node (lf 134155184144532) (lf 9298239979323086733370) (lf 134155184144532) (lf 134155184144532)) (node (lf 8523800679) (lf 6789068428839538032652) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026202252887867526) (lf 1144013270325116980) (lf 8560289158177139441734) (lf 7896026202252887867526)) (node (lf 16577388695) (lf 7527109346167288709164) (lf 16577388695) (lf 16577388695)) (node (lf 140202699612375) (lf 1026940569861783642) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 8191020979543525720078) (lf 3260685) (lf 3260685))) (node (node (lf 11208532131) (lf 125351037091845) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 9298122879135705120814) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 124804099932174) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 6125039689778361270292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3383707) (lf 6125057710773940551712) (lf 188423)) (node (lf 90673421238059478307651620) (lf 837764092583575580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 981884782378696758) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085498367919587504) (lf 1044959920468590648) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 94567060668460) (lf 846773492874969136) (lf 3288473615)) (node (lf 12282388627) (lf 125351037091868) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 9298140910026889052236) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032793) (lf 8559964867118130970636) (lf 8121032793) (lf 8121032793))) (node (node (lf 12416393367) (lf 1080963975187660854) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 963864886311043116) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 9298240002412830916708) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 7305631307199385174030) (lf 3162395) (lf 3162395))) (node (node (lf 125906229469349) (lf 117655797940229) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9298239972726016966702) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1022405086409916438) (lf 1958125) (lf 1958125)) (node (lf 3457359) (lf 7674638249566820237332) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1384583) (lf 100064484048924) (lf 8191183119025716002848) (lf 1384583)) (node (lf 8707709976289488486564) (lf 981880382318559260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716465226405969936) (lf 8043699252721969889338) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 1022431477776384068) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 1026916381478387758) (lf 7231970454783723536440) (lf 14027071633)) (node (lf 103915996995733) (lf 1135026961187029020) (lf 103915996995733) (lf 103915996995733)) (node (lf 1126020867820241098) (lf 1144031961552699470) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1139548161054703804) (lf 7674638245168773726220) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 4093911069) (lf 981886982408585274) (lf 4093911069) (lf 4093911069)) (node (lf 12685107373) (lf 9372026947921477763116) (lf 12685107373) (lf 12685107373)) (node (lf 9003056068993060733092) (lf 1022395190134030348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 8191147080333092323342) (lf 3375405) (lf 3375405))) (node (node (lf 127005875364007) (lf 1135026961925505114) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 9297996781644673400884) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 1022413883174158368) (lf 8389533805) (lf 8389533805)) (node (lf 3391835) (lf 8191345242015231868948) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3211625) (lf 8560036930209727168534) (lf 548899)) (node (lf 15637749927) (lf 126452763656294) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 9372026952319524274228) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 124805576327204) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 131950455947292) (lf 8117360116132747804708) (lf 11476787339)) (node (lf 1450033) (lf 100060793061404) (lf 1450033) (lf 1450033)) (node (lf 14832787653) (lf 981886981401952314) (lf 14832787653) (lf 14832787653)) (node (lf 7852564533) (lf 1044959922884509788) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957909) (lf 981883683739484212) (lf 8117504244514963456060) (lf 12147957909)) (node (lf 12416639155) (lf 9371729710346070769708) (lf 12416639155) (lf 12416639155)) (node (lf 69825364451415) (lf 1026938370838528086) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 1044912086343942156) (lf 3514795) (lf 3514795))) (node (node (lf 6375612439) (lf 1035940071326973957) (lf 6375612439) (lf 6375612439)) (node (lf 1515681) (lf 9371783754641110941742) (lf 1515681) (lf 1515681)) (node (lf 66527500755045) (lf 675618016075104270) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522871) (lf 8560226076996030562318) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 3539315) (lf 846759199223808022) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 138546787581957) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082885) (lf 918834387595395126) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 1022424879364341808) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 94567060324396) (lf 8560136018197622521894) (lf 1171471)) (node (lf 16174686353) (lf 1135009369000722460) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 9372080998813587701818) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 8117234002149041668108) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 837769595309211702) (lf 8560280156475442823248) (lf 1677910037)) (node (lf 66524279136309) (lf 8412553061706957799468) (lf 66524279136309) (lf 66524279136309)) (node (lf 14966988961) (lf 1035947769116541018) (lf 14966988961) (lf 14966988961)) (node (lf 3211535) (lf 6936651389728249266190) (lf 3211535) (lf 3211535))) (node (node (lf 8338730055520019054755) (lf 8053702661) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 981880384332185646) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080992019110461608) (lf 1022405086275698708) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195205) (lf 7674566191972782178324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237127) (lf 3506559) (lf 747685504979615776) (lf 1237127)) (node (lf 97318390292645) (lf 981879282806915100) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 9371972910223507357750) (lf 52232238784583) (lf 52232238784583)) (node (lf 1085497268139327664) (lf 1022425979681292348) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5435957261) (lf 1144008872278605868) (lf 8191237171017337569328) (lf 5435957261)) (node (lf 1482805) (lf 138546787237916) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 9371972922318135263308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 6936696424625011425292) (lf 1024123) (lf 1024123))) (node (node (lf 828750302635278484) (lf 100064618807350) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 9298140892434703007788) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280644) (lf 9372081021903331885156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 8191075022739054264334) (lf 3277089) (lf 3277089))) (node (node (lf 8412526037914533249156) (lf 1135024762902249558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 9372080992216517935150) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 846759199962005526) (lf 1941675) (lf 1941675)) (node (lf 3260753) (lf 828743701202665492) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1384581) (lf 102263641554972) (lf 8117414157129253093408) (lf 1384581)) (node (lf 8707709976289488437388) (lf 1135002771930857500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174948553) (lf 918836586618650682) (lf 16174948553) (lf 16174948553)) (node (lf 2056439) (lf 1044959921273897028) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1080959575597105157) (lf 8191201146618365050936) (lf 1543675923)) (node (lf 101716973625493) (lf 125352379449372) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133398229021) (lf 119854821228622) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089087) (lf 6936804511016068513804) (lf 2089087) (lf 2089087))) (node (node (lf 6241361941) (lf 1080966172666970117) (lf 6241361941) (lf 6241361941)) (node (lf 16980091061) (lf 6862999539014284247086) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 1130491476795719692) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 7674674275065304383502) (lf 3522861) (lf 3522861))) (node (node (lf 8486322024707362447494) (lf 1035953267547095140) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047094345) (lf 918833288083767348) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1022424878290599968) (lf 7315693645) (lf 7315693645)) (node (lf 3539291) (lf 6936696430122569564182) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 8117360108436166410262) (lf 1335429)) (node (lf 12416589993) (lf 1135033558861054054) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921925) (lf 7527109351664846848054) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 846767996055027750) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740957921293) (lf 9060679708) (lf 6789194543922755797030) (lf 24740957921293)) (node (lf 11216124826914795126800) (lf 1080963973643681820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832672917) (lf 1026922977675739194) (lf 14832672917) (lf 14832672917)) (node (lf 2007269) (lf 6124958620587021942796) (lf 2007269) (lf 2007269))) (node (node (lf 5838921751) (lf 1080962874132037637) (lf 999902477678215228) (lf 5838921751)) (node (lf 16577405111) (lf 9297969755648862617644) (lf 16577405111) (lf 16577405111)) (node (lf 8523604059) (lf 9298194958719975735382) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 5903624714399380570126) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 112158239719429) (lf 778255) (lf 778255)) (node (lf 12685025441) (lf 918829989548884014) (lf 12685025441) (lf 12685025441)) (node (lf 62129454243913) (lf 1022408384407977998) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326265) (lf 8191345238716696985614) (lf 3326265) (lf 3326265)))) (node (node (node (lf 303109) (lf 3219847) (lf 8191246163922941165590) (lf 303109)) (node (lf 6862972516324592599178) (lf 139646433427461) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 1080963973643878454) (lf 121510062301381) (lf 121510062301381)) (node (lf 7583965233) (lf 1022439173015715888) (lf 7583965233) (lf 7583965233))) (node (node (lf 81605370723237347941498886) (lf 1026915279751708679) (lf 7305739412282139934768) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 981896874993221660) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 8412679180088710447180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 6124994649384040972300) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797333) (lf 963870384875814966) (lf 1044957166320730200) (lf 2214797333)) (node (lf 11511308765289616048152) (lf 9297996777246626889772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14899871904) (lf 9298239996915272777818) (lf 14899871904) (lf 14899871904)) (node (lf 3195157) (lf 8117243010447808053262) (lf 3195157) (lf 3195157))) (node (node (lf 55528894341157) (lf 138547525812302) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 8855464071760653877294) (lf 13490495683) (lf 13490495683)) (node (lf 1080992018976014504) (lf 846758100450377748) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3211591) (lf 8560009907512451268628) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335889) (lf 9060679685) (lf 6936768493214165762080) (lf 335889)) (node (lf 103915728511141) (lf 94566053412892) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 1080963974181027894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974947) (lf 124807186939964) (lf 974947) (lf 974947))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 8117504237917893689392) (lf 9731956877)) (node (lf 33538661720085) (lf 1080981565829988380) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900403601495359512) (lf 9298239989218691383372) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072827) (lf 8191075021639542636556) (lf 2072827) (lf 2072827))) (node (node (lf 6107144203) (lf 1144014369970962486) (lf 6107144203) (lf 6107144203)) (node (lf 68723570860077) (lf 1026915281094344748) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132933) (lf 1135033558257041510) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 6789149494732342476814) (lf 3260709) (lf 3260709))) (node (node (lf 30239724199971) (lf 1035947767908483077) (lf 30239724199971) (lf 30239724199971)) (node (lf 8486466154191170060422) (lf 9297978767246163886132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 1022431474689376278) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 846758099712180244) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646737) (lf 119852807454725) (lf 8560181050895361425440) (lf 1646737)) (node (lf 11142328842871013457958) (lf 918833285130780700) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107619411) (lf 981886979388588090) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1022439174492110918) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 95666572296238) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 126451891093532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810651) (lf 1144039658134208590) (lf 1810651) (lf 1810651)) (node (lf 17114718431) (lf 8560117989505461846028) (lf 17114718431) (lf 17114718431))) (node (node (lf 18143888187405) (lf 102263507845178) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532087) (lf 8043600166933097791534) (lf 1532087) (lf 1532087)) (node (lf 131407277777063) (lf 1022418279878557708) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457327) (lf 7674692289463813898254) (lf 3457327) (lf 3457327))) (node (node (lf 3288670247) (lf 125352379449349) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 963869284357554228) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 1022438072430329888) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 720658409657204758) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 7305739397988488773654) (lf 1335431)) (node (lf 1400875) (lf 131950321795184) (lf 1400875) (lf 1400875)) (node (lf 51132727140421) (lf 8486340043499488362550) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523735087) (lf 1022431475763118118) (lf 8523735087) (lf 8523735087))) (node (node (lf 95117487743115) (lf 139647037456412) (lf 8560081975002093977638) (lf 95117487743115)) (node (lf 132503030849709) (lf 918836583665713180) (lf 132503030849709) (lf 132503030849709)) (node (lf 120960373522580) (lf 1035930176930496570) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782161559) (lf 98964972961844) (lf 8560226107782356140102) (lf 118209782161559)) (node (lf 12282388647) (lf 8412535047308448284716) (lf 12282388647) (lf 12282388647)) (node (lf 8523604047) (lf 1135024762164019286) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 7305577264003856629774) (lf 3326217) (lf 3326217))) (node (node (lf 1297054836503805968) (lf 1144026464464650316) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5570601027) (lf 8043744282121173909550) (lf 5570601027) (lf 5570601027)) (node (lf 108807456308923179341512744) (lf 882783598934523918) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473723) (lf 6936651393026784149524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3441021) (lf 999881586957287446) (lf 1351813)) (node (lf 33538393350157) (lf 1144052852877934716) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306155323533) (lf 963870383869182006) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856689) (lf 1022424879901212728) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95667109314694) (lf 1080958476085460999) (lf 8560118009296671146032) (lf 95667109314694)) (node (lf 12550840499) (lf 1135019264605519900) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 9298122895628379537484) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050110474928310) (lf 7674521151578461880332) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 5972959257) (lf 1035927978913873974) (lf 5972959257) (lf 5972959257)) (node (lf 12416639129) (lf 1080958476085739564) (lf 12416639129) (lf 12416639129)) (node (lf 811075) (lf 9372081016405773746266) (lf 811075) (lf 811075)) (node (lf 3326229) (lf 6493974567954688507918) (lf 3326229) (lf 3326229))) (node (node (lf 99517413499043) (lf 1035945568885194757) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576645) (lf 1035923579860729902) (lf 15369576645) (lf 15369576645)) (node (lf 909355) (lf 1022431474555158548) (lf 909355) (lf 909355)) (node (lf 3457357) (lf 8117306064141126238228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598057) (lf 98959536390149) (lf 6936804522011184791584) (lf 598057)) (node (lf 130304007577741) (lf 837765192095219740) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1144014369366933558) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 1022439173821022268) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 95666571952174) (lf 1044931877553242160) (lf 10805715085)) (node (lf 103916265447603) (lf 1026940568519524380) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357961290) (lf 9372081008709192351820) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 8117306059743079727116) (lf 2072701) (lf 2072701))) (node (node (lf 745531) (lf 102263641718842) (lf 745531) (lf 745531)) (node (lf 68723570810909) (lf 9298194935630231552044) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108474179749) (lf 1144046255204139120) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 8191102044336818536462) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120682653817520134) (lf 119855693889626) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 7896044232040197341236) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 1130525562327777302) (lf 1663147) (lf 1663147)) (node (lf 3277145) (lf 8117459186528457113620) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7379454317793767374980) (lf 125351036682247) (lf 999887084515426336) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 1026919677798285340) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794259) (lf 1135009369000886330) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 1022438075651555408) (lf 1728691) (lf 1728691))) (node (node (lf 945853788350218387) (lf 1144009971924451374) (lf 999900278654959672) (lf 945853788350218387)) (node (lf 9002857884217955877012) (lf 1135039055815114780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353243) (lf 1144046255204073550) (lf 16980353243) (lf 16980353243)) (node (lf 8523817073) (lf 8191201122429109239820) (lf 8523817073) (lf 8523817073))) (node (node (lf 51131384602653) (lf 1144016568860000314) (lf 51131384602653) (lf 51131384602653)) (node (lf 2089143) (lf 7527109347266800336942) (lf 2089143) (lf 2089143)) (node (lf 131407143297191) (lf 1022425976460066828) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244337) (lf 8191237152325639897102) (lf 3244337) (lf 3244337))) (node (node (lf 3825541157) (lf 1135032459349426276) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 8855464075059188760628) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 1022408385884373028) (lf 16175177901) (lf 16175177901)) (node (lf 3539301) (lf 6125057705276382412822) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 548871) (lf 3506535) (lf 7674593214670058078230) (lf 548871)) (node (lf 11342766245) (lf 1080990361923141637) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 9371981916323250487348) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 1022424878559035428) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 131948911755269) (lf 8560036937906308562980) (lf 9597722763)) (node (lf 11745419407) (lf 1144013269854748700) (lf 11745419407) (lf 11745419407)) (node (lf 14430134419) (lf 8412697184591615311930) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 127558583386200) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 918833288956182580) (lf 891816086218522684) (lf 10182836929063844724740)) (node (lf 11437512781245968695318) (lf 6862972516317008347180) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353229) (lf 981902374564741206) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 8560226075896518934540) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 981896878013235276) (lf 270351) (lf 270351)) (node (lf 1548465) (lf 8855274920576303972398) (lf 1548465) (lf 1548465)) (node (lf 9076870067985174806694) (lf 1022439170599796748) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 936826793724870670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335443) (lf 3391859) (lf 8560117995003019984918) (lf 1335443)) (node (lf 11611234467) (lf 1144046255204073477) (lf 11611234467) (lf 11611234467)) (node (lf 100344827885064449117683724) (lf 7896125297933001785398) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 846773493613166640) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 837764097616855084) (lf 8117396146029278461990) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 1035930175722176540) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 9372026955618059157562) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 6936642381429482881036) (lf 8523800663) (lf 8523800663))) (node (node (lf 963870386017198214) (lf 1144013269854748679) (lf 990906273405534288) (lf 963870386017198214)) (node (lf 135801968320663) (lf 837764093925867564) (lf 135801968320663) (lf 135801968320663)) (node (lf 139652943790294) (lf 9298185953719744233562) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293453) (lf 5903633721598635327502) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 126450682937349) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 8412697177994545545262) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 1130524462279262222) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 6493974571253223391252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3408255) (lf 6493992592248802672672) (lf 319495)) (node (lf 90673421184014633310388236) (lf 918828887084204060) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 9298140897932261146678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8892402629997261095088) (lf 882808887701962812) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5435957263) (lf 1135001673023848492) (lf 8117414165925346115632) (lf 5435957263)) (node (lf 12550824099) (lf 126450682937372) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 9371927886321861476428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032761) (lf 6125039685380314759180) (lf 8121032761) (lf 8121032761))) (node (node (lf 10805780629) (lf 100063611633669) (lf 10805780629) (lf 10805780629)) (node (lf 11585104750433446281258) (lf 8412697176895033917484) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1859747) (lf 9372026978707803340900) (lf 1859747) (lf 1859747)) (node (lf 3490079) (lf 7674566188674247294990) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 117656670634070) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 9372026949020989390894) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941731) (lf 1022408384944848918) (lf 1941731) (lf 1941731)) (node (lf 3490127) (lf 8117360107336654782484) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1646727) (lf 100064618266652) (lf 7231970441589584003104) (lf 1646727)) (node (lf 8707655931444491223180) (lf 1026916379263352860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948557) (lf 8412634134196832010298) (lf 16174948557) (lf 16174948557)) (node (lf 2007267) (lf 124807723810884) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 1035923578652311557) (lf 7305757431078695960632) (lf 14027202705)) (node (lf 99517816152213) (lf 1144034160575987740) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 1026940568519524430) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1139548161054572732) (lf 8117360102938608271372) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6241394717) (lf 1026922976333217797) (lf 6241394717) (lf 6241394717)) (node (lf 16980091067) (lf 1135001672419835948) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 1022398488668962828) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 8560081961807954444302) (lf 3440941) (lf 3440941))) (node (node (lf 6715398561535624495238) (lf 1144034161046044762) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 9371783757939645825076) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 1022418281220735008) (lf 7584194637) (lf 7584194637)) (node (lf 3440987) (lf 6125039690877872898070) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 6789194535126662774806) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 126451891093511) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1135006070466347060) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 1022439172210409508) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 8053293061) (lf 6936804524210208047140) (lf 13624270987)) (node (lf 62125695688749) (lf 963870381587218460) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832787605) (lf 9298140900131284402234) (lf 14832787605) (lf 14832787605)) (node (lf 16980549861) (lf 1044959923018727518) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 1026919680013271092) (lf 8191291220809935880252) (lf 810731505810817156)) (node (lf 101717107957911) (lf 6862999537914772619308) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087639) (lf 9371972927815693402198) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 8191345237617185357836) (lf 3547567) (lf 3547567))) (node (node (lf 6375612431) (lf 1035940073541779532) (lf 6375612431) (lf 6375612431)) (node (lf 1450145) (lf 7896125293534955274286) (lf 1450145) (lf 1450145)) (node (lf 57731273498697) (lf 1022399588314824718) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227961) (lf 990869989521817614) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1089541) (lf 3252619) (lf 8117414151631694954518) (lf 1089541)) (node (lf 11745452171) (lf 138547391594616) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082829) (lf 9298077847537477845046) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161873) (lf 1022425978875985968) (lf 7584161873) (lf 7584161873))) (node (node (lf 3154255887) (lf 963864887317676076) (lf 8560226090190170095654) (lf 3154255887)) (node (lf 8855234388183685070992) (lf 1144016568389681180) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 47834326425623) (lf 981896874993238092) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797335) (lf 918834388467810358) (lf 8560289163674697580624) (lf 2214797335)) (node (lf 66524279136281) (lf 8486340038001930223660) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832771233) (lf 9298194960918998990938) (lf 14832771233) (lf 14832771233)) (node (lf 3244303) (lf 7231799294908138962958) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 8926462030) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 9298140893534214635566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8855486620552901755048) (lf 1022407285298987028) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 720657310145576980) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1368199) (lf 3539327) (lf 8117315077937450762272) (lf 1368199)) (node (lf 97318390292621) (lf 1026915279751708700) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 8855473083357955145782) (lf 44535523106831) (lf 44535523106831)) (node (lf 974965) (lf 936852083230507068) (lf 974965) (lf 974965))) (node (node (lf 3288604689) (lf 1144008872412823596) (lf 8560172052492199690288) (lf 3288604689)) (node (lf 33538930286629) (lf 139646433083420) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248486510664) (lf 8855473095452583051340) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1040507) (lf 7674566187574735667212) (lf 1040507) (lf 1040507))) (node (node (lf 483357) (lf 1135007170581987382) (lf 483357) (lf 483357)) (node (lf 33539064504349) (lf 9371927868729675431980) (lf 33539064504349) (lf 33539064504349)) (node (lf 107598678076773038304280612) (lf 1080990362460094566) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 8560009904213916385294) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 1144031962157006934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 6863008549512073887796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958115) (lf 1022420479572934678) (lf 1958115) (lf 1958115)) (node (lf 3342673) (lf 8117396136133673811988) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1646725) (lf 112159112134684) (lf 8191201133424225517600) (lf 1646725)) (node (lf 1433647) (lf 1144009971319816220) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 9298077849736501100602) (lf 16174948497) (lf 16174948497)) (node (lf 2023651) (lf 1022431477910601798) (lf 2023651) (lf 2023651))) (node (node (lf 172051) (lf 1080959577006932014) (lf 8560136028093227171896) (lf 172051)) (node (lf 134702591025317) (lf 1135032458745249820) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718605853) (lf 1135026961187029070) (lf 68725718605853) (lf 68725718605853)) (node (lf 14093884496544902529118) (lf 828739303156154380) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 4093878285) (lf 1080966174076698682) (lf 4093878285) (lf 4093878285)) (node (lf 16980091053) (lf 810743598491795502) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563847118798886) (lf 1022407284762116108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359023) (lf 8117396132835138928654) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 1080989263820882020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159881) (lf 1080962874132250676) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 1022425977802244128) (lf 7315693613) (lf 7315693613)) (node (lf 3342685) (lf 7231844335302459260950) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 8191147084731138834454) (lf 1597573)) (node (lf 15637815465) (lf 1135033558995271782) (lf 15637815465) (lf 15637815465)) (node (lf 51132458688581) (lf 837769591484006454) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 1022420480646676518) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217805837) (lf 138547391594524) (lf 6936768496512700645414) (lf 42334217805837)) (node (lf 11216124826914795094032) (lf 100063611633692) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443482261) (lf 9298185936127558189114) (lf 16443482261) (lf 16443482261)) (node (lf 16443547829) (lf 6493893502061884063756) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546404981246148614) (lf 1080962875541815348) (lf 1044938474623008828) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 9371756731943835041836) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364418639) (lf 1080981566367072342) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 6493920524759159963662) (lf 3227913) (lf 3227913))) (node (node (lf 6375530511) (lf 112159112495180) (lf 6375530511) (lf 6375530511)) (node (lf 12416589985) (lf 981880382318821422) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243881) (lf 1022413881966198798) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 8560289127390813863950) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3375485) (lf 8560181045397803286550) (lf 565253)) (node (lf 1417261) (lf 139646903238776) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 100063611830326) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074417) (lf 1044959919931719728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 783705509597364358) (lf 1035922479140667397) (lf 7674674293757002055728) (lf 783705509597364358)) (node (lf 3959873587) (lf 1026932871938015260) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 8486466156383682871372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 6493929530858903093260) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 981884783251111990) (lf 3825410069) (lf 3825410069)) (node (lf 12416639157) (lf 9371783753541599313964) (lf 12416639157) (lf 12416639157)) (node (lf 14765654176) (lf 9372026973210245202010) (lf 14765654176) (lf 14765654176)) (node (lf 3227925) (lf 8191029986742780477454) (lf 3227925) (lf 3227925))) (node (node (lf 88253503491431971867082756) (lf 139647037456462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 9298185929530488422446) (lf 125907840311491) (lf 125907840311491)) (node (lf 893027) (lf 1022420479438716948) (lf 893027) (lf 893027)) (node (lf 3260743) (lf 6493992585651732906004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598033) (lf 94566925828124) (lf 7674638256163890004000) (lf 598033)) (node (lf 97318390243469) (lf 1135001672419213340) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 9298239977124063477814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974931) (lf 990895278759051324) (lf 974931) (lf 974931))) (node (node (lf 10805715087) (lf 837765197262700590) (lf 8191291214212866113584) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 117655797940252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 9372026965513663807564) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089211) (lf 8560009903114404757516) (lf 2089211) (lf 2089211))) (node (node (lf 6107389981) (lf 918836587491065914) (lf 6107389981) (lf 6107389981)) (node (lf 68723570860061) (lf 9298185928430976794668) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132901) (lf 1144040757646000230) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309861) (lf 6936723447322287325198) (lf 3309861) (lf 3309861))) (node (node (lf 56628540203047) (lf 1035947770123173978) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789254) (lf 9371765743541136310324) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859787) (lf 124804636803094) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 8117414150532183326740) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1384601) (lf 119855693643804) (lf 8117504229121800667168) (lf 1384601)) (node (lf 11142328842871013457934) (lf 98961281417244) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 5839151171) (lf 1035930175722340410) (lf 5839151171) (lf 5839151171)) (node (lf 2056403) (lf 1044959921408114758) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 1135002772535476270) (lf 8117504242315940200504) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135033558256893980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853197) (lf 126451891093582) (lf 14832853197) (lf 14832853197)) (node (lf 1148555360443678942) (lf 7674692288364302270476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 33537319477269) (lf 102263642062906) (lf 33537319477269) (lf 33537319477269)) (node (lf 1532079) (lf 8855256906177794457646) (lf 1532079) (lf 1532079)) (node (lf 135805324288199) (lf 846753702403866636) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506479) (lf 846754801177296910) (lf 3506479) (lf 3506479))) (node (node (lf 3825541159) (lf 125353252028516) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 8855419039062914973748) (lf 14027399365) (lf 14027399365)) (node (lf 16175177957) (lf 1130524463487221792) (lf 16175177957) (lf 16175177957)) (node (lf 3391845) (lf 8117288050842128351254) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 7674674279463350894614) (lf 1597575)) (node (lf 3154485291) (lf 131949449314311) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 8855274924974350483510) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 124805710544934) (lf 7449731119) (lf 7449731119))) (node (node (lf 112711552835723) (lf 783720902088310828) (lf 6936804525309719674918) (lf 112711552835723)) (node (lf 16174686383) (lf 102259816349724) (lf 16174686383) (lf 16174686383)) (node (lf 134155184259220) (lf 9298194943326812946490) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 98965107179572) (lf 999907975236354118) (lf 118209782145171)) (node (lf 12282388631) (lf 8855256905078282829868) (lf 12282388631) (lf 12282388631)) (node (lf 14967070935) (lf 1144031961552978006) (lf 14967070935) (lf 14967070935)) (node (lf 3178765) (lf 7674512145478718750734) (lf 3178765) (lf 3178765))) (node (node (lf 1319065) (lf 1144026464598868044) (lf 1319065) (lf 1319065)) (node (lf 97322144410151951708749891) (lf 8412679163596036030510) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108807751456828358694338600) (lf 1022424877082640398) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 7305586274501646270484) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3473789) (lf 1044917583902081046) (lf 1613957)) (node (lf 33538124849165) (lf 783720896249823260) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 9298122883533751631926) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057660081) (lf 1022425979412856888) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 94566053412869) (lf 7231970450385677025328) (lf 1187857)) (node (lf 12148170915) (lf 1144026463994478620) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 9371909871923351961676) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147497) (lf 675616915825278988) (lf 8121147497) (lf 8121147497))) (node (node (lf 5973155865) (lf 1080963973643681797) (lf 5973155865) (lf 5973155865)) (node (lf 12416622761) (lf 1135001672419491884) (lf 12416622761) (lf 12416622761)) (node (lf 811043) (lf 1035953266674679908) (lf 811043) (lf 811043)) (node (lf 3162391) (lf 6789122473134578204686) (lf 3162391) (lf 3162391))) (node (node (lf 125905692565667) (lf 1035945571099918422) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 9298194936729743179822) (lf 15369609413) (lf 15369609413)) (node (lf 811051) (lf 124804502585364) (lf 811051) (lf 811051)) (node (lf 3490125) (lf 8117315071340380995604) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869320014184452) (lf 98964972404764) (lf 7305739403486046912544) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 918829986595848220) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434573) (lf 9372080996614564446262) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 1044938474623098940) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 963865986829303854) (lf 8191345257408394657840) (lf 11879456909)) (node (lf 101716973740197) (lf 1035947767908483100) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675210) (lf 981902372551442510) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389369917) (lf 747674509863337996) (lf 8389369917) (lf 8389369917))) (node (node (lf 10404369013426366857226) (lf 963872580610506757) (lf 10404369013426366857226) (lf 10404369013426366857226)) (node (lf 68723570745373) (lf 9371981911925203976236) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041039229124) (lf 9372081028500401651824) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 6936768483318561112078) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952419553286) (lf 119855828107354) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 8043618184630142189620) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023323630321834) (lf 1044959918186889238) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3293529) (lf 8117504222524730900500) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1138699) (lf 125353386082332) (lf 1044923081460219936) (lf 1138699)) (node (lf 11879702695) (lf 1035926877187244060) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 8486466146488078221370) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 1022439175163199568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 819754097153851444) (lf 1044936275599753272) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1144046255204073500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 139103053766861) (lf 138546787582030) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389599345) (lf 8560136003903971360780) (lf 8389599345) (lf 8389599345))) (node (node (lf 33537050976269) (lf 1144016568994218042) (lf 33537050976269) (lf 33537050976269)) (node (lf 2089135) (lf 837765193437495342) (lf 2089135) (lf 2089135)) (node (lf 135805189808295) (lf 1022431474018287628) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 891790797451083790) (lf 3309873) (lf 3309873))) (node (node (lf 7046766629) (lf 1135032459483644004) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1026919679140855860) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 1022413883442593828) (lf 16980484325) (lf 16980484325)) (node (lf 3359079) (lf 6936714444521079078934) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p30826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a3c4c79b10621e241834fffa11e3ffc18190848ed3208c3b4444b807200fc233844aa2933e9c0b48ec89f4b088c8a44ec79d8e05a47d25259851a09d24e9c06b00d201b4037852102ba274a92bc6210c891f1641187c4a4ab05840b48ecc868f1b4c1118346a4a725e40a788968ff70b5c3c2c7fb10461e12928c039007a0a741128266a49f0dd44bc524d8ff220c43b352258baa19228e5c7750f3911ce4188473244909e630c86ad03ae472c13c476f908a1dba925c1b51c0949260f98e22a48f00e401e86450baa099a922c6210b05490e1c58644a4831b3c377523f8c4a0a7c322523d900620c43e1523b90461fea91cc82f0e2e017a905c4632416017a91bc14500f909fe13f81e8a46b1f5c39fc8330e7d486e0a5921a904f20ec4138660a4671f6439ac8350e69109e1ff8426a2ff488c0ce47218e4245fc14c5231962e0d4459b522f87ce1362916c74b03391e3e14b83330f1e1df2915c2b5056e2f52914c8310f11489e4189225905219823edc82f0fb51cae419872aa4471f6c417874aa44346c43ce51c18d5612cc8e0856ca43f1f2490ec8350e4146ee90e850d23754876684851719dd486e071807ca43311bc03e521781ca01f290ac35115dd484e320839893a7274c4e8807ca4231e643c3520f89b2469602f91a50fb9482e9058716a41b11943ed920b905e1f2a904c3910c891d4e4178752940b280c502807ca40f074c19451e987420f528ddc51119c546e615682ab00f912960fd81b6893b127433484a4902f1abc40b514f8db246ea3e8c6d52371138e41887d0899b453c5f184e3099947763f987c6a3a3172c2e4916389f2458a3d0c7a70f41473e3c591b1904620128a7c14f1505303e8b3883697e30adc5e9c6d3068d2c4e06c80b89073175c33c84e4902f0454185470d878e15b2271c4e3239d1c2e2fc86e489c71c2c54184e302a22fe2271c4e317e202cc28f8bf523ba303c8d8884d0e1a1d1c5e9834b0c3a1b3c1b284f51626087c2f991d11072205c36d81670dc219442e183fd229d47468f48199022a47428eec36717a546c630e86cf09c647a437786a70a3e2fd25e9d1dd23611c2e385884717a548161fc807ca3bb247c48e84f5227144ee204847d09f6139289cc6db22720d2489d82c7059247723a2c8330e89480e8d2805ea2731b6c2ee8231046644e2900c74b0f1f20bc3c751ff902e20ec3e051fd8fbe1e4e3f88792896b11d425a51fb8af616c2388c7110ec9138e27191b1a3622fe25f6c6250c91206e40d85c296df188c37b44e38db62dbc20784e296df47a436d891f123a476c8fd834923fa10245f88bed06ca0ddc5418b1301522dbc05e809701663a6a8fec6db09c713d42714bd386f22f4c60851fb8db617741189136a3b71b6c33e82c70592476c27351f98e1620e28fbc3bf088947d623d84c8a3e719ac33e849e8fc721143f14bd3a3d20ddc1ba8b6f17a618748b651f18db608cc1a451ef8d22127a8f6c47f090200b28f4d1e9099b0de460844c7899a19c426351eb86860e622b8c53b0ae147a628e8bf0a3cf1acc37b51e5841a081c2b051cd8bf247328f1c5430a8e07a240ac711102a170a8f0c5c304ea205c41d8770a3bf1b842e18837108a20523f5c70d0fd51f9641d87e4a3bb103c8edc40d005947662058407005945868b087e4a3af471c42451d58a8a151c01651d3907e1ef641187bca2a714148a951d186ea2f4a8c2c6092309473e1bb8b6ea39b1b6c34883670dc946c60a88a829087150430191848ef346c4421470f8e1e1de28e5c56f23931dcc8e3c831100547161118274a387087c1478274a28345042e151c1900a208c3e951bf8b861fa4411881aa37b0a9c13251bb8d2213f437151b98a061a4437151b789ba10a43f188450f7146d631a862f21c546ce3f191b1908a20da3bac8230ee946be367822304f61bbc8d6c7751046212a8d5c1e70c5207aa8d4c03901ea043a8d3c33300be1e448d2c8210e31468e1d083d285ff00f410381a503990bd617a866b05fd4686027820904fe079a051c03904b6028a8cfc48309c103d607b80f50cfd467609086bb0245466e31280ab014617ec045822f0bbd466601d82bb058a043a2d6c6b90b59465e1f98470a32b14b432451938076052403e51918a8615f42ef518f834a072a8c6c69905f1462e02883a507a146260278225044e07a28c3c5410a8a0f028c2c6db0452177a8c1c04f041601f28c0c4090bbd45fe41a877aa2fb01441fa807ca0f318c431a9078a2f7150c36b86b10cfd45e68bb80a50c1209928bbc03901451d4641a8750a2eb081c02781a503d545ce13f804f041207b23d9c8330f6545c638888370dc145be36a85ff0d1e1b928b6c6cf0d521bba8b5c3fb00f916de2db85bb0cc20d1c41488310f3545a63b387bb229617042155167908a1e5a8b2c6d922c711f426f51618e16211a89bd13709cd452e2fa914aa28f14e434685ef228d457e36a86070d220dbc372515d857a0bf28adc5410abd456635d867ea2af06bc1468244a2ab1b6420484e4a2a718143745151838201f28a7c47d09c94536423879990761e628a5c0970491452615a8346a28f06d42a9514587f216ca8a1c5c3108e450641d8816a27f2114421513d8e1a213289dc4e50cfa0d2289cc4e5226f1224245802c8b5b150c31481e50b0d16ae2d5807b0b59) (ReplayFast.packedGroup 6 0x2e602580b8814f00e405340ab807202aa090c04d024115862a085608acb15042b245858a8616122c1c5430b0516062a18580839300f40e441d1807a07420e6c03d0399073e01e81ce878300fc1e043498db60d222b1c5410ac5159e2a085668dd71b5437546e98daa1ba2372c6d50dc91b8e36a86e28e2f012c93f47058d9a49e22cbc6cd24e9165636c913a8abf00f47f744af8bfa4942231c6d910710f1602791e2825700fc8c340af98ae02bc2f08b77189e186429d86cd187604ac62a858d18960a4c300860318562c7c10f8c35016614641ff845b23fe170a095c113189e30ec3558b770c3214ec149856d100620c43e183c500e604ac2d983d721a50f166278c3b05262ddc30c83d7186a02ec28c80b308b610147c18521188504ae039812a85270f1c61a411398b21be462a40af8226315c4a08c55015e01cc5bb8c4f0c3214ec61d86f918b20f5c61a817b017602cc28c83c70d923e0c8e0852108ea310a138c705001d086e069859482f72ddc61d8c4f07ae30d405d80b3078e3daa089c17b1282049c0578c4f18aa163462585410b32162461d8943127e1b1c34a811323ca118a089c5410d2a157c8f283b9214640141ea80d30226165c85041c581a6469a0bdc1d30b1231542318b77189e16346258941015e086c0e18b1f18ae07145e8835b04e601cc2b581270d8e05ec1e285410d2a157c1c483b907aa439a0bdcf2b203a02dc01283d4815f16cc25780af03da049c03e8271052605ec5d242939a9e31545e192891a2d05ee09381ed0b66118c3639095201e05ec0eb829288c7313c2c68c4b0a821b1c84a856b0e3242d2138c0bf024e07b4095820304e2287c50d8d4f18aa2f0c68b81d7022a401c80283ed08c606847f344638276017c38b882f10a21df43e587030532118c10f91ac84e304ac09381ed0b6609c4627858d1896150436381a1052215ac3c483c5830a0f5c82f429185224012138c12b024e07b42d986a30d8e1be41e2827102f72eec0bd858d0ad6372c5da8789a03a1c6634a83d50742157a138c1d704e234446a9811503420e641a5837919360adc3c48bf0878b40140d08291830a412a095c12703da16cc0958d4f18aa2f0c68b8115250d04ae09381ed0b6604ac6278c3b128624fc05f81a1052207d41e28185204e40ec09d83d7206e165e1e3859587be482a1e2cc3b189e0f5c61a83c720e90a46806818520a104ae09381ed0b661be4095900d02f60a44149c1151a210a46710861924ce200c4188773022a0a4468d827b06f2088c640429183160684828417b822a2e82095c6f90d061b3409581d704e609c46888d53022a06848138ffb1e720e64196837901aa0d2c6018c9b1d8a0dac5f88b5b15e61e5c2f9817b22e104ae0fa8047017e23b45d08297022a1df4813903b105e0cbc38b805f07be0f5c81b40af83da1bfc5df8071025620a45bc8c51128e252c61e8291052616542cb862f213242dc2b591a721a202bc1ea8f61004a02da149c94b128e04ac85e90d9213a07dc1998791033e208482d871901a2017c1f590dc85232d74149829104e618c431a90f91f1a469c05b83c5004a0f5488e482980e220a40a18129004202dc5ea8c050c5e415c0c38f60980b416c0c38f6697ab41e43188635030e3e325dfc6ff03da049c03e80bf105231444a3894b177e30142ca85970c5e42dc5ea9012980b20a485e90d9213a40640fb8131234e0f7c1f290d323d2433a5dfc631177d2f5609891a6977f049c31a903b0342061483c4829977e20a43179099216e0c0c8094bbf96ba18c431a90f9060640ea5bdc0b7011a201604785de895f07b42d984af100a35445e28c571ab6075c5bd86c70d8a42925bdd0a90d9242c2402c8051792316c6aa81d716ba4274317909896bb18c48574805900a2d74363862f216d2d7685e86c921b920165ae880518a52d764028bbf1a2a0a3c08a8b5d16f6050c1cc8365193e053c57b4b7ba03e0cb4602836b033e0e62402c593225512be0f685b3024e01f440284af25162dec6298593174b40640d0818520b52dee41485931a2a045431790129053427485e8303203120166a88bc518ae356c68c81d7022a40343639004895f049c2578bc91a3a316c6aa81d7022a18c480644af824e2e945bd8c53187e0a3c59081a107320d2c1b28c2306d61b4c2c986ab0a76184c5ea868724563e943ce879b104620c440288290ada198431a84af207544ae31a912b0d9243e25d2cba5177e3454147811516ba407c1968c0506d606841cc501f8c6a407a5d2c593215e075c5d281150c6a40ea857c635215d4a2e5e48d1d18b63554944c11503ae400a943c1d720190e9e1ea8545074e19fa942ceb302d23e62941c5d9046608c433f8485890a121c01652818bb2175c04891d4a27b425c859830320211f1e014802108211bbe367861b08ae1bbc89e87c6a4ff036c93ec08f017149ee025804f051549e636886d3191d46b630e851d016645b48d6827a99c7147428d8ce2a4ef17bc0da8244a4eb1b443678d3ca4e7014426352718c321a94377526f8c3a18545df526d88f612827f7c065003a07327a1cf4303223fba935cff703223d2a934c53b24cf186435681d70add4996153826ca4c713a4930c03b007e1272388c7110f2d497e335867d094149768e48274a4b70d7442b508f89d21272842c2a70452)) (q (ReplayFast.packedGroup 6 0x2bc03b8c550b6620ba625c3671f4920be627869f0a1214ec61a8617200e30ec1eb882f18b21be46258c56905f313c61d83c70c2e142441786c50d8e43c2803c69f0a12148c62c86f918ae4904425923b200d404e280853689f746cc37043bf88fa13ec1df849aa01f1cfc3844fef8d2a456a7f3c0bb01663dc43638f969f1b14041df847b0d2a126a422c60123ed02be62a8845015e0dfc62c86f918ae140c348853307121b9a762c4f923a21b8a422c0af189e14ec2848c550d3e3b1462b88450a3e148461d8c59186a1854625d241109646c4386858d1f1a312a422c0af18aa3b1462b8c4f0d3e14246218fef18b21854920884b108e48ec3f29007187611d47f386051089401e23d87d10a061a447c6849b0bc2312c1d586850b1a15327f7cc550a12313c2918c350c2e1f442ff8c4b0b5616344174ec58df23b127f3cc2b080613742768a949f4b057460f4f8d8bfe21127b5c4fb22c93d9e31588509d8b0dfc62c4e798c021a541df915a9c43181427f86e2815f02bc61a85090a26146428e8c4317ab30ec62c88510ba62f526a7c5ff0fa1208634886e6815f02bc68a8c4f16ee117461a882118b202cc62a86191a223dc43648f909a2b036c05d4d118d3e14ec29185211876310c1e3847508b21f0c27191c709661b143864c538c0a1b9261fc6c7226930163cc881e8a0f181428386e2980711d42758bb588061372410c82110961f14352861901661bbc22c83fd080a0ffc1e38c43185630ec28f8483052713dc26f40af815e0a4c3598bb50a121bdc2e98c350a26310c5eac48309cd2f46366822306ae477a5e1c20f03a12efe10b85ae9777101426e4bb598aa02bc1498b77189e148c61a80b3176a16ac625858d1f2e02ec05e80d70042420c090818520852ed605782930d66148c37b85cf0dae11ec34a867f099203e40904ba587a600a4090429398b20a4c28e8c3497432a540a88c4296f71c543bf82989437131c26284870241105628f848309bd0a4e5bb8c59189e208442586cf18aa1be420a8c5682f717ac37040af815e31540bd80af17420a4c5d08b7b18ae313c5bb8c590d9e286a5d0cb1318752dee0578c5516f62e840bdc6c718762ddc627894507ae30d40bd83c7016603647b54ba1815e0a4e5b78c55189e2ddc30c8293105f30ec627852107ae30d462183c708ea43d4364882e852702bc5b7829307ae4492149cc3b0526313a5bdc6f918b12dbe10b85b296b7036405d4b1f843e1fe2057cc3b162625140578c55189e2ddc30c8b5b0bc217fc30286070b56312c6158b1f0b1a087c61d8c4f0a760f5c61a83c70e1a0ffc73c8a1e96b725140578c55189e2d6c2c4858d18961a3c8ad856122ea2d7436286c7214a15ac8784b5d87420f525adc945015e313c5bb8619186a02cc6278c3b078e14ec386880723ba116c202914f18852c4e28c8c34943f45044004a1b9042212c20ac84518aa48ec62786190a7617842ff86050c0e16ac6258c2b163e1a142c6821f0a9a1fe420b8415080644b427e8c4290a709c438448458d2220ee372883586ce2a540a78c1e8437012410d48338da246da418c04b16f520be29d91c0905b051c8d4482b8072466a412c6d9226d16e601c91788b6f16e42db42798a7609e2386c6ab0e19208e30e91ae90431b3c938481f8da63e9240ec5fd24c9206e2fe908484ff013c13f480f842a486a252c03509491ffe30991c28a9b14e42a641038066040a2b6c53b0ad906e601a81b8836f00d40db43af806e0eba1d8c037076102660188098813700c404d4117808a045a083c033020d02d602180b483b7011c0ed41dd808e07720ecc04703b104260198108876700dc1d941bb806a06ea0efc04703bd04160198104879701241e543c980920f221e6c049079915be29d856e8fef20ec3fb47a9908a1ea23f9c8450ffd003e410800e8f5f20843d7475f90421d7a3aac8210ea91c9641087248f9b208440747b790421f323d3c8210f6d1d76417875c8e6f20bc39b478d8f4e1e323b6c7a70ed91f563f987d48f7f1fcc3df47478fe61d1a3fcc82310350e7e418839e8f0720c43c147ef90621fe23d2c7a50fdd1ec63d287b090271e9440947e18f4a1f823e7c7a50f9d20463d288528fe31fc4408477f8fe21dfa3b0c7f10ec11d5e3f887568e0f20d438347ad906a1eb2138c83304e11d6641987588cc320b43304819905619823d4c8250cc1170e40f85c28e3b20742e1471b9032170a1cfc7a9073d017e38e805e8e2b1c6c02f47138e2a017a384c71300bd003e384800e8e0f1c1c00746e18d9a1b8226ec6d109b9153e29c854e8aa314e42a845538a72154a4a5c04b24f9250e0258b12927f150c922444b8bf6112a385c6d50e1523b636b8b6e90a31b5c8f34839809a4672414c04f2355028e06f80a2900701448d147978daa454a3c8c6d9233d1e26103918e83cf013c0f341e9809e07a20f5c04f03d507be02781ee87ab01441ea43d980a20f621e9c05107a50f4602883d087af01441eb46f78dae1bda0f6c04f03d9072e01e81ca89c31b6427044e78db2139a26fc6d909bd139636c84e48e331b648b146e78daa1b9a054c0390151029601c80a4835b151c0d643a98a8a0ea2087c03b021d02f602580bc8b0f150c2c34123809a048a092c04d024904a60268128824f013409340bb809602ea05bc04b016d) (ReplayFast.packedGroup 6 0x2974110836d14b60ad40da854f0fea459c5e952e58a464212971c7f910314b8629086f6a5bf084c0e852dd85661ea296cc68125b2299c344868d14da296c28186e786da1b9a96dc3f907814b6696c8d4f14d94b663418a6aa3cb0aec33f42458f7a1da421291e504894b5e1108bd2a5ab18148d752d3834a079a589c67d25922c4c1a452d18ce60bda892c4e322494b3e2ae84a0a59b071c3018264837b09b413481bd045600b287cc60321f14b2e93481d710121e34185519981f603e433f48398282043c34c81211072466433f444381da041a219c4430866177a964c2c704620d22963c10306624b163c9873aa55b0f741cd8105255a0eba961c56b03b54b062b983d2a57f0324018804501da1c4c39a92baa57b052c06b9204a57705d408252b981de0584082517f80ba016402a917f09a14a9e1fc85fb254d4ade2fb85b0a56b1a5c2b352b387360eba952c049008a40d23a7d2a50e9d4ac61fa83d69ed710247b552af8cc619c424f51a98c1246a2956c7b10e794aae2c58d128c530f8c91c41e58d7218a40f285828dd71a4c375443d885e10f42ef52a9827203b42568116a54f15541e052a58eb2076a179c1a7039903d6109802701ea0bcc951c55b03994a862ae85b48013040c0048098a53f15dc2d8430f86360c3c33f529d897e0f42084c2d302114a6e1e985a108e1042602d805d037204243ab873aa533020405a5297810e035405c52958cf619bc1945293811203840525291841e0732947c2110395481601f9204a51b1a648f684a0a51703140619056a51303440638f3ca50f0fac74052839ce2387c2b58e86a4ff0c4c093527d8ce619f42644b5d87e22d7293cc1a3036d095e12b81caa4eb075c8d651598db60b0c8ac50d389ea434a938c0dd0155499e0a18126a4cb035c05d50d38a06434a928c61d248149163c182d8a1b30acc86c522b8e4a1ce290dd20323ff1f7426a51f785660c1a8f4c21f04ed479e30386e4a3cb06bc1d58566a3c71a6433f51df8c0e47461b786e4a39f06d4346854ea3870cdc8e0c2bb2319196632c9240a36f0d4440f51b38d221b928d7c69306da1b928d5c22504d146a611285dea34706d416b519f82a22bea8cec4050c3e116a8cdc1d7102d19863c68660a31f02cc1ff827b230f1c3c2e1482f8d2e20ba8bcd283069145c61ab8afea1bb1a2c2f990dca2c7021c0165153816609e289dc22304ed44de0a78c8aa1a7434c89b8d37227634d27bfc68b1efd44ee37c8d32a26f44dc0a88afca26f434c0a88aff0df22bea89ac47b099544ae30d916ca1a7434c1bc8c8b029e2b8227dc5f109f5434e1bc90d2a24b04541e384b8a23b05040905103857a0d2287cc1c70ac143d635681d724d2439e8e78304a1bb0d6c37050d98a761ab491350d382ba05445544b1f8c3e2c7a868c28d04ed433e110835517e109de059861f04ed42f615b8816a16f177413444b5822a1abc25a50b5880a02cc30f8456a163082c0f64b63a1620d741ac8b62a163302c1af8b10a15f127c24e90a98d2a0f02852c47b093d428e15e82f8a14340f40c58f90a133050c0904f85838e180c2b34ec5857a19fa625c08d01792c4e11991ec822702248bb40af989602bc589811285271024149411382263e12625cb132132315c762850318961b9a762cec5188542660578b130227421408950958e32172c8a750858d62189c37b501f843e09da61dc47d09352c4e61d8b129f4b069c0e44f858d22315a61dc5211875313e1d083d09877407c2938fa5188530d61d58bd588f6126a5d0c3c109352dde28186e6907706ac3e0c20d03cd02be5d087c1186a02bc28c851d17a902be6278c350f8202bc41d8c3b078e31545bb837f1f092dde61a807516ee02ec05990851f0520ee5d087c1015e01e42418c55212a316437c8c5709f2137c29885cb07e620ec3318a1aa12b02bc61a87c100f201d47b386b316ee02ec50d80b3210b0fd47c886c51f2d3dfe1ae86e098570ebc3d8805e97a317fc34786e28f831f04589cc591efe31523e0c509189e148c2908c3b188630d43558475080a185c1e38c55206e15b436284b30fa61f143e0845a89bb03cc09040af89ba313c5e88c3b1626313c05784dd20762f4461d8c55186a0f5c1e391250d8a447a5e8cc551f0a31544288f670b8a174c3058c3516ee2f443e88c5697a314ec3418379183e3e94621848309be13a427b8c2b152a17c41ff8bd09f4b0de47d25075828a048282fc2190b5d40ee10c85b2a06f101423a880723ba1f5422d81910971137662a84dd1f0b31647bfc6f9106b315c281869110693446281849e89bb313c057901f187630d41e38521188611d41eb8c551efe16cc26e80711a213dfe03982191a230dfc61a8b77017602cc7bf86c51f09137661a8c4f128a250403e81a109ba1f06059837f16ed137661a86170a42310c20285091a22116c22e87c10a6e1f9427484dca04f12cc27187e6906b20d4373501f8a3e2e8280ec149021d406607a810ea00f1c543bf82969fcf1b243629102987f30fc87e482f838e0bda057c82f015e3f9c61a80710a26146428e8c431876316424186b310a213242e9814309be14d427b84709fcf02bc03b882f0b66315461a8071189e3f9c8038c3b07ae0f1c87986c72249401e0388f6718b21be462b819f0a6a14cc28284709fcf30d47f38b76905f))) (q (q (ReplayFast.packedGroup 6 0x17402c8055218a0d0c0a5922320a94f7625684d0a7b715742d8537d8636404486284ad00ba01649be8442a7b305d4004c19d00121d229ebc149068548d62bd81eaa447488c91a53d587e60f429d5c1e7212d48d60ce874182ea4eac77143199c5638a43a0908b03e6425c18c82c50042009c009801b005207fc86592350af64f4c242867f0d2a130a91ad0c106020c6c808805d00b203ac86284ad246a045a9e8c16927611d06180831b20220164075802927a21ae418c86bb212e07e486590c527a6430425681170e821cd43d693d5059a0bb40838fc2a7ab01740f88027039a15242ae90bf07360ec29e9c3f507a94f4616281f1004e38a4715848105be19fc9e7c69503994f0e36284d4a77b07248fd81cca76f18bc23253ad82d23b8c9aec0dd064f10fc052431b83e238a4715935d064e42cc18b831b212e07e40f990cb276e422a193d35d275a38a471581f703fa081484b908b21960c9c9de535d83e24f0c859814526ba0d0a9e6c01b00260fdc90b53cb828a4f129e4c3af1dc6104c9e3c0dd01494f162538126a78707c40138e291c5607dc0fe8205212e422c86581eb0af2466434c9388a77b4e248cc53ad81e64d7407c918ca6bb4ef4865935d03e238a471593ad062e1ae484b93b703e6422a9d6c14526ba03ec7148e2b2786425c0f993ad21154f0e0f8802703ce0e3482a8187050e3d7a9e0c0dd22ed4ef69ae80fb1c5238ac0ff81f9040a422c84b90b3062e05149d6c2df0d6e049a9aec1f1004e4eb486581f9040a425c9ae90b2a75b0b340798fc300ba01640f880eb004238a471593ad23321a5c9de85b0a77f02e47af53ad81e603e433182f9275a0e3482a53ad828a06249d684c121914ef603a83f507f60fe486090c3217e041c39c87af25664eee209841f2773029477153b781f6009c8cc82df25454ed60f59096a767033420f809aa763020c04d53af88fa13929d6c18524fe4042192c31f064a19fa9d5c18b27534a5c7af53a7810e035405253a58872029218ac0f302450c3618a830d0cfd4e8e109917ca74311f42704629809218a29cfc013003601f2177c011003201f216fc2ef05be19fa004d21d001130ae024839b18554e7616f81cca73708642d8539985d6407295cc13525710226044808b0bbd4e5e019819d0e921d2c39a9239000a04129cac4d923fb47f419a53938aba0f02279c6df09e54bf610392fca6b700cc9ad5215806604e41f5935a94fb2a9490a8a7c855317f415453918a0620829c7c0d522ed0a1601c80dd00f909f613e82850bbd4e361ed80750f564acc20980a4a717014c02a86c9066647f4917424b81de0b4c0814243848616ec12552a187f24a82911d22309a14e262ad82fea70f1c549c2c79306614e0e02383e30ad61c543b081dca70303bc0b6813926ff04149bed23309a14dee25d80fb02454de60f981a30371313e1f88c4ea2d7039c8b55377850207a401180b6a6eb00dc1f39202a6e705840b28ea6a3a3181c33391d0a6af05949ab53718bb215042a39367014a01cc06f81cd04c94dbe2568dde8fef153c3fb8800a6cf17649b3536d809a013c94a536ba6a2380471d82d51b654da60618da2a6cf09ac9488268a6cb19e43339363875612829a6c2d1026e040a924d34d249238429b0c2d524f14d7e09e81351b7d4d7618b81eaa6b7480c39c8104a6b303549a0535782c635e29aac0c926a7020c04c52918a82151c94852ab81a603146d14d0d8a82150c68b92ab1a194d469a88db7059e36ba9a8c2d105a638129a7c43b01494d360ff81f91bf94d2e01b80351c0d4d260b281611b6d4d1e06480d11afd002639a8008a67f4cfc6bc81751b6d4cfe0bb933ea68b006403080a4a6870bb49855341810e02da99fc1791acd384e7098e3703ea388a709c20303f2384a99ec1611bd94cee316905ea62f15042a19316a67304bc09a8dd7266a36fa992c52f0dc548d691a84d0a62f4c5c99293378b26166c5745335828203cc087530b8a82151c98553339c8238f420f8d74a6630084052532f8a9637b2996c049008a374a995c66f0cf2150c2a283d309954c9e99393298d8a1b1c72153279c8a1b2474353258a82150c991caf30b1a2baa990c5410a8e084c0e642a985521922095d2fb0255218e42f886300f94c7e21a931d87ee0f0298dc2a30432191298cce111b860b4c72253178a82150c98acaed15f6162c57a53138872126a988ce8d02ce37ea987c1671d194c3674086351c6d4c2e10881cca61339d474284ad1bb54c1e14e8644a60b113c10d50f98d2e43e2261c3f5098546968d284d0a6070ccc8fe84d4a6031e9c3ee51fb8c06456a261c20d23f512f625e84c30cfd4bfe10581eaa5fb06940e452fb8d22141a97cc0df22ed4bde0a3810e8f83161c3e08580a3b7159c109915a9f773b6c0b48fba904b19f48ed42338bba08c41198824a5eb0de451fca6f147e29b437c8a6aa5e7150c35b91e2a5e3128421f849ea3c711ec8f144fb980613ac27d52ef86ce1c2a326d1b90c9719342e2864aa5db17ec23386428e1b14ec38652eb828a049a8edc4e7081e476a916d23924594ba63018268a5cf1a5c0e392d986d60bda3c8c51f0f2129a628f8292947f1a4451f8a6916ef17e43e84a678b4218843214a5b8c46214251fcb770a0e297c2f38a6b25b20d2c3e886070bfe28fc533859b06ce) (ReplayFast.packedGroup 6 0x8400d80271c5238ac0c08ee3252e0a1406e8f5f029645dc05290b30d9613543eb87dd0e7e480c08b80c706020b14861882903ce10bc8d4432380520f42136c0c71ebd0916070934e8473020c9d9415f818e4a6a08cc7ab1f8502567e187ab218a046413680951f8601740758013020a1ccc39c87590f5e08e4122841302be42fc1f3937525660ecc1d790c10a9200341fa917d098616c484b856903b6077413782c520aa030c9a08f5e858b050c0a5913c848b3f0c04a826d023208e4998424187f6180c31d85b48473017407580bf01c24854861415f81d6041439e87e104da017400d8439218648541f580bf01a213449029055094e050c80884ad189e430208ccfc3012a09b47718119218a04e412280eb00ba00a411c824102be4d6c1f083d12181091602e80eb07b60fec2bc935a848302547e18119218a19ac3348239273e046c07e423981d604e4082873904da017401480bf242a4dd486190bf0ab216d423583c082333f0c3d58ee3023202fc0afc0c11ebe008405c41199dc602540758fc3020a1ce439287330e8a1cfc1368119211600cc02e80210036004c01380291c4e38a4715935b07b615dc20990c5242a0f9c1f090bf21820f048f6849f0aaa13a419191990cfe404416292350106425c04c81a3048208e40078401084a09143dd879d073e11dc23c811717e2057a2bfc41307b615241d683c1217d15de07581050e721c949d8455b81b602e2191c57707a509b6022857f202106ee39d8793066906de070843b252616e204acfc3012a058482a40959f86156c94690110232422c04a939f218a039486180bf025a0114019805d01d60fac9018739020e0b4c1c690b2812b3f0c08c855b251a40448c48ee30302431c0968045211600cc02e80eb0296431485982d3020e1ce43aa8095036e06ec93c800d0a92425c13684c3218109b61f08322812b017404a920307d614bc861426384c617341365189825a422c02e80eb0042006c013828501ba45dc0a585b9046e4314859822505a6041c39987390e7e1d5493c909703ce4624180857b25524302946c01b02c205a482a8ee302860a122adc07507b60fd41fd83f92182430c86290bf0272094221ac44f277d0946019805d004205a47719297014a3d7c209928c82333f0c019805d0042006c1289011086a046482a81430f56156c0b4816d1dc6431c14280dd252e029421d93ad07ea3d7c20990c3217e4304946c0c71855156e7e1825120221eac2bf811920aa050c21a805d01d6008400d80130ab64d6c85f80bf00fa45f41fd90c121864ab4066841327711eae09c90c48aff009c0148049008e4a348609097023e0fd42bd83d48ab70944808811920aa050c21a8fc300ba03ac00d8e291c5615fc90290c1017e01249ad41199f8609448088161026a10d402e80eb0036004c013855b0f56430c1fd807d02324a349ad929f8192030c94dd3a91dc54a360248047218248d484b47ab8ab610d47e1874181a2058409a805d01d600849ad8043277d156e7e182512022058409a843500ba03ac0148075017e4d6c024818921824a7486444359c5238ac18d90c10afe156c85f42519c5238ac21a90c10afe42fc128855b87ce4312128ce2b1c5210d4860857f217e0fd47e190c5251a15242ad825121661d042a483f5025a03ac014929b07661eac3d687b10e7e1f6439e844307a2129c08b832d09a94a6e1fa80210052104c0528ee3083e4a6c8614741825a0114019805d01d6006c05f805f26b61ec43a083b284a3009c0e4854907ea04b4022803300ba03ac00d825100be4d6c3d883b308264a7c3a0d2bf0e82415295fc071050a0394771841f21854a7e096805d0042004c8be80a502963b8c95f905484a30fd400980291c5238ac05f917d0296415406480d11dc6430c12892c1087a4a6a2add28d0ab615247e18e2b1c5210d4860857f217e04b4022803300ba008400982cd0582071c22182f90e721ebc90183b3017e104c8be80a702963b8c0649054a51b10d48608111004e0734160928d05f219a407e528d804e07341fa80291c5238ac2d8857705be121c1e852238042006c0098027251915fe1fa80210036004c013855d23da07341608699253e19fa21acfc3025a0114019805d01d6008400d8013004e00a418d90c5016242fc1fc855d272647b40e682cd0d32041c24f92f10e7210d477192030af3033486140b1895a04b4022803300ba0084013839b0646110c16681cd0a920ec43d587ad0f6602c43894323895a011402e80210e661ce43d9920301630f2405f80b1277d0c6e1f090c481eb1ae42d8405d80ba42cc10290cb03fa422c0fb909703e2009c7148e2b063603d42bc832303d50c6e02e831b0aeb0b048c6431b8036004c013802123da01748598205219607f484581f127ad0c662ba81e90c4a16ca02ed223219607fc845802703e201740e481cd0c060c640fc909703ce08941348e7900420d0c03880a480bb07c418c80272446432c0fc909703d607fc845801b002600848f6805901d638a471582cd02160b7c7e1857f020e430439e87e1218a0c6c808805d00b24f72911c01b0026009c01091ed063207c47148e2b26fa3f0c91190c107ea48d484b81f321164f5c34c82df0aee4b3c2d853d7839a4a8c967537d82164f5a911c31b20224df416690c5095a07c418c831b2022)) (q (ReplayFast.packedGroup 6 0x1d162ae81cc8e8303bc09c816d02091cfe102872f827e48e2217c13f085d1c9631682988aff17142ea82648af3085c8b5457781ce085c32082ae891703849d24479857e00b2235c02b039510962f8840309d6109221ac143242d100615b830b24222f4a1e6c6db1d8909f613e83c981b220c21d9c3ff08490e7e15d92d8866715142a186790cde1314191c3f307a50c6e18d8ce50a26342a18dc5190a1e33c2162c143058a048c24584de858b050c136d37b09c906de241852509bd046624484e4814f027c02ec22b012100367c89129089e447a003c14506260482001d0c5001a0464003901101e63f0c001807700ba03ac05390c1095243240db81050e761e4c9e28301067642cc19992c70d8a0b4c8658213211506de003901101e63f0c0b0816d058a4152053c00d094e06da006c119000e40440798fc3000603ac053800d2196084c10c908b2166431416981070e7a1f840afc6c909a9003600690bf02be43140538119000e40440798fc301d64dfa128c5f70ac1057e003901101e63f0c0018073004205b40b490c7064e3b8a006c00d000e404486280f31f86029c08c8033000601740758211040e42cc84b86cb008e057a006c007202238ac00690c101f238a412884bd218a03cc7e180032116152c136820b21660bd436582d30d2a2ffa136c007202243140798fc3014e0464019805d01d6425c023826d02bf0e7c26a816102be1f7482a8f5f24060ecc235426d8d8a4312128c00d218206de001807b0645046e33184a0814f029c86583ef2189029e01480072022046c8618057023203cc7e1800300e601740758021041a084c10c9097211642cc16990c5020e1ce4392875524f24de411b857f27a20f9c77190bf0872029a006c31b0232001c80880f31f86000c039802104da425c103800d02c205b40b49055218e3b8c9d681b7217e0944861400d800e40440798fc3000609b484b820b2166081c84582d3041a432c08c805d04961ccc39c873d0f661d543f08401219210d41e683c9001a06e42c684d5218910d600180730042114c9df4401800e40440798fc3006601740248119000609b484b82072116082c859824b0e72480c0398021253e415420084350a5a430a200c007202203cc7e1805d02321ce439d87930eaa1ccc3d9800304da425c10590b3040e422c169820d21960f341e4800d0372163419a426d800601cc010826d277d057e003901101e63f0c0b4815e84db000c039802104da10d422990c3219214b40c3905484db001c8088049023203cc7e1803300ba03ac136800d07921ed43d987350e12030c0639055218604141d9c007202203cc7e1816d076509b60248119000e40440798fc30066000c039805d004211e41e683c90ad60e6c86590bf0426086484590b30802480c38a87390eae092c136855982d23b8a200c00300e6008406380c1080111e60039011010a012408c80f31f8600cc001807300ba03ac01087b50f661c1c384839b018e030485f8401a1864e947714119800e40440798118875f0204060809a800f000c039800684db0b4c93c823722ed025621e80a48007000c04a905501e60614808411b87d6431204ac003028e02549cf80f32022035c0c88f5e8163480c3ee814a812b000c079901100ea001e0108191277d000e02e80eb0042006c0098fc3006602548658119218a0fbc058811b04da050c00190c301ca4f3403e90bf07e643040248c2b26b6104c0b493b8800709b408d80b1012a432c86283ef02323f0c019805d01d600840138003251a05a40b680751dc6431c9e39297064e104c7af90bf0086480c38987390f5a0ebc0834003816209b40a1811b012a432c86283ef02323f0c02e80eb0042006c009935b020a01240218003000e1ce48608f5f0e4a1ebc06b807d07e242fc9d993c884db046c04a90cb218a0fbc08c8fc300ba41540b09396823702fc058801b0026046c03e8143253e41520afd2971dc5046e08d815e82971b1426c411b823643040588095219643141f7811900ba008401383f7217e0e6c1368ee3271a1ecc20083cb0ad6052c84b8301062e42cc365930288030084862811b218209b477184a921924a5c7af80c30a5a4152136c0bf01824efa08dc0bf01620084200811b273e0fcc86180b904d911ae06390c2885f1b2c26c4401817e025486590c507de3f0c014840120aa1d049ea90c2880302c405f8143085e4e7a058c095219643141f781191f860174075802920220114058935b0802129c25690c107a210be1f9815f82be430a200c3ef0d8a0e7e082923309a9052e2b4856b276902c68088045012a432c86283ef02323f0c019805d01d6009c0a590c1095a058482a80b1217e0e7c05f80dd01ae039431487091dc63d7c861872f0f661cfc2279299079a045c137856b06024eaa058d0c5095a025486583ef02323f0c1cd80b12116152c1d887ad0fb24f0a1cfcfc300420e7c86193a51dc606041d9c52f218d0e7e04a90cb218a04647e183ef00ba0e7a0a5d0110042052c03a83f307e2430c85f93bb02be43147e18045012a432c1f781190066017401392030e261ce43d68443075f0ecc16685490a960734845439f808a00cc8d2815f819a057a0a5d0111f86058482a814b032643220a5c323094e40440a582c58a56431a0a5c045012a432c86283ef02323f0c019805d01d6) (ReplayFast.packedGroup 6 0x48faa31c6fd1a69518630d85112481517e37e8b48a8bb186c28b924099c70d141b94b9b99c62e6c920545ba63619142d29218973718745cd5459844a0a2aa2bc5cb0ba61912a2ad3a70515514e0398071068509662fd8bec849b093412c85de9737186c5cd5451844a4e142fe862517da48fc132927b042648628d0d1a10731513e233864aa89b18842c24581989e16121e7c5a30d6e18841e78580a8970e6414f8382a85f50bc95d8a84a3d30a3c8f452e984524ba2a24c6b70991511e0a08124a88b02cc8ce51f7865a47daa21d167103d50c6a1886e2a88316842c0543f8bfa1912607cc0f17a550f61aa90cf181f303c37054118c425042a1dc78305ad50e60598458a84314eca105437842a464aa1ac071055d50ce01f803908914916922883ca86319a426f542f86a64a3293cc2110afe49e2a16c1d70f3648a4182542ba33204a29a7d34f0fa550a69d38266a84f1a8c0eb9269284b1b1c18254238bee190a93ac21f24e950462fb9410a843075c8c7541f8da608849bec3ff26f950768e4827aa83708340f6524d83ae1a7a3c2c5e3051e473c926927685b706d48e7878505b51ba62fc84ff0dd12fb614f8beca83317bca0bc2b5069a4aec0da92b2a82b17e43745413a2ce1fd2a08c5a10c894f2620293c8a81f1754134540d88ba115a8adc5f722b5502e2fe8266a8130edc1d454078bfa09a20dbc409036d50162f187f8a80703bc94d527f841249faa00c0d701714ffe10482aea7fb199c2a0878905ed4fee94b828a86e31a4c30383710dc94fe6054808b09c94fde68593710c914fd6359867ea7e717e437142e385c619fa9f4c1b70ba64fa29f8c1611fa94fbe01e803b05f9478629d861903ae4782413c6d30f32209a9f6c6b9127d45868b08bba8b5b18942d6539d8a7610149ce53eb8cce1b929f4c52510a1209e2df8826a7cf168432353e5816614647c8538da71a112296ec6a325b94f8e3138580a7c300fc01e8566a7bf1acc26250679d9a41a420f9066a7bb119c2fd84f722af1024223465d8a76185c20287f8890b455c2b040fd80a2121425e80fc8b7f16fc32e8bd2a7b705740a78ae6a7af05a476953d187ce486a9e6c3ff0ff13e560c88f94a793187c3fc53c3809e01442c3475f83b21d0e3af8742a77f01ec0f453bb8be2100c21447ff83ae1ffa0d2c1a503d11a7e30685930d3e15ba9aac6ab0a76101428583c726aa1c729dcc07126610ece22f83b2a76b471c93453ad8bde15329d5c4110bbd4ea629d86170ff14e96241867ea73b185c40a539780f201dc2da53398b064ce42c353958fde1c6a9c9c6270d62160a9c7d1cb04ed40de1e390370e19065e8418f4f032e3fea9c6c5cb0bba09aa9c2c03d0072098a9c1c14f02ba2b928c0c5fb23014dfe35b893e88570ffc215537d8bea1fe27a4cff5032e3d229bccf411fda065c837421b889a086a832d0652062063c7965065831a062c7bd5055a0aa41947f581971e7d415682a9025031e3caa1b4c229057a0da41a448258b2609e2119c233104a0d229bbcd5b1a8a16346a844418b363552218c4310882177a831d06302c63bc29bac08901494dc606f80aaa6cf17142e984449f4f4d9c0b681671f4d4d9e82c81611f8d43c67e781691de1408687e9021096243c29b0c5931a85476e8ed85b322b515c630b83c7206e15c29aac7d509714d3e8d88570a6730fd42da531b854e4c0e2fe8648a603088c15b81d7060a09d4973c7750f154b4633192d0a5b302f40468348a1834304093814105f13d9e2918f66a5af16240d785eb0d12153a244c489081a137a8c3c405230e09da969c5fd257b08a4132525d83ae497495e52cf843216d2965c5ed0a7206d410f8359102a1d948a550e783ae439c963c58d24d116b611285fd0bbd07962d681e525870fd41e84a69890629a2960c09706b23b6a3fbc5e30b161fdc95e52bf8eda210290cc46d24314af62c59268a5770ad41a692d6a5671a343ce879b24761e0c2a786c705ad463e30f918e97ff085c5ff52ad84324f5a954c135272d4a8e09f9394a54304fc98151798db645e294fc1fd270930ae1ee8c2aa53b07e49c1529b826e4b1a81bc513206d0e9e02883a69067100c419473f87de1cfa94cc5c726e120e607988389fcf1ab49654c3f9fce30fa946c2b725ad425e3139096906304cc418442f87de10ba21ac04d08690e7e19b839e849704dc1254319841a0c6208cc40d02314a2e0f99360a51304f499c527f81b24dda93cc5fd263548d609a92baa467086495e522383f24b0a24cc21309311eae1fa87aa8e8b084c3a2521787ea4b02205c2132545029e20580a6a423042c91151ab84224e7218ac141062946a610992a0a3130fe49c9516b8b8e4d9a89ec16326a91c3630b870c94cf17dc533512b87e64a72894c0c12531095e1078256a23f031c94550c581a64a22860c14524fd42fe28e912a877f1a541df427f841209fa52ed2f514b942d6043938e9f0b081c96946978d2e3e12401c3f110051e2601e8788a12f1ac43e05055831606347b84479858211e2771c29d23553b1628990b49c570aec19b92e68393083c0e444d387f6190410b85b4899f133c02d84d29a1703840554ce58d2a15921ebc3f307ad2ffe8dc85b289330fe49ed44918922126433f4831895a03c408b4829a60213423d7c045026648e23d5c57b07a5)))) (q (q (q (ReplayFast.packedGroup 6 0x52ec6ae8b610be64e8467c851f1a2e2bec1af945d108e47e437084f10b2a334aa5ec11501663cb262ad0bf06ea3152a5dd4bb0ba61484970867109c152ee2909484a973083c15743d587e60f52a5bc2b50d16303aa5ac6a70a364902a59c115080152c6356942ca80b14e4a0254af87a2161aa56c5430a8216c28e5c83f2476473a1d2c5870b060e949614275868e075c8e58274a95708641a154a98426072a161c2c30d320cdc1b182f6a94f3da40c5901aa94b13c42f88f7ea74b1b649d254a386de2082a50c51d2481527e34c803d00760bea2dac5870b6a160aa4ec58d0e194e36304938ca9370d5452c54998c421f02a44c53929113b8e2fe8ee2a92f17ec233840909ee1112a4ac3630705524e1b18348a38b1dd48e2549183ce0cfc8d0548f991e0b5c623548d86ee2ebaa45c37725e9315e62b82d7194952262f78b1ea90f0e2c325465984461962900c13b033a4804198545b8c4217f49c2945a96430d4c5904ccb87fe332a863d14324a142ae8638f7904e642aa273c4e70a561392a40c21f22811aa63548c44a793088c9e44bef8bfa0a9c1b58bee8cb31b3c30d83ff0ff21e74425865917a54d3e9a784b8a06f1aac81b53e981ce11c29c3c50f180516d61fa82130b694ce67c281c12671351631e85de994344e42958232993f188c9704c9d89ee455264dc131270d322637e8d4498ff164c2c58d4898ef3cdc68a8b5b207218d480b4c69906e44fc9284c1d8d76132a597c2a7280d2a9e5978c9f18d22a9c60e8521290131a6a448ca0983b522c6508b2f193e521c63b8c9d0dfe326c52d837d18fe307408a85330a62499c2338aa7208213c46344c7798ee144c28c8c8927d231faa43c4f5290d522e5978c9f29131be464e4b2f965e4254a43caa7290305446444b2f8a121f443038b2f25f631a45bb8c9b29023284291943118fe322463b847508be2a9c419c4ed106552065bb9481193520ce2fa80971065521623e84e6a90716248e745618d2a1582a40c6fd193951fe3e2845aa8fb02a4055937124e20084038810f1f4d45a604b85f522d1287e50f9268a3e347c4054547b804201c408754798c321c6aa1dd0dd06b606d4a1d883ca8ef11d42858bbaa8531894112829d28515156a2a8268a85350a414554758a1613ea242c5f72822168424254678bf6519aa39c49d08fe0f0293cc4030ff10a8e15192788e9f07cc3a753fd8cf64ff29cec6d12739460636c9180a2c317dc8b0545d8d4e51728e7c5ef239d48ce0259232a35717e48d741a7834e46aa59ec29b16791fee2f791cf036a1feaa38c58d1a8d51be1a39221249950b615b942d068d50c629084f928da1b8ca1886630ba64b82a36c5210b8a172c26fd2e10ce2137a428c52310a12fbe1cc8649067e2fbaa35c6170e3551a62e984dea7c71ac49f14d299a52299c69844ff8812181427f9430a8cf119c324538f84464e3c1a3544b8cc20c1aa1ec5f328794f9e03c93e6a85f119c9f0c62326351bae10783988dcf181437546938d261b9a2ffc5ff27c106de27f81b684570a9c1b58697038e4b342bf881d0456122c98d541d8b42158a388c71122951bae1b686eaa7cf01c423853cd83ae50749634347856e0d1a9c4c52314b54c1e1d083c0a51b17f43129306a2c318849f34cf38d2a127a2ddc6990936127c1dd85ba99c717c49e64ccb8a7217b45f54bfd95ee295c153941097d71b4c30e82230ff12e6e34282b7065a06d495d834d28761e6a2ded4610a2245822ddc10d00f90b5e37e8b9b0df216ec37c8b9b270616545cd86f9029e0b5c27a85bd108e1e644258acd08fa2af45fe8beb14ad2ff630d8899112e1bb41a28301285e507c29c853b15de2bdc270941114ce0aac29692190682512a5f7c34124312fae27285fd054e17742e9840f17de09a2305c5fd0c152c465f58b11069e294a5f5c34d06a62a02305c2a704c615fc3054bb78d221c2a5cdc2d727212cf611282648c170994949931a85af182c16b425988ce096238cc4c90d6e200a305c6f90e320d2c305928d06d6053c52b460b8e321be43d0884f029e16f685f8acc85af0b5c38c86f90dfa16ee0a78afc85af2cf416b86f90e324e0a182c47b098e132433186b71006128216bc5fd054e1be438c834b0d4611f427a811905ae2fc410e85bb0b7a088c9d084e50b2a14242e9840f24824c6c322884b08de1c5c2c4923b014a099c0d7918909361a0434a93890a9e0a2c5db42d78bfa0a9c37c871906961a8c15b879b0f421e0c914884f17d60cb434382d7060a06bc0e98bf30a12147c9208b9b0c1608945f6828b04ce119c9d34bf389ea4e825f7d31b08de02925f5c14f15092cf638c8ce2904f164c386474f83461d3c0dc47198dfa0db438c86810d0a1a1c2818bd10dc617e45fe471986de1c641b686fd16ee209c28187d117a2178459e8b4902ae294a59ec6fd282e348c0ab8aea904f2a040ab8bf68e330dbc1b687190cb651ac37e834b09f22f444138b3d17d6053c5294beb8c3613e45e886fd06960adc3698221251a519c3ce92fb26fa332a413c6d316222fbc97d8221251a186c5f5937d0f391c66a35834b056e1a8c413884706da13e48a78bd10b96105438c86fd0d462cf45f947198c3649042848718967b1bf415b8b3d28d233ca5f9cbf328ba2fbaa35c5f9229d51a69469467836a17bc95954658bf2) (ReplayFast.packedGroup 6 0xd228dec5430a8216ac10c91bca9830d5c59b42c5858a32b41af8aae858b0d541a98b04813f027c5bb82c4a8671db41245413a39e504c95d53bba8662a1a8d3c163234d4c6610c94bea463085ca5652098a82151ca664d4d9c1635bc20f8e06813f027c6a68219058a46f62e785c7297e0e2c3244d4d813e0b146a685cf0b8e48226a6c09f1a9a0b142ec867b0a8239849dd930b1c220d248de92312632304a918d4c1246146f62ec85c7237953061ad835517cd4eee19b809ea54315042a1821925414c4e97883c0a5430fe42d8529f895e2332900cd6b1bca08ec6f051a782d236b2161c6c9234d027e04f838f013e530416285cf0cf219ec2e386670712192432282f729aa4cd4297849e813f027c1614cf58b9e19e42a085c70a8a199ca33864906660fec2948ba085870b0c95094c1058a173c33d85c70cce33d417d8387037a1924a6a83fb062a129ca5681f10b9e171c1628649046e0c0498993bb253e536411d80cb24023782a6ccde5019248060b19200a53f35bc6b58d8102761b2494f87df099d4eee71293bb1c014c4e2e786790b8e199c9fb843b26254eee11d8d74a62307f41008dfe99eb0b0c11b92a106ea0dca1cfc5430a8e33d2161d4c1013e0e7c58b8a590586053c59b439f8cce0e7c1ba8f7f97ce053c543409f86ea027c687ccad029e2c1267ac2ab053e07a204fc2c50b9e536498d809f06f62e340a78a6e813f17642e394c1058a0a9c13380931a9a150422e809f19322abc2f58cf509d210ec7bf8c71107e1ef49dd84f5192133d655782cd0cf2199c98894d5266a127a04fc5d90b8e530416282a704ce00e49b68d4d0a82150c2a38545236e088c3ce87a1247646c442094db1a862bc4a528ccd0876027c988802d19ea535408f870d1a1d536e34582cd25420d2c6a682c50b9e19e42e386670bd61534a5b83ab09d21914a6a93350945536616683732541534e1fd8644a54353049b68d4d058a19e433d85410cce0bdc1ba8399252a0aac153829f055a4a845ac8b6b162e2c3459b85eb26d6088c1a88141296e3984274920509354a861628399252a0dd4a60936d0602534c9b5803b062a050425391b907b64a841ad834d19594a867028e3b1caa07f436492a0a9a7199ca60867b05ee3534162830118262f9c1aa8e611c0a37ac71d864103fa3944068814f2401530616285410a8e530410782a70395530616285cf0b8e06f410994c0a6530dac1cc42998402033c14c515188720f026a6c5411a9a352ca6c93289a9b53642c485431a9a4c9c6ab4d4da9b245446a6858d058a19ec2a085430a8e199c15582a70396534c1ba838719560bdc1aa924b182145462c482c5037b173c2e38644813b47542e38545037a02748a854d98b120b14921c5cf0b8e490aa6bc35b2495534e5b4858d16bd4cbe28083c09a9b15042a18d4d1ab216346b052958a86151c13f92949a8f4cbc6f042c58b8e1f4416294c51a8e4c9c6b053eb81e6021c8ea538b8b8e4faa6a3c2c51a8e15042e385430cce0cdc2d593612716304c37291d1162e4c2c708866707224c3471b823b1b12141c685538b870a4e2aa19ca59036a2bc29c5c5430a8216ac6a39361066e4c2c70882c50b8e199c98786e5263335340da8b6aa61f17642e3838b04c9105637f8caa858b351c2a085432716534c162833b066e0cf42d5930f0a82151420a807503420f042809310882b175c33c84151b86125480e8e8d09ca4e7c27884ef0776331a987c6dd290110560b581611cc20e4c6fd42c5858a534c9c58d470cf215042a185470a8a199c2d59319093e1054280930f03994c6699a92951bbe0dec1e2807300ee043c01080b7032236aa20ac6dd263250ca162d4d30cf219ec2a085470a8a199c20a82c505f60be424f836b0a02072c987c07b078110562a185410b564e2c6a385470cce4a541bd827f264e07a45e58e37040e0a3c1cf8b68858b150c2a085ab2716534c24a8e8d0dba351c2eb932729024c3c2778dfb1a76105416254d5a52a0deca68538ba6c2351a8d3c13f07ce4e2c8d354d38dba351c33c86670dfe520424d84f506ea34ec0ab8caaa9a308341e253618a864d842cd94cf8b16355a9b0c5410a864d846a542558a82151c12a94cd841e072a9aac47526a9532e33c94c98cce127a8b8c50f09f5351ea6294c906ea329c2a08d470a86354c2e386670dca357c50e858d22e23982a64c5430a8216aca6441c584020712a64c385298f4c9c50e54c58a82150c2d554c39cc21b948b88d5ea1270b441699092a74715049d14785843e1e12a60c649297f0feca564d1188f61a446884c11982230042c68c06a9772c0c578858d15f1520658186ff160950ce60986ff18214f0e37c86fb14394e8e23d869522b1078e01581e307a54b9e44b8359124149161ad835f10c5467e92286e0a23b189c35893c29abb11d42de4d5b8be65202699c03d2745345e10581e68f2313d43c84cf9812e335a669c0a5015617f40444ca381e6447264ec5dd0b9a50ca62ac3670f2d302640b92e704f51e3e100878e943b28748cf8d3284eb186413a4b6186da4e4257dc367272128862f9835f0dc1287627a8b611ab62bec0a78ca3144228741b3913896c32d84651814f15f52d8623e94bb1aba33e457d8b6118aa211c8fc8369193a3024a528cd296c3288450e8b610d1630241b1913896c3)) (q (ReplayFast.packedGroup 6 0x37b25ebc04703f21c4a5dcc047008a386418b8dd096e339240bf8749033a0e5c6f64b37871e37b239bc737066929be1418087017e02da493c67b0cce095417c92908e6f1b247334701810e4be2051c08701450e9e1d38e628b1f0c8439b44638186033c6cb439f8b9e171c1cf846329a219122a7d3c319123522231c5c7247e2fb41a2c20d297d0b162c6858b143906f63188a1c835f0d140c281871b1d027e231809f0a8206bc6268d530b9e176433d85c70cce06f43728c5f058a191432494bf0426099417b8b2329ae2f5a0dec09f035e31740de82c50a9e317a0dec34b013e15040d78c4d18ba1a1423185cf0cf2171c2a28667037a19241fd854f18be119c61883c1187233d424d84f5188251d4624454f813e15040d78c4d23a20db41b38b2317ae50646124463835e0e1c04f86670b8e1b9462f85411aa619ec2a38c5d237a0b1415382ab1646072c1ad82f717ad0b1604f8c5d0dfe31620d7c1af070e0b1220ac5430a8e08240f541af8bb2173c38082c5013e06bc1458389124e1cdc6d581871bf506be162858f0e0206bc23183770712153c20a858f058a354c04f867b0a82199c1b990b505f6328c59b8aaf15e229649ed868914de50f259bc14f166e48040c281631ad1153e16287010b1e06bc23185d90b8e2dc2231c3770712249c231836b1efd118e2e785410b8e151c0e794a905e219146fd90b51b86537ca6e44158e02163c1bb8d0e868b37140c88d90835f0d14380858f013e173c2ec81af05161cdc1bb81bd195a105465341af858a163c3808345059a0d2c2ec85410b8e0ddc4938cad19322abc1b9868b0bd60544648846309d21b8441f923b0a9e06bc5b8d29704cd0d1638082c5029e0d14166858f013e0dcca6e85cf0b8e1914a3393210e6e50a25b4c32d143929be2748462924f171c2c4923f26c11c06162809f0e020d941c147818442303a380c7811bfa354c2a0892716e21c04700832d1795249e162809f29291e066fe8b0d0b1e2f342a08bb90bd61a24162834b0a8e073c1b18b8d14de0adc1108c0f09d213bc2318bb08b1f0b141b6858e8e032ee40da8b0c8b1f163c6a982c50712379c2a091d10a8e073c1c38dfd0a861c042d593611c891c066a98e011c4a07ec06786dd0c5a0a5c3c088110e01163e1628367058a3dfc159832d06960e1c1c4854723a215040e7809f0b9e17641c1858f0b121cdc14590b516d21504900892719322abc34685ef036a0b6c5e0c1751add249e2a09413029e2bc239bc5430a8e08340f5458f8a82171c91f8cab1a962da49b09412858b37f45e082c51aa6027c33d86671822373c2c78ca305f1163e6038b711c2e38a42c780c50196366c94b8d788b1f354c71d8c0716e230446e78e171c5208042a08c010b1e1df414b862d0b165314730458f9aa638ec5b88e171c52080404f8ca31b6e04dc49389230a821cdc2c792391cc20f6ca56810700ee03ac0904e178a82300414f94c529b230322c7c9231802163c91c4c11980e354c71d809f0cf615042a185470cce0c0c70b81eb22ea083417b8c111cc1301e6a9809f0a86151c6038e1703d607bc143917500ee366c9b584dd0322373a603cd531c760b3404f85410a8e0c0c6e78c07024201dc0a081cd26a1301e1668d531c7615042a185470a8a03cc9a89321039a398403d856b07a63932162c2c51bfa4e2c60383771ab3350c6098be706ae2a1a6a1cd4306ba0d3c6564d43960a0d445574c07979a2dc41ae8a6e858b37f46a9867b0cce0bdc60386670b8e350c6ac82c506ae0d4c3728b6a858b0b14586835f16c22f32162c6670b8e0ddc59b86e5058935666ac8aaf24970ddc53752439b8e377c2b58dd29ab3350ca4d86670b8e1b945824d43813e150c3338d530cf60bdc8ba82f9293e173c2ec85c70a8e15148e88d4304d20d246ac828b010e042c0164d59979a2e341ab8a6e9a87474414d82a7179a2f1e5e386ff1795301e04f854322ea173c2ec85410a8e019402588fd03960a6c1454bc18a864e2c6ac8dfd1782354c04f867b0cce490c71d930f180e0be49fe8ca328a9301e2a18b5f0a82350c2a381cf2496301a987c543013e173c2ec85c705360994134917527f5490e2a1837724862a9a6fec5430a8e027c13781ef0bb219ec98794c30692027c2a0854706c60d941c481cf1bfa4eec6f181611b62328ca66c1851b8d530ea61930f0a82150c2a381d71a8653341b183650712301c57c81cf16be06d46ff8de104e6058c6c990b51add530e98785d90cf60e1c1a454559b9e0c0c70b530f813e09bc1c1524386ae2be28dece3b0d923952711c2c514b1355e35686192601354e1c28d53237a199c9219361013e4bfc71185c70a861b949878d570dfe356462f81d71799355e6ab8c5d03ae2f2a987d1bd1cc2027c97f8377058a4c3c280945516d21bfc5b554558b9e17642e3829b28a94c3e8de8e610cf2199c24f8e8d26861b7c9878b6a9aa746f4333924326c2027c97f8e230b8e150c6a98c5903ae2f1c1bb8ca7070a530aa6fc1751b115376a408afea48746f492154d98b163982a38d4d91bdd4d869b085410a862874a388d52a50f4a1c1f783ed1cf54a1e9438e86a9b70f8c1f08e86a63f15042a2931ea9b3378c2b58dfa87d30fa41f78e66a5ff150c2a392fe9a8f351c6fd5331a03a140499854d58b8e1f42a66c5d90cf6) (ReplayFast.packedGroup 6 0xe3c71d864907b638a20dec0ad000a175c33c81bd04be2cdc6f882ef1bea13940b9816d1bd636b42288def089e053c0a881af18ea0d8c99a44518a86200a177cb37092a1cdc229425f9ad6469c0b884951be906f600281bd04be12541c482ef02d605a46bc42ef9ace05bc6db425f815a00fc2a1880304be019c1fc83f729964a0407985c70b9e190c5b886790cde132c73984511d05097e33c80ad007e199c24f825f00ca4a0407982ee977312b48d242ef85de2dc60b883bb832235a2177c1911bb1097e33c8667093e171c2eb85410a8a0f0422380e500e2150c40184e5007e10d4612807d2656097c7398e831bb212b460889b902ae258212fc04f02e605c46bc8d691afa36046b882eb095a35d49b68303126901c601f86790a82151403c807700c601c41dd83c0837b00142a1880304be001429586790bae13940de8b7105de2ee21ddc5bb18490bbe61880dd0cf217642e386670776127c0a386e318724c9c9a18393072e16e401082ef067e043a61cccff09de33b2618c5cf0a82171c2a18c309773173c2a085c70a862ee4618c3f9246246542d54c258cf2199c1dd849f028e4e7c0874bb9837a2ee2608c5d90cf6524a5dcc6790bae13945dc4b718cf2175c27280dd0a8215141e080ab07f247445dc8b71196213bc6574bb982a23a342a0854319ce33a42c68cec96e313b42788cee84bf00140ca8b3701ba39d473f8b711cba2ee46e0803302da3a2421f87371d0a02ac747813904be096c7078e3503f618cc9824bb9966e12542984b7182d605cc6e084951d1106f659b80dd0a8215145b88bb9078202ac1fc81bd1ca205ac0b98dbd092a39f20dece7b1d02173c2e3825b0d8a38c432381bc97732cdc21f8e7d02e639445dc8e81180f0fe46004bb99cf6173c2c486c525da287431883951c612dc62a18803166e010c063844f177210fc739817302da39346dd8e7107762dc460086c51ced30062e785410b8e150c2d592310c912dc673883eb028e104c06e85410a862dc473b8c011c7e04fc26c87dd0f6e119431685af03e2084c90180351c11300610c939f27312dc62c485cf25da2dc25dcc0dd0a8215141e080ab014a01e40108bb9092a043c739817306d639325dccdbb02d60e247264b378a8215141fb91508ef739fc2278e748e934c243a484a90956374a3a4ce710962375a39bc6790a82151433383f92625114e6fd8df31be2173c2e3873688a33a346ec86c5095a3432051c45108a639ba002c3d5000a36e40518ded028e14bc7338e6507d61d2407993350242001c16683211c7a386436481f725451d260518ded0a5639ac0c98dd08e6f190c092c6c516e1028e05180051b721dec2948e651cce0fac0688b37180238f45dc81492686381c9a587491ba203cc99a82eb09a239242538165024a48b418b87368e932cdc26c84d10d8a1d247364c019cce39941f586c909b12dc63178a1c966f00146dc803b0fb61d2c0ce81631af606140c38dd11b3e01349f548618cde19e4026805109951e4e02591628e93150c2a284a7095a4f4c731473b954e320c1e38c7a8e6f07cc70c470181e6475221dc43b1a150f5633c83a78cce126a081c5430a8a0f52051c13d1ccd00160518005267a040c71683a71c7a173c2e38701014600140b68e688e0314bc7328e670c920f6e31a86c91439040e1c780a3267a0012051c3a71c7a03fc10081fd1c5a249c703400587b6399405180050e7230441d38e3d026e00cc2a085470e0238b439b8e0701de040c16682d105fe4c840e78e491c3239b411b825f17ae35ec90e80988e6f001439c83a7049638f2380c3a71c7a03fc493824b1c0d028e06980d1166e38b2002c3db1cca1d5400280d3018e028c7168d9f1c320f1610482810789001601983db1cca30441d38e3d026e480c0238e19000a0e9c71e85410e020bfc70382d310c11c0607f867b0a86199c16682fb25360c048ba43db874e0f6c07f867b0cce0be438080ef074e38f41ed82cd01fe19ec33382fb026e040c39a8749124e38b433ac0cf03390f6e1d380ef1c7a04dc1ed81030e761e4c33a87368133020c065809887b70e9c71e8675026e03fc01985410a86151c2a282d305a2381c7248927039a4c840e7825f1c5a01ec73682371af6032c9a983db0e451c061c48dec8ceb15042a181f1040a08047368e2d0c820fec2d743db8c520f6a1d3c3a70e0237b21d3cb711af60e9c90e8135227a309433a8c011c912dc63808b709773011c5dc92ff1c311c066038701184b03bc1d3873502d6040c16682d52616381a603c1391ccd30061c88e2c96e337b494b81871b3d1dee0c48e6a8e030e4c72446758a82151c11b823b251e381a051ce650a82151c06980c7019a38b46cf8d7b0146095c3808e491c0e08dc94543a7874e0fa618892fe874f38641f48dd1025a2dc40198047074e1c4c1c5877b1c590f6e1e98e62874f0f6c337867b0cea150c3338e6707c24cac1d343e987d20e2c71643e987d21dee0678c2487d338640fa8c01008e1dec01983e918621c4a1f4c5410a860f6c1f48c071cd930c609a8c25871a37b2600c14518023864023803304de0e2c71681f504e6367c0908021016e02fc06b80db1bda399409a871318230fac7334c07a6760a5a600c31318012dc62a0854700aa07cc0fa8e071c5a095412b8b711af530066e8838d030a))) (q (q (ReplayFast.packedGroup 6 0x2ee2229c049008e386a226c13d084304ec72143e3806a00c46b743db81a24da2095c033006a36ba05ace8726de39da051c5410a86333c668859b1991001e00380050146364405a812b1bf615042a283f707822cdc6b5931f1bea119c0b8931682572cdc6b580310a8215141fb83c108264c7c6fa80db009619e42a18667177e3794065812b1be6127c0b893530e461ca43d284f31bd6200c6f78049050a37840fd872f1bce0e7e10c9192850b0bc4990412b8a82151c11b94a9240102d660384528147001405a812b0146171c2e78005024a190c337852b0dee027ca6a85d70cf215042a294850a020f041f884c5036504962a085451849028e0928c070145049694b812483b318bc98641258b8e173c2eb85410a8a111c1e083f90c8607640b88d7f1b0204946c441d98b8e173c3218e7d1d1a0494741412b800a19bc2e785d70a8215141fb83c1025614b42338c11290a076205ac005016a15142a08c39180d02d600280b50b9e171c1428643073e535429593171d1a2b2c993839707264c3473086df15f90e7e33785cf0dee0e7c04f43bb87e24cba1cfd4d5016a2b2c37c8acc850b001433785cf0cf215042a283f7078204ac2968467052607620d1ca1d0df6347205ac5410a8a02d41fb83c10256068c2ca866f0b9e14b423381d986661bdc0dec09f036715042a1854f278646ec7428e8f0d8a0b146aa41a3988202d62a188030b9e175c2e394d5016a01d41fc8643262e36ac7408e77089a3a3c2958e8d252e02ec2238d8906fe108404f93c3157902d62eb85410b8e150c2a283c10a0214c422381b30b564c5c94b8daa814736ac2e385cf0c8636940928da280e31b1450e4007800a06f40388007000a02d42a1880301461dec2a081a30367171c2e78c310c85068e2d593171d02113c73b410b912a0b5c43340b5800a02d433c931f299102d60028b37015a00fc05a804d01e64a0205ac0050a86200c33c866f099615042a283f70782173c2e386670a5a1d2499284670dee027c9e18ad8800f150c401866f0cf215042a28def089e37c41fb931f166e0f046b58413006203041d787230fb6532c6f983e1000e371426584ad0f5e04cc56981f109aa1664a568dfa800f1d746b580c10062010c0038ca31bf60c045df858f1bca378c13981f503b21cbc0d18de726863782038c1bd00e200142a085430a8a02d41fb83c108a2119c6088ac7158a0b1473b40b5800a150c4018541000a02d41fc85430b6202b42e785d9042e08347178e1b051609cc53040b588a239dc2e785410b8e150c0d94071837a00142e785410b8e150c085873f00e202d474081b3958e1cdc56240b5850a02d41c6838f1c4902d614280b50a8215141fb83c108260ebc39180c100620f0c01f839f086a06ca1cfc04303e21cbc1c78e32850b02d42a0854507ee0f0420983af0e3e1cac894826f015a09cc98f83c30cf2199c1428b37007e150c2a381b3009a4a040798db1064207ba0d9c3f7265614b40d940b5966e36241c780b51ae50a1607f849e816b0fdc59b803f0776021410180c507c6039402180ad009a10d40a1928101d603cc6b3935b026e35d48c182111ae235bc13981a3016a488c3b0873080e30fe414280c1018a01c459b8bbf1ae50a162a0854507f20f04209839f0e460ebc60880718a8215141fc83c1015a35fc21f807110e20a1410b820d07b638c41398e1c873f15142a083f9078202b46268c59073e020460883da873f02b462c8c4d0a8215141fc83c10826010c05a87310e5a1dfc90e809b07b62cdc6b98c5d0c5a0a5c1cf81f51ae131762a083f90a8616bc82f81f1042635d46b780350e5e36021edc5410a8a0fe41e085cf0bb235fc21f887100e229841ed828498b30fe49184c4d87f209bca688c411c3a09cc9188e30977f15042a18bbe988315042a28c3987f20f04608c46729891cbe1f0872e8e7f15042a185451be20fdc98f8b37078235ac20980310102030404d87230e3e1cac05a826f0e7e53446f182731bca2efe3208bbe8e7f37ec0038df284bf0c5c97f400787c6010c33c86670e7e127c6f393431bc207fc3d78dc501e6001a085c1bd04be042c0028df50a8215146088c2587f24cba608c543158e15045628dfb0b1a2b2a085c25f08ba06f4002810b1822309461c83790a420bba61ccc25013e173c2e3866718621b8c32193c31599309674483c30cde19e474184c509522b02608c0dd0cde173c21f80ab23a22b3429586f7013e2dc637c8aca821706f412f810a83671d24560410b815a0014438803f25022dc4a658005015a1174438803f25022dc408580eb018e010c0d9852b032a3a120d9c52b1492150456283c30cde19e42a384c5158212a46e0921503e206cc0e58e0e96e30f0c337867901e6132c56084951d0612b46ec42f986aa1b82085c871000a00fc9408541158a474456685eb0d120be45b887ef107a1b841a5810b22d52dc62a08ac523a22b3434485eb0a862b1c2e785c716e10be62a08ac523a22b3434485eb0a862b1c2e785c705f20d2c370883f24762dc62a685890e6d0be62ec867b0b8e199c8b58269072e0be212fc1bd04bd1cde2c5864315910f6e106828a84bf13a433c85d709ca176433d825f06960d24177ca9f02ba2b0a12fc45d0b9e15042e3854304be0e241c384530c9216aa12fc45d0b9e171c6f58e55071a) (ReplayFast.packedGroup 6 0x28c0ba832704161c4c90e8344841707ac003813d06560c9c02f87cf075d05d6002931f092a10fc6de8dbb089e4e9c6c540a38016001498f928700fe047c22881eb000e04f4019805f24721f3c3a58175075e10fc907820b08ca18b42c980a2875f001498f93b71afd05d6003817503390d160b193b0864f00cc01a80310e56359a0f5c45304be4cb20a5c007027a07ac10584610f961f6c0a5420b800e04f4002931f1cde012404e84951b7907ae002931f000e04ae05f83db268e021c193411f800a150c4018e770092001c002800b263e3a04068813d250e12546e1809d806604aa03fc00500164c7c94380070a821514226811f013a01fc7408d8901a2125421f8dc3078200cc1f881eb1ced01fe002800b023e0274003844d263e4a1c2a08545092a01fc7208d751b66034421f803307820fc471f81eb809204ae3898735257101fe002800b263e125403f811f013a001c22692870416002c0028495263e001c0f580d107b614049d38d7e80ff173c2a085c70a8600cc0958dbf124e1b2c323807e84170014005811f013a4c7c2e785410b8e150c021820b0d9627e450786430589082e6c08da5087e4e9a0f5c0070e26017c39a87e1085e4ae46df411f83d6080c10281ff1c4a047c70041eb9c8a08040fe8e371c22047e24a8926813b001c064800500164c7c943809d023e12549548dc2823f001c0028175092a370a04ec00b000e001408f809d02ea12546d9409d800a002c98f811f000e0324018844d250e027471f80492459047e003844d000a002c98f9287023e07ac24a8dbe83d7001c0648031000a15042a286cb0776125490780491b75047e003800500164c7c2e785c702ea190c98b409d8a8215141dd409b800a1254005c00b000e058c0058725000e059c6c1407f94160b144fa400b8e52002c2a085430b5600141fb85410a8a119c1e0400b8a821514002872907ee0f04234800b000e027409e85410a8a001439483f70782104c39285430a8e026c38f807f03d607c4314811f26562d742cc932d0e5d047e333800b00fe150c2a381eb00ee19e426e849e80ff026c002872907ee15042a283c10e4a18a470980070e4a1c7c005809d027a15042a280050e520fdc1e084130cf2199c24f8543006201fa04dc00b013a1c942a08543082a047c026805110c2221443f8873248602d42568591013635f208fc00b082a001439483f70a8215141e08725007e1cdc314809b80161054003809d027a15042a280050e520fdc1e084130cf2199c24f85430062032403fcca326562d742cc84530e59002e002872907ee15042a283c10e4a001c2a1854704161cc431480c9001609fc1a28e36801700142a18803000e1c9439485410a8a00141fb83c1013a082c01f807f0c5200c41d7813d0b32114c39f92390e46002a03fc20b0cf2199c394849f009a006c031936d09aa4d0c1f1400b84160c04003809d027a15042a280050e520fdc1e084130e4a00fc2a186290016026c5ae807f2656047c8ea43af8cf2199c24f85410a8e07c49248e132686073494a804d01ce16ea005c03101360ebc0058dab1b2a4a746d047378cf215042a387368e7f082c003809d027a15042a280050e520fdc1e084130cf21c9401f85470096036c31480c90e5e1cde0f892490b760732398c20b0a86001439488030b3219e433383f7093e0a6400380cf013a04f42a085450782104c39286290e5e012443e88831126163473b472f80621cb691c8723276118a66c4834588ce4c5a14cc20303f6080470893431c89082e0028c410e5102762a08545000a1ca41fb83c1082619e4333849f0e4a001c2e785d91b0203249d887270efe082c5df8e33068a369414c809d009e49ec42d82731c3d0a660c58298868b1ca400283f7041619e4333849f0a8215141e084130e4a360400380c927621c9c3bf804b013a0d12279c21924090d160c282999946375a04ec729000a0fdc5df8e33068a387c0fa80070e4a360406486790cce127c01f866f0cf615042a392a106520a6499a80f3028252a4142809c841719e433380050e520fdc24f85410a8a0f0420987251b02001c06493b1243a11440188e87041616649418e1f17ae36042ec85c70a864a2422682eb268609ac72a8e0d047e2942105c7290e4a360422885991d0e39c40248007019200c42a08545000a0fdc1e084130cf2199c24f803f009e18a46d280db078a38cc0418203013613cc3919335041616ea314c0c90062150c2a383af0e46082c0f5818b0642375a105c1f104161134314445188a20012394c729000d1cae6b793431ae91c06026870085b71a3416d4729833614da392c005000e066c59b8536853315042a18e0d04761c9472182990c5a16aa392c5410a861c9482f43e3800e030c2a1800507ee4cac5ae85990b1e4cb459b83e30e5236246c08d691afa35bc25681ff23491ca60028b3707c6001c06185410a8a0fdc1e08413007e150c2a383af0e4648e40f89249009e07ac03e80e703164c441888dca89ab150c00283f726562d742cc932d0a8215141e084130cf2199c24f8b37000e00fc2a3934307c6135402580db005a464c03f81f1042a13cc38fc0cf019235ca279c58f09e51666a6d8e7107de39da2c7c13d025e375a279c713243a026c0c28d6889ab0f8c9968dab1b4a364c6b28d8f1b420fbc09e81ff0192)) (q (ReplayFast.packedGroup 6 0xf261cd86fd0df226445bb899a875f1a64348892087370dfc1cd839513ce2bec1d7439b86fe0e6c0ba8a2887370dfc1cd899d07771404225439b86fe0e9c501839b13ce0ddc1d7c97d02ae226a1d3c03d007e1a542fb856687370dfc1ca8a3b08fa4a7c01d803f09ea128c34c8925036a226c01c803d09e2025c76e439588fa00ec01f869107290e5e0da92c0872b13f425143459f5e05a47684327832a06447fc42e99e9a064c7934281807600f47d4904905aa417213fc03b007e1a64a4f825f8cfa128a12ad3d71f6106f62fb81bc84173a9c0b18faa83ff04ec7e641f98bd617cc45941ed926e243419689dc83d7253c490832d145d07a604b8ed883c714e440a876524ed05d60ba8a3a837b1bfc51441a9812e226a0bbc6bb0d320aec9d241758dfe28da0a5c68f0bfd036615d8337293d02360238043254a402c79b808d02ea078c76181e902ee17ec3008789037a400482180d9202e08ec45e88b50296152c81c84372065036606c93fe82ef023495281a90bee05dc0f59039008e402c0f4808d035217dc3c4900103c63b0c20f88a9131608ec2a590170c7a410a0f5c047201607a404681a90bee1e2480081e31d864a941f9863f0c764c1c80b9043206608ec2a588b48353010c79b92a5035240e406d9196835306a4821814b03d506a60d481e903c63b0c0ba808d00863cdc023900b041a15542ab90332002107c454823b202e036415741eb83d2078c76188bd1326025c44541a983d2078c761804720164a943c481bd2002410c0a589f11326152c0d49307206507a60f18ec3011a011c80592a50c1217f430181bd208607a41f981a92072052c4c941e9811a180c2fe860900863cdc9529307206607a481c80db08e107a69528047201602342fe8603037a410c30481e31d86052c20f899283c705d402193591e6d06f610683f50af616ba0d4c3f307e240e420f903282ef40cc06ac3f1260d02360218f37008e402c14380431e6e023406d903901aa3b0c06c901700e6011c80592a502ee079c0f68f85035215f42bd900104ce410c323823b029622f20bbc0431e6e02340398075008e402c9528ddd02ee078c0f49191011e02f20bbc04318963cda046d2a500863cdc6ee8047201605d4046414b829618cc80b408d816e0094011808d011e46449df83d282eb010c79b8047050e402a0a5c0431e6e011c80592a51bba376c0a5862d008e402c0218f370502082406c82af254a182431791972071052e140927f0afa0f22095c2d715310496127811280a7014c3488aac80a7014c34a8aa4823f1bfc55440538d9a014c557869914e61a0429c8aab023e2a8c0928aa906fa4e245448aa105660cb4351811508ea512a092c6ff1555047e334866309ea1484a3492e080a72aac34886f91559002600283ab0cf2199c004817700a502fe1b5810e80a702c40048053024a171c2eb8005075602fc08f8021014a1404222411f828e19ec2a085470cce047c087812b04ae0e5417b41258012014c092811f072e04ae9558d97018e38c2092d3430012014c05f85d900420e4c1cb85b88013014c004811f035d002633c805300120084122800507560e9a004c00700a602fc6f880c701a636440048de4823f00e42a385450f25028e3378679023e132a029c12b019a001c00283ab0cde19e433380530996132404e81251be1014e09580cb0182001c00283ab0cf2199c0a58175014606f402981771b8906f600285431be63694719852d0a5e026c1e287491d064a0c2118cb6814700141d5866f0b9e175c2e3844908ce1414297852909ee379437b809b0379014e06580c1000e014c02b8005014636446f28def01360f141cd84ad28e220a41e541778a5e126a0bac12b019a001c6f88dd500fe14ac0c98e7e8297150c2a283d8825704ac6c381931ad104ae0038d6b000a0eac33c8667024b14ac24d411f87e64caa058d3650009028e297807f800a0eac1ea40078192001c03f80c31aca4d1c1418d14800f001c03f8a6f07b5001e2a3807f0a8609fc06180071b4a02746d0800500fe026c6d585470a82095c6c9854b0a8636542b58d3f01361b146d5409d8a8615141914007810e01fc05f800681370fec5df407f8e3e4a5c231400b81924ae491583448013021c003c283016d0016002800b024a001c2a085430a8e02740f8809b00123a1c051820303fe07e47198e1f04ae04ac08f81e88013027403f800907d215042a38e1304ae4922004c09d001207e404d807f000e02c41f4807e82574cfc12a8bc11b5d047e2a085470396095477193168163533402c805503e215042a3825f1b6235c4924930b03960b3411b93d88013026c04e805900aa07c403f80070a82151c6e180b12616072c16682e9046e39840bb811f0012362208fc09b1b86001c005807f013a0014058930b05d239840bb85410a8e151421f82570782384c1f892ff22fe0c5c05a40b187d24922051ce8703fe383204ec005001612540518dbf000e4d7c03f845103d60014005931f1cf60344943809c814701fc002800b263e4a1c228811f000e028c209812b029607ac09e832b064e02c20a5c00b000a4c7c943807f08a2028c2098495025607ac003813d274e02740c38d8a8257001498f800707b64e9c9a340a3800a002c98f80070256002c002931f250e01fc08f8451029607ac003813d0656) (q (ReplayFast.packedGroup 6 0x1bc19686a3074e23944b4942d13da28144e9908483530e9c49d412380260fa40d4837d024506a60d481eb0102004c1f4814b12fa0dcc11183e9029628ec2f5834b007200f42fe82a71136099ca5b83e9029628ec27484f1193a26720f5c14b073623ec1be88d283530204346801306960fa41cd803b0072005401e803f00da0c0415981e7035223dc46a88f30bd60cb40f587fb113e17f41538267043a423c60741eb82960e6c47d85890b1a4e4c47441a986020204009834b07d2052c0d48a370247048c1b941a987d2052c0d48a3b12fa17ac1119263296d06a6351832d06020fa41cd80150c4606a44bc8347285a1e745cd8a150f8a231c35887c1210a4c6c1e1850908ba26cc30f943883530cb4036839b002a0c040f382b30d1a17ac09181a9036a1fec2c4858d25664e4c1a38aa6835317ac01d803f114e0f6484794b68247188c2a4839b002a005c036806f0bfa0a9c92385b10d62105a040c01306960fa40a5839b007200f4492892111a20df447f84d5010222842fe881b054e241442f8267068e1e8425788410bd61b8427484f1193a241a040c14b124a0df41f4892109aa247447f839b11a2004c1a582370be6087c211808106f22412040c6a307d22484366839b11a200ec01f8347056e1e6c60784af09d214e4017c4730945004e01c803d103a0fa40a5839b00d6004c00a806d005e28dc48e88c1145e0df41ad81e7068625241d389f7036a04847ff402f807200f440e83e9029601ac034803b002601b4037802f124a2484450837d11fe4e24091890b10be491408a8f9d02d23aea017c06d00d602041be83430d0e00bc01c803d103a0fa40099389077610dc09181a9050207ac19681ed126645c4497428180220e6c03480b70363406c0c88f6883530fa40d492e7118d06a61ad925a805f00e401e881d084600bc040c14b00d601a4036806f01020e9c5024081807200f440e814b119a0fa451d835b036a3b6c1dd81a9133900be01c803d103a108c34086670cca198c1f4839b00d601a4008806d06fa0de41a180b7005e25e4453892b11aa0d6c1968f690166256a017c39b002a004401c803d103a0de411a837d00d6004c090806d03ce188c1f4801707b200bc4a788a306a217cca5b941709d224ec2fb8c9f08964eaa017c011073601a405b83e9065a1a8c01788c7113e0d44a53909f1ed20a04139838f216500be15a86d3007600e4017803d007e0d3495d8fff1dda43947e58e39213e3da480d879b036208ec9138047010203b4859839d04e20e3c399923520b9108e33183e902960e6c00a801700de249449088d11142188c1be837911fe2414867879d095e46c49638913082f4e241e887c084eb088c13a43db8d1a468a1ecc39b0446088444f43d5a10a0ebe29183d083c717bc0f1414b87b6052c2118a23007200f41ec89cb24c20ebc27a88c7112e278c40d83d487b3052c1ed89b307b2266c2118a23074e27f42f6844d073623dc01c803d0a2e105c463881d10360d2c32c8978882f052c1ed89b307b2266c2118a23089a0e6c47b861d0d9e087c9be884b28b90ebe1ed814b07b2266c20b842314460e9c4fe839b11ee18743678449075e4b2c44b444d8a7214ec4fe845114290f661ed814b08460eec511414b8846052c5bb915f11750e561a981b50e224aea0a5c14b07b20e545bb89ee87b34bec5bb8990872b17bc29c83950d22113410f861d0d9e01ac034806d00de0f64444887723561c2c201886306960d9c3fc886b0f3a207a1ecc3950d2211341ec846902ae137448b92ef120913768d5846112dd11a64ec91ab12190f6697d8395043e187436781b525960d648a584030eca510c1ec444d87362ddc477442387d20f6c37e8a2e883715647e1441787fe26ca1f1c2d505a63bb21edc6fb2786137420b83a70d321be44fb844d089210dc34483db138e0f8c4ee4419873623ca20bc6f909ba0e6c1d38419082e23ca20cc6f90be217f448e846909e2224220bc6f9123a1be4460861d0df21b3c10f89f704930d6c2f88539036a09248a3841721ba20fc3b484190ff1105e20b84232866170a124c35b0be21fd43fe87ef102a1db441e82490836437220cc4190491137626e89910a02498226ec6f90776265a26ac6830d162472257c3a7121d11a601c803d054e207440d8267069625d410e94b688a317dc2284463807a00fc2fb856308a216249348a0c88c300ec01e869906c64572228c03d007e5072226c039007a2874460843f86d620721ecc039007a26144b1836725810f560ab897887931b243639132873700e401e83c907d210fc11b839b0d321a5422883af13fa06d41bb8979069a0f541b98eda87ab025c44b439b889a112421b843f07d20e6c1ec869d0d9e11444f189cb08ea1184490868707aa0e9c4fe8539239e1fd43d492dd056a493c4a7446187360ddc4bc82d701b2253a228c3d90df20e6a226c589089210dc21f83e907b20f241cd86f907aa278c4e5829f0a1a11d4325845d1066225a224c03b007e49b221fc3e907360f6421f84af0df2231a21fc3e907b20f541cd4437807600fc23e84f5094510be23e84f509c90fa601f803b0a0612721ecd26107b213d44ee43e38a1a13ea1edc35f11210f66448815706ee25d21e4c39b0792265c97d8501145e112c9e143c987360f2497d850108960f5637e86f91445) (ReplayFast.packedGroup 6 0x286437c8a0a848f09644738031006a188c9f09467048e22da215c031006e10aa123c28d043e091a2c8c2430dbe269c2f087b88afb17fc3b387ef0b3227ac121834b0b5e17542c8857c8b5f17fc4d3876b0f7e109c121931b0af9090e2ff89a70b5e282c37c8a190c461804233825928ce090c98d88e7051a1d9445b861f01661dbc80f4243806200d4233946726360a3412188b68c0326342788880884f00c401b845d08ce109c4c645ff941617c44c684670be622dc37c93e1143116be4d385af106e17863f18a0b0df228649c489bd28ee27542ddc47d09ea148427045af8dc21a0c5054599806a00dc34485528afb15f445b4591854e2204966835d122115f61af8880802300443804579802219322b6c011194115ae0088bee8467004411940fd802203f22b3c011243110d6008843488f3004423c456380222ffa2acc0110af115560088b128a9300448bc44dd8022203a26ac011237113060089138897300448ec44b5802247b2257c0112305128e008917c805b0044016407d802201f2239cb27167e0d5c524417b8d1205ea234c6d727e9118e33c86710cee19a4a15446188f620e2228c2a728b5113630c93cc8897185c9aa439584420e52124c6cd049111263668d5a887f04ec0ce44378da24f22211c68b28750b6e2f782da83b311740ec42f98be60be21d2c5d30749106630d94a0882f185c81b440b8a1e12d21f4c69921450f3634c83cc85ef1a6417b42fd8d320bf2046c04501190f6634c840a87ab0a9c1b292d287771b448c343b3853a51421d3c60d24b90e7635690e687371a64860430f8d9a338a17dc68d0ff50b0601b8c2a8503179c1d9427f86be0d6c543426788ea12e48ce87c50fa508760c38f3483f318945f6829f0b9a49ea0f6c6630cd2132a085c10b10d907ae81a844f207107a634c82fa837b05149bd830f0242049c260919882970aec0a541a98b4a495a04cc23d02de02620a5c6bb23c5048e00a8b011a7213b466c4015802a13c42758ae281b300c4066871481031b6c15e92f280df01d403985b280db1a8430883c70b2601ae2b6923d08a901a634e86a51a5900f6159832d07b500ee099813121f500e634c82c105f900be008804d246d005e0b4824a802b2aec2778cc28027168c32140118022004c158949f0d320e149f74013802203640f480130d1217ac1cd8017005e00e44698223181e004406c8039002e00540f483550246228a01cc02f002e07a400986890bd600e41aa8780807300ec017801703d2004c34485eb00220e6c01c803d00d21b8441b86ff22ce0d1c44f843f11dd01a600b801503d20d5c0918856807f17142ea826a807700bc00b801503d2004c34485eb073623cc1118c0f06aa048c460402f83d21b7c274801101b207a401789490dfe2504225892f09e22192017c017002a0cac0a5839b005e28dc479808129622832017c4e903d21bfc01784e903d2004434c839b11de112c21b88d909d62382017c0170d4607a400986890a721b340088699007600fc1a3802f0f35005e00a832b0022036400981eb02960e6c4be88d5125625d4351808121ce2a9a00ac01101b207a400986890bd607ac0a5839b007600f417a834b002a25f446a892b12ea005c370883f23624b1c0408aa6802f07e40084015802200f401d82f506d60d2c0f480130d1217ac1ec81f9181d004e0f5801312ea07ac009803f002225a401e92b50bee25bc37f81e8802700440a5839b00d601a401d8039002a00f401f806d00de087400b8697140a03641b5801303ce24ec17a881d051a0cac96789ef2726184c0d489ec802f08740f48011007a00fc00b92b5116603641aa893b068e0adc3ce879b236248a44fb801101b224ec0a5806d00d601a40378a05284e02044f6401783d2005c45985f711761bfc460401783d20d540f681bd03d2004434c803d007e01b403780d9002e18b437f89f70aca02042d94017837a087411181e900221a6400b89ef13ee24ec2fd8683056e2624607843709d6274200bc0110d320e6c00a8017007a00fc036806f0aca17dc2d9909708920f420dec1e90296280c0de8a36843b07a4008839b007a00fc47292b50bee23bc37f841883f313a413f41ed83d2004401e803f0bc24ad40fc41eb88c200420f4c01108c207a2009c013002107a61f4925282eb0f44a4c401386d64e12008c17506f2004493084f50a0226144ab815710dd0046008801313560fa44d986ff135d00460098011073623bc1f488f70dfe23ca091c039007a0e141c58262802301a40378013082611c4008839b016e048c01d803d03d202cc7a98f1f05aa0b4c7ba83851ed907a6059801307d2117c51185f102461a2c366861f002201a41cd80b7007e07a44b782b506a2088c8db8c0f0f3a10746ce8ce283d30de40bac14b002628a41f4814b02e906a635693008247004c48b83e912421bfc48e40818736005400b806f06fa0f5484b40138102004c035806d02460d940d4834306f20e9c0a5806b00d200e401e806d00de28dc4a988cd113628141dd832d036a07a44ce41a98026048c1b2808106960fa40a5806b00d201b4037830106fa07ac51d88cd1136087c1d38a05036a0eec4ce94a5257e452a091c14b024606a41be83a7140506a6091808100260d2c0d481ed073623cc4ba89f7068e488423141ed82960e6c035806900da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c27d489b913e226a44bcf43030e061479748938ffa225c44948a1914205b47d648a384b64dc244fc635113d22860b3872c913f18bc870489ba1aa18c48964897830e061431a8f30912718d43d747fd8ffa061c0c28f288ffb3cf40c88fe88f5f3fcc0c88f46864f1ff431987ae84ab0c9c12a472d9fbe058483b421d8e5a08749354891900a22440b086311fc1076698681d90c6238c2448cfc502c2415a402d079100921f6788816f22351f063e0887d1e71222e15e91f0911305940b381631df5221e0b081631d451a268c6868905e91d9e3b3885888f311e48c648839ff6064c841488181e6511a43fc85d05aa0b44844487d831a3e5a0f4c2bf03d11e4e02480451fe10c9e0b081631d59082e3c98327041521ee0b081631d6121de0b78ed2849f093c12e85de90e3171c2ec826890df05847e9486b8b9642da432c5c5281d20a63168864825f04bc41448699f6a05a476b4865a66e4c5242fc1691d9d217684590b305a63f0a1d4c3a9005911069e793bc863b31fc2208d408187030c18e485b840207ec7dc482990523e640988fa88187033c061431d8186034c0658ece859700cc01a80311d3d06ae9c9917b03560c741654857830a0624821440f9a8e4804207423f800a098c6b98e291c6e08fc6ff425f8cd6097a407c0cf101d1f8e3f1880e825f04d4097484183f6080482447e381a61f8a2d9c2170b6520e6027820900f920ce0218f3485fb3e1417e949083ff1cfc0ff42fd857e0bf2414c137026a04b47f5481b9036061c0c28f1290373e640c88f14902f070419f82f4902b3bac3178ee48187030c06480d11dc9030e76480cd20ad03060618f3d01823b22097c13b025e3e6a407d11f218a3d82402d0570c5e416a3fecfc90c5e3f12061c0c901863a5a3fdc7fb14661bf451e47fb8c5a4f0c37f8a388f7f04d43df47f9845e201414547e3818a3d1a2d9c5b3223a01f23f0c43923110f7e1ef91208fa3062c7c947cb818a032c74947c1831e062c82147bf827204b47fa47bb825e04f47d047b98c6a3c1a3d7c6351fc11ea633b866d028613223d2c7a5217207ec84847a583fa080484644bb8976118a3c9c20b02f24dca3c0c59b28251dee7a081911fd90c9e0b5816f1d39082e92a820a85d30ba4193818503123cda174c32705d11dbe16b8afe8edb4e4c553476183ae14641e387608ed71bf4557476790da0d5444c476588ea409ca3b45dd8d32150c35c91e4897312e48c242e38d320b8a26fc5dd0baa148426f47618166187c40b8c090f161704a3f475d85062d6a39fc139027a04fc7d4446b8aba11ac8c4446188c20c5239bc0e70c820fec23847339f0a0834076473196d202ba193c187064d1cbe03b94348e5b04440c2926a8e5718d4803472982ce05847f244fd89fa453c392c5cb275d1c8e3918ea901963f12391c0cd01a63a8a38fc04f041a01f238ec0b30ddd1c5628a851d158514362868511158108fe11f854b081d1c4603a807b055d1c06595815114891b9e31890d68d1b504c523464d804a00ac11a4647982a0acc5ec463b88ce404a207c40f0c8e2d1a207c63b16b2103c5ab86f916a9103e3268b2d09f21852206c40d081e00b2344c2bf039519360a78a4e8c7718ec323864c8cb302f405d802300e6079a326c521168d18ee31d8b5506fe2c2c8428b5106f22cb43268b5328de1bfc1a5939116ad19361bf8b0b06f22cb4111908516a2075c3568a5b168605745a38115212a10045ab8357149d191e0a88a4e8c7b0804916463b86fa2c72314c1cb067e1baa30ac3671041184e27c86928bdf1e242f791748c03084c10c81e88bff0f9c1d845ef8b42456a076c59905ee0afc0f3409581da4d32044c08901291786022883107c2403a2d7c63501a611922ccc2bb05ed16460198135019e1c222bec20f05ed154e10f871c8aa30db454042078fa2171437b41a5840e06920f0c1e10b4a4fb2215c4d50c91109e2fb8648877f1b4493c43a9896a0ea216dc2b321e9090e2a8824313ea0efc4e28427146a26b416d8f8d13290b6e16d8a2d0d4a10ac3dc913f0831109e16d8a2d0d9a14ec1be8f67271226b44a388f1143a0de40eb85e512e6057411189db231e29a44ca43bf848615444fa89ad084e26541df8e7913b6162420b44278c2e0b6c51686cd0a7617c41ff842b0f761ee43de91c7102a20fc3868589111e529448d90f9084e22fa215c5f1085613c4447455184860b6c51685eb0b321fd489f855112e6053c447455186ea0de44a38a35217e26b2213c221043e25cc1bb88f085b700c401a80371a9e27d416d89950a0a1b9c3cb94a312360d2c1b388bf228e25cc2f787fd044250ca16dcd4f13ea17b421389db09f2528c45f84f90d2650c45bb939115f60d2c3c882da884f353c4fa85ed0d224e4457d8b6123be0d2c44788bf006a00dc27691690fde154c0ab890285b700cc2be85910aa2109c4918a2705b628022c8c03312be26ec48482db138115f6019888710d2217443d82db8b160ad416d45518c2a1b3c29d8035084e08848a587670eca1fbc40a83ff134a154c48a8035006e162c2a844279206259c4b685530b161fd43f9870d12b1090e50582431426109c50c86fd16ee281a2a9c035006e1a342a942438486281c37d8a19084f22040a7824786f22a9a121c9a70bfe090c36f859108562634213857d048e) (ReplayFast.packedGroup 6 0x283e66a93c319ad28369e18a1d299e352a505c3eb241a135a503c6c510d1246e325864907ea18841e9487b870e082a1a2c91b068921a643d8868940b17349124a0382c23e7a500c69127e527f60b18f0893f32c3459181d716bd27c697d89d293cf037c4f844cb88f6279a24dc4cb01aa126a4fbc16f02d63a924fac16b02de3ac20b2c16502de3aca4f8c12526e9022607080888a9313244a9867d0a91271e875816f1de1261606280d31ee91efe0a494aa8f771eec3df44098bae1022437c86f1d8d254e3318669099124964e38efa911343c40b8816d1d4921de43b888902e6254a3dfc7bf124a04cc7cc411b88f6046c8fa491b82c2058c755486f82c2058c750473f930a21ba09ac1350e7e27c21acd3f120d50d3e1ac834f123527c6830813702763eba4f7c04500863cb20b4cef902d23f524f6c04700863d5a437c86f20d127ae9ab8dea852b3f4c0b48ef684770a5411d8fba834f069c1a449dda3a227724c2c16502d63eb240ac9851029279e99a84c893c7058478d44d787d6135a4eec2290c0e219443585de93b34454256903093ab3f640b48efc824b037c0928432938f05a47eb49bb828e40624d5c765154d246e1ab891a86b30d3c4d58be4869f0d641a7835d166912c64e38b4e84ff26ec13f835d162d12a625484b12059274e054947b015527464e8816702c63b9a4e8d05902e23b224e5d06302ce05c476549c7812e331a1dfc53b0c320efa4e2c6830d162fd232dc211005d195e66a86fd19b116f610f84050da216f432b865b228651822dec4050da22eec2de87e90caa2c7a4e0c5f3163d26f669e86fd1a71111e23385fb088d26ee609835916d526cea0c8bf6935f2d2c1ca8d24863b0c749bb49ad979a2f1437e8bc893570d3c1a98b14934f518c69c49a58df233b24cec6f918d9266e37c8cba932f0a34a1f499580fa13540d4430f861e1e724c9d10b220e12ac814499199f61bf467f498d99fa1bfc68048199a6e1bfc69d4437886e20623b2c4750d42142c1e38bbb0eca1fa48d886c50e1911de29e8477244d262e20291bf28ed26262cd91ce80d70f1c0354979a3ae1c322eec6d908fa177243fc87f12f110c60559177128e10cc21885fb011611124c2c16502d63ed240ac81520e125f69a48dea91ef189414e9302903f23dc40f49799f5205a476549759dda05a47e544098db2172c2e9840926e925ce0c98fec92df345c8d049258f761efc7d7477f854e50fa393c699124a50aa31fd47323dd0f8e01980311d4d0a5675383e31db5074610981d08133032c04c823d0e4e1dfc14a46398196080439045a98b52169c03e427d8e2e18fc31c827c8e4308f4390809892db12741fb90ae92d30fe438f49678ab600949ea4963808e010c7ae431f81f20c7c094495f830e0614796495b84522cba4acc62112af1264325495382e23b32460c24d1181253e24e91ef07470e8c98e4949929229524a3c0e1128e342a4a4ca530dfa29624a3c11308792506338849a927711f42ca93f8869b2ab4542834d14ad24de5548afd06aa294a499cb11155124be5888b3106b22f82495cb0504fe2962493cd4317ce0d5c60949258d324792491c20f00f924867778ebf06063b7a48ec67106511f460e990bc867b1f4481f433b867a0cec03e491b86be2c3a48bc35506b629ca095caad02562c0248ac8051082080443f476f8ede2872489cdf702c636123b7caa90ede2a52095c12b1609244635b9498921f243c7d981691da907d610181fb03ea421a487c16102c63aba486c5cf0b8e3004321490b8c464c0a484cf95208123a606a916110050b0644b82c111d1241e483905901963b4a483c0cf01923b9a482cd39291e34f2481c04b009a06ba47fcc8b17560d1c62148fb8b96174c32448f7a29a4942479cdfb030a377a478d41915e123be3d983ca91d33d140c88ff091cf061c0c48da8918f41949bc444b8da2112a45ed0b1118d07fe0cd88bc826b04d40ff465d8da219722b8c5132889110e3558570825b04b4221481786d6205a3ddc1350f7511ae109846a880f101ca0448e5838e4ce207ec02701f90eee30f83ba80d7185c03548e18d16467a46cc04900863e0246ac94b22c91b9e8da86e7225d2106420904703fa414a085c10b1139143646a850d1586145c56848d595b62b9c2858ace919b4a5c46648d3826a0412466c8cd02ce05c476a48d191a2234c0b981651f61234e0b588d191a23eac0b38fd691a305b40b0906c8e532344394816d1f6523467f281612101233678781632101231e7c281ef057e0bda460c20f03a11a267eb8fcf059e3ef2206c40d275d095612a88bd02e205b474e41d18d12074245fc14f02a2323a3dcc89b02e21ee2448c35504e9220e5668ad9082e2bda3e0c1851d75065e3e0819690af13c42768c468f97215c44140c18f96030243fc16302c23a9242fc85f02c2058c754485f90be3eb242ec87f10b9221e3178635219520164439148864f20144488161064d21fe43f8fc1059e3eda45ec16704a91f2e06787ca91774e0c55648b782d205b40b58efa901f182413447e3901e1f8a3d7c7af030e061479848b59e9e06447fd48b39ebe064480845b381be16ca454d02b03223dd2453cabd08be2b32450c0bd0cb20094a57472d9f4e18d4450872c90ef222443b906c902b05940b08fda8f73205431887b8913f)) (q (ReplayFast.packedGroup 6 0x149a0d3c3d5054e0d9411481a707311056086814c85af34dc62182d719150f961be8a94864f434c27a84e9064e0f9457281cf0a6a148c56688a715b251dc3f487c506fe3b1453643dd8a460f721f2c4f507ca103e37f8ae287cb073c29a85090a461bfc1e243dd956251dc55943c595762b2c56b845f18061fa43e28ec506fe29aa193c32709ea054469c83c50dfa34f21e2c379075b053c647432782a20c9a1cdc6ff0df634ea193c4f50dfe0c9c199c14f19190c9e37f86fb06f234ea18fc151226d0bee0ab8ca68587054469e4299800a1b6c1e69018850b13d4293853484d30acc17d418fa7b62aba0c6c2691e92063c0c68f3284d3428483e42678eba1eba12bca0706890916065890e847b0c9c11e8815114621a211fc385102908f631783270e7e228c42f4239831225ca0fdcec302c63fe20f9c14f1955073e0e78a1d15fe1be457e41cf84ae52020d9c69d0d4e2b5a0d7c51d19c1068e1b4888a81974e9c06582e8827b147428d8ac08277183c30d8ac8820709749b840cd8fc61ebc44b889307ca04ea065c127277204a2008c3e5002102d618f839a81630d944ad40a381a61caa04fc0370585027609985e0813718a40e740878a16099a03fc6ab269d01c606587208023107c06693b3243e1192004c8ef0e11001603f850300220014033866f0b9e14bc29586f7121a1fec004401192060012004c8611616014402685410a86270c4f98a09058a02d2003caa714a20d5457b4005802214bc29480070136039c058800908da0a9ca1b84d52412108499381410009002600885c70cce002437280070136173c33785290dee027c19984f5036500261c38006800b026c00280370a8600240519295020610541e287492492344c9e89282800f004429780b1000e29bc1cc80110a5e02c400385c7013a0f742e7864514de14a419983150509001e2e7866f0a521bdc04f852f000a00dc1d585d90a82171c2a186670b56021c00381a30dca09a41cc9343047e103c0d793c3053201c418e8e871b120f9c09e823d119248b20d1c5030b9e19bc29486f70a8615042d5809f034613dc19981b28347150c2a085ab0a5e14a404385cf0cde1bdc1c293270842001c04f8005006e068c17881fb2786153c32b831d14620eb40f941a38b9e19bc37b809f266a132c08187490345021e2ec85c70876021c13293430731021e21d8245010e0dac99a82e883b34f0c32b40118a0600420d7c54108a6153a008c011071a0e3c2a5401183b2175c0588ca300224cd42a29209161d00460ec85d7035e02c4008887083fb0e2c17b41f3a41e3a1a038c5430a8216ac58b817900e236220ecc58f001206bc2eb8b31000a0eac2ec867b0a82150c2a389eb06922c8c0ec8679252a105458e86430b5618b438994a903e608e499981fd1a991c4e2a18541035e175c4f586430b56173c98d46438b9e171c321931711e519e64f585d90cf60d24591838b03b1095e9e186fd160107662e785d90a82171c2a1864904d216ac0ec41af8bae02c42a08547035e4cd4651854504ae2c3a2a2d335066e152a0d7c0b10bae173c33d85410b8e151c004858f035e095c33c929505ee105458e85450c861c4a2a2c5410a8630042d580790a8a043c2808021253119e62eb80b1071606ba2a2c5cf0b8e14049fb41af8bb2171c2a5934304ca42d40d741f38a8a07cc0ce874d0f6e119458a4545800a00dc02f922d0f9e11946f841d983b224da142c6790cde13242c78009000a00dc2a18545050a4f4c0fd932d0e9246946f981851bad1c4e5988005006e15042a185ab264e492450e920f1cf618bc74345d7870e1c4a008c5d70bb200443ae80908e270e142a5c5cf0a82171c2a186490b560764a634453800a38142a58e60878b2cdc1e28452800f001c6f280cb1ad50f761ee80048473001401b8713245a48746f882391ad52c8e6f581851b9d07ce6f081f31bc507ee593931103f638022c7c58f1645108659684211be52cde02480431b412cc600283e507ce39ea597c21305ed2c5e58b8df2965b04fc09e8de6964f4c447124b239be604cc6e24b1d808e01146e34b179b0205e472a4b159c3a07cc70549eba6ae27ac0b78d6a96271a649364b1181be0494669413b8ffa293c44b8201027600dc8034b0f866e1662537c5cf0b8e29bc3224b0b80ce0194a564a6fa63219220f4cf8503d2079a31bc6231459109e31b8d448663188c213412d825a4b14198412d903605840969284940717dc2fd92a7263a192a160c2ad0baa173426a85a90c860fdc8ad412f82c63b82060c12f0182201443f8201058104ee09d8a02866321fc097881b06620584181928490872194131886b10860732501c131027e3fd23c9c049008a280c3c94a4f949e3cfc0c88fea949f061c0c28f2a942b1b2450a4a3b8d923db2038c63100e128de51a86c921dd28d636386c521d1286697d8a1893c7278c7a04a2f92fa27f64fe907a945b192c95b864887bb0f741f38e708f1f1b2409f878e945305b40b88ea6944f17ec8ab4a238c9618842d8485b90fe04d41a283eb02bd2106420816110b50f7e1f683eb07bd28663488bd1174121ee1c7887a942b1b1c786816320fd0b0640d8161058125f60b381711da110ce36b88d106fa1bd4a298113015610cc333897d18a60d3a4fbc6cb143925d64fb89749427221c88886312185) (ReplayFast.packedGroup 6 0x5ec55a83dd0fda1e841be93e11516291c8678379153905ee03a8069064e14d429084e903d20de40bd8aa315c60df49f08683152206aea1e8a4c82f714d4284837f06fa188c9c484e927c206ac3218683035a099c32186830d62300ca3a87e90696173c3e286990ae20f0c9f185870e6605ec17e426782ba29720f4c5350a424e241bc93e103d21a0c0038aa3149a0df4a1e8a9083d314d4290864e800f0df40d58683000e06b65478aa1287a292a003c68328ea1d9400341ab82ba2a7a0bac1d700fd05360eb844280ff197c03f407580d201d429a80e98a420de445f40cd82a203066848cef1a5e311c5d78c8f01230adc3b04075819a001403483270a6a148431193890dae0df49f0837901820dfc04881e90d6206ac0a680b301d2334c0548075004a008c0ba40e9835a192c1cc85a50b460dcc9088129082a01f445080e8835b2d6c1c3887b0e123d020a6cb9102ba2df2048c16509d203040f4809104cd03061af835716490246059837d055a23ec502864b2562506c048814d0175024604892eb070a257c7a0409181220e641b9921102520ea406082bf05e206b2156c28d02a230a4660827518c9099e5c98b91172a1d945c741e9995e05746304165800a188c36b8b1119a6053603a80730c6d0336034832727c20de4066814d271214d49f081ab09d205920d5c37d0c461ac41bf83850716192c2d181e902f612840d5847f05fa52ba0f4c3850d32125c0d5c433041505ee24787bf05c245ea0b2d3e10a6a14849c4816506be0d5c2398b2b165226ac5994165a7120df429a92eb0a424f841bf8563290e16249cd817b00ea02cc05580bb112e1ebc1c28720829b188c2fb83311fde169c9fb82ad072250dc10540cd80d20c9c1bc93e106fa4e24066834b06be0d5c1a7839916522c6405a9371022a0592066c32700d21b5c31185350a424f841bc814d06fe0df49c484cb0d62158c066864b27260aac9b883870bde25bc076887b004e123c0d5414d800a1a6424b837304162c441cc40cd8b46169406680b304ce1284395847f06e60f440f48586819b0b94250847f09760f440a687930b0e135432c80cc85cb0014247831504ce19fc056804305ca225c3d780cd083e4dc43e08ecc899701a419385350a424e241bc837f27c2132c3258b5b26e20e1c389887a899716242f884e909961a0434c84970dc20dcc2b186bd01661caa265c58909d2132c2b1817b01660df4a0d86230dae1bcc13384a10cfa12ec3958373070e0b343008a2d00ea02ac05d887f10de07dc096472b84164e9c4f14267800a123c18a867f05ca0e645ad937104ce225c390c41f1d310b9617283728ac705440a78c748997188c2fb83310b4e4fdc5ad856309960dcc1058713a0ce1c2618a895e8dcb1b24907417b8d7a05ec5d38bb3082e2e7a35ec83f236205445ce850b8e1a2ea2034c4f500d1114e85f877921b901a629a8069064e13a42938453160a2af45669383155a2b94284850b14ae17d433c837714d9114e2cb84530cf719440c744538a12142c30784530df22b8c5658a550cf20ddc53546798c3616f2229cabf08a62b3a285c2a70a16192a229c5f114b219bc9258af114b2187c10f824908a62a1a337c5f714ce4e8c5f68af915364bd4333c53b03ae087c8c74657a906192a32acad71aba2b2a328c6f90c9f2b8c321c15d1555183e2f985f1148d17860ae8aae8bb329541ad8a828baf2aec5718c0315ad173e48b8a4506a22902142caa106a229e2034c285064e13a4034450b854e11ec1ea83650732142c2eb4353854e0da41ea83650c96175c1cc4069800a11ec29a851f0b2e14242e7806906960d4c2fe931b054e182c5f685d10c960e6428585d707060c3418983d903da00ac48d43538bb218a434e862f02a22d3466283530bea0ffc32145d98df20d7c0a88b4a80d314242f085fd26360a9c5f686210c96162403486290d3a05445d78d2f24a2212c8d89269029e311c1ba8c8e80d31be430785f10bb20ffc0a880691a5a2eb4928853b10962fac8d88c8d24d20dd462245e18bc218a434e864f02a23312327c5090c5e0ffc0a88b4d0bea053c321cc8f291a087c928884b29124ea46938a671a5d18be0a88cee8c53054469c45e18a121be42f0860f82a2330a2f0c5e117da17dc2ec861b02a22d2c692853902f620fca0f8377191917862f885d90c360ffc2f081511696087c3078a210c9e1944863460f907e20dc58f913f0caa49422f0c151175917660a88cec8b9f11ec29a85cf06960204153860b0c960e6428589270baf0dd496487bf2559142e1768b128103147c13f82c3000a1a641a5847b06be142c5a0888b06ee02048ac82bd161a22f44fc92d901663cec0bc8e948b9f147c2e785fd26360a9c5f686210c9616242c785d90586147c34186e10be2175a2ecc83f236205445d88d31029e49a464883751891173e28f85970b8e0b0c2a1c6830b9e175c2f883ff0dc220fc0a88b4f0bb22ec41bb85428bb3087ca4493a91a51175e0a88cc68b9f054467845c78a3e163e0a88d3a8a9f0d14364887e813700141ba8363079a0af496486bd0692299c04d454b8a36337a2a3cca906a62d9a2a2c14f02a232322a1c1510a834f6c648450b86be5302265c10d10f5119651a8a37222d114e15e836306924b2404dc09b03fa281221dd3a718962d6ca03442189ea))) (q (q (ReplayFast.packedGroup 6 0x9c01487c70c9e12841e085f7037a08d4153877f073216241a582ef11060302177c68307720bbc1e28ad102ba2a821e2c0b30a324f943648f708773298c52f8a6128ea29920bac09302ea001a08fc11f15590ed61bc80928753264c25489d8819713d4065433d88f64f7a065c0070a52024c36b837f1a2a05d423793890c460de41be846705ae0ba4088833d01960ccc289850f19c105d62808174867b0c54975854e82eb14a41bf908527ce34541be81750d6607ee50d91f507e62e9207fc6ff1971024e04980ff03f613d457241fb812603fc00381fb075207ec04980ff000e117427a8cc519de0ffc19e851d1a721a7448286ef016652321d4c4f708ce269a19ec375117d0ab6355806a83f7024c07f84f51a7904b61539328812703fc04984f50689024e00381fb01fe13a427a80930df20ccc676846719860dd40968c45067a2fe2049c2ad19e2119c66383ff0be211740968bfb294a20fc3de8429012602c425841af8a3606ba0c6c18d0d9241521c8c8e71bf10d6628e854a86a70c541744345819a2b9a096c3630aaa04b219ed4a50ef242fa122d3c3103107ee9e180ff09ea2062065c0cb048a0c540fd40ff82a203fc582800708ba140455e8403159a2c0434e851109b64e0c55686ef0166522a108c151039d03fe28080fe82cb14ec1118a1e81ff03fc0a885e10df2190a07fc151000e14a422e84e9039e11bc236833d08f60dd409680ff068a0d941ea82a701620e64998821102c90d165b886f9152e2a0c2298a5481ff2afc5818a9b150e0cb415980ff06ca0ddc1ea82a708760e6432d82e881ff17c45438a59018624ac211883f11c22bc43de80ff0d2a4d8c212433d88ba0cf40d986f90ca90cf655f8acf15b64e1c3f487c51d8a522a002c005084d02260028088824b00140924331800a279a193c00513750c960029018861b0014218427d800a09f2127c005049d0c16002894685cb001446042e3800a12e216fc0050ff10b760028460849b001412642db800a11a20bbc00502ed0b5e0028cd281fb001407e42cb800a4602161c0050b590a5e00284908503001416f4257800a12f211fc005233108f6002843c83eb001441641ef800a20aa0dec0050bbd068e002867e82eb049c1744165805e0c12096c00508da11bc1e6812d02970cfc1a08566825b0d8c0f4839925a2043449140078a02001a066c6f915c5030e52c90dd150d020619682da80df05d43b0406985ae2872003c081018601a4040806f019a13d429a88bb189e124c24684f509d2052c9f0837d025a05945688ab3000e2b5a0b2c50902ca1a0c0d180070357057454e41a3952206ac551416582ca2b2a0a5c14b21a5059657185d715ea2a5c23a87e70d5644920a5c5090dfe0f1457141358dfe2b2a066c3790101026e2f285f115710206037808109ea063c32888ba810301a403785350926123427a84e90a12026c04080cd000a0eac5668abd22b22a6485f884b0f7a0a0457e861b15ca142417e837714ae052c97a40cd891a13a427a8509013602040e7850905fa0ddc30792f50c3a1be45718a550b7a2b2a040c005092612348ac84f50b2e2c0c5678a9b039e0ddc17e808125ea0c9c52c8af10166087c2268af88137165c0668135157a2b9456c8b01080611d45da87e90fd648ec37e8afd07560bf404d8a57150a17d48a38aef0772299c1728af725ea49bc29d8552826b03340e782fd01361be45718abb15ae2a0c2ec889e819b2b6c5828abf15ce2c0c34181cf09f60bf404d892a81032c1455f8acf14b2183c337406f810201bc061c5230a6901be29a808106fa06f4037808100d212342498c4f025a13d41bf80cc80df020403481bd06fa313c249848d092a04b403793e102ca082c1b9800510be0d141f5820b0dae1bcc43d838505c61c9c0618915026a21fc16587930dc904b6358862722f6161c9f1837f107501be27a83ab09d201bc0d190d280df001436b848d0926125462786f306fe1c9c33f87bb0f260afc0f7806f047a287412b93a710361ebc01983df025a293c16f8385071608fc3fe87e30d8a07d45bd835f06b104b636386c9067a22d2037c2cd07f24514037903b03e2205c05d80ab025a21ba0dec3790101068e37f815119da330c5fc828123a652920bdc35706be2cca0a5c5f50b790206040853481531f348ff4081800a01a40bd8081092a12342498421015223dc98d82a70ba223a41c18325183902a605485c90ba24fdc43d864881530014253862d02960e0c1378625053e0b943258025076a11ac054820b10be0d1440280c306e60fac0d182970efa1f6c268885b037a1eea0d1c1f1108228b416e92f2829700140a5837304164dc41868398810305ec03484f5091a124c0408421058600148ac8377064e068c153895707a90c9e1e78a670d6e0f0406a802b2931068e3178151169a2ebc62392751a5d0206034817b08420014246849322b2125427a84e901020ddc0d182fda6360a9c4ac83d48347142427481a302a20bf20d1c3630346082a17ec6f90d520bf2040c3530b2e02042a1858e85fb2d2c5fc8bad18d24372172c29f14062fb20bdc17b05c90bc60a88d3485cb434c27a815113790ab60a78c9083d30d8c1f4417b89ea434c0a8839a80eb1bfc66d406980d214d4290807502f606b6572815d06f22ab20bdc07500d20c9c29a852109d2) (ReplayFast.packedGroup 6 0x2e2c642821f03ae186408a842b0ee648a48e383090d8e15ba06fc37901da1ac4553837d22e61bcc1c5838706fe0e3c06f810322de16ac3e582c5024a324a081c28d19522e2c65283a70b2602b413c40df81da1bc43598663070e0dfc1be8379071e1b5c65181270e5e479c06f40ed831a0e1c1bf837d06f20e3c14680ed0316040c8428aa7032e45bc6548b8b194a31f40598824832f0de408190850dee17141c7837d06fe0e1c0c680ed03160a348d98aa7171631f418e9152820703b40818196824b164c2c58c9482071bd41be8ca30dae06dc1c3838f11a221ec19881250205065e076837d0dea0e3c1bc837f070e06340c58ca30dae037e55688d110f60cc412e80df194a2e2c65487110e5e2cd42d98839084a1db20c5cca3036a024c4688aac81db0e1c1bc80ed272232a2076c38f06f20dfc1c3838b03162a9c1be830b272242145ad81970a42323c0768be505430cb452740ed8c4e10dc15282a111ca03b417a8587272604342514437994a42141468b350bd2087c2918c85022a31f40598d8d07750c2e1c7837906fe0e1c1c5818b154e42140c681b50616148464786c927120de41bf8387032e0a9c59a821f051a321420587d30eea09dc63e430b96b6293a0dac0932829065e9c88b8a83170e1c1bf8379071e15a40c58b8b171245bc5c2858d176e16ac5ad81972862148c5c18b81082e2dfa0c5c37d0ad245cc1c38379071e0a340eb8437195245bc64a843b06160a9c8d5818b16662f0c5f181b520890c2e2b485ab058a0c2a0c5cc95054e46ac5998bc317c606d47fe818b1ea110ee1bf8b5a85230e2c1c78290886f075c1be856922e60e2c1c7828d074e02b413c84370d8e061480244378d8e412a1d3c1d7051a0e9c36486c704f241340c59008874f412c7aa818b20090c2e0eb8436831b0e2c1c3837f06fa0de41c7828d00ce0194026804b009e44741858aa711ae24b40eb8977031a1bcc1d3897b22de16c44b5858d086f09e4828818b20190e9e88e8aa70dfe25c49c48c9f12ba2584221896486170e2c1c3837f06fa0e3c21b830b074e25445db806100ca457c15743a7929a0d441aa8901114a04b437f894486174474033828d06160d441aa835704ce088c21d8a11123e23140968a1d16de0e9c87c89fa88770c2c146843d054e10ea21ec2231172355c0eb861908561dcc36393b4887701840328067055e2dbc21d86ff123110ee111804f21f21bfc50489f303ae1634226818720a10c2e0308065087a0c2c21d88f8887b01840328a1708771a4438591e7055d0c2e11182b70d5a075c30c842b0ee648a4185804f009606140c88f3a886f0e1c1bf838f051a10ec025804d086e231c290815d11c510ee1be804d071e0e1c02588c70a42057449c44378446447413a83470f3a1dd413b89a888671b344e044318a56032a215d259073110a60269272884f08fc09443718d560dc2128c5a1127e4bf412843e587ca32e40ab8cbf0dfa32ea1f2c0ff16ee32f20abc0ff197a0de465d8c6322be353c5bb8b61167232d465c878117d103fe2138c6301fe0d5c55940ff933632fc1f2842718c6266c65f837d184e0adc2148bd30f3648a43ce91b1197603fca138cb70d624b840ab4429933632fc2138c6304460f9207fccbb133632fc31180fe82af32cc0ab8ab2884f266c1bc8cbe817b312c04780bc87cb0dfc5c7428f8ace10aa134c68f0a0d06de97d81b70d622ddc36a85030d262f443489391071214dc9f38325129d06de0db828f04d22b7c292909484d30574134428f836e2b1c0db8af515a61a845bb8af304d21b4ca188adf08ea353c57486850bc614e41be837f1526099c15b8436836f2ddc14781b707c90dc629d86d308ea10142db92e2836f09a41b88221051e14ec369860d0bd2109c1bf826706fa2a340ae91e915221dc40db914107fe2a2a213c28f084e0df4546442786e217a4306842704d20884147853b0da60df45478827100245041ff92fb1515109e147837d152d0dc6147915f06fa290a147c28f059f0dfc133428f851e09a415b8b77084e287452a836f23be0dc48b78681150620a4576926921ea1fdc40082cf1809109e0eb82230c320adc213869f0b2609ee4048fe70e1e064413d442796ee457c529428f8d5a14ec13486d316ee08841bf82670c32075c97d84270bea0a3c21284290b860ffc5644429856e1c3c3c6827b03220c2a212c1d708490a3e1108a1d051e09d41d3834b22de2bb2213c1d715722aec212c69f23921ffa134c379154e0de4134837d151109a61bc805323be29145bb8aa91556164c9c885030d26353c1a58a73154a0cb4134442384461aac0eb94b284cf099c53285bb147d1086153881d0afe0b5a0bdc17b0a8d107e7c280ec872b2d245fb83951a4510560d98adb0d422c0a1a9c3530e510f7e3328677093d0f764d693c3178d0d362e7834c879f0f3c7d981951e290f3e0c481871e490f3625684ab21e50f1628985151a010d669ed8aaf02a23242145ca05051502466458d0519d634ac0488baa86370c6c1ac851506350ee637c8bb0876b17cc2f88b3a85df1a8c8fb407599ba01d466b408f811e06f211ac5e70bea294a0bad251043e450a049c5030125030637e8ab88127024c00380cb076a05d429488ed0d6a19c433184670c464e2423690850dae0dfc68a82e905ba4bac09484f50042)) (q (ReplayFast.packedGroup 6 0x14a443b80bf04a90f5688e83d10c460194033852d031a28b21e8c3d10096013417443d1a71223b435a86710c46447436b801d0dba018400f806500ce0dfc0c68389145a519c29784e101fe1084a1f918904d50efe31181bc803b0efc8e683bf003a0dd44a8837711f20de451e80b1136a4d1415383d5217e212c8d883d1142e49a42c4944e87a30f5c1b4855e803b0efc1bc83bf06ea28f41df837711f228cc30e88cb02160144027801d07a251341eb8911293216244ff89cd0d0a52d4425923b275a0eac13584f502a227921e8c951119623e450b927513690efe5bb810b029e25ea1dac6fb13990906112829d0c4a49ea0c5c051009a146c8209123095a44c20abc051009a090207fd11d076a03fc50b89b5139a0f4422140ffa23a0efc4c780ff115626040ab88db0be6062a1dfc5f109d6102c20783f311ba26841df87e9270d0fce29d84eb0be21b4430b898b07e6508449a440f8da2012c02689a9137e24f447581150c3e02cc6c6898a8817103c20588b9043e23aa207c8dd043e22b2205c4eb07e6087c457876511890fce27588df0eca23d21dac9e513ae22c44d18987076a24e447186cd0ccd0f5e028804f07ad055e0ab811512610f5e2d0944c87a323e450b81d712a10f3e1ba894c879b26c403280670df226dc0c6911d0c6d0a2e312828a8523277c28f89c884830904812410b852222640318061009601340328067036e227444a869d079a0f3c1b6836f06ce218c42c886d02164aec1bd82e90f42099c284884f24a10f3e148939111310f36148889907770e249c842918522227437c889485230eec36e837d10ce0dfc13380ed06f221b488e888503ae223431186d700c2013c026938928ce21cc16b8423022a1d9c75a90030c720a421ddc6ff11290ebe95790a5093a131434a80d4874f14749e18990874b14742898d3c86e326446814291856e355c14890f486a70dac87c8697105e0cfc8a2434f952213ac545406d8a3201b21a6c61107fe117c22b433384460dc2198c52b01250c2e263895308f61c645ea42e78326406a162c6910a0e353c36a8d1105ce0b7428186910a4613f416286b715f60c2c0a883330dfa1502185c5030d224fcc2d586930a061a449f98a1d2946140c4e99391070a0e24184ca1513950b9e57d86910a0e140c348852327e6344436a82e71a9e0b743b786bb05890b9e29184fd0c9e1bf40c742c588f6126a154d031030a41ba152c8cd06a50a5e17482dd079d0a462c4899684f30b9c14b42758286328c2ba812084d7198c4a041ab83562ad20ddc71515ce144c567409585a206ec04a425d87f61c7a127c47b12d90936049842910e509061e6902083d707ac79b423fa1fa0b447f142278342067c03e420988de0aa20dfc62301da519a003c0070a6d062e10f844a81db06341c3838f012614dc0768797036e528c685887681db062c002938301d906d608a82ee81bf0d3c1a64005831603b40da800506aa0d5c06f8357081e2b8206fc2a7149900160da80df01da0dfc1468005037e1bfc104938f27122eaa104d38919d506fe5d6938f19d900160da80df01da0dfc1be8379051a06fc15382090f3a1e6c3ba91b12452089c111827504ee33a466f87d10009089e15b8bad173a1a8c08a90bd060e074c36380050a162e5a104d0cf068e2c220dfc1bf0ee21e641a388ff0dfe2eb20dfc1bf1756088c13b8cea837f1bfc5d6913b19d906d60ae80ec832f148c09240df8316065c076838b070e0dfc1be81bf054e2d6c0da80df02ba2dd206fc15d163630cc1aa80b301bd06fe1be80ed032e02bc0c586ff036b0574622418b8a42062a0cbc37d01da06341c3838f27220574623814d8a420492076c18d07160e1c1bf837d06f20e3c04880ed1842307c9c886ff184503b607681b5184503b61538c2116e62c6410f93891832188c1468c170c3e02cc28c82770ee61ddc0a691c723ba0d6c5e780ed000a2a9c1e3870d293a11642c48c1b08ba508a0a6cb73182e02cc5ad80df9ed21b247bb4091831a0e2c1c3837f06fa0de41c780df01220a9c0cb8aa7029a4e24002414d81da1ac48428b5b054e0a349c480930a420534527821d0dbe08241968c83037e04546e6420996da2f74a5e8bda800b1ac431186d72726161c1d285a307a2193400241bf97122ccc63d8c8d043e17cc1dd4197871e0de41bf838701be02440c586f306fa15a48b986ad031a4e2464f814d032e2e24641873b18f6323408a80b3010d065e1c58387032e2e045bf8b83022a105c3b286c70dbe406a0cbc28d03ae0a4436386c904f249a4059880718e631d43ea840a831706341c78124812306341c78091024b024c299410397121bfc5c3409186f204941be9173071e0dfc0c680df02063454048414d99461b5c291809302522344029823e81232a9c291852107ae062c37f8b8718f232040a6809083172a9c5c4873b18f6075c0598f58824b0e3c1be837f070e0e2c0c69085024a4f8c9c991a1032e040c1f9818a832f00ac38883ae824b0e3c1bf818d024a085c1c7818d032e09040814197871e0df41bf8387031a040c31386d707f6134c0c59097037e089c044826a8317189c84286d727d2148c049918b189e093c126938c824b15dc081c0930a6d03b6104841e81bf0de407686b1154e1acc34d866307160e1c1bf838f01be0a9c3858b351952) (q (ReplayFast.packedGroup 6 0x1b40e741358a3a146456d406d86da04d414e806d035a2c04290852315c62b5c9c387e90f8a3b1416741ad8dfe01b41b68521035901b61b6813507fe184414e837d06fe421413383a900da2bd454b8ad703ae01fe3b081150a320f1c03f406d8dfe2bdc0368ad887530dfc133908506fa1acc1bc81970b760e340cf92650c9e02cc0fd8a3b1f0d0db69c88503050b04d41ff8611036e0d9c1b7836d17a20a143b583ff0c22179c37e86d314b22a1c57882210a724e544c44285955629542668aed0da60884a02879d257504d65658285026a06dc566429d88be04d422f8acb08be2b3437e81b7159d0a1637e8ace840f084c11341c1853a2b541038adb154207041da8ad68383081c56d829d15aa188c1d48ad90dae2a841a5828506aa292c1048343285e018c21081c1044d0ed6167837d151e0adc1a3879d0f3646c4914942715a61ac464f815d15a10ea610381b715b5081e1038ad516ee2b6437c8ad6853b0a7456c81b7040e2b6a14ecaa10df62b6c0ae85bb15a1081e37e8ad6820714bc04940bd853a0894a05409188ce288ca334079a3964372035c26b0651006e18a8129024e118c24f849d005201e48544005852600140818b61171500160028b7d0526081c5c08b8923562e2c341801b0bfa2c1c0488b830a1e01ac27d409180362e2414991ab17161be45c684f528d901ae1af826680372e2414991ab17161be45c6862306fa1b5c34c820716fe02f40358aa704664214358819f0a42109c0498b830036099a035c20717020a4c5c491ab17161be45c6837d16e604540028b7d0d420ffc28c83c70c2e024422e806b08aa1b143e184e3096d02465c4829323562e2c37c8b8d0c460df45b980910c9100161498b8925aa00145c5429397120a4c1d48521171a0ed414983a90a422e3437c8b88876b1bf45c58b77170d0a4e1498207170214645bf429396da0ed45c583cf17060f345be82930ce22e2408186f9193e2e321e6c3b517162e241e68b6d06fa2dcc1598b89065a081c5c083b51716045435083070f0e47e4a528266879f1b345c48687040e2e0423a83cf16fa13ac5da86f90fce2e341be908516e6436455343cf9712001608183cd0c460014a3343cd8df22e321dad0950753099c0a88b82840f0ea45c583b5171a1acc2918206876b0ed41d48b7717150ed65c486fd170d0ea60818b890df24e245c6423d84a608f21cfc16b20dd0c461888598847f08fc88a43438efe0fec98d4339867207042cc433b812614da198c0b30c32146c1e3870d08b2116c2c4845d0b8243443254233802618841198073051d004e310846d00250c3e30f830e85c7506457542c5957a06dc55f42c1871a024a006c00d066104960068124800f00340034227801a089a150c00d08610536006814c832f00340cb414b801a052a147c00d051d024e0068092819700340654291801a0b02120c00d0a9108ce006899483f300342d441eb801a50da0c6c00d0675062e006840c82af003423c410b801a0b8a07fc00d09e502fe006839e80fb00342284067801a15e2032c00d0ad9018e006856a80c300341194051801a159a027c00d0ab101360068554809700349024041801a1372016c00d0981007e00684b4803b0034016401980fa003600c801f003a003429b401d8a06006200dc4ef0439006600e801a801b006400e800d00c20144026806708e2141c33481ed22aa149a00ec0190a42007200fc0190a56003400f80670082012c290851f08fa273c4e18a190769012e00c804b0a4e0b1400d404b8082006429189b906f20064291815d12c1010600c852b003e019c020852108fa286400d4041894e0064293801d86f2010200cc04b009a0ba4030810b00c6013c00c801d014a0144025804d07120ea40b78ec303223a6a031c04f00ce0034030801d08e2014402684c70096260c4d089c303d6117c0c88f8a809f014402684c717e6013c28785191345013e4d08513137100767b5801d0083042c0a8814f12c9007662a8379003700343fd8a2b001a4f0c3fd8a24801b012c0288063001a14b408581f90712007402683cd00361be447a80b3008213bc36f82911eee3dcc2568f2c8083018c006852d00960144085838f003a0f340fc801b0df223d405988550a560e241c6804f008201348558f351f023e3c7ad8f891ede3d8c1ae830307c207dc0698c9a8037018c006852d009600741e681f90a560e3400d8a39017e23f40598f8f0d923dba006c019021601840068467014a018c2978051009a131c1c4801b003a01941d4835706be1b7c0c5897f0162233a032c01b00ca0072006c051009a131c0318389071a006c00e83cd001a019603289ce801b042c028804b009a14641d4815703d600341ab81150d920f3c4bb40bf8216006c00e84f109de267c2ca89e880cb1be44e4406380360074085804b009a03fc031899f09e2087427a815113d1018e030801b01fe02fc00c818d22ee018c032825929290196085850110ed018e51c895500c6012c026806506860a84494418d80c6019400d80bf04820e0c1b48365054e47aa07fc0ff0b2a042c00e804b009a03fc27a821d09e21be44cc40ff803a1be4085815113bd02fe1ba810b029e006c00e897f0df225da00dc37f06fa0064085801b07a214842918623223a007436e806300c2019403383d5031a519c052863701fe) (ReplayFast.packedGroup 6 0x16409880f101b6345405c826f050e009402d830313fa000404289670646129c2b481170e86077a000c09d106200043af4085a0e6058c780404180720e340208389138e031c0a38389010a0b741c7838d24ca50041bf8289004a008416f810f059a1a64023813101920c2c18d8f0f02de4462064c0570a5a149c2538bd5140603248d487a50d9247f426740c990fa226c4fb40c7850e4992054c66d0cee1322042cd8502de396202fc14f0e01016e097904e80b33b040b18ff680af3c240b79112808f3b040b7902e8083035c4a5842e807309541c48925116e05bc75640358aae52a2018c33f0dd60bda00bc6b323e9002e23d83ae8013002c0048dcd002e37a429681931cb5002e72980091b9a03c400b8de91c9e00d401883eb0016391c0048dcd00b206446cc80410fae135c0af8038808300246e680450a7e14f41389297008d00c60048dcd006235dc94b81911b3100e63628e392466397a01ac00b1c8e00246e684a7095a313c725400b8a7a14e400585ff1ca5002e0058de9002f00240c28dcc8017002c1f38e528017394c0058e570f5a1f643e480091b9a016400b8e5b0a5a13449178e4f095a107436286c91c9616bc72f8e391c4e0fd402040178f5a1f640048dcd00b212ac268400b8012373400584ab0a56396a005c7ad0fb202a2004c0ef00160024723805924ce129c00b87d91ca60f9c268401780120b84723400b9bd2394c0778ca31b6a002472383e700b61ec439e92b8801303bc65180351c9e002c713853b0a7200240a192672132005c3e687550072397c10183ed0c66167201cc021004e00a46da8d63007238e40ab820101ea1d14701401781de002484c8021004e00a49338143194636d46b1873900ae397c01c8e3902ae1d14701824b002e05b46bb935d1cad00e624394ab00720a0435b849880af1f74077800924ce129c01a8e4f00b2394c36284d6801303bc6518db50016389c02c8de902c2002402ac74d0ce900263d380ef194636d46f48161006600d4727800b1c4e016429e853b1ca60fac02a8e4b00120f2c9e58e3880ab00d47278e5307d603bc6518055094e313a02ace531b6a4e040498e56806b00d47294047810635da004c201019e01241f080092406129c39c812901d6234a01ac00b1c4e0fdc02a8035008e015c0a28e391bd203bc6518db502c2033c02c805f1c9601241f0863c80bf01546f483a12256062472d40098a7a14ec1f0800880af37a400c80db030e3662023c033006236d46bb814101c2006201ac1f100ee01cc02a8de907ee002c71380ef0a7e14f409081271946008407580f91b6a00d40198e3901fe12bc72f8e1507de011c05c85911b320214138405587ee002c71380ef00b214fc29e8143086a03940f892672132328c01080eb01f236d401980351c7203fc2578e5f1c2a0fbc02380b91b3203140428852806b36d4010853b0a7200d472f821304ba380c70a82d30e9e09bc13980b71b3100d66da8021094e358c29e853b07de0814405880d0f661cd41e587411c96395c24980fc801703bc01a83f700ae38e40058de9028610d402781f1041e397c7018e53040a20343a880f5194636d2005ce53006a03bc02a88811b6a017c2098439001635da02fc03500ae38e402a80590d92313c72583e109b21f7c3f882050e6e397a02ac03500ae38e402a8e5280af08540794055806a0fdc02f84a700aa02a41f780571cbd02a602c84d080af0cac6da80d9006a358c29f853907c2392c02b81091c05015e1d092170aba462421682e480ab00d41fb805f01b2129c02c87df0fae1f6c3ab87f10f661d2c1028e5f00aa015c0ce40559b6a03640cd80350a7a14ec06383cb00aa032472580f51aee0e843f08e0280bf129c0738059028207ac0278e391cbe394c36583ef0152081201ac38b1c7200d46f4805f094e034406cc0d902c236d206cc0ef194503466f48e4f1ca60fac06880c79ca637a402c84d10fb61d2c21f405f81de00d402f8d99025200844a1405f830e37a201ace5301c6050c1c58e391c9e016429f853b07d6040441c80191c2a07c410b820f008e397c7018205006a202c40987f100be1d6406c80c703b635dc6cc826f268104061f5814301de14f429d83f907e2397c725820510161ecc9e283ca81df0c4c07740f387ee039c01740ef8642385472983010a7e14ec71c81f703ba1d6c3d680ef04ae391a077c3011c720c8470a81f70a7e14ec0ee875b0e6a394c3b18813040a397c0798db523821d4407a8e03020e011c02c810101de0412080c745005646242ae80330a7e14f429c81010e0e4b242ca815502a6321a083c05901de041a07ac53f0a720b4c0dc40f39ca638e4180853f0a760c8470a81f703ba1d8c40982051cbe358c079814105da391c08783f90b3209e4109855d01e90bb6180853f0a760c8470a81dd0eb60b863d68e5304af14f429c85fe840b14ec29c86cb040a0fbc2cf405b8a7a14e41d84059862e016471c8137026236d46518dcc80b301646da81391ca5016618b805b1ac614f429d80590f6a0ea46e68881266a129c34c82e10796095c725405980b21d4417693351b9a0ea60998e5285db14fc29c82ec862f016429f853b0a720c047298139026604fc6da8dcd1c720c5c70a81dd0eb61d4499a82ed859a0bb40dc8e02853b080490d41ad86f20012036c62d06da))))) (q (q (q (ReplayFast.packedGroup 6 0x14e029808503b6025c060836f01e209a40ce40f1836e0212060c7970109014e04280f104ce076c04b869d2356041462a80c10dd213fc710834b0a12207c02940c1810a31548d5810501e2099c0ed80970d3a1bb406093f3282a014c1a581bb103d0306282808596ee021404b80c103b503c65b0808503b6025c08280f102761414060413b810a04ec0db8377153906de62a80530a0d04ee04b81db29462f44082819d01e302142fc825928ca2fb42c4837702062a745e894a30d1a2ada042c6911a9e076c04b869d15f602148ef80f1235617e408293f30e16040c1a58bed04ce04ec5528add03ba2b1209dc61d0d3a17b409d8ac314922a7c20181b6827717b430e86cf07fe04ec5268a4503bb144440f413b8a72087c38d81e30fde0a3432b40f1812e0db40ed813b15922bac554823514a60ffc9c8834b036e1542042cafb012e0db436781db0c2613e48ef810527e608d40428a5302762b245758aa904420ffc29c82b501e106de11082b50a721b3c078c0f10e35025e6a7869115f6025c0db8aaf03b62d8408281dd03be477c52c41df8f022bc20eecb77012e06dc57f4097812e07720dbc1dd012e06da0eecafb03ba077c97d81b7029e353c63341df83ba4bec6a78ccc83bb2bec0ee81df25f631c20efcb6106fa4beca188c6503b62f6460a832d0d46191c36886850a720dfc149839d154e4b941f2811508ea198417741dd8dba4bec0a782c483b74bec57d81db09fa15120edd39116ee287428182851575076655a806d15c103f60a880fc839b06e419d41cb86820cfc00c41b9857a0d240e682bd0d3208a411881d903720a440e581fc83b30af42ea85cd039a534c0ed80e5071a076400c41db857a0734018805083b317542e682f7042619120e6c341021a07a20e1c219165d06e610a857c833b1bb437e82e31291047e08f8aaa83131b14880418187d6486c28c920a82ff2f340598d0282c7401c059920a81470fac051415f9ebe18d47ba4157a126424416a90ea81bb3f1c7df82731e45032602680dd04521b6c1b483490cd619cc1938157014a0094064807b02c6070c0af416380f608a41a492bd0c06057e1e0925e8193013406e8157014a009411483490ce60dd4164909904820da436d866b064e01841c683792592032495e92d30c06497c96d931d06360552064c0dd014a00940e6815f0192089a0afd18924bd055e11483490ce60da436d866b064e19f4978804c82ab30fc3738a1c82a701cc42140db87461272026c229009a19cc1a440b986e24f0c4c6404d86d202e411492e904c64b241a4804d039a19ac03b829881730dd413192e910ca08a4a03815307d20bfc2da85ab06f2036c0ab80b912ea055205ccef521de02e47e8415782a60fa406d8229280e0de40e781570e6230349e18c0a82af054c1f4826325d22194114940705fe16d41bc80db02ae0c743638a0c82af054c1f4826325d22194114940705fe16d42d589f51dfe3f6c44381812222040c88d415590524c8c50e4153871a04920a2c2e721d9050636b83be825f0e3c097853708ce0a9c685838710ed04c61c8829702c20e7a097c38f0125045e1d383710a32348203ac1d900e901160228832812f140c04b409da5f6295c04e8a530dfe295204ec09d037e296204ec117013a294a090c6f914a9045e5bb8a550df2295a04ed2fb0139044e2ca811715c6044c37f8ae08227044c08bd2fb15c9044e0df834482130dd454d4107a912099a082c107020a2a12083c69116ee4e44281850715020a1453a4105820a2a1c37c84cc820b041454081b7150a1bfc26641058c46041453d810714ea0b2c27b84de820f06dc54285f10d9a0df4538810514f6327c358837f06f229fc1338a730a76075c111918f14ed04161bc815d14e5040655e806d15f903fe0cf81a1071e07e432540f58b0e4b0c2c140f39216149a078c7ef0f06473c36383da812f528c04b40ab8d221a4c36a832501e60fdc1354097812e104c349819b0daa1a4437193f30b8a02ac29b81ff266a03bc2ad802127ce043a077c19b02ce087204bc0f1012e20841b384fd01de13b43498bd101ea053c59540f586ce0d2c07a814f17bd03d607a80fd829e321a07ac14f191a32442cd837f0f0a0012078c09710420d9c27e8a0109da1a4c5e88395191503be077882106ce280404b869317a213b4a2f84ed01e21bf469140f189da1bf44d98c8a81df20841b3809709da1a4c5e884cd09fa26bc64640978c2a03bc04b84fd00bd03be0a784130d262f4450080ef01e249c41c78ee70c6218d47888f0307f64e5c31f80f38d26043c0148481143103c67698d0b28fa18d483b40ef8c2a1a4437185cb02a24ebc64540ab860a02ac06e853681d70adc111861903ae09ec93440d797a62fc415a814f14e1034606880d681c7003412640e184fe24aa064c07b0191036e36d89dc81b3188c3bf40d795122a641aa8a4281a303441ab8b2081a32c641af8c22819f044c18640c98d2a0ef49de8ce4818f28a449240b982fe073a04ec6fb14ad0216497893280b72a8c2898a9e80b30484093848701f20b6a00bc523002d01060008da70082061c6fb40419b4e01040ca8e8a80831b5436d86d9117e1b5c1ac85d10b920e3c8ca93c280034a5c000403984de4992000c04110ee0e1402089cb0a6e01043ae89d10402241c01c891305ba) (ReplayFast.packedGroup 6 0x536029804905ba0a8402085d10db6148c28f83ad00cf13c4122812f28ce005600a86f9198d012602985230542147c0a88187009202b40c6853702860e3c24e80650342019c122864b12d20a2c09cc0b307722eb2033c053015a34d4059864b175e012c1fc80668093014c150814d00a604e40a884bf0542147c2538537071e05c40b6816100923aac94b8f2082c31c8c94b8f1f01a63c5a024c16d02e205cc1c780491d2228a47548ea324ca500431a826f00420e4c84c888906021e3a024c05302da05cc1c792971e3e3c6c78b8f1d07d618d402483931e321b2409f82011416486c27889e08273014c25f82a1094e000446c81851f023c8c7c7803302c205ac09c83e1016a3de42968f89071e3d8c1c980d302fe3dba0c2c05302a2061c25f82a1094e053400088d90a6e0e3c0c28fdd02d60e248844185889e0614893418d80a60a840a6c52d029a09520c3c0530a46147c67789a519e106167ef90d507c20314019816b027244341c990f702ff1b2414e414d893a10e40a6417780a6048c2238a1c829b1274127802509160952036cab100da2b2204ec09d148d046e67c8b6481d72b3c57c83c715b503a6949808881b7514c072921281ab0574548409f845a06f204bc1030c91014e0298503077614da042c0651439014e34885070206353c02980db093d014e08186e30c0e2d844f8818d0a5a014a040c3a519de1454681407580ea2b2a015c64b07ea15ec10687ab145a00ac18c4075959e1be40428acc80b7025c58240038006003402d808111da1ad452d81030a6a01d41c690ba810301948428af3143a0dfc1be8267152a075c84d90b1283642ec36390e280b701940068003210a13d4280850300b62bcc55c8ae115fa0dfc1be809b04ce2a54040822306f22aa2040c4030da2478202dc50309ea00340818003210a23b452d890b0d6a0dfc1bc82670382143c02d8ae5152229344488ade80070b0400184150a0613d428080810a1a0dec1ba826703820d640d59251108e1f9404f86f91175027e5718c03160102060018103001a13d428690bb00eb14d486d92670d92405c54b811515ad000e0818503039e2814325800d0a0211ec29a81a1033e0e3407f8075010249f426380d51a66046c1c4860b05ee043c1a480df0005020665190990052009c96d84a124220f64082838910b901d628181cf0206003429a80ff071a067c0d0847b0c9613d428083010d76131406a84c3094607c403a837b017501d60dd90db217643344b1809e80df0574570406580de0544040806f02ba01940ed862d01d101be032808100de01d41be8c3680eb01bc0a6817701d601940408b9900ea0de463d40758c1a01d20a6c08119da01940408521210a33da037c17701d6129c03280810a3201bc0bf8301022a0614290814d210a499c0ef8bbc830b02040328379191a053c571417f830a14840bf418586fa4214628406f81d614640bb8065094e02042b483c700de0614290837d024a2de41c7926501663d947c1863125623e5a0c2c06f00ca02040bfc37d188901be07583c70ad214643088177094e01940408301022a05fc0378bac82ff14840a6838f24ce405c81a86312562410a0bbc37f00c903ae07581770f2202043278791010215120bbc0650102320c0ae81178b76341a075c37900c901d615b919b01d6075c08b878a80cb019404081db0c5a073c37d86290b2a01d208bc631238904460bb800a80eb02040ed862d00ea019437d81cf0222347405c845f07fe053c654851b0d4e1bec04081db06ee1c745e441118102076c03286fb0c5a073c0a887911a71019604081db0c5a04440e78d61022e0e6c0f9838900c904a61b281e6824f3cdc0068f34822302040ed862d039e35840a8839b025202040ed81250c5a073c0888127001a00040c2818702c23cd418a8f22824f02040938cab03b618b40e78111024a0034293808103b618b405c8d6106ee2f2c05981290169049e04081db024d04a6278859500e9045e04081db0c5a0842088c08103b618b40e785c70249020637e80810dfe025c0888c13035a078c69e87911a42045431680b9022e04a4177878b0f8a0d342ca8cdc82531bf404080970dfe05fc1bb812882231bf404b86ff010218b40f58111195907ae37e80970dfe02040f18d3d06c607a627a802c83cf04941c780c883c718b437e8097010208420d6c0810dfe1bf404b8c5f06ea04a604086ff0dfa025c65680810dfa025c093c62d0223053c0e740f5824e04a403b8029004e079c07a408181021bf404b86ff0b764e0a040c6fd012e18b404080e986f2047a040c6fd012e1bfc040837d06f2308a040c37f035a1bf404b86ff010203a48424081848e0c0437e80970dfe18b42c981d7249a1094404878d06f22cd40408be506d622f4088865305620ae41a98c970b561fdc85680ed06c242743d18753094904467f3919b0222005c64241df816631da0eecc571abd019e033820d0515072e28f84890906512426383230a61002e28f8a690db213d4005830a836f064c0ca8f34833b3dc40c89024816b00047a5400b85ba002c00d40ab862a470c05a40538a6e2f4402981db16ee02ac0a493970611063628185310a66051c055413b827645d419b818d0b4e0bfa09dc5a30b42072c17f40f1a19205bc77440c1a13241d41cc4053810a181402991af0209)) (q (ReplayFast.packedGroup 6 0x161496d8c3a80131a9c02a8087039e01bc22e846700ea186c06a86f90c1e295455d835501ea0ffc0438a5504421b4c3b4937d275214e40048af515da04cc34c848481ab145c30d86a700aa021c36981ed0256073411084190bea0ffc42587c526fa4ea422a853903be0f0c01f86210d725102037c055039e1a9c04386d300de01d430d80d503da073411085f507fe1064425937d275214e40ef8a67007d035630d86a70da61be43078a551576088406a80f59096106206ac3ff26fa4ea429c8af514ce2bb2037c15d02250156032800f810e003c0de837d06fe080c13381eb0c46076c03f81df0d624b82007c2cf00de16ec1be808701aa059408a80ed0c46519c04382230dae129c0ae815b02b206ac43a887915c61a0c07a800f17e2433c8db834b149a04141a180d9041210841038062801f045435782b70da61e6c3cf922908ee1d1c85e830703aa09cc197800f00aa066207ac37d01da088c001801b202a372436f8ac3061e0d1a037c37d010e09bc253806f015e1484842817e817b02f496b928c810f2aac0f180650df2047c557862306fa4e2408b8a8906fe070454e86a3022a099c54f807f0a3202cc55386b101ea4b8455184eb010e049c1e186590b0d045e0df8aa8813b29340f684eb013902d62fe82a7044a18949468b3d1dc6082409d93fa810b2b5c04280b519c2144c08b40b5810a06bc68f4085810a07cc05a835d06be13341268b44816b091c05a819b012614cc09781511a0d04be670819b002a133409785211a3e186c0fd83e508ce519c12c949705fa18845d18b451a2649d40b641fb83e6529441b913f22da05b61ba8c3c816b02d41bb8246816b02d40fd816d01260a920b6d26507123dea05ac24b001a347c5d18ce103f6149c0a78c8303e60dd461e90bf109221343c18747005a06641b2838906c62d1405a84cd138a087c0b682b3235a0c0c16c424d95ae053c1b48c8284970de4123c14f1905091634a825083af16840eb424389de30a20cbc3510d160ad4199417f95922bcc56a807f04cd04e609c8184802f005c0cb4139815e05840bf807f027107ee5d180b319c1068e0d191fb1f4a159205ec6250bfa089447b8089017901662ee8acf0e1a2be2002c00518e2267402c41d78c4217dc34a915b0ac23e149bf8580800b00146328151153900161be8c1503f60f94290908506fe2a9c0028c6100ff075c30c807e83f731b40fd938918d507ee37f805883b3000411c825482cb143c28c8ac282030dfc932406d89ea01b404d8151039d026e0328245027901b61bc8065143a13d4280800d03f6090c12381cf020201b40ec8aa904ce42141be809b080a088c30f8af3152a197435681d702ca0adc3c59424848f019427a831e84870dfc0e78065143a0dec03480530df20bea120c50908ba001c12080b30dde10140f74241800e016a11cc2dd0439077611c82a880a7014c0ee408180a6020208fc053023d08d60298e2281a3014c068423180a622fa080c053020102e602980b88257014c095422d80a60a820bdc05302f5037e02980de8197014c065421780a6315a070c05301c108560298d58839f014c0e7421180a6283a107c05307b9083602988568247014c091420580a62ff2101c053270507fe0298a7c83fb014c5b141fb80a61c120fbc053160107ce0298d1c83e3014c65441ef80a62b920f6c05314ad07ae0298a9883cf014c56c41e380a62ab20efc05315ed076e0298acc839b014c55e41bd80a62bf20d6c0531a1106360298c0a830f014c62d418580a634620bfc05319f505860298bc482af014c6af414380a6329209ec0531a6904e60298d508267014c1b940c180a630ba02cc05318dd00fe0298aee803b0b2400e4027827e04cc795401780a6005c0a18523210a0cf4401885127121acc1c7837907120e341be80c104ea016465181fb0052009c0108695093a0f4c2d5850100f604e49e38441007e037a09cca1308ca287209ac135027a2b3a033c1570d1101260298359117e1be42a2404582ce05c46b6404182e23aca01dc1711d2500561b181cc800f005402080070a46147c0a88139030d00560298161025e010400380490a460a8428f84a702a20054296926507120e3401d86df00ce27bc7968f5f1eea3ddc7b48621130a0fac09986c90402090c90d403b8a1201147b181271f1e3e247b7803b07d6034c364820113b6486a00ac05300920a840a68161000e148c28f84f10c7600520b0c1510a3e148c122800680af345493285368083010400385230a3e091403280070082148c9e1837705f5010602982a102fe147c29180070c4a0584296804111ee06841bb81ef07120e3402b89c70d9215120bfc053000e012429182a10a3e05fc12284ef029905fe0298049054218940a680070a46147c0b0c4ef00cd001e029851f117e0ddc003414d80020872003c053029a04bc02485230542147c2848151030e34f469c8baf0c361a74920884b2362058432588fb0b12001c2fd9467088a18844018d2f24d2311c35d9134800f014c0a6812f0a12147c0a881870a4634f45d78d390d3a058432585890c36490442587c5247602cc02482a1198a0ffc22d83c300a634e400381ed01fe349c34285ed186a15320b0c05308ba119c38e83ff19890536029851f00ca0bc2024c0530542147c02482dd0db601040a684ef117d) (ReplayFast.packedGroup 6 0x27e2fd8008813b119c004408f88de0022034c46d0011007e3228008803b192c0044017893a0f7c31290af078217dc00b822f011d005e23e801f0822027a007c2c70039002e80b81911ec9002600583790016005c004800e802f01a400b800a8137147438e4091869e07aa03ac363037101b6311946680a300c4a27402d8a2219e200dc0c300b5002e0368aff001305440048ae100120c7c00483790135002600580750602014423e84f500120de404893c31a3604542ca801b042213c4016836527f2046c760409180120de40e74009801601442dd93c3001101a6640814f00a9002e03483790016026a034c017001601d41808068801701d4180800a80eb01d43c88c4306fa026a03ac0af06ea0df403680099a36329c0a7800880db4f0c028405380620e62028c07500a2002c1ba805280a3014c028837510690146180806d00a2055a029c053028501b60368301143a0ddc10b406d830a28740b08301042e146c3579251109248a40da818d00ea0d8c0364075837a054409e406da1a600b2029c14f0379014602986b100a1014e029813d0a424b84842862b0271014e1bc815d028501461bf8138809f11b419d4031871e0e2c1c3807500620aac19d80510206043407a4031812201d41c3838f0676039c0278377057a00c4157404f871e0cec07380b90126019450e809100ea03b41c3838b00a602742bb804f021a01b205cc09100ea0e1c1bd94b9161d02460328a1d012201d41c3838b071e024c19d809d09a6013c0e38100813b119436f83c9031243ea048c091053603b41c7828d00ca083c50e883502ae1a741ba814304460494284925110961dd413b80b8812301d414d80ed06020da41c1405380ca014c50e407581da0e3c071933500da04640e782ab0676014403a8383023a015203ac0e3266a01b408c826701da073c1c7833b08ce01d404985330c820a9c082838707164b240f481c90a4e019c091809d012211941ad824082330e1c1c7811880db03b41c3838f053e073c03688d081c701940768387071e038c14f829b0506073c0fe805881c70e1c1c780e30676024c68a814d02e60162071c0ed070e0e2c1c78105039e0a9c08f84a701c60cec0e584671a2a0164527821d01be1b7c0918375065a07aa08fc0ed070e0e3c02a86db03d2047c29382e8823f03b40e7838f04fa0cea08cc09311a1045e168940282030e1c1c5810d05e903d68f9918c80c30e2403040dd8712011c16e81dd17e614bc0368a0501ba4bdc08091030091011e0238533020614d4023c047252e0e3c0b780f502320e3408b411983263ba208bc119022e064c779411983263c2a08bc52f01d6064c78240f582e6000206ec0212801011e16e929701ba05bc1c7834b1d6e3afc0b980470a5e3af4075838d1d7103ae1f582010d92500401092f7059a4a8a06ec2dd252e0374759817d01263b0206ec2dd02f2060c0498ff681af192c0aa40d5a15603741688f6f214e09cc85c40bd8f120c4205ac69909ea14dc61d80ff071e046496d864a815b00541b181b901fd024636186bf0d8243fa037c4670a6d018e065853280b3257c3bd40358c9600d4324405580120702009c1b71211002602a81cf00aa016402d8009010e2b3c03782670c3e0244573801315f2065c082822b2976105a009c055094e002415380910a1a016457385fd00b62c0c3418621002606a4a338227157e018c10a84fa812301bc02a8009054e0244082836b07060cdc19c812d033e014447d842e812301bc133808700b2015400482a7159e02cc25381350c3e016c8db879d0f8a10bc1fe940d11f501be02c805500120a9c56785fd1606016c253862504b24a3447b8abf0b1211741ff8135055a2be4a08823306f62bc40cf8a9b00c60454037810505de1b643c5923b017901be02a818f00b301540e7851b010e0024153806f0d4e015402c810501220d2c40f826704b201d4353851b020a207c13388f708ba189430d84191096212442387c524521e6406b85c108ae02b4a2c81d3217a07ac37c8a96812300242fe806f00aa0e0c91f88f7016a0ecc0cf921280b30024037805506d601641c1406f8d4e002402a84a7010e073c03786f91596145c20c884b108e1dd43e291b10f320dec13391b7066202cc0828af510460dac15d833701561ae4903406f80aa073c00486a703ee076c20c884b236201bc082836b1c560cdc01f812d293a067c03e81de80df01540e78009054e076c04386a70a2e106442591b10f8a1dd42fe8237059a0dec1338331103e077c10281ff03c2004c0488ccb0399016631283b3033e018a004c0550012016c0378b030d06073c52c85f3010e088411a86d300b21e6c41e82f909d2035413391b70b7e04141ac85dd085e2be41fe947881ab129c02a813500b62c0c34180870da6096455f84fb15ce046456781e507fe2be429d946a80b3471c27184a700aa04d4004806f160610540438a59044208d406a8bd32576197c082835900b2177436280eb0965035658181cf0f3a057402d8a590be608843698ae702262afc56783ff27522be42ee86b9020a0914478406f80aa002402d8a590be6021c1108235094e2a6c15b86af039e2c0c3418135022a433c0ae943d08021e743cd8ae7022613a40e98769236248a4271811905de0c1c56781050d8e1b2434c870d096e2be41e184850c42))) (q (q (ReplayFast.packedGroup 6 0x124001819d00160804364813f011a0194023816b02e6004c0818067032200e47928037092a3df2033c08d1e6e40e47d180c507d61254819803702c5011e00582010d9204fc04681f7111e1b7c0098103159600e479b90390166028a01cc201027e06447c583eb01a6486c08a81c4800704941c6838f252e000c77990bb00ca00e404c4003a52e04941c4838f0092011c07886c9000607dc36f90de808f0804023806500e1011e00f9297024a0124761806702d6011c75740678d92080409f809503ee3abc36f8f0f020603ac7824049824a0e3c86d8049207a0e341c4819121fa44547c88065252e18e47854049803e049416e8067071a0122033c1251fc605ac1c49114809304941c790db21fa080400f82dd1fc60e2488a823f022e0414180805e803f007c36c86d70db6012200fc1250db601543d4838f000a19dc33685d10b920e340d083890152131413a85991a66019400f405f871a0e2413a405d824e02ea02cc375000901361ba8054805f1c5c0ad4023812e04e44b6400f801e1424094400f8062003a010ca4f252e272a007c04f001e0084064804d252e04c2010c00f06f2013c0f481b6801f00840188377009e0dd41b4822906924b24007802300b2017402f80a528a600ba02fc2c90cfa19cc335804f06d208a436d86090216028413282f3080e0edc0d185731a660fd408d819f02520034037405d809e01cc05285b904260194028402386d24a5c0a980b6804300c402783690452009401180210692017494b804d101e210c974800d00f601dc1e0810f04bd01760278229069219f4010803106ea0da4053805d005e0e3483a901d05d200340328cf302fd00be0278229069207a41bb837506d21b6c02f800d005d017e339866b00da017c0fa823880bf041402f8f8500cd01b6339866b020a0244091832d23e64cd40fa8a4e80bb21ac02e4063826a2bb202fc10501aa099a02cc0650161013e1b58365000901161b5805302960cea017c3650192014a004c515134a0202002c0050012018c0744009805e001407480090266094c1308045009e1b640db404f800a00bc004813304a609840748045009e02242e98032809f00bc94b80090266096c0748007009e03a41168009026600bc12d80050e5a4cd444940458dae1bd4044833a805f03a4002802f0087024c12a402f800a4cd402180e9005e03bc0a6803b80760644020402f81d200140218877266a0534022802e8087001406580e8805f04cc0178d150e2e019408c4033885e06da017c005067500ae0be8382801303a4004800501950026002802f01d221dc4689335252e0162002c38f000a06540178389000a017c004838d1ed23d7c10081931e5a4cd478d852f006604dc4c2815f1eea086c7b98f7700561b244f68180800b017c00484e9000a03a41c6802f029e0e247bd90ed0086064481893351fb20e3c2978033026e43244c2910f040218d488a80d701fe1b241f58589192a13340f8807916f5017e074805f0dae1b64024405f80be0e3c0048005005e03a494b838901ba275202fc06500120e3c02f85c90ba2025a02fc38f00ca002400280e9071a00bc94b838901ba0f8c0b4897508361b2409f8201099a14bc0b6801d01fe0a540b280d30302074411d88c28013001402f80650a62027403492652802009401092f70011017e036805f000a03a4957806502020122036c0050a62039402f80e9071a00bc99a8147021e004c0148065013a048c0248101071209ac23281612639017e9d0800587120012027c15b085e03ca002c0e9000e14b41c6802f018e1b5c29086f5071e06841be837f24ce4994027807d01fe007403680cf25be053c0a880fd00be2f7c1cb8004818f00bc074822d0a5a0e341c7819f01b2031c08780f700ca056c27281b681b30194116807d2782008c010818b036d013e4598635115100be074834b01be0194017838d009e01f60578031033e03d4296822d000e047c03e85d3018615fc079826d09ca0e0c0d2867d1239013e02780e8805f03a4017804f97e606aa017c0e90696037c032802f036e02bc00688d100a60524095804f085e174c0c1402f827a030c1be80d906fe3454029818901b608643df802f11a2003417441b7800e149a0d5c14f02a208c41ae8bde8333102427340e981d2066433d819a8353057404341a7825a2afa0cdc0e90406021a0ccc065025e0152074c79100a9005e4688255047a09840744009802e0022027c04f001102d605a800880df01bc00440ad815a00220cbc1d7001100d601a8008802b005400440db81b60022015c02b0011025e04b800880eb01d4004414182820022036c06d001103ce079800881ff03fc004418da7ba00220c4c3430011036606c800880a301440044185846600220a5c14b0011060e147800882ff069c004417d91ee00220bcca27001105b6502800882cb501c00440cf819e00220b0c1f90011056e47d800882b3484c00440b1816200220abd43f00110556a2b8008828706a4004413da7c2002209dc2d7001101f603e80088273519c0044135a2c20022097d389001104b612c800882570a8c004412797da002208fc3b300110476a088008823718b48ed411985860022086d31b00110406476800881eb465400440ed8b4a0022073c5a30011038e31280088187188c00440b98c420022057c5fd0011) (ReplayFast.packedGroup 5 0x540424019959600c400085090022015455d83ff2916002430d8011036617cc366806524a2087c0ba809b10964ea429c845d00c62bd200ac0650062004400481b3025a04e413380b924a225e457a4013801204840088055009e07a2008c013010e0574008401380121be4565948b00221014004861b00ca003c37c8a550be6145426d80310d9a00b409181391f1a02e45768af50a721a940ba401180121e44066400980ca000c00c806500262be405c8b0300222b9c01886cd0272047455f8af10806007c52c802300120414070801b107e20f43c1803d15362b3c1c08106801300c403a8015003a067c0d08008804700440c7401f817200c4057804f001e04340ab8189028600140a5822702b10066032801315f202e40088ae7006213ac09c8abe80272c0c341801115ce0194018801309d213ac55f81a700a2027409c8267159e16240ad9367108a0eac57885eb0a9a1fd43f9939d258e088c0114013803e099c5678619003229640098af10a762c0c341801115ce1b342029489089220fc40082f9258e008e0848086803f00441bb818e8027006452c853b00222b9c0098005003620fc56784050866522a009c065015a006452c85f316061a0c0088ae7010e088400982f880330044573800f0351004e41f865d159d0046008879100aa003c52c8adb09b6044c55f804d0e4a0ddc56782670c3e087c0328a9b00fe2be40c28197033e2bc400a824902090046006800080070df41bc80028017083412180c0800704bc2dd80c30dae001402a80010d3200343798427002614b41c6803106fe04f40d0819f071204e400e8057019e0024a0d800b01a205ec00186c902e60042005c00b0362048c36481711df1004e0028699084e01540a68537011e027409d812304aa21dc4be86c905d60082008d02303223dba005d02f03223de2004c0ed01ce0062001c16f124100060008193032a04941c780650006002c7948f33071a0e240138f2b1e5a08043648009000a01841bc8129037602041e2835f1695002616683350f2a204438186ed0a3a06bc088800880172fcc092800124ca0dfc1bb81bb06b205440a7851d18e9000e00f82dd00ca04941c78389000600141ba9099005203e407d80110691000600f812500020b741c7800b07120dd484c802901f203ec1a48065002317542e6802302d9002e00f800105ba049400280038712470c02f4001809204940d0838f071a0e24001814520621b240c88f7b252e3bf40418065005e00040058103223223540bb400b871e068406b910f01fe0174a008011013e009496d91048003007c94b8efd024a05c44ea80dd0001000e092838d071e)) (q (ReplayFast.packedGroup 4 0x40328003031a06da003c015194600c4003800100ca000c0a6800b8a5a056c0194007806200040038065002a328c00c852d02b610bc0058123003a0054651838d0d92006a00ec1711d7d006e0b88eb8803300c40008007002a328c032801900160cec5178069011e006c01080bf02aa10ba00dc015003604543648c2d09e2061a00dc007010a1b24517401982ce0102005c015001604541f284ed09e206b200bc255002e0c1200ac05900320054587833705760684000800d0a5a001c055837b003617740d283290ce2066403281790169006e02c801906ea000400a837d066e036402c801900020cdc00a8007015614b400681a1071e470c0a382bb0036070c025806501fe03cc05e806a80371ee400e4019802a0cdc0294015871204941c4837d000e0034027837b0a6e34540328527013a1b64685825503b20c54077803a80230e241bc81e9001206dc00040098022002400a81e70026016c0fb869d03b6147430d9241109248a407481e906ea0d8c0f581b5020900563c88011801207dc00481ef03b61014009805b0d3a1b3c00881ed00ca518442587c5002a099c762948908ba00fc07f833a802b0ddc074401380ca000a008c009001e066a004c0010026002437680110a4d004e00085090026004400480650df22b2c00c80510b12) (q (ReplayFast.packedGroup 3 0x140058065008a0004005800506d2019400180150a5a00aa002c00b000e0004006800f00220012007c04f11a1002e00783890015003e19d800f00ca0274685400f800e010a005c007001e082c000800b002e440c032801500620e348c682f5057e004c1c180e30a5a00d2007c00b002e440c032800f24e24f0404f808b0282019400a812d0705003e0008007001d005e003800500020044007c00d11a1002e0058065006217542e680f50001002e03280310baa176c2e68007012e005c0b64007800e08b4000400780ca000c0038001071e002a003c007001e01940008003127606da007c065001e01140024007800e) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30826 : (runProg 6 (evenMask 217) (s30826,get4 s30826 0) p30826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h103 h106 h108 h112 h124
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30826 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,Z7212,(R u1 Z6 1)⟩,⟨(R u4 Z987 4),Z4689,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1877 53),Z5407,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2785 117),Z6358,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4029 u78 78),Z7483,(R u1 Z176 1)⟩,⟨Z1161,(R Z4795 u78 78),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5555,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2946,Z6666,Z2946,Z2946⟩⟩,⟨⟨Z446,Z4256,Z7728,Z446⟩,⟨Z1341,(R (R Z4901 u78 78) u124 124),Z1341,Z1341⟩,⟨(R u112 (R u106 Z2385 106) 112),(R (R Z5751 u103 103) u124 124),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6865,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z670,(R Z4472 u103 103),Z670,Z670⟩,⟨(R u95 Z1590 95),Z5226,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2660,(R Z6010 u108 108),Z2660,Z2660⟩,⟨Z3551,Z7018,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7243 u108 108),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z4712 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1939,(R Z5428 u124 124),Z1939,Z1939⟩,⟨(R u117 Z2833 117),Z6441,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z270,Z4126,Z7581,Z270⟩,⟨(R u96 Z1219 96),(R Z4817 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5580,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u57 Z3002 57),Z6735,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4306,(R Z7825 u108 108),(R Z540 u79 79)⟩,⟨(R u95 Z1384 95),Z5100,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u112 Z2430 112),Z5816,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3373,(R Z6896 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z4520 u103 103),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨(R u65 Z1689 65),Z5281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,Z6074,Z2693,Z2693⟩,⟨Z3596,(R Z7048 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7287,Z88⟩,⟨Z1095,(R Z4752 u78 78),Z1095,Z1095⟩,⟨Z1969,Z5480,Z1969,Z1969⟩,⟨Z2904,Z6510,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z335 4),(R Z4178 u124 124),Z7645,(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R (R Z4850 u78 78) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5682,Z2234,Z2234⟩,⟨(R u64 Z3058 64),Z6760,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4354,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),(R Z5147 u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5855,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3424,Z6936,Z3424,Z3424⟩⟩,⟨⟨Z901,Z4605,Z901,Z901⟩,⟨Z1761,Z5306,Z1761,Z1761⟩,⟨(R u53 Z2735 53),Z6158,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3682,Z7107,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3987 u78 78),(R Z7439 u108 108),(R u68 Z160 68)⟩,⟨Z1122,(R (R Z4773 u78 78) u103 103),Z1122,Z1122⟩,⟨(R Z2052 u48 48),(R Z5521 u103 103),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2929 57),Z6562,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4222,Z7683,(R u68 Z373 68)⟩,⟨Z1317,(R Z4879 u78 78),Z1317,Z1317⟩,⟨(R Z2344 u77 77),(R (R Z5722 u103 103) u124 124),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3183,Z6814,Z3183,Z3183⟩⟩,⟨⟨(R u13 Z653 13),Z4388,(R u13 Z653 13),(R u13 Z653 13)⟩,⟨(R Z1522 u32 32),(R Z5187 u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨Z2608,(R Z5872 u124 124),Z2608,Z2608⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z952,Z4641,Z952,Z952⟩,⟨(R u4 Z1827 4),Z5336,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,Z6294,Z2753,Z2753⟩,⟨Z3732,Z7161,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3792,(R Z7222 u108 108),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4696,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R Z5412 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z6374,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4034 u78 78),Z7501,(R u65 Z207 65)⟩,⟨(R u95 Z1175 95),(R Z4799 u78 78),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u121 Z2126 121),Z5561,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),Z6690,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4277,Z7750,(R Z466 u42 42)⟩,⟨(R Z1366 u31 31),Z5065,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,Z5794,Z2401,Z2401⟩,⟨Z3323,(R Z6874 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 (R u13 Z709 13) 15),Z4490,(R u15 (R u13 Z709 13) 15),(R u15 (R u13 Z709 13) 15)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5232 u124 124),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2666,Z6022,Z2666,Z2666⟩,⟨Z3575,Z7023,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z7250,(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z4718,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1948,Z5446,Z1948,Z1948⟩,⟨(R u117 Z2845 117),Z6454,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4143,Z7586,(R Z279 u78 78)⟩,⟨Z1224,(R Z4822 u78 78),Z1224,Z1224⟩,⟨Z2194,(R Z5584 u124 124),Z2194,Z2194⟩,⟨(R u57 Z3012 57),Z6742,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4312,(R Z7834 u108 108),(R Z545 u79 79)⟩,⟨Z1391,Z5106,Z1391,Z1391⟩,⟨(R u112 Z2482 112),Z5827,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3380,Z6905,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R Z4536 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z5287,Z1706,Z1706⟩,⟨Z2705,Z6092,Z2705,Z2705⟩,⟨Z3625,Z7071,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3883,Z7400,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z4757 u78 78) u103 103),Z1101,Z1101⟩,⟨Z1975,Z5487,Z1975,Z1975⟩,⟨(R Z2909 u128 128),Z6538,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4183,Z7649,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R (R Z4855 u78 78) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u108 108),Z5693,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3071 64),Z6781,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4358 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u77 77),Z5168,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2560,(R Z5860 u124 124),Z2560,Z2560⟩,⟨Z3470,(R Z6941 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z911,(R Z4612 u124 124),Z911,Z911⟩,⟨Z1787,(R Z5310 u124 124),Z1787,Z1787⟩,⟨(R u117 Z2739 117),Z6185,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3690,Z7116,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3993 u78 78),Z7447,(R u68 Z164 68)⟩,⟨Z1126,(R Z4780 u78 78),Z1126,Z1126⟩,⟨(R u112 Z2071 112),Z5527,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2933 121),Z6614,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z384,Z4234,(R Z7692 u108 108),Z384⟩,⟨Z1325,(R Z4889 u78 78),Z1325,Z1325⟩,⟨Z2348,(R Z5727 u103 103),Z2348,Z2348⟩,⟨(R Z3208 u128 128),Z6826,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u13 Z657 13),Z4398,(R u13 Z657 13),(R u13 Z657 13)⟩,⟨Z1531,(R Z5191 u124 124),Z1531,Z1531⟩,⟨Z2613,Z5962,Z2613,Z2613⟩,⟨Z3531,Z6982,Z3531,Z3531⟩⟩,⟨⟨Z966,Z4648,Z966,Z966⟩,⟨(R u4 Z1834 4),Z5354,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),Z6309,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3738,Z7190,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,Z7228,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z4700 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u103 103),(R Z5416 u124 124),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2809 53),Z6394,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4038 u78 78) u124 124),Z7518,(R Z225 u77 77)⟩,⟨Z1189,(R Z4805 u78 78),Z1189,Z1189⟩,⟨(R u106 Z2171 106),Z5565,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6713,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z493,Z4293,Z7757,Z493⟩,⟨(R u95 Z1372 95),Z5084,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2415,Z5807,Z2415,Z2415⟩,⟨Z3341,Z6879,Z3341,Z3341⟩⟩,⟨⟨(R u15 (R u13 Z716 13) 15),Z4498,(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R u96 Z1643 96),Z5250,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2670,Z6042,Z2670,Z2670⟩,⟨Z3585,(R Z7028 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,Z7254,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4723 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z5453,Z1957,Z1957⟩,⟨(R u64 Z2877 64),Z6470,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z290 15),Z4160,(R Z7625 u108 108),(R u15 Z290 15)⟩,⟨Z1235,(R (R Z4838 u78 78) u103 103),Z1235,Z1235⟩,⟨Z2207,(R Z5661 u103 103),Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z6746,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4324,(R Z7843 u108 108),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z5111,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z5831,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩,⟨Z3388,Z6911,Z3388,Z3388⟩⟩,⟨⟨Z869,(R (R Z4544 u103 103) u124 124),Z869,Z869⟩,⟨(R Z1736 u42 42),Z5291,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2716 u124 124),Z6118,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3641,Z7078,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3889,Z7421,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z4763 u78 78),Z1108,Z1108⟩,⟨Z1986,(R Z5500 u124 124),Z1986,Z1986⟩,⟨(R u57 Z2916 57),Z6546,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4190,Z7667,(R u4 Z352 4)⟩,⟨Z1300,(R Z4868 u78 78),Z1300,Z1300⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z5699 u124 124),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6788 u108 108),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 (R u13 Z603 13) 15),Z4364,(R u15 (R u13 Z603 13) 15),(R u15 (R u13 Z603 13) 15)⟩,⟨Z1507,Z5178,Z1507,Z1507⟩,⟨Z2583,Z5864,Z2583,Z2583⟩,⟨Z3489,Z6946,Z3489,Z3489⟩⟩,⟨⟨Z916,Z4626,Z916,Z916⟩,⟨(R Z1813 u103 103),Z5323,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2743 117),Z6202,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3719,Z7126,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4008 u78 78) u103 103),Z7451,(R u68 Z168 68)⟩,⟨Z1130,(R Z4784 u78 78),Z1130,Z1130⟩,⟨(R Z2079 u103 103),Z5531,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2937 121),(R Z6634 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z4241 u124 124),(R Z7713 u108 108),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1331,(R Z4893 u78 78),Z1331,Z1331⟩,⟨Z2368,(R Z5731 u103 103),Z2368,Z2368⟩,⟨(R u95 Z3255 95),Z6835,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u13 Z661 13),Z4408,(R u13 Z661 13),(R u13 Z661 13)⟩,⟨Z1544,Z5207,Z1544,Z1544⟩,⟨Z2639,Z5978,Z2639,Z2639⟩,⟨Z3538,Z6989,Z3538,Z3538⟩⟩,⟨⟨Z970,Z4679,Z970,Z970⟩,⟨(R u68 Z1848 68),(R (R Z5370 u103 103) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),Z6326,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3756,Z7195,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,Z7236,(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),Z4705,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,Z5422,Z1931,Z1931⟩,⟨(R u53 Z2819 53),Z6418,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z249,(R Z4044 u78 78),Z7572,Z249⟩,⟨(R Z1208 u32 32),(R Z4811 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2182 106),Z5576,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6721,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z522,Z4300,Z7763,Z522⟩,⟨Z1376,Z5088,Z1376,Z1376⟩,⟨(R u15 Z2419 15),Z5812,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3355,Z6890,Z3355,Z3355⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4504 u124 124),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5265 u103 103) u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2675,Z6061,Z2675,Z2675⟩,⟨Z3591,Z7038,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3874,Z7280,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z4728 u124 124),Z1082,Z1082⟩,⟨Z1963,(R Z5463 u103 103),Z1963,Z1963⟩,⟨Z2895,Z6493,Z2895,Z2895⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4172,Z7639,(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1250 57),(R Z4845 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2215,Z5676,Z2215,Z2215⟩,⟨(R u121 Z3040 121),Z6753,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4340,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1422,Z5129,Z1422,Z1422⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5835 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3417,Z6915,Z3417,Z3417⟩⟩,⟨⟨Z888,Z4592,Z888,Z888⟩,⟨(R u106 Z1746 106),Z5302,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2723 53),Z6138,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3671,Z7084,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3980 u78 78),Z7430,(R u4 Z155 4)⟩,⟨Z1115,(R Z4767 u78 78),Z1115,Z1115⟩,⟨Z2002,Z5505,Z2002,Z2002⟩,⟨(R u57 Z2922 57),Z6556,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4206,Z7676,(R u68 Z366 68)⟩,⟨Z1311,(R Z4874 u78 78),Z1311,Z1311⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5705 u124 124),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6795,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 (R u13 Z611 13) 15),(R Z4377 u103 103),(R u15 (R u13 Z611 13) 15),(R u15 (R u13 Z611 13) 15)⟩,⟨Z1517,Z5182,Z1517,Z1517⟩,⟨Z2600,Z5868,Z2600,Z2600⟩,⟨Z3498,Z6964,Z3498,Z3498⟩⟩,⟨⟨Z938,Z4634,Z938,Z938⟩,⟨(R Z1817 u103 103),Z5328,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2748 117),Z6218,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,Z7134,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4019 u78 78),Z7477,(R u68 Z172 68)⟩,⟨(R Z1154 u31 31),(R Z4790 u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2100 57),(R Z5538 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),Z6647,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,Z7721,(R u65 Z427 65)⟩,⟨Z1337,(R Z4897 u78 78),Z1337,Z1337⟩,⟨(R u112 Z2377 112),(R (R Z5747 u103 103) u124 124),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u64 Z3265 64),(R Z6843 u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z666,Z4414,Z666,Z666⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5219 u124 124),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2648,Z5990,Z2648,Z2648⟩,⟨Z3543,Z6997,Z3543,Z3543⟩⟩,⟨⟨(R u4 Z980 4),(R Z4683 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),(R Z5394 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),Z6340,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3778,Z7199,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,Z7215,(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z4690,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z5408,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2786 117),Z6361,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u13 (R u1 Z180 1) 13),(R Z4031 u78 78),Z7486,(R u13 (R u1 Z180 1) 13)⟩,⟨(R u95 Z1163 95),(R (R Z4796 u78 78) u124 124),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u121 Z2121 121),(R Z5556 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z6674 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z461,Z4257,Z7730,Z461⟩,⟨Z1349,(R (R Z4902 u78 78) u124 124),Z1349,Z1349⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z5752 u103 103),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6870,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨Z672,Z4480,Z672,Z672⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5227,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2661,Z6014,Z2661,Z2661⟩,⟨Z3566,Z7019,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7244,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4714,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1942,Z5429,Z1942,Z1942⟩,⟨(R u117 Z2834 117),Z6442,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4130,Z7582,(R Z275 u78 78)⟩,⟨Z1221,(R Z4818 u78 78),Z1221,Z1221⟩,⟨(R u106 Z2187 106),(R Z5581 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3003 57),Z6736,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4309,Z7827,(R Z541 u79 79)⟩,⟨(R u95 Z1385 95),Z5101,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u112 Z2433 112),Z5824,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3375,Z6897,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),(R Z4524 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5282 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,Z6078,Z2698,Z2698⟩,⟨Z3601,Z7050,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3880,Z7290,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,(R Z4753 u78 78),Z1097,Z1097⟩,⟨Z1970,Z5484,Z1970,Z1970⟩,⟨(R Z2906 u128 128),(R Z6514 u108 108),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4179 u124 124),Z7646,(R u4 Z339 4)⟩,⟨(R u121 Z1274 121),(R (R Z4851 u78 78) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,(R Z5684 u124 124),Z2235,Z2235⟩,⟨(R u64 Z3059 64),Z6761,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4355,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u124 124),Z5159,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5856,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3427,Z6938,Z3427,Z3427⟩⟩,⟨⟨Z903,Z4608,Z903,Z903⟩,⟨Z1765,(R Z5307 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z6162,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3683,Z7108,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3988 u78 78),Z7440,(R u68 Z161 68)⟩,⟨Z1123,(R Z4775 u78 78),Z1123,Z1123⟩,⟨(R Z2055 u48 48),Z5523,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2930 121),Z6602,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4224,Z7685,(R u68 Z377 68)⟩,⟨Z1319,(R (R Z4880 u78 78) u124 124),Z1319,Z1319⟩,⟨(R Z2345 u77 77),(R Z5723 u103 103),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3205 u128 128),Z6819,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u13 Z654 13),Z4390,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R u96 Z1527 96),Z5188,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2609,Z5914,Z2609,Z2609⟩,⟨Z3506,Z6978,Z3506,Z3506⟩⟩,⟨⟨Z958,Z4642,Z958,Z958⟩,⟨(R u4 Z1828 4),(R Z5337 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),Z6298,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3733,(R Z7164 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3793,Z7224,(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z4697 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z5413,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,Z6378,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),(R Z4035 u78 78),Z7502,(R u65 Z208 65)⟩,⟨Z1178,(R Z4801 u78 78),Z1178,Z1178⟩,⟨(R u121 Z2128 121),Z5562,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),Z6692,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 Z476 106),Z4278,Z7751,(R u106 Z476 106)⟩,⟨(R Z1367 u31 31),Z5067,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2412,Z5795,Z2412,Z2412⟩,⟨Z3331,(R Z6875 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z710 15),Z4491,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5233,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2667,Z6030,Z2667,Z2667⟩,⟨Z3577,Z7024,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,Z7251,(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z4720,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1949,Z5450,Z1949,Z1949⟩,⟨(R u117 Z2847 117),Z6456,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4144,Z7593,(R Z280 u78 78)⟩,⟨(R u96 Z1226 96),(R (R Z4823 u78 78) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,(R Z5585 u124 124),Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R Z6743 u108 108),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z546,Z4314,(R Z7835 u108 108),Z546⟩,⟨Z1394,Z5107,Z1394,Z1394⟩,⟨(R u112 Z2484 112),Z5828,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3382,Z6906,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R Z4538 u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5288,Z1712,Z1712⟩,⟨(R Z2713 u124 124),Z6094,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3632,Z7072,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,Z7412,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,(R Z4759 u78 78),Z1102,Z1102⟩,⟨Z1976,Z5495,Z1976,Z1976⟩,⟨(R Z2910 u128 128),Z6541,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4184,Z7650,(R u4 Z346 4)⟩,⟨Z1282,(R (R (R Z4856 u78 78) u103 103) u124 124),Z1282,Z1282⟩,⟨(R Z2239 u108 108),Z5694,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3072,Z6782,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z589 68),(R Z4359 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5169 u124 124),Z1500,Z1500⟩,⟨Z2576,(R Z5861 u124 124),Z2576,Z2576⟩,⟨Z3471,Z6942,Z3471,Z3471⟩⟩,⟨⟨Z913,Z4614,Z913,Z913⟩,⟨Z1789,(R Z5311 u124 124),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6190,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3691,Z7118,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3994 u78 78),(R Z7448 u108 108),(R u68 Z165 68)⟩,⟨Z1127,(R (R Z4781 u78 78) u124 124),Z1127,Z1127⟩,⟨Z2072,Z5528,Z2072,Z2072⟩,⟨(R u121 Z2934 121),Z6618,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,Z4236,Z7693,Z387⟩,⟨Z1326,(R Z4890 u78 78),Z1326,Z1326⟩,⟨Z2356,(R Z5728 u103 103),Z2356,Z2356⟩,⟨Z3209,Z6827,Z3209,Z3209⟩⟩,⟨⟨(R u13 Z658 13),Z4400,(R u13 Z658 13),(R u13 Z658 13)⟩,⟨(R u96 Z1537 96),Z5192,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2623,Z5970,Z2623,Z2623⟩,⟨Z3533,Z6985,Z3533,Z3533⟩⟩,⟨⟨Z967,Z4673,Z967,Z967⟩,⟨(R u4 Z1836 4),Z5359,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),Z6310,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3739,Z7191,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7232,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),Z4701,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R u53 Z2810 53),Z6402,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,(R (R Z4039 u78 78) u124 124),Z7527,Z228⟩,⟨Z1192,(R Z4808 u78 78),Z1192,Z1192⟩,⟨(R u106 Z2179 106),Z5573,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2979 121),Z6716,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4294,(R Z7759 u108 108),(R u15 Z500 15)⟩,⟨(R u95 Z1373 95),(R Z5085 u124 124),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u15 Z2416 15),(R Z5808 u124 124),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩,⟨⟨(R u15 (R u13 Z718 13) 15),Z4499,(R u15 (R u13 Z718 13) 15),(R u15 (R u13 Z718 13) 15)⟩,⟨(R u96 Z1644 96),Z5253,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2671,Z6046,Z2671,Z2671⟩,⟨Z3586,(R Z7029 u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,Z7269,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4724 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1959,(R Z5456 u103 103),Z1959,Z1959⟩,⟨Z2878,(R Z6474 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z301 15),Z4166,Z7633,(R u15 Z301 15)⟩,⟨(R u57 Z1239 57),(R Z4840 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5672,Z2210,Z2210⟩,⟨(R u121 Z3037 121),Z6749,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4334,(R Z7844 u108 108),(R u4 Z555 4)⟩,⟨(R Z1419 u32 32),(R Z5112 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),(R Z5832 u124 124),(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩,⟨Z3412,(R Z6912 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z877,(R Z4546 u103 103),Z877,Z877⟩,⟨(R Z1738 u42 42),Z5298,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2717 u124 124),Z6126,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3642,Z7079,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3892,Z7423,(R u4 Z152 4)⟩,⟨Z1110,(R Z4764 u78 78),Z1110,Z1110⟩,⟨Z1995,Z5501,Z1995,Z1995⟩,⟨(R u57 Z2918 57),(R Z6549 u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4194,Z7671,(R u4 Z353 4)⟩,⟨Z1302,(R Z4871 u78 78),Z1302,Z1302⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z5702 u124 124),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6789,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u13 Z607 13),Z4366,(R u13 Z607 13),(R u13 Z607 13)⟩,⟨Z1508,Z5179,Z1508,Z1508⟩,⟨Z2585,Z5865,Z2585,Z2585⟩,⟨Z3491,Z6953,Z3491,Z3491⟩⟩,⟨⟨Z917,Z4628,Z917,Z917⟩,⟨(R Z1814 u103 103),(R Z5324 u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2744 117),Z6206,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,Z7131,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4016 u78 78),Z7470,(R u68 Z169 68)⟩,⟨Z1135,(R Z4785 u78 78),Z1135,Z1135⟩,⟨Z2083,(R Z5533 u103 103),Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z6638,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4242 u124 124),Z7715,(R u65 Z415 65)⟩,⟨Z1334,(R Z4894 u78 78),Z1334,Z1334⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z5739 u103 103),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u95 Z3256 95),Z6836,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u13 Z662 13),(R Z4409 u124 124),(R u13 Z662 13),(R u13 Z662 13)⟩,⟨(R Z1551 u78 78),Z5208,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2645,Z5982,Z2645,Z2645⟩,⟨Z3539,Z6994,Z3539,Z3539⟩⟩,⟨⟨(R u4 Z973 4),Z4680,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1851 68),Z5386,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R Z6330 u108 108),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3763,Z7196,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,Z7238,(R u65 Z25 65)⟩,⟨Z1018,(R Z4709 u124 124),Z1018,Z1018⟩,⟨Z1933,Z5425,Z1933,Z1933⟩,⟨(R u53 Z2820 53),Z6422,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z250,(R Z4046 u78 78),Z7575,Z250⟩,⟨(R u96 Z1210 96),(R Z4812 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5577,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2999,Z6728,Z2999,Z2999⟩⟩,⟨⟨Z523,(R Z4301 u124 124),Z7764,Z523⟩,⟨Z1377,Z5094,Z1377,Z1377⟩,⟨(R u15 Z2420 15),Z5813,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3357,Z6891,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R u1 Z1663 1),(R Z5266 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,Z6062,Z2677,Z2677⟩,⟨Z3593,Z7042,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3875,Z7281,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨Z1965,Z5477,Z1965,Z1965⟩,⟨Z2897,Z6494,Z2897,Z2897⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4174,Z7640,(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R (R Z4846 u78 78) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,(R Z5677 u124 124),Z2228,Z2228⟩,⟨(R u121 Z3041 121),Z6754,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4346,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1425 96),Z5130,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5836 u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3418,Z6933,Z3418,Z3418⟩⟩,⟨⟨Z890,Z4597,Z890,Z890⟩,⟨(R u106 Z1749 106),Z5303,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2725 53),Z6142,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3674,Z7085,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3984 u78 78),Z7432,(R u4 Z156 4)⟩,⟨Z1116,(R Z4768 u78 78),Z1116,Z1116⟩,⟨Z2003,(R Z5506 u124 124),Z2003,Z2003⟩,⟨(R u57 Z2926 57),Z6557,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4208,(R Z7679 u108 108),(R u68 Z367 68)⟩,⟨Z1313,(R Z4875 u78 78),Z1313,Z1313⟩,⟨Z2295,(R Z5706 u124 124),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6796,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 (R u13 Z613 13) 15),(R Z4378 u103 103),(R u15 (R u13 Z613 13) 15),(R u15 (R u13 Z613 13) 15)⟩,⟨Z1518,Z5183,Z1518,Z1518⟩,⟨Z2601,(R Z5869 u124 124),Z2601,Z2601⟩,⟨Z3500,Z6967,Z3500,Z3500⟩⟩,⟨⟨Z940,(R Z4637 u124 124),Z940,Z940⟩,⟨Z1818,(R Z5329 u103 103),Z1818,Z1818⟩,⟨(R u117 Z2750 117),Z6222,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3727,Z7135,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4025 u78 78),(R Z7479 u108 108),(R u68 Z173 68)⟩,⟨(R Z1155 u31 31),(R Z4791 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5539 u103 103) u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R Z6654 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,(R Z7723 u108 108),(R u65 Z428 65)⟩,⟨Z1338,(R (R Z4898 u78 78) u124 124),Z1338,Z1338⟩,⟨(R u106 Z2379 106),(R Z5748 u103 103),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3266 64),Z6844,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z667,Z4416,Z667,Z667⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5220,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2649,Z5998,Z2649,Z2649⟩,⟨Z3546,Z6998,Z3546,Z3546⟩⟩,⟨⟨(R u4 Z982 4),(R Z4684 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),Z5396,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2782 117),Z6342,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3780,Z7200,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,Z7216,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4692,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z5410,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),Z6362,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),(R Z4032 u78 78),Z7491,(R u13 (R u1 Z186 1) 13)⟩,⟨Z1165,(R Z4797 u78 78),Z1165,Z1165⟩,⟨(R u121 Z2123 121),Z5557,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z6678 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4258,Z7745,(R Z462 u42 42)⟩,⟨(R Z1363 u31 31),(R Z4903 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u112 Z2388 112),Z5792,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3317,Z6871,Z3317,Z3317⟩⟩,⟨⟨(R u15 (R u13 Z706 13) 15),Z4482,(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z5229,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2662,Z6016,Z2662,Z2662⟩,⟨Z3568,Z7020,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7245,(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z4716,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1945,Z5430,Z1945,Z1945⟩,⟨(R u117 Z2836 117),Z6450,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4132,(R Z7583 u108 108),(R Z276 u78 78)⟩,⟨(R u96 Z1222 96),(R Z4820 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5582,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u57 Z3010 57),Z6737,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z543,Z4310,Z7830,Z543⟩,⟨(R u95 Z1386 95),Z5103,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2439,(R Z5825 u124 124),Z2439,Z2439⟩,⟨Z3376,Z6898,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z840 65),(R Z4529 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R Z6082 u108 108),Z2699,Z2699⟩,⟨Z3613,Z7069,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3881,Z7398,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R Z4754 u78 78),Z1098,Z1098⟩,⟨Z1971,(R Z5485 u124 124),Z1971,Z1971⟩,⟨(R Z2907 u128 128),Z6526,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4180 u124 124),(R Z7647 u108 108),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),(R (R Z4853 u78 78) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2236 u108 108),Z5685,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3069 64),Z6762,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4356,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5162 u124 124),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5858,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,Z6939,Z3441,Z3441⟩⟩,⟨⟨Z905,(R Z4609 u124 124),Z905,Z905⟩,⟨Z1773,Z5308,Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6174,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3684,Z7112,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3990 u78 78),Z7441,(R u68 Z162 68)⟩,⟨Z1124,(R Z4776 u78 78),Z1124,Z1124⟩,⟨(R Z2056 u48 48),Z5524,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2931 121),Z6606,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4230,Z7689,(R u68 Z378 68)⟩,⟨Z1320,(R Z4881 u78 78),Z1320,Z1320⟩,⟨(R Z2346 u77 77),(R Z5724 u103 103),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3206 u128 128),Z6823,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u13 Z655 13),Z4392,(R u13 Z655 13),(R u13 Z655 13)⟩,⟨(R u96 Z1528 96),Z5189,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2610,Z5954,Z2610,Z2610⟩,⟨Z3527,Z6979,Z3527,Z3527⟩⟩,⟨⟨Z961,Z4644,Z961,Z961⟩,⟨(R u4 Z1831 4),Z5338,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z6302,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3735,Z7167,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3794,Z7225,(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R Z4698 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z5414,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),(R Z6382 u108 108),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4036 u78 78),Z7508,(R u65 Z213 65)⟩,⟨Z1182,(R (R Z4802 u78 78) u103 103),Z1182,Z1182⟩,⟨(R u106 Z2167 106),(R Z5563 u124 124),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2955 57),Z6694,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u106 Z482 106),Z4282,Z7755,(R u106 Z482 106)⟩,⟨(R u95 Z1368 95),Z5072,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2413,(R Z5804 u124 124),Z2413,Z2413⟩,⟨Z3337,(R Z6876 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z712 15),Z4493,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5234,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2668,Z6033,Z2668,Z2668⟩,⟨Z3579,Z7025,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3841,(R Z7252 u108 108),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R Z4721 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1951,(R Z5451 u124 124),Z1951,Z1951⟩,⟨Z2859,Z6462,Z2859,Z2859⟩⟩,⟨⟨Z281,(R Z4148 u103 103),Z7595,Z281⟩,⟨(R u96 Z1228 96),(R Z4824 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z6744,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4316,Z7838,(R u4 Z548 4)⟩,⟨Z1398,Z5109,Z1398,Z1398⟩,⟨(R u112 Z2489 112),(R Z5829 u124 124),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3384,Z6907,Z3384,Z3384⟩⟩,⟨⟨Z859,(R (R Z4541 u103 103) u124 124),Z859,Z859⟩,⟨Z1724,(R Z5289 u124 124),Z1724,Z1724⟩,⟨(R Z2714 u124 124),Z6110,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3633,Z7076,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R Z7418 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R Z4760 u78 78),Z1103,Z1103⟩,⟨Z1982,Z5498,Z1982,Z1982⟩,⟨(R Z2911 u128 128),Z6542,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z4186,Z7664,(R u4 Z347 4)⟩,⟨Z1288,(R (R Z4857 u78 78) u103 103),Z1288,Z1288⟩,⟨(R Z2240 u108 108),Z5697,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6783,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4360 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1505,Z5170,Z1505,Z1505⟩,⟨Z2581,Z5862,Z2581,Z2581⟩,⟨Z3472,Z6943,Z3472,Z3472⟩⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨Z1790,Z5312,Z1790,Z1790⟩,⟨(R u117 Z2741 117),Z6193,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3692,(R Z7123 u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3996 u78 78),Z7449,(R u68 Z166 68)⟩,⟨Z1128,(R Z4782 u78 78),Z1128,Z1128⟩,⟨(R u112 Z2073 112),(R Z5529 u124 124),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2935 121),Z6622,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4237,Z7694,(R u1 Z389 1)⟩,⟨Z1328,(R (R Z4891 u78 78) u124 124),Z1328,Z1328⟩,⟨Z2357,(R (R Z5729 u103 103) u124 124),Z2357,Z2357⟩,⟨Z3211,Z6829,Z3211,Z3211⟩⟩,⟨⟨(R u13 Z659 13),Z4405,(R u13 Z659 13),(R u13 Z659 13)⟩,⟨(R u96 Z1539 96),Z5194,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2634,Z5972,Z2634,Z2634⟩,⟨Z3534,Z6986,Z3534,Z3534⟩⟩,⟨⟨Z968,Z4674,Z968,Z968⟩,⟨(R u4 Z1837 4),(R Z5360 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),Z6318,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3741,Z7192,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7234,(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),Z4702,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1925,Z5419,Z1925,Z1925⟩,⟨(R u53 Z2817 53),Z6409,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z242,(R (R Z4040 u78 78) u124 124),Z7567,Z242⟩,⟨(R Z1206 u32 32),(R Z4809 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2180 106),(R Z5574 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6718,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4297,(R Z7760 u108 108),(R u15 Z512 15)⟩,⟨(R u95 Z1374 95),Z5086,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u15 Z2417 15),Z5809,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3352,Z6886,Z3352,Z3352⟩⟩,⟨⟨(R u15 (R u13 Z720 13) 15),(R Z4501 u124 124),(R u15 (R u13 Z720 13) 15),(R u15 (R u13 Z720 13) 15)⟩,⟨(R u96 Z1646 96),(R Z5255 u124 124),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2672,Z6050,Z2672,Z2672⟩,⟨Z3587,Z7031,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,Z7275,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,(R Z4725 u124 124),Z1070,Z1070⟩,⟨Z1961,(R Z5460 u103 103),Z1961,Z1961⟩,⟨(R u64 Z2879 64),Z6482,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z304,Z4167,Z7636,Z304⟩,⟨(R u57 Z1242 57),(R Z4841 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z5674,Z2212,Z2212⟩,⟨(R u121 Z3038 121),Z6751,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4336,(R Z7846 u108 108),(R u4 Z557 4)⟩,⟨(R Z1420 u32 32),Z5113,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z5833,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩,⟨Z3413,Z6913,Z3413,Z3413⟩⟩,⟨⟨Z882,(R Z4548 u103 103),Z882,Z882⟩,⟨(R u106 Z1740 106),Z5299,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2718 u124 124),Z6129,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3644,Z7080,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3962 u124 124),Z7424,(R u4 Z153 4)⟩,⟨Z1113,(R (R Z4765 u78 78) u124 124),Z1113,Z1113⟩,⟨Z1998,(R Z5503 u124 124),Z1998,Z1998⟩,⟨(R u57 Z2920 57),(R Z6550 u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,Z7674,(R u68 Z361 68)⟩,⟨Z1305,(R Z4872 u78 78),Z1305,Z1305⟩,⟨(R Z2266 u42 42),Z5703,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6790,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u13 Z608 13),Z4368,(R u13 Z608 13),(R u13 Z608 13)⟩,⟨Z1509,(R Z5180 u124 124),Z1509,Z1509⟩,⟨Z2598,(R Z5866 u124 124),Z2598,Z2598⟩,⟨Z3493,Z6960,Z3493,Z3493⟩⟩,⟨⟨Z928,Z4629,Z928,Z928⟩,⟨Z1815,Z5325,Z1815,Z1815⟩,⟨(R u117 Z2745 117),Z6210,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,(R Z7132 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4017 u78 78),Z7472,(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),(R Z4787 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2095 57),(R Z5534 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6642,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4244 u124 124),Z7716,(R u65 Z421 65)⟩,⟨Z1335,(R (R Z4895 u78 78) u124 124),Z1335,Z1335⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z5742 u103 103),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u95 Z3257 95),Z6837,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z663,(R Z4410 u124 124),Z663,Z663⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5214,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2646,Z5986,Z2646,Z2646⟩,⟨Z3540,Z6995,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z976 4),(R Z4681 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),(R Z5387 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2763 53),Z6334,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3775,(R Z7197 u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,Z7241,(R u65 Z26 65)⟩,⟨Z1023,(R Z4710 u124 124),Z1023,Z1023⟩,⟨Z1935,Z5426,Z1935,Z1935⟩,⟨(R u53 Z2821 53),Z6426,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z257,(R Z4048 u78 78),Z7576,Z257⟩,⟨Z1212,(R Z4814 u78 78),Z1212,Z1212⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5578 u124 124),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u57 Z3000 57),Z6733,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z529,(R Z4302 u124 124),Z7821,Z529⟩,⟨(R u95 Z1378 95),Z5096,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u15 Z2421 15),(R Z5814 u124 124),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3359,Z6894,Z3359,Z3359⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4510,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u1 Z1668 1),Z5277,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2689,Z6069,Z2689,Z2689⟩,⟨Z3594,Z7043,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3876,(R Z7284 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z4732,Z1090,Z1090⟩,⟨Z1966,(R Z5478 u124 124),Z1966,Z1966⟩,⟨Z2898,Z6502,Z2898,Z2898⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4175,Z7641,(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1268 121),(R Z4847 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z5678,Z2230,Z2230⟩,⟨(R Z3050 u124 124),Z6758,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4352,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1426 96),(R Z5144 u103 103),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5837,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3420,Z6934,Z3420,Z3420⟩⟩,⟨⟨Z895,Z4601,Z895,Z895⟩,⟨(R u106 Z1752 106),(R Z5304 u124 124),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2729 53),Z6146,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3675,Z7091,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3985 u78 78),Z7434,(R u4 Z157 4)⟩,⟨Z1118,(R Z4770 u78 78),Z1118,Z1118⟩,⟨Z2030,(R Z5507 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2927 57),Z6558,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4212 u103 103),(R Z7680 u108 108),(R u68 Z371 68)⟩,⟨Z1315,(R Z4877 u78 78),Z1315,Z1315⟩,⟨Z2316,Z5707,Z2316,Z2316⟩,⟨Z3158,Z6802,Z3158,Z3158⟩⟩,⟨⟨(R u15 (R u13 Z615 13) 15),(R Z4380 u103 103),(R u15 (R u13 Z615 13) 15),(R u15 (R u13 Z615 13) 15)⟩,⟨Z1519,Z5185,Z1519,Z1519⟩,⟨Z2602,(R Z5870 u124 124),Z2602,Z2602⟩,⟨Z3501,Z6968,Z3501,Z3501⟩⟩,⟨⟨Z941,(R Z4638 u124 124),Z941,Z941⟩,⟨(R u4 Z1822 4),Z5331,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z6224,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3729,Z7154,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4027 u78 78),(R Z7480 u108 108),(R u68 Z174 68)⟩,⟨Z1158,(R Z4793 u78 78),Z1158,Z1158⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5540 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),Z6658,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z436 u77 77),Z4252,(R Z7724 u108 108),(R Z436 u77 77)⟩,⟨Z1339,(R Z4899 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2380 106),(R Z5749 u103 103),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3269 64),Z6845,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z668,Z4418,Z668,Z668⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5223,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2658,Z6002,Z2658,Z2658⟩,⟨Z3547,Z7013,Z3547,Z3547⟩⟩,⟨⟨(R u4 Z984 4),Z4686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z5404,Z1871,Z1871⟩,⟨(R u117 Z2783 117),Z6350,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3783,Z7202,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3791,Z7221,(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z4693,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z5411,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z6370,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4033 u78 78),Z7499,(R u65 Z202 65)⟩,⟨(R u95 Z1172 95),(R Z4798 u78 78),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u121 Z2125 121),Z5560,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R Z6682 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4266,(R Z7749 u108 108),(R Z464 u42 42)⟩,⟨(R Z1364 u31 31),Z5059,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 Z2391 106),(R Z5793 u124 124),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3319,Z6872,Z3319,Z3319⟩⟩,⟨⟨(R u15 (R u13 Z707 13) 15),Z4484,(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5231,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2665,Z6018,Z2665,Z2665⟩,⟨Z3574,(R Z7022 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7246,(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z4717,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1947,Z5445,Z1947,Z1947⟩,⟨(R u117 Z2843 117),Z6453,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z277,Z4134,Z7584,Z277⟩,⟨(R u96 Z1223 96),(R Z4821 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2189,Z5583,Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z6738,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4311,(R Z7833 u108 108),(R Z544 u79 79)⟩,⟨Z1387,(R Z5104 u103 103),Z1387,Z1387⟩,⟨(R (R Z2453 u79 79) u103 103),Z5826,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3378,Z6902,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),(R Z4533 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,Z6088,Z2704,Z2704⟩,⟨Z3620,Z7070,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3882,Z7399,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1099,(R Z4756 u78 78),Z1099,Z1099⟩,⟨Z1974,Z5486,Z1974,Z1974⟩,⟨Z2908,Z6537,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z341 4),Z4182,Z7648,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z4854 u78 78) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u108 108),Z5686,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 Z3070 64),Z6780,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4357 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1469 u31 31),Z5166,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5859,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3465,Z6940,Z3465,Z3465⟩⟩,⟨⟨Z908,(R Z4610 u124 124),Z908,Z908⟩,⟨Z1782,Z5309,Z1782,Z1782⟩,⟨(R u117 Z2738 117),Z6182,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3686,Z7114,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3992 u78 78),Z7445,(R u68 Z163 68)⟩,⟨Z1125,(R Z4778 u78 78),Z1125,Z1125⟩,⟨(R u112 Z2070 112),Z5526,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2932 121),(R Z6610 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4233,Z7690,(R u68 Z379 68)⟩,⟨Z1322,(R Z4882 u78 78),Z1322,Z1322⟩,⟨(R Z2347 u77 77),(R Z5726 u103 103),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3207 u128 128),Z6825,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u13 Z656 13),Z4397,(R u13 Z656 13),(R u13 Z656 13)⟩,⟨(R u96 Z1530 96),(R Z5190 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2611,Z5958,Z2611,Z2611⟩,⟨Z3530,Z6980,Z3530,Z3530⟩⟩,⟨⟨Z964,Z4646,Z964,Z964⟩,⟨(R u4 Z1833 4),Z5339,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),Z6306,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3737,Z7189,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,Z7227,(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4699 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R Z5415 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z6390,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4037 u78 78) u124 124),Z7512,(R u65 Z214 65)⟩,⟨Z1186,(R Z4804 u78 78),Z1186,Z1186⟩,⟨(R u106 Z2169 106),Z5564,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2977 121),Z6702,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4290,Z7756,(R Z487 u78 78)⟩,⟨Z1370,Z5074,Z1370,Z1370⟩,⟨(R u15 Z2414 15),Z5806,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3339,Z6878,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z714 15),Z4496,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5249,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2669,Z6034,Z2669,Z2669⟩,⟨Z3583,(R Z7027 u108 108),Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7253,Z35⟩,⟨(R u117 Z1065 117),(R Z4722 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1954,Z5452,Z1954,Z1954⟩,⟨(R u64 Z2876 64),Z6466,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z289 15),Z4156,Z7621,(R u15 Z289 15)⟩,⟨Z1231,(R Z4825 u78 78),Z1231,Z1231⟩,⟨Z2204,(R Z5655 u103 103),Z2204,Z2204⟩,⟨(R u57 Z3015 57),Z6745,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4322,Z7840,(R u4 Z551 4)⟩,⟨Z1404,Z5110,Z1404,Z1404⟩,⟨(R u112 Z2495 112),Z5830,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3385,Z6909,Z3385,Z3385⟩⟩,⟨⟨Z864,(R (R Z4542 u103 103) u124 124),Z864,Z864⟩,⟨(R Z1734 u42 42),Z5290,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2715,Z6114,Z2715,Z2715⟩,⟨Z3637,(R Z7077 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3886,Z7419,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1105,(R Z4762 u78 78),Z1105,Z1105⟩,⟨Z1984,Z5499,Z1984,Z1984⟩,⟨(R u57 Z2914 57),Z6545,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4188,Z7665,(R u4 Z351 4)⟩,⟨Z1299,(R (R Z4858 u78 78) u103 103),Z1299,Z1299⟩,⟨(R (R Z2263 u42 42) u48 48),Z5698,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6787,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 (R u13 Z602 13) 15),Z4362,(R u15 (R u13 Z602 13) 15),(R u15 (R u13 Z602 13) 15)⟩,⟨Z1506,Z5171,Z1506,Z1506⟩,⟨Z2582,(R Z5863 u124 124),Z2582,Z2582⟩,⟨Z3488,Z6944,Z3488,Z3488⟩⟩,⟨⟨Z915,Z4620,Z915,Z915⟩,⟨Z1799,Z5313,Z1799,Z1799⟩,⟨(R u117 Z2742 117),Z6194,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3696,Z7124,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4002 u78 78),Z7450,(R u68 Z167 68)⟩,⟨Z1129,(R Z4783 u78 78),Z1129,Z1129⟩,⟨(R u112 Z2076 112),Z5530,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2936 121),Z6630,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4238,Z7695,(R u13 (R u1 Z392 1) 13)⟩,⟨Z1329,(R Z4892 u78 78),Z1329,Z1329⟩,⟨Z2358,(R Z5730 u103 103),Z2358,Z2358⟩,⟨(R Z3237 u31 31),(R Z6834 u108 108),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u13 Z660 13),Z4406,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R u96 Z1541 96),(R Z5205 u124 124),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2635,Z5974,Z2635,Z2635⟩,⟨Z3536,Z6988,Z3536,Z3536⟩⟩,⟨⟨Z969,Z4678,Z969,Z969⟩,⟨(R u4 Z1838 4),(R Z5369 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),Z6322,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3749,Z7194,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7235,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),Z4704,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1929,(R Z5420 u103 103),Z1929,Z1929⟩,⟨(R u53 Z2818 53),Z6410,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z248,(R Z4042 u78 78),Z7568,Z248⟩,⟨(R Z1207 u32 32),(R (R Z4810 u78 78) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2181 106),Z5575,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2981 121),Z6719,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z517,Z4298,(R Z7761 u108 108),Z517⟩,⟨Z1375,Z5087,Z1375,Z1375⟩,⟨Z2418,(R Z5811 u124 124),Z2418,Z2418⟩,⟨Z3353,Z6889,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z723 15),(R Z4502 u124 124),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1649 96),(R Z5260 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2673,Z6054,Z2673,Z2673⟩,⟨Z3589,Z7034,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,Z7276,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R Z4726 u124 124),Z1076,Z1076⟩,⟨Z1962,(R (R Z5461 u103 103) u124 124),Z1962,Z1962⟩,⟨Z2892,Z6486,Z2892,Z2892⟩⟩,⟨⟨(R Z328 u79 79),Z4169,Z7637,(R Z328 u79 79)⟩,⟨(R u57 Z1248 57),(R Z4843 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,Z5675,Z2214,Z2214⟩,⟨(R u121 Z3039 121),Z6752,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4338,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1421 96),Z5114,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z5834,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩,⟨Z3415,Z6914,Z3415,Z3415⟩⟩,⟨⟨Z885,(R Z4552 u103 103),Z885,Z885⟩,⟨Z1744,Z5301,Z1744,Z1744⟩,⟨(R u53 Z2722 53),Z6130,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3647,Z7083,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3978 u78 78),Z7428,(R u4 Z154 4)⟩,⟨Z1114,(R Z4766 u78 78),Z1114,Z1114⟩,⟨Z2001,Z5504,Z2001,Z2001⟩,⟨(R u57 Z2921 57),Z6553,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4200,Z7675,(R u68 Z365 68)⟩,⟨Z1310,(R (R Z4873 u78 78) u124 124),Z1310,Z1310⟩,⟨(R Z2267 u48 48),Z5704,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6791,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u13 Z609 13),Z4374,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨Z1510,Z5181,Z1510,Z1510⟩,⟨Z2599,(R Z5867 u124 124),Z2599,Z2599⟩,⟨Z3495,Z6961,Z3495,Z3495⟩⟩,⟨⟨Z935,Z4632,Z935,Z935⟩,⟨(R Z1816 u103 103),Z5326,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2747 117),(R Z6214 u108 108),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,Z7133,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4018 u78 78),Z7475,(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),(R (R Z4788 u78 78) u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2097 57),(R Z5537 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2940 121),Z6646,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,Z7719,(R u65 Z422 65)⟩,⟨Z1336,(R Z4896 u78 78),Z1336,Z1336⟩,⟨(R u112 Z2376 112),(R (R Z5744 u103 103) u124 124),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3258 u128 128),Z6842,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z664,(R Z4412 u124 124),Z664,Z664⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5218,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2647,Z5989,Z2647,Z2647⟩,⟨Z3542,(R Z6996 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z978 4),(R Z4682 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5393,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2780 117),Z6336,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3776,Z7198,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,Z7242,(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z4711 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,Z5427,Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R Z6430 u108 108),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z264,Z4122,Z7578,Z264⟩,⟨(R u96 Z1217 96),(R (R Z4815 u78 78) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5579,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u57 Z3001 57),Z6734,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z535,(R Z4304 u124 124),(R Z7824 u108 108),Z535⟩,⟨(R u95 Z1379 95),Z5098,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u112 Z2428 112),(R Z5815 u124 124),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3372,Z6895,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4512,(R u112 (R u96 Z803 96) 112),(R u112 (R u96 Z803 96) 112)⟩,⟨Z1680,Z5279,Z1680,Z1680⟩,⟨Z2690,Z6070,Z2690,Z2690⟩,⟨Z3595,Z7046,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3877,(R Z7285 u108 108),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,(R Z4751 u78 78),Z1093,Z1093⟩,⟨Z1968,Z5479,Z1968,Z1968⟩,⟨Z2901,Z6506,Z2901,Z2901⟩⟩,⟨⟨Z334,(R Z4177 u124 124),Z7644,Z334⟩,⟨(R u121 Z1270 121),(R Z4848 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,Z5679,Z2233,Z2233⟩,⟨(R u64 Z3057 64),(R Z6759 u108 108),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4353,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),(R Z5146 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5854 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3422,Z6935,Z3422,Z3422⟩⟩,⟨⟨Z897,Z4604,Z897,Z897⟩,⟨(R u106 Z1755 106),Z5305,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2732 53),(R Z6150 u108 108),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3677,Z7103,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3986 u78 78),Z7437,(R u4 Z158 4)⟩,⟨Z1119,(R Z4772 u78 78),Z1119,Z1119⟩,⟨Z2033,Z5508,Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z6561,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4220,Z7682,(R u68 Z372 68)⟩,⟨Z1316,(R Z4878 u78 78),Z1316,Z1316⟩,⟨Z2342,(R Z5717 u103 103),Z2342,Z2342⟩,⟨(R u64 Z3174 64),(R Z6813 u108 108),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u13 Z624 13),Z4385,(R u13 Z624 13),(R u13 Z624 13)⟩,⟨Z1520,Z5186,Z1520,Z1520⟩,⟨Z2607,Z5871,Z2607,Z2607⟩,⟨Z3503,Z6972,Z3503,Z3503⟩⟩,⟨⟨Z942,(R Z4640 u124 124),Z942,Z942⟩,⟨(R u4 Z1825 4),Z5332,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2752 117),Z6226,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3730,Z7159,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z175,(R Z4028 u78 78),(R Z7481 u108 108),Z175⟩,⟨(R u95 Z1160 95),(R Z4794 u78 78),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5554,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2945 121),Z6662,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,Z4254,(R Z7725 u108 108),Z440⟩,⟨Z1340,(R Z4900 u78 78),Z1340,Z1340⟩,⟨Z2382,(R (R Z5750 u103 103) u124 124),Z2382,Z2382⟩,⟨(R u64 Z3275 64),Z6846,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z669,Z4420,Z669,Z669⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z5224 u103 103),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2659,Z6006,Z2659,Z2659⟩,⟨Z3550,(R Z7017 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z986 4),Z4688,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5405 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),Z6354,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3784,Z7205,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30826 ok30826)
