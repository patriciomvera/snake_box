import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s40319 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3547567) (lf 6936651388628737638412) (lf 155655)) (node (lf 88253503491431971867082756) (lf 139646903238708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 918821190502973470) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 1035945568885276758) (lf 1892579) (lf 1892579))) (node (node (lf 1646745) (lf 3473717) (lf 1153049057485979662) (lf 1646745)) (node (lf 90673421238059478307651620) (lf 1144031962022789206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 1026915279751872556) (lf 5167996995) (lf 5167996995)) (node (lf 1941675) (lf 1022401787338113038) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 3359083) (lf 990879889287249946) (lf 14026940557)) (node (lf 3959857203) (lf 1035922479140667420) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 1026932871938015284) (lf 53331750412365) (lf 53331750412365)) (node (lf 1153052362061512880) (lf 138001461280830) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 85231410240267290920763402) (lf 927828393583034398) (lf 1153025969217847332) (lf 85231410240267290920763402)) (node (lf 9224227824150620029098) (lf 1135024762163740700) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332287348809) (lf 1144027563506122816) (lf 53332287348809) (lf 53332287348809)) (node (lf 13872496543863466033208) (lf 1130507972691607612) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1335435) (lf 3244303) (lf 6936723446222775697420) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1135009369739460666) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543875) (lf 927828390697353246) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 1135032458745249882) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7453250302387237781643) (lf 3440961) (lf 6936723450620822208532) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 136348502524000) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1144008871808598060) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 137999447916564) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161240211) (lf 3449251) (lf 140748495519780) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 113254932578332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6107619411) (lf 126450683084852) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 1022413883442593828) (lf 2007267) (lf 2007267))) (node (node (lf 33537050976269) (lf 94566925893676) (lf 1153035865627951152) (lf 33537050976269)) (node (lf 35738221977645) (lf 1144039658134208540) (lf 35738221977645) (lf 35738221977645)) (node (lf 6107586635) (lf 1135032458745249856) (lf 6107586635) (lf 6107586635)) (node (lf 9445854497302812360920) (lf 1130531062436134972) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 188423) (lf 3162395) (lf 1153029266142167052) (lf 188423)) (node (lf 7046832169) (lf 138547525812288) (lf 7046832169) (lf 7046832169)) (node (lf 118211393151171) (lf 1035914782559649822) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 1144050653250650208) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828891648401540) (lf 3178833) (lf 720660612841160726) (lf 918828891648401540)) (node (lf 91276186993368266130636814) (lf 1135033558861054054) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301325) (lf 927837186790375470) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 1022408384944848918) (lf 8523735087) (lf 8523735087))) (node (node (lf 118208171548823) (lf 3473791) (lf 855787294031331388) (lf 118208171548823)) (node (lf 16577257623) (lf 1116994970222805020) (lf 16577257623) (lf 16577257623)) (node (lf 14832836757) (lf 1116994970222854202) (lf 14832836757) (lf 14832836757)) (node (lf 8121131109) (lf 846767996055027750) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521357615255) (lf 95666437619758) (lf 8560226102284798001212) (lf 88521357615255)) (node (lf 1564735) (lf 9371720695450234617886) (lf 1564735) (lf 1564735)) (node (lf 16913244364) (lf 1035940071327137868) (lf 16913244364) (lf 16913244364)) (node (lf 14020088513050675347516) (lf 140754334285892) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598041) (lf 3260711) (lf 936836692953399310) (lf 598041)) (node (lf 11745468587) (lf 113258758144078) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 9372062969021915398174) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 1022408384273760268) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600842263877932630150) (lf 3195229) (lf 1153022669743390742) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 86867458637852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302181903) (lf 9372080992216517935150) (lf 5302181903) (lf 5302181903)) (node (lf 17248936113) (lf 1022413882771505178) (lf 17248936113) (lf 17248936113))) (node (node (lf 12416393367) (lf 8926216220) (lf 140751448309840) (lf 12416393367)) (node (lf 16711622809) (lf 1026932871938015260) (lf 16711622809) (lf 16711622809)) (node (lf 5839151175) (lf 1144016568389943354) (lf 5839151175) (lf 5839151175)) (node (lf 8523800663) (lf 1022431476434206768) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521290481808) (lf 102263641554996) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866527) (lf 86867458818078) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523571231) (lf 1135020364117262414) (lf 8523571231) (lf 8523571231)) (node (lf 9445881521099734106302) (lf 140752723837016) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 3227913) (lf 828750301762093068) (lf 286739)) (node (lf 125905692598437) (lf 918836587491065914) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 86867861569566) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 9371972927815693402198) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1006739467) (lf 3277113) (lf 1153003977911222292) (lf 1006739467)) (node (lf 97318390292645) (lf 126452763508826) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 9371873825534146887724) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 1022413881966198798) (lf 1958059) (lf 1958059))) (node (node (lf 1204243) (lf 3539307) (lf 6936768489915630878746) (lf 1204243)) (node (lf 1466531) (lf 95661001654300) (lf 1466531) (lf 1466531)) (node (lf 12396576851988690042896) (lf 1035941170838618164) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 138001998151750) (lf 958547) (lf 958547))) (node (node (lf 837756402512576650) (lf 86870479028254) (lf 8560118003799113007142) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 126450683035676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900403601495359512) (lf 1135024762163740736) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141303956299993) (lf 1022425979681292348) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1597603) (lf 3178773) (lf 6936804511016068513804) (lf 1597603)) (node (lf 15503515811) (lf 113258623778880) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 9150512888952648220702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 1144040757645852762) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 42334217805837) (lf 3178821) (lf 6936804515414115024916) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 139647037456480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 9371981911925203976236) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941709) (lf 1022420479438716948) (lf 1941709) (lf 1941709))) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 828759099197292592) (lf 83417800140907063963435012)) (node (lf 12819308711) (lf 125351036878876) (lf 12819308711) (lf 12819308711)) (node (lf 1728707) (lf 1117018059967332404) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 1022421580024102948) (lf 2023651) (lf 2023651))) (node (node (lf 10478164998020038606860) (lf 918828890909671468) (lf 8117414170323392626744) (lf 10478164998020038606860)) (node (lf 68723839311917) (lf 1135043453861691420) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555817037) (lf 1144052852273938496) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302006923448) (lf 1022424880303865918) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1237127) (lf 3375389) (lf 1153042460281896972) (lf 1237127)) (node (lf 12416524455) (lf 139647037456448) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 1026907583170740254) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 9372081021903331885156) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81604190059559036492267526) (lf 3342673) (lf 855771900197453846) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 1135043454465704056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 963865983809404974) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958095) (lf 1130506870629826582) (lf 1958095) (lf 1958095))) (node (node (lf 14429642899) (lf 8925904903) (lf 1044938478381236284) (lf 14429642899)) (node (lf 1107986675349635222) (lf 117653516058652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832672917) (lf 7896134307331279798330) (lf 14832672917) (lf 14832672917)) (node (lf 7852564533) (lf 1022431475763118118) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282391) (lf 963865986695086126) (lf 1153049060572987452) (lf 105014166282391)) (node (lf 35738356146207) (lf 7600842271570151194654) (lf 35738356146207) (lf 35738356146207)) (node (lf 6510305311) (lf 9371972922318135263308) (lf 6510305311) (lf 6510305311)) (node (lf 141304224719069) (lf 140752723689542) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1187975) (lf 3440941) (lf 1153012773601722382) (lf 1187975)) (node (lf 11745452195) (lf 1144027563976278094) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 94562295382060) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 1022420478901846028) (lf 909421) (lf 909421))) (node (node (lf 1140973581) (lf 3514795) (lf 7674692293861860409366) (lf 1140973581)) (node (lf 35737416622125) (lf 1116979577059786780) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967751) (lf 102261024309300) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906709681) (lf 1130517866014703642) (lf 15906709681) (lf 15906709681))) (node (node (lf 14563877013) (lf 125353251864604) (lf 140752253616220) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 1144026463994478620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804250415303) (lf 1135009369001033786) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 1130524464560963632) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521290481808) (lf 113258623778868) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551768223) (lf 1144001175226843166) (lf 140200551768223) (lf 140200551768223)) (node (lf 8523472927) (lf 1144027563506270286) (lf 8523472927) (lf 8523472927)) (node (lf 141304359002361) (lf 140754334482524) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 936836692819181580) (lf 1204357)) (node (lf 1026915284114751620) (lf 102263507648570) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1134993975837982750) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 9372062999808240975958) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10403029131) (lf 3391803) (lf 846764700808478740) (lf 10403029131)) (node (lf 95119232770189) (lf 139646903238746) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 94564443177004) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 1022425976594284558) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 3391859) (lf 7674692296060883664922) (lf 10134659219)) (node (lf 29140480991253) (lf 95663551791132) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 117654187327540) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 138003206111320) (lf 974931) (lf 974931))) (node (node (lf 102264984453258) (lf 1035914784640122910) (lf 8117396151526836600880) (lf 102264984453258)) (node (lf 35738222026781) (lf 125351037239324) (lf 35738222026781) (lf 35738222026781)) (node (lf 14564384921) (lf 136347495645248) (lf 14564384921) (lf 14564384921)) (node (lf 141303956283625) (lf 1130517868296405052) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 172037) (lf 3293461) (lf 7010609501709550452748) (lf 172037)) (node (lf 2751782949) (lf 8926265408) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 963857188119035934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288199) (lf 1035953265466703968) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000834017453136196747268) (lf 3162439) (lf 8560136008302017871892) (lf 81000834017453136196747268)) (node (lf 8707709974640019669132) (lf 1117018059967332359) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301387) (lf 1144009971319865390) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 1022431474555158548) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268876947) (lf 3441021) (lf 140749300826160) (lf 10268876947)) (node (lf 16577405095) (lf 139646432870428) (lf 16577405095) (lf 16577405095)) (node (lf 14832836819) (lf 1144040757645852724) (lf 14832836819) (lf 14832836819)) (node (lf 2056403) (lf 1130517866685792292) (lf 2056403) (lf 2056403))) (node (node (lf 2080595991) (lf 1026915281966759980) (lf 7231979464182001549372) (lf 2080595991)) (node (lf 68723570810909) (lf 7527046288075924013086) (lf 68723570810909) (lf 68723570810909)) (node (lf 51133398229021) (lf 963882476483821644) (lf 51133398229021) (lf 51133398229021)) (node (lf 1040507) (lf 140752723623998) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204807) (lf 3195173) (lf 720658413281001486) (lf 204807)) (node (lf 15637749925) (lf 1035940073407561804) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 1144001175227203614) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 15235022971) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 81605370723245044522893318) (lf 3277145) (lf 1153011674626949142) (lf 81605370723245044522893318)) (node (lf 105015240155279) (lf 1144052852743716988) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898132620) (lf 1116988373153300526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911023) (lf 1130517865746268182) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 95666437472284) (lf 1044939577892864062) (lf 1677910037)) (node (lf 66524816023605) (lf 126450682822684) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269854691476) (lf 963872580879171642) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549861) (lf 140754334040102) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 1026916381478387758) (lf 1153030369411907652) (lf 105014032031887)) (node (lf 69823216705583) (lf 8486285987109820284958) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523620431) (lf 963883575995449422) (lf 8523620431) (lf 8523620431)) (node (lf 9445872513900345131196) (lf 1022438075651555408) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1187973) (lf 3359023) (lf 1153022669206519822) (lf 1187973)) (node (lf 12550758539) (lf 117656670437462) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 1135001672419278892) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1022431474018287628) (lf 909355) (lf 909355))) (node (node (lf 5435957261) (lf 3457381) (lf 1153024868766679062) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 837764092583575580) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405532684431) (lf 117653516058676) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248886993) (lf 137999716450340) (lf 17248886993) (lf 17248886993))) (node (node (lf 1269787) (lf 774706006252159006) (lf 6936768495413189017636) (lf 1269787)) (node (lf 105016045559987) (lf 1026933971449659420) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804116066455) (lf 9371981919621785370682) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089207) (lf 846777891659677752) (lf 2089207) (lf 2089207))) (node (node (lf 11208532131) (lf 8926265396) (lf 11208532131) (lf 11208532131)) (node (lf 35738356228145) (lf 7896044219945569435678) (lf 35738356228145) (lf 35738356228145)) (node (lf 53332555800657) (lf 9372081009808703979598) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304291885304) (lf 6936615359831718608908) (lf 141304291885304) (lf 141304291885304))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 6493992581253686394892) (lf 1204359)) (node (lf 10846892702916925472774) (lf 1035930177802911802) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 11953940559313576148996) (lf 918821191845249054) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108474179749) (lf 136347495694426) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476787339) (lf 3522875) (lf 1044923084413141012) (lf 11476787339)) (node (lf 130304007577765) (lf 125353386082400) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688581) (lf 1144008871808548908) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501029) (lf 1044959917650018318) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403111059) (lf 3252619) (lf 1153035864151556122) (lf 10403111059)) (node (lf 33538661720085) (lf 1144009971319816220) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 125351037190196) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 138004279853160) (lf 679987) (lf 679987))) (node (node (lf 51129237069845) (lf 1134993976576671774) (lf 1153024870511509552) (lf 51129237069845)) (node (lf 68723570860085) (lf 139646433230876) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711884953) (lf 126450683084864) (lf 16711884953) (lf 16711884953)) (node (lf 141303956185305) (lf 1022438074309378108) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1220741) (lf 3227927) (lf 8560136003903971360780) (lf 1220741)) (node (lf 3288670245) (lf 126452763508800) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821735768159698950) (lf 9298122870339612098590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 1117019159478976608) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 774698310208405636) (lf 3342663) (lf 1153029266679037972) (lf 774698310208405636)) (node (lf 26941189316623) (lf 1144039658604183652) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 95663954591790) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 140754333892628) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256777027746147745798) (lf 3359103) (lf 936849888300892216) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 102260621656092) (lf 12013854871) (lf 12013854871)) (node (lf 14832787605) (lf 102260621705274) (lf 14832787605) (lf 14832787605)) (node (lf 1728691) (lf 140752723410980) (lf 1728691) (lf 1728691))) (node (node (lf 34636696838159) (lf 1144008872278605868) (lf 1153025970828460092) (lf 34636696838159)) (node (lf 138551150198956) (lf 774706003769131038) (lf 138551150198956) (lf 138551150198956)) (node (lf 68725987057693) (lf 1117004865827717196) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089211) (lf 1022435875822960708) (lf 2089211) (lf 2089211)))) (node (node (node (lf 204817) (lf 3326245) (lf 6936669404126758780942) (lf 204817)) (node (lf 1400875) (lf 963883579015348302) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 9371972897029367824414) (lf 7047028807) (lf 7047028807)) (node (lf 15638257865) (lf 1022399588180606988) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124955787) (lf 3440987) (lf 8117360108436166410262) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 837756396002066460) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465223) (lf 1144009971320225838) (lf 5436465223) (lf 5436465223)) (node (lf 17248936169) (lf 140752723296278) (lf 17248936169) (lf 17248936169))) (node (node (lf 5972893717) (lf 8926003228) (lf 140750643003460) (lf 5972893717)) (node (lf 11511056563710483300376) (lf 927853678659469340) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1761367) (lf 1026922976333479994) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 1130506872374657072) (lf 8523817079) (lf 8523817079))) (node (node (lf 855771900802187414) (lf 1135002772535476270) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 837756396002246686) (lf 12819325087) (lf 12819325087)) (node (lf 8523571287) (lf 9150548944137946316878) (lf 8523571287) (lf 8523571287)) (node (lf 8523735103) (lf 140752723771472) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1253521) (lf 3244337) (lf 1153029266276384782) (lf 1253521)) (node (lf 26941055082509) (lf 1035945571099918422) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 8412553061706957799468) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 140752723214348) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3457383) (lf 792721505682587674) (lf 11879456911)) (node (lf 11879686313) (lf 963864884028997660) (lf 11879686313) (lf 11879686313)) (node (lf 1071971074416656526) (lf 138546787123252) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153052362330144976) (lf 103364831240252) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 50029725442059) (lf 837756401035460638) (lf 1153018272636338212) (lf 50029725442059)) (node (lf 103916399648923) (lf 1144027563506122780) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076770979996205891734) (lf 1144026463994478656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 140752723574840) (lf 2039929) (lf 2039929))) (node (node (lf 12013887651) (lf 136348368306228) (lf 12013887651) (lf 12013887651)) (node (lf 1441187619047702584) (lf 8486340030305348829214) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843875) (lf 1117010363385856086) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 720660612170072076) (lf 155659)) (node (lf 88255274378863047984037892) (lf 139647037456436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 927828389891932190) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 1117010363385905238) (lf 1859779) (lf 1859779))) (node (node (lf 1646761) (lf 3522869) (lf 720658413683654676) (lf 1646761)) (node (lf 90673421238059478307651596) (lf 1144031961552699399) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 1135001672419377196) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 124805308334094) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 3391851) (lf 140748227035162) (lf 11879587985)) (node (lf 3959840803) (lf 1116987273641295900) (lf 3959840803) (lf 3959840803)) (node (lf 53331750395921) (lf 1035940071326974004) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153051262549885104) (lf 124807724400708) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 85232590831888008332066826) (lf 927828393717252126) (lf 6789194543922755797030) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 1144031961552699420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769431) (lf 117653784674368) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543862660726840) (lf 882808887701962812) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597579) (lf 3260687) (lf 6936768482219049484300) (lf 1597579)) (node (lf 11745435815) (lf 1144016568860000314) (lf 11745435815) (lf 11745435815)) (node (lf 13758963909) (lf 927828391100006430) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 1144039658134208602) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3473729) (lf 1153012774004375572) (lf 1155085)) (node (lf 130304812884133) (lf 138547391594592) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 9150611975841031946284) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 1022407285298987028) (lf 7315497005) (lf 7315497005))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 855775199403425830) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 117653515960348) (lf 12819308723) (lf 12819308723)) (node (lf 6107586627) (lf 136347495694388) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 1022418281489170468) (lf 2007251) (lf 2007251))) (node (node (lf 51129237020685) (lf 837764097616855084) (lf 1153040263674527792) (lf 51129237020685)) (node (lf 35738221977629) (lf 1117019159478976540) (lf 35738221977629) (lf 35738221977629)) (node (lf 50033349713947) (lf 1144039658134208576) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 140750105632828) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 319495) (lf 3195163) (lf 1153035863212032012) (lf 319495)) (node (lf 7046897705) (lf 139646432968709) (lf 7046897705) (lf 7046897705)) (node (lf 127007486173379) (lf 1116979577060278302) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 1144052852273938528) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1171471) (lf 3211601) (lf 6936669408524805292054) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1135033558995271782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 927837187193028654) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 1022413882503069718) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429659287) (lf 3506559) (lf 936852087324147772) (lf 14429659287)) (node (lf 855785096216887446) (lf 1135009369000722460) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16443449541) (lf 1135009369000771642) (lf 16443449541) (lf 16443449541)) (node (lf 8121131061) (lf 1130506871703568422) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615247) (lf 95666571837486) (lf 1153035866433257532) (lf 88521357615247)) (node (lf 35738356244527) (lf 783713200071098398) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510305367) (lf 1117004865827766348) (lf 6510305367) (lf 6510305367)) (node (lf 14020088513050675216444) (lf 1022431477910601798) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 598057) (lf 3309863) (lf 990879888481943566) (lf 598057)) (node (lf 11611234467) (lf 1026933973798649934) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 9372080983420424912926) (lf 7047094345) (lf 7047094345)) (node (lf 16712016073) (lf 1022413881831981068) (lf 16712016073) (lf 16712016073))) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 7010609507207108591638) (lf 7600842271574581174406)) (node (lf 8781505959233624260750) (lf 86867861291036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364581849158054887438) (lf 102258876825652) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040730801) (lf 846761398985261082) (lf 16040730801) (lf 16040730801))) (node (node (lf 14563877015) (lf 9060433948) (lf 990910676015480920) (lf 14563877015)) (node (lf 136351858360472) (lf 1035940071326973980) (lf 136351858360472) (lf 136351858360472)) (node (lf 5839052823) (lf 1026922976333529146) (lf 5839052823) (lf 5839052823)) (node (lf 7986798679) (lf 1130517867491098672) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521290481808) (lf 8926003252) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819226783) (lf 86867861471262) (lf 12819226783) (lf 12819226783)) (node (lf 8523538511) (lf 1144027563506221134) (lf 8523538511) (lf 8523538511)) (node (lf 1153061709118619838) (lf 140754334449752) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 846764700271607820) (lf 548899)) (node (lf 774711505958748292) (lf 927843786745823290) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14161600707) (lf 1026907583170478110) (lf 14161600707) (lf 14161600707)) (node (lf 59930162274341) (lf 9150621006130030886998) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812045835) (lf 3309881) (lf 720660612706942996) (lf 1812045835)) (node (lf 103915728511147) (lf 126452897726554) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980291) (lf 963864884297777196) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 846754801915494414) (lf 1859787) (lf 1859787))) (node (node (lf 1543675923) (lf 3285391) (lf 1153018271965249562) (lf 1543675923)) (node (lf 1466515) (lf 837765192095219740) (lf 1466515) (lf 1466515)) (node (lf 12396644407632502292496) (lf 1117005965339246644) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958515) (lf 124808529707088) (lf 958515) (lf 958515))) (node (node (lf 86871821664394) (lf 86870344859678) (lf 1153022670817132582) (lf 86871821664394)) (node (lf 1548349) (lf 136347495645212) (lf 1548349) (lf 1548349)) (node (lf 12691900407449987383320) (lf 1144031961552699456) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141303956299961) (lf 1130512370738184252) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 7969822179145682452492) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 117656670355520) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 9298086841542593069086) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 1135043453861691482) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 80999653353768227677749252) (lf 3195205) (lf 1153022669609173012) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 1035953267547095140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 9372062976718496792620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941677) (lf 1022424877485293588) (lf 1941677) (lf 1941677))) (node (node (lf 10182728842672787832836) (lf 3375485) (lf 846773497706807344) (lf 10182728842672787832836)) (node (lf 12819308695) (lf 126450682724380) (lf 12819308695) (lf 12819308695)) (node (lf 1728659) (lf 1135032458745249844) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 1022424878559035428) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 963864887183458348) (lf 8560136028093227171896) (lf 1302559)) (node (lf 68723839311901) (lf 1144050653250650140) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 927853679464792140) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854496202495295672) (lf 1022431477373730878) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1368199) (lf 3490077) (lf 720657313769357326) (lf 1368199)) (node (lf 15637749927) (lf 112159112249420) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 1035914782559698974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004648) (lf 9372063008604333998182) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 81605370651179753903570950) (lf 3178841) (lf 990879889018814486) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 1144050653720461432) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 963865984212058158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958063) (lf 1022424877619511318) (lf 1958063) (lf 1958063))) (node (node (lf 14429708439) (lf 86870344319004) (lf 140750106132540) (lf 14429708439)) (node (lf 1107989974287171734) (lf 6040322076) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16443285653) (lf 927843783860142138) (lf 16443285653) (lf 16443285653)) (node (lf 16980582645) (lf 1022435873809694758) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 963865986829303854) (lf 1153029269497610302) (lf 105014166282383)) (node (lf 69823350956079) (lf 7895990176750040891422) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510272591) (lf 9371981929517390020684) (lf 6510272591) (lf 6510272591)) (node (lf 141304224719037) (lf 140754334302278) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1253511) (lf 3457325) (lf 6936768483318561112078) (lf 1253511)) (node (lf 12550791339) (lf 1144027564110495822) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 94564040212524) (lf 14564270279) (lf 14564270279)) (node (lf 893003) (lf 1022421578413490188) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3375461) (lf 7969840199041750106134) (lf 3288473615)) (node (lf 35737416622097) (lf 1134993975837704220) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858267791) (lf 1026922976333217844) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248919761) (lf 1022435873004388378) (lf 17248919761) (lf 17248919761))) (node (node (lf 12416458905) (lf 139646903238684) (lf 140753058922600) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 963883575726948380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441649815) (lf 1144016568389992506) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040055) (lf 1044959919931719728) (lf 2040055) (lf 2040055))) (node (node (lf 10805772432) (lf 113258757996596) (lf 10805772432) (lf 10805772432)) (node (lf 1144019321196232862) (lf 837756396404949022) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510321753) (lf 9371972923417646891086) (lf 6510321753) (lf 6510321753)) (node (lf 17249067261) (lf 140753059471464) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 990879888347725836) (lf 1335429)) (node (lf 1026915284316102788) (lf 102263641866298) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 55530505183301) (lf 1144001175226941470) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 9372081014206750490710) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3440955) (lf 855771900063236116) (lf 11476770955)) (node (lf 103915460059277) (lf 139646433181703) (lf 103915460059277) (lf 103915460059277)) (node (lf 927853687049044106) (lf 1026915279752085548) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1663147) (lf 1022431474152505358) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 3424627) (lf 8560136011600552755226) (lf 10403094675)) (node (lf 33538930286629) (lf 95663954444316) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858316945) (lf 1035945568885194804) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 124809335013468) (lf 974899) (lf 974899))) (node (node (lf 837756402512576650) (lf 1116979577932939294) (lf 8560118009296671146032) (lf 837756402512576650)) (node (lf 68723839311931) (lf 126450683084828) (lf 68723839311931) (lf 68723839311931)) (node (lf 136903762043081) (lf 138546787336256) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283577) (lf 972880880249536572) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 303109) (lf 3326229) (lf 7674692288364302270476) (lf 303109)) (node (lf 3288670247) (lf 9060483136) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 8412679154799943008286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 1117018059967332448) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81000834017453136398098436) (lf 3211591) (lf 1153024868632461332) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 1135032459349426276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 837765192497971246) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 1022438071625023508) (lf 16980484301) (lf 16980484301))) (node (node (lf 83572884127876) (lf 3473789) (lf 846777895753318456) (lf 83572884127876)) (node (lf 16577405079) (lf 102258876825628) (lf 16577405079) (lf 16577405079)) (node (lf 14564352197) (lf 1144050653250650164) (lf 14564352197) (lf 14564352197)) (node (lf 2056371) (lf 1022435873675477028) (lf 2056371) (lf 2056371))) (node (node (lf 34636696870927) (lf 1035922481221517356) (lf 7969849227131725791292) (lf 34636696870927)) (node (lf 68723570745373) (lf 7600833264370896437278) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605853) (lf 963882476886474828) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007707) (lf 1022425980218163268) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335879) (lf 3227941) (lf 6936651389728249266190) (lf 335879)) (node (lf 12416589993) (lf 1117004866700378188) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 8486529181489698734110) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757233557544) (lf 138001326563388) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 96217938927759) (lf 3342681) (lf 6936723451720333836310) (lf 96217938927759)) (node (lf 131403519221903) (lf 1144052852877934716) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 1144009971320176686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 1022435872735952918) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410071) (lf 8925904924) (lf 140750240350270) (lf 3825410071)) (node (lf 66524279119913) (lf 136347495432220) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098997070428668052) (lf 963872581281824826) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2072821) (lf 1022418282294476848) (lf 2072821) (lf 2072821))) (node (node (lf 105014031999119) (lf 1035923580733145134) (lf 1153035866970128452) (lf 105014031999119)) (node (lf 69823216705567) (lf 9150368773764572102686) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510207007) (lf 963883576398102606) (lf 6510207007) (lf 6510207007)) (node (lf 9445872513900345000124) (lf 1130524466708447312) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1253509) (lf 3408175) (lf 8117414147233648443406) (lf 1253509)) (node (lf 6862972516324592599178) (lf 117656804655190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 1144008871808237612) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1022435872064864268) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3506533) (lf 1153029266813255702) (lf 5436219409)) (node (lf 11879702701) (lf 94562295316508) (lf 11879702701) (lf 11879702701)) (node (lf 1071971074416656582) (lf 6040322100) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17248886961) (lf 124805711134758) (lf 17248886961) (lf 17248886961))) (node (node (lf 32437673631771) (lf 783713205506916382) (lf 7010555471708161441828) (lf 32437673631771)) (node (lf 105016045559979) (lf 1035941170838618140) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108004270019068102) (lf 9372062984415078187066) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 1022420481854636088) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 125353251864628) (lf 11476967587) (lf 11476967587)) (node (lf 35738222010417) (lf 837756398149779486) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401323098192) (lf 117654187360342) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 1152999579327774732) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 6789140486433576091660) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1035930177937129530) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512800755716) (lf 9298077834343338311710) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307497435301) (lf 138546787385434) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13624270987) (lf 3350935) (lf 140748226986004) (lf 13624270987)) (node (lf 103915728511117) (lf 126452763508832) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 1026915279752134700) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 140752723230734) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 3375481) (lf 828752502127525924) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 102258474123292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 136347495645236) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 17181728928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 1144001175697211422) (lf 1153025970023153712) (lf 33537051025421)) (node (lf 33539064438813) (lf 1035953265466703900) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117012018962432152) (lf 136347495694400) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956185273) (lf 1130524465366270012) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1351813) (lf 3277079) (lf 1153024868095590412) (lf 1351813)) (node (lf 3825541157) (lf 126452897726528) (lf 3825541157) (lf 3825541157)) (node (lf 118211393167559) (lf 9371909846634584522782) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870068535266394278) (lf 1135033558256894048) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918813498284261508) (lf 3457357) (lf 1153035863748902932) (lf 918813498284261508)) (node (lf 34637904994319) (lf 1144039658134208519) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 1144009971319963694) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 124805308399638) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777031044749778950) (lf 3383707) (lf 990893083829436472) (lf 10256777031044749778950)) (node (lf 12819161239) (lf 102261024309276) (lf 12819161239) (lf 12819161239)) (node (lf 14161584277) (lf 102261024358458) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056518695862450) (lf 140754334023716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2080563215) (lf 1144008872412823596) (lf 8560172059089269456956) (lf 2080563215)) (node (lf 16912982202) (lf 8412490003615593103390) (lf 16912982202) (lf 16912982202)) (node (lf 68725718491165) (lf 1135019264605634636) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056379) (lf 1022438074846249028) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335889) (lf 3162407) (lf 828750301896310798) (lf 335889)) (node (lf 3154485291) (lf 113258623877198) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 9298194927933650157598) (lf 5436416069) (lf 5436416069)) (node (lf 15638257833) (lf 1022401787203895308) (lf 15638257833) (lf 15638257833))) (node (node (lf 113811198828687) (lf 3473755) (lf 1153018271696814102) (lf 113811198828687)) (node (lf 8781505959783715651750) (lf 86865713807388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 9371972905825460846638) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 140754333909014) (lf 16040927441) (lf 16040927441))) (node (node (lf 5973155865) (lf 4295196679) (lf 990900780410830918) (lf 5973155865)) (node (lf 11511308765289616048152) (lf 963882476215304220) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5973401671) (lf 1035930175722438714) (lf 5973401671) (lf 5973401671)) (node (lf 8121147495) (lf 855780692867924016) (lf 8121147495) (lf 8121147495))) (node (node (lf 855771900802187406) (lf 1144009971790233646) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325179) (lf 86865713987614) (lf 17114325179) (lf 17114325179)) (node (lf 6107619359) (lf 9298122896727891165262) (lf 6107619359) (lf 6107619359)) (node (lf 14093884496544902529086) (lf 140754334384208) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384593) (lf 3309873) (lf 1153030365788028942) (lf 1384593)) (node (lf 33538393350157) (lf 1117010364258517078) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 9297996777246626889772) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 140754333827084) (lf 1941731) (lf 1941731))) (node (node (lf 14026940559) (lf 3211625) (lf 828750302701617178) (lf 14026940559)) (node (lf 11879686289) (lf 94564040146972) (lf 11879686289) (lf 11879686289)) (node (lf 1071971074416623758) (lf 139646432968756) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153052362330144944) (lf 124807187529788) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 50031738724379) (lf 837756401169678366) (lf 6936804524210208047140) (lf 50031738724379)) (node (lf 103916399583387) (lf 117653784674332) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108004270018969750) (lf 963883575726948416) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 66527500640313) (lf 140754334187576) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8338730055520019054755) (lf 136347495333895) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441187619047702576) (lf 9150422816960100646942) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 811075) (lf 1135024762163773526) (lf 811075) (lf 811075)) (node (lf 3326211) (lf 1153002877862707212) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286731) (lf 3178761) (lf 747685508469276684) (lf 286731)) (node (lf 88255274414891845003001860) (lf 102263507386426) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 963857187447767070) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1135024762163822678) (lf 1859747) (lf 1859747))) (node (node (lf 7379454317793767374980) (lf 3211577) (lf 6936651393026784149524) (lf 7379454317793767374980)) (node (lf 90673421238057828838834188) (lf 1144031962157006934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 1144008871808335916) (lf 5167996939) (lf 5167996939)) (node (lf 2056431) (lf 87970460688398) (lf 2056431) (lf 2056431))) (node (node (lf 14027071633) (lf 3457387) (lf 6936714446720102334490) (lf 14027071633)) (node (lf 3959840787) (lf 1135001672419213340) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502292552) (lf 1144026463994478644) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974965) (lf 138001863934020) (lf 974965) (lf 974965))) (node (node (lf 102815008776339) (lf 963857190736281630) (lf 8560081975002093977638) (lf 102815008776339)) (node (lf 9224227824150619963546) (lf 6443188252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769369) (lf 117654187327552) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496542763149099064) (lf 1022424880169648188) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1335443) (lf 3293455) (lf 8117360102938608271372) (lf 1335443)) (node (lf 15503532199) (lf 1144016568994218042) (lf 15503532199) (lf 15503532199)) (node (lf 125907840344261) (lf 8412643126002923978782) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 1117019159478976602) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 15944059559947) (lf 3522881) (lf 6936768486617095995412) (lf 15944059559947)) (node (lf 130303739076749) (lf 139646903238752) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 9298185928430976794668) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941733) (lf 1022418280415428628) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 3539321) (lf 990883188224786470) (lf 1220629)) (node (lf 12416606375) (lf 6040223772) (lf 12416606375) (lf 12416606375)) (node (lf 6107586579) (lf 138546787385396) (lf 6107586579) (lf 6107586579)) (node (lf 2007219) (lf 846766896543399972) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569877) (lf 94566925991980) (lf 8560280138883256778800) (lf 51131384569877)) (node (lf 68723839311925) (lf 1135033558256893980) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584816600607743361050) (lf 1144040757645852736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854497302812229816) (lf 140752723607612) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 581639) (lf 3244315) (lf 8117540246923703418892) (lf 581639)) (node (lf 11342766245) (lf 139646903238720) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 1134993975838195742) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 9371981942711529554020) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 43433863553039) (lf 3244369) (lf 828750302433181718) (lf 43433863553039)) (node (lf 91277957943850287122169870) (lf 1144040758115811430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121509793800333) (lf 8486430111093989425198) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 846759199962005526) (lf 1958119) (lf 1958119))) (node (node (lf 10671546515) (lf 3539327) (lf 972880884343177276) (lf 10671546515)) (node (lf 1107989974287270054) (lf 1144016568389681180) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14564237461) (lf 1144016568389730362) (lf 14564237461) (lf 14564237461)) (node (lf 8389566565) (lf 1022424878693253158) (lf 8389566565) (lf 8389566565))) (node (node (lf 105014166282395) (lf 918829990421299246) (lf 1153040264479834172) (lf 105014166282395)) (node (lf 35738356244511) (lf 6862972508620426952734) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510305359) (lf 1135019264605683788) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050138345532) (lf 1022435875957178438) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 79791760605869320014184452) (lf 3326247) (lf 140748226936846) (lf 79791760605869320014184452)) (node (lf 12550774955) (lf 1117005966212005966) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 8412499018511429255212) (lf 7047159881) (lf 7047159881)) (node (lf 16712016041) (lf 1022418279878557708) (lf 16712016041) (lf 16712016041))) (node (node (lf 7600842271574514024582) (lf 3408225) (lf 7231970436092025864214) (lf 7600842271574514024582)) (node (lf 1450033) (lf 1026907583170199580) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 963872580610506804) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248919785) (lf 1022424877887946778) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805780629) (lf 8926265372) (lf 140751985180760) (lf 10805780629)) (node (lf 1531963) (lf 1117004865827602460) (lf 1531963) (lf 1531963)) (node (lf 119311441748167) (lf 1035930175722487866) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114800375) (lf 1022435874480783408) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805821592) (lf 9060220980) (lf 10805821592) (lf 10805821592)) (node (lf 17114325167) (lf 1116979577059967006) (lf 17114325167) (lf 17114325167)) (node (lf 5839118367) (lf 1117005965339394126) (lf 5839118367) (lf 5839118367)) (node (lf 1153061709118554302) (lf 1044959922884509788) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 855771899526365196) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 963872583764852794) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 1035914782559436830) (lf 14161633475) (lf 14161633475)) (node (lf 64328208785445) (lf 9298194958719975735382) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1812062219) (lf 3326265) (lf 792721505279934484) (lf 1812062219)) (node (lf 97318390292621) (lf 136348368306266) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 963864884700430380) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1022420479036063758) (lf 1859755) (lf 1859755))) (node (node (lf 1812111379) (lf 3482023) (lf 6936804518712649908250) (lf 1812111379)) (node (lf 12550824099) (lf 95661806960668) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502259728) (lf 1144027563506122804) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007735) (lf 138002669240400) (lf 1007735) (lf 1007735))) (node (node (lf 102265185853586) (lf 86870479077406) (lf 1153024869840420902) (lf 102265185853586)) (node (lf 35738222026805) (lf 138546787336220) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564384969) (lf 6443188288) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456473) (lf 936852083230507068) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1089541) (lf 3227925) (lf 8117396131735627300876) (lf 1089541)) (node (lf 8486285992611741450374) (lf 8926216256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9371873817837565493278) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 1144050653250650202) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 3293509) (lf 7010609506107596963860) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 1035953267681312868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 9372080991117006307372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 1130511268542185492) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 855780696961564720) (lf 10182836929063844724740)) (node (lf 16577454265) (lf 136347495333916) (lf 16577454265) (lf 16577454265)) (node (lf 14430134467) (lf 1144039658134208564) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1022425978070679588) (lf 2023603) (lf 2023603))) (node (node (lf 17044242358287) (lf 94566926204972) (lf 1153024871048380472) (lf 17044242358287)) (node (lf 33538661785629) (lf 1144052852273938460) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555816989) (lf 927853679867445324) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056315) (lf 1130517868430622782) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 3522845) (lf 6936642382528994508814) (lf 1630343)) (node (lf 11879653541) (lf 112159112298572) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 1116979577060327454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 9372081023002843512934) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81605370723237347941498886) (lf 3211609) (lf 140748227002390) (lf 81605370723237347941498886)) (node (lf 105015240155303) (lf 1144050653250650119) (lf 105015240155303) (lf 105015240155303)) (node (lf 8117504253868195217548) (lf 9371909855430677545006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718439) (lf 1022425977131155478) (lf 17114718439) (lf 17114718439))) (node (node (lf 7895918115861830975622) (lf 86870478536732) (lf 882809991307231294) (lf 7895918115861830975622)) (node (lf 1107989973884518550) (lf 6442975260) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098999269854691524) (lf 8486430117691059191866) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712114405) (lf 1044959919260631078) (lf 16712114405) (lf 16712114405))) (node (node (lf 87421577519247) (lf 95666437832750) (lf 1153042463637340222) (lf 87421577519247)) (node (lf 69823350956063) (lf 783713202621235230) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523620439) (lf 9298276018015710412876) (lf 8523620439) (lf 8523620439)) (node (lf 141304224522429) (lf 1022435876628267088) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1384583) (lf 3506477) (lf 8117360104038119899150) (lf 1384583)) (node (lf 11745452171) (lf 117656670388310) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 94564442865708) (lf 15638012103) (lf 15638012103)) (node (lf 892971) (lf 1022424876948422668) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3391845) (lf 8117414151631694954518) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1144001175226662940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967695) (lf 1135009369000722484) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248919729) (lf 140752723329050) (lf 17248919729) (lf 17248919729))) (node (node (lf 14563942553) (lf 139646432673799) (lf 1153012775078117412) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 113255738097692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415255) (lf 9298185936127558189114) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 140752723509296) (lf 17114783975) (lf 17114783975))) (node (node (lf 1335331) (lf 117656670355508) (lf 1335331) (lf 1335331)) (node (lf 35738356260921) (lf 7527109338470707314718) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321745) (lf 9371981930616901648462) (lf 6510321745) (lf 6510321745)) (node (lf 17249067257) (lf 140754334580840) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1044923083876270092) (lf 1597573)) (node (lf 1368103) (lf 1026922978548154426) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 7896125284738862252062) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307766132933) (lf 125351037239386) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624254603) (lf 3473723) (lf 936836693356052500) (lf 13624254603)) (node (lf 103915728511141) (lf 139647037456474) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 1035922479141044268) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 1130517865209397262) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 3473779) (lf 1153024869035114522) (lf 12013707411)) (node (lf 33538930286613) (lf 1116988373152940060) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027448521) (lf 1144031961552699444) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 138003474546780) (lf 811091) (lf 811091))) (node (node (lf 15944730714125) (lf 1116979578067157022) (lf 1153022671488221232) (lf 15944730714125)) (node (lf 33539064504365) (lf 136347495694364) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043033) (lf 139646433181760) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 1022435875286089788) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 565253) (lf 3162391) (lf 7969840193544191967244) (lf 565253)) (node (lf 3825541159) (lf 125353251864640) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 8486466131094915432478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1135032458745249888) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552835723) (lf 3260743) (lf 7231979442191768993812) (lf 112711552835723)) (node (lf 1433647) (lf 1135032459483644004) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 837765194645454894) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484269) (lf 1044959918052671508) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256524826167014998022) (lf 3506557) (lf 855785095008075832) (lf 10256524826167014998022)) (node (lf 12819259559) (lf 927843783054671900) (lf 12819259559) (lf 12819259559)) (node (lf 14564352149) (lf 1144052852273938484) (lf 14564352149) (lf 14564352149)) (node (lf 1859795) (lf 1022438072698765348) (lf 1859795) (lf 1859795))) (node (node (lf 2080595983) (lf 1116987274514333740) (lf 8117423179721670639676) (lf 2080595983)) (node (lf 139100906021037) (lf 7895981169550786134046) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057741) (lf 9371909871923351961676) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 1022431477776384068) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598023) (lf 3260709) (lf 1153003977508569102) (lf 598023)) (node (lf 15637815465) (lf 1135019265209892940) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 9150611968144450551838) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 1022395190134030348) (lf 15638257893) (lf 15638257893))) (node (node (lf 113810124972175) (lf 3359067) (lf 1153012774138593302) (lf 113810124972175)) (node (lf 105015105904783) (lf 783713199668314140) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 1116988373153349678) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718383) (lf 1022438071759241238) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 9060122652) (lf 936856485370658884) (lf 5972893719)) (node (lf 66524279119897) (lf 138546787123228) (lf 66524279119897) (lf 66524279119897)) (node (lf 1098999269451923604) (lf 9371909862027747311674) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007269) (lf 846773493613166640) (lf 2007269) (lf 2007269))) (node (node (lf 7010483411371519295630) (lf 1116988374025961518) (lf 1153042464039993412) (lf 7010483411371519295630)) (node (lf 69823216607263) (lf 9297942726354516951070) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523620383) (lf 8412679181188222074958) (lf 8523620383) (lf 8523620383)) (node (lf 9335178535360133824700) (lf 1044959922079203408) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384581) (lf 3457327) (lf 1153024868229808142) (lf 1384581)) (node (lf 1417261) (lf 1026938371710943318) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 837764092986343468) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1022438071088152588) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3359079) (lf 738678310154043418) (lf 9731956877)) (node (lf 11879702697) (lf 918828887084204060) (lf 11879702697) (lf 11879702697)) (node (lf 936862535504150670) (lf 6442975284) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15638077617) (lf 124806382223408) (lf 15638077617) (lf 15638077617))) (node (node (lf 50029859676187) (lf 783713205641134110) (lf 7231916400593078714404) (lf 50029859676187)) (node (lf 105016045559963) (lf 1117005965339246620) (lf 105016045559963) (lf 105016045559963)) (node (lf 972895731106496662) (lf 9372080998813587701818) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023655) (lf 1022424879901212728) (lf 2023655) (lf 2023655))) (node (node (lf 12013838499) (lf 125351036878855) (lf 12013838499) (lf 12013838499)) (node (lf 11806208975238779568176) (lf 837756398552432670) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1859683) (lf 1026938369496268886) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 720657313635139596) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 6936714439023520940044) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1116994971095728186) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758931139) (lf 9371864810638310735902) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229124) (lf 139646433230938) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11476885643) (lf 3375425) (lf 6493992585651732906004) (lf 11476885643)) (node (lf 130304812916909) (lf 126452897726560) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458688525) (lf 1116987273641721900) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 140754333843470) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 3408249) (lf 846766900637040676) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 4295393308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 941365585509941392) (lf 139646433181748) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023669) (lf 17181925536) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069837) (lf 1144001175831429150) (lf 1153029268558086192) (lf 51129237069837)) (node (lf 68723570860077) (lf 1117018059967332380) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869851) (lf 138546787385408) (lf 6241869851) (lf 6241869851)) (node (lf 141303956054201) (lf 1044938474623098940) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1613957) (lf 3293463) (lf 7231979437793722482700) (lf 1613957)) (node (lf 7046766629) (lf 136348368306240) (lf 7046766629) (lf 7046766629)) (node (lf 127007486189767) (lf 86867861782558) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 1144040757645852768) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 1153042460818767892) (lf 7527046280383705464964)) (node (lf 25841409253391) (lf 1144039658738401380) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 9371864819434403758126) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 137999447932950) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777031044682629126) (lf 3408255) (lf 1044936279357980728) (lf 10256777031044682629126)) (node (lf 16577454247) (lf 1026922976333217820) (lf 16577454247) (lf 16577454247)) (node (lf 14832836805) (lf 1026922976333267002) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 1022413883576811558) (lf 2007157) (lf 2007157))) (node (node (lf 4228112407) (lf 95666437521454) (lf 1153029269363392572) (lf 4228112407)) (node (lf 138551150198956) (lf 9150359766565317345310) (lf 138551150198956) (lf 138551150198956)) (node (lf 12839366271999406604316) (lf 1144026463994593356) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2072701) (lf 1044959921273897028) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598033) (lf 3211559) (lf 846764700405825550) (lf 598033)) (node (lf 3959791659) (lf 113258758094926) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 9371981904228622581790) (lf 5973286981) (lf 5973286981)) (node (lf 16712016101) (lf 124805308317708) (lf 16712016101) (lf 16712016101))) (node (node (lf 6420178585566483398790) (lf 3490139) (lf 6936804516513626652694) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 927828389891653660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465167) (lf 9371981913024715604014) (lf 5436465167) (lf 5436465167)) (node (lf 16040927409) (lf 124805308432410) (lf 16040927409) (lf 16040927409))) (node (node (lf 10268893333) (lf 113258757996572) (lf 972891879459455056) (lf 10268893333)) (node (lf 11511308769138242289688) (lf 112156226453532) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 5973401623) (lf 1116994970223067194) (lf 5973401623) (lf 5973401623)) (node (lf 8121147479) (lf 1022424879364341808) (lf 8121147479) (lf 8121147479))) (node (node (lf 855771900802154638) (lf 1144009971924451374) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105015911243935) (lf 927828389891833886) (lf 105015911243935) (lf 105015911243935)) (node (lf 8523571279) (lf 9371909873022863589454) (lf 8523571279) (lf 8523571279)) (node (lf 141304358953151) (lf 1022438076188426328) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1646737) (lf 3375413) (lf 1153040261392826382) (lf 1646737)) (node (lf 33538124849165) (lf 1135024762768031830) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9371783753541599313964) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 1022398488803180558) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 3309929) (lf 846764701211131930) (lf 10805715085)) (node (lf 797232803100295312) (lf 94564442800156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1071970524325265550) (lf 112156226453556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1071986469257216176) (lf 138001327063100) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 50029859659795) (lf 86870344597534) (lf 8560118002699601379364) (lf 50029859659795)) (node (lf 105015911211163) (lf 117654187327516) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108003719927611542) (lf 113255738097728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872496543863466164312) (lf 855787289937690684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1351717) (lf 138547391594548) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 9297996769550045495326) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 811043) (lf 1144031961552732246) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 720658413146783756) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548875) (lf 3211529) (lf 792721504743063564) (lf 548875)) (node (lf 95119098552483) (lf 102263641604154) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624713411) (lf 86867458916382) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1144031961552781398) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3227961) (lf 7010438369321756573716) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 8926265434) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553867) (lf 9371864818334892130348) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 1022408384407977998) (lf 1958091) (lf 1958091))) (node (node (lf 14027202705) (lf 3506539) (lf 6936723453919357091866) (lf 14027202705)) (node (lf 1532083) (lf 1144008871808172060) (lf 1532083) (lf 1532083)) (node (lf 101553310987325458780586000) (lf 1026933971449659444) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 124807858618438) (lf 958563) (lf 958563))) (node (node (lf 102815008776331) (lf 86870344810526) (lf 1153018272770555942) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 125351037190172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691792317210438467608) (lf 1035945568885194816) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303956300009) (lf 891816086956720188) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1597587) (lf 3326223) (lf 1153018271025725452) (lf 1597587)) (node (lf 11745419427) (lf 112159112134720) (lf 11745419427) (lf 11745419427)) (node (lf 15369609413) (lf 8486430102297896402974) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1135033558256894042) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3547567) (lf 1153018271562596372) (lf 42333143932939)) (node (lf 130304812884109) (lf 139646433230855) (lf 130304812884109) (lf 130304812884109)) (node (lf 59929625468941) (lf 9371972904725949218860) (lf 59929625468941) (lf 59929625468941)) (node (lf 2072813) (lf 846758100450377748) (lf 2072813) (lf 2072813))) (node (node (lf 29139004465171) (lf 3187075) (lf 140748629737510) (lf 29139004465171)) (node (lf 12416606359) (lf 6442876956) (lf 12416606359) (lf 12416606359)) (node (lf 1761491) (lf 139646433230900) (lf 1761491) (lf 1761491)) (node (lf 2056439) (lf 1022420480512458788) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569869) (lf 94567060209708) (lf 1153042462697816112) (lf 51131384569869)) (node (lf 35738221912093) (lf 1144040757645852700) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810525) (lf 1144050653250650176) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 140754334220348) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3277083) (lf 1153040261258608652) (lf 1171591)) (node (lf 11879653543) (lf 139646432968711) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 1144001175227154462) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 9372063007504822370404) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43433863667727) (lf 3260753) (lf 846764700942696470) (lf 43433863667727)) (node (lf 91277957943850287122137102) (lf 1144040758250029158) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130305886822541) (lf 9371873826633658515502) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089199) (lf 1022420479572934678) (lf 2089199) (lf 2089199))) (node (node (lf 118208171532435) (lf 95666437472263) (lf 990895282852692028) (lf 118208171532435)) (node (lf 1107989974287270038) (lf 113254932676636) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16443449493) (lf 9371864826031473524794) (lf 16443449493) (lf 16443449493)) (node (lf 8389566517) (lf 1022425978204897318) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357582479) (lf 927837189676056622) (lf 1153042463503122492) (lf 88521357582479)) (node (lf 69823350956091) (lf 783713200876404766) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523620443) (lf 1144026463994642508) (lf 8523620443) (lf 8523620443)) (node (lf 114852565098911132447113276) (lf 1044959921408114758) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1106053) (lf 3375405) (lf 1153011674090078222) (lf 1106053)) (node (lf 11611234443) (lf 1135020364721520718) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 837764092583641132) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 846753702403866636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 3490145) (lf 7305757412386998288406) (lf 1187857)) (node (lf 26941189365801) (lf 1035914782559158300) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300559) (lf 102260621656116) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906709713) (lf 1022431474957811738) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416393365) (lf 9060483100) (lf 1044956070567280732) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 1135019264605519900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748119) (lf 1116994970223116346) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 1022438073504071728) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805821584) (lf 112159112134708) (lf 10805821584) (lf 10805821584)) (node (lf 17114325151) (lf 1134993975837884446) (lf 17114325151) (lf 17114325151)) (node (lf 8523538463) (lf 1135020364117311566) (lf 8523538463) (lf 8523538463)) (node (lf 1148555360443678910) (lf 140752723869788) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 882793497290637324) (lf 1138821)) (node (lf 1026913085091496068) (lf 102263507599418) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8338874188302428700867) (lf 1116979577060065310) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 9371981935014948159574) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9597722763) (lf 3359035) (lf 828750302298963988) (lf 9597722763)) (node (lf 103915460059301) (lf 138547391594586) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198019) (lf 9371909854331165917228) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 1022424877082640398) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 3359091) (lf 1153022670011826202) (lf 1812127763)) (node (lf 12550824083) (lf 927837185984806940) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632368042000) (lf 117653784674356) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974947) (lf 124809066578008) (lf 974947) (lf 974947))) (node (node (lf 102265185853578) (lf 1026907585385365534) (lf 1153029267886997542) (lf 102265185853578)) (node (lf 35738222026797) (lf 139646433181724) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711885015) (lf 125351037190208) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 1022431477239513148) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 106501) (lf 3277077) (lf 1153022669072302092) (lf 106501)) (node (lf 1384489) (lf 9060433984) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 963857187716382750) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777095) (lf 1144052852273938522) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 7674692292762348781588) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 1117018060839911524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 95663954493486) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 1022425976996937748) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182836931263069331460) (lf 3416479) (lf 990888685782925360) (lf 10182836931263069331460)) (node (lf 12416508055) (lf 138546787024924) (lf 12416508055) (lf 12416508055)) (node (lf 14430134419) (lf 1117019159478976564) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1022431475628900388) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870935) (lf 94566926254124) (lf 7231979461982978293816) (lf 34636696870935)) (node (lf 68723570810925) (lf 774706000816341022) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605901) (lf 9298086866831360507980) (lf 68725718605901) (lf 68725718605901)) (node (lf 1024123) (lf 1022438074443595838) (lf 1024123) (lf 1024123)))) (node (node (node (lf 139271) (lf 3178789) (lf 1153002877996924942) (lf 139271)) (node (lf 12416524453) (lf 1026932874152804428) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 1134993975838244894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 9372081032898448162936) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81605370723245044590043142) (lf 3227993) (lf 6936714444521079078934) (lf 81605370723245044590043142)) (node (lf 97318524477583) (lf 1144050653854679160) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 95663954804782) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911055) (lf 1022431474689376278) (lf 16040911055) (lf 16040911055))) (node (node (lf 1253401) (lf 94566925828124) (lf 990896382364319806) (lf 1253401)) (node (lf 1515577) (lf 125351036977180) (lf 1515577) (lf 1515577)) (node (lf 990910679371776148) (lf 9371873833230728282170) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2040053) (lf 140752723427366) (lf 2040053) (lf 2040053))) (node (node (lf 105014032031895) (lf 95666437881902) (lf 1153049060707205182) (lf 105014032031895)) (node (lf 34638576082975) (lf 783713203023888414) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510272543) (lf 9372062994310682837068) (lf 6510272543) (lf 6510272543)) (node (lf 9445872513900345131228) (lf 1130522267685158992) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1646727) (lf 3522861) (lf 1153018271159943182) (lf 1646727)) (node (lf 12550758563) (lf 117656804606038) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 1026915279751774252) (lf 14027399365) (lf 14027399365)) (node (lf 909411) (lf 1022425976460066828) (lf 909411) (lf 909411))) (node (node (lf 3288473613) (lf 3424613) (lf 8560136009401529499670) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 94561490010140) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 113813078204559) (lf 1144016568389681204) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906513073) (lf 124805576917028) (lf 15906513073) (lf 15906513073))) (node (node (lf 14564139161) (lf 139647037456412) (lf 6789194542823244169252) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 113256140750876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 118211661586583) (lf 9371972912422530613306) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 140754334122032) (lf 17114783959) (lf 17114783959))) (node (node (lf 2617548835) (lf 8926216244) (lf 2617548835) (lf 2617548835)) (node (lf 35738356260913) (lf 7600896314765679738910) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510288977) (lf 9372062995410194464846) (lf 6510288977) (lf 6510288977)) (node (lf 17249050873) (lf 720654015100207116) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3260685) (lf 140748226920460) (lf 1138823)) (node (lf 56628003282983) (lf 1026922978682372154) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 918821191442595870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705812644005) (lf 126450683084890) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403045515) (lf 3506491) (lf 990879888884596756) (lf 10403045515)) (node (lf 97318390243469) (lf 125353251864672) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1116987273641672748) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1022438071222370318) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3539315) (lf 1153029267081691162) (lf 14161191059)) (node (lf 31339638464533) (lf 1135002771930857500) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448465) (lf 6443188276) (lf 14027448465) (lf 14027448465)) (node (lf 811059) (lf 127558583844968) (lf 811059) (lf 811059))) (node (node (lf 33537051025429) (lf 1134993976442454046) (lf 8117414165925346115632) (lf 33537051025429)) (node (lf 33539064504349) (lf 138546787385372) (lf 33539064504349) (lf 33539064504349)) (node (lf 16711885001) (lf 125351037239360) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 990895278759051324) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1155205) (lf 3211543) (lf 8117414146134136815628) (lf 1155205)) (node (lf 7046766631) (lf 125353386082368) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 9150548917749667250206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 1144039658134208608) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 3293511) (lf 8117423157731438084116) (lf 112711552868493)) (node (lf 34637904994343) (lf 1144039658134208517) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 9371783754641110941742) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 140752723279892) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 882806692772347960) (lf 84023517438318590189256710)) (node (lf 12819259543) (lf 963872580610506780) (lf 12819259543) (lf 12819259543)) (node (lf 14832787653) (lf 927843783054721082) (lf 14832787653) (lf 14832787653)) (node (lf 1859763) (lf 1044959919126413348) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 1135001673023848492) (lf 8560145037491505184828) (lf 4228112411)) (node (lf 12685099180) (lf 774706003366477854) (lf 12685099180) (lf 12685099180)) (node (lf 53332555702301) (lf 112156629221452) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072827) (lf 1130517868833275972) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204805) (lf 3309861) (lf 720660612304289806) (lf 204805)) (node (lf 15637881001) (lf 1144026464464650316) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 9298185920734395400222) (lf 5973286983) (lf 5973286983)) (node (lf 16712016103) (lf 1022398488668962828) (lf 16712016103) (lf 16712016103))) (node (node (lf 96217938911371) (lf 3391835) (lf 6936768487716607623190) (lf 96217938911371)) (node (lf 105015105872015) (lf 86864908501020) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 1135002771931267118) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1044959918186889238) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825410069) (lf 102263507337244) (lf 990899680899203140) (lf 3825410069)) (node (lf 66524816023577) (lf 139646432968732) (lf 66524816023577) (lf 66524816023577)) (node (lf 1098999269854576788) (lf 102261024571450) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 1022420481317765168) (lf 2023543) (lf 2023543))) (node (node (lf 720663361889681550) (lf 1116988373152940039) (lf 1153042464845299792) (lf 720663361889681550)) (node (lf 12819325103) (lf 9371729702649489375262) (lf 12819325103) (lf 12819325103)) (node (lf 6107619407) (lf 8486466157483194499150) (lf 6107619407) (lf 6107619407)) (node (lf 2089087) (lf 1130531063778312272) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1646725) (lf 3178801) (lf 1153025967741452302) (lf 1646725)) (node (lf 33538393350181) (lf 1035945570965700694) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 837764094731173932) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 1044959917515800588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805715087) (lf 3424615) (lf 747685509408800794) (lf 10805715087)) (node (lf 11879702673) (lf 927836086473162780) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 125351036977204) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17248690353) (lf 124806919094328) (lf 17248690353) (lf 17248690353))) (node (node (lf 32437539397643) (lf 86870344499230) (lf 8560081973902582349860) (lf 32437539397643)) (node (lf 103916399648939) (lf 1135020364117164060) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108004270019068054) (lf 112156629106752) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023639) (lf 1022431476971077688) (lf 2023639) (lf 2023639))) (node (node (lf 11476983971) (lf 126452763508788) (lf 11476983971) (lf 11476983971)) (node (lf 11806208975238779568176) (lf 8412553054010376405022) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827491) (lf 1035945568885227606) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 6051198665889813790732) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 1153011673955860492) (lf 1204363)) (node (lf 10847144907794660253702) (lf 1135009369605242938) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 125907840311491) (lf 7896134291938117009438) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 1117018059967332442) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 13624369291) (lf 3408193) (lf 6936714443421567451156) (lf 13624369291)) (node (lf 130304007577741) (lf 136348368306272) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 1135001672419639340) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 124805308383252) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 3424633) (lf 990882088713158692) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 112155286732828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728595) (lf 125351037239348) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1022408385884373028) (lf 2056437) (lf 2056437))) (node (node (lf 51131384569883) (lf 783720902088310828) (lf 1153030368069730352) (lf 51131384569883)) (node (lf 68723570860061) (lf 1135032458745249820) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398278171) (lf 139646433230912) (lf 51133398278171) (lf 51133398278171)) (node (lf 136904835801273) (lf 1044959920737026108) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3326231) (lf 8117423153333391573004) (lf 122887)) (node (lf 3825606697) (lf 138547391594560) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 1026907583170691102) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1135043453861691488) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3490127) (lf 1153049057888632852) (lf 918828891447050372)) (node (lf 34637770711055) (lf 1117019160351539302) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 7896134300734210031662) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 1022407285433204758) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671562903) (lf 3441023) (lf 140749837697080) (lf 10671562903)) (node (lf 16577454231) (lf 1035930175722176540) (lf 16577454231) (lf 16577454231)) (node (lf 16443482329) (lf 1035930175722225722) (lf 16443482329) (lf 16443482329)) (node (lf 8389599349) (lf 1022418281623388198) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228112399) (lf 837765197128482862) (lf 1153030368875036732) (lf 4228112399)) (node (lf 16912982188) (lf 9297933719155262193694) (lf 16912982188) (lf 16912982188)) (node (lf 16980353229) (lf 1026932871938179148) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 140752723673156) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 335897) (lf 3227943) (lf 855771899660582926) (lf 335897)) (node (lf 3959808043) (lf 113258623926350) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 9298275992726942973982) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 1022407284762116108) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600770206283894702214) (lf 3539291) (lf 7010591492808599076886) (lf 7600770206283894702214)) (node (lf 8781505959783715651726) (lf 963857187447488540) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302214671) (lf 9372062977818008420398) (lf 5302214671) (lf 5302214671)) (node (lf 17248936145) (lf 137999447965722) (lf 17248936145) (lf 17248936145))) (node (node (lf 10805780631) (lf 117656670355484) (lf 990906277968969808) (lf 10805780631)) (node (lf 16711622825) (lf 112156629106716) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 1135009369000984634) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1022425978875985968) (lf 8523800679) (lf 8523800679))) (node (node (lf 855771350710796430) (lf 102263507337268) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551866543) (lf 963857187447668766) (lf 140200551866543) (lf 140200551866543)) (node (lf 6107553823) (lf 113256140849230) (lf 6107553823) (lf 6107553823)) (node (lf 1153061709118619886) (lf 1044959922616074328) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1384601) (lf 3424565) (lf 1153042460416114702) (lf 1384601)) (node (lf 90671650296583557193433100) (lf 1144031961552699397) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 94564442964012) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 1022399588314824718) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 3342697) (lf 855771900465889306) (lf 11879456909)) (node (lf 1466419) (lf 1026915279751708700) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 112156629106740) (lf 1712209) (lf 1712209)) (node (lf 1153052362329948336) (lf 124807321747518) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 50031738740763) (lf 86870478815262) (lf 1153024869706203172) (lf 50031738740763)) (node (lf 102816351084699) (lf 1117010363385823260) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 113256140750912) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 1022421581634715708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894341157) (lf 138547525812276) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187618913452080) (lf 9371783745845017919518) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1876195) (lf 1026938369496318038) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 6789077436038792790028) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p40319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24344908905122619dc2d0871a93c32ad439787270d0a1eec38f932719d6285c32e86fb0df218743d18253020e00f40429241009a18ec4ff89e1140e28ec531839913c927863dd8fa7074a0e4c4f049ff8d0a1cbc393863b009a1eec5618a211482298c1c689fe94c73e847a186291f15285e55a868514c6285c12986650df52ad639386850e3e198c37c8a3788ea1e8250bcceb264e285c67b8da10f763e9c51b82fb156933de50b8ceb264e1a4434287bb0dfe36847d38a3702020abc55acd3d073a320251bca35146e021250bcceb264e1a4434287bb1a561bfc50b8d6d15662ad40428101055e33da50bc7bb1f4e0e4c50b8a151e3a3dee08280849a5733ac99387bb1a563e9c1d4839318f2285c50a931e9a5733ac99387bb1ada2acc55a808505f633de652838f1f4d298e67593270e4e1c7c3d186650cc63e9c7bd8cf707e63c747b786f514c533de7d38cf70f7634f267bcda1073e2d3a675d3270f764c747d3865d19d635b4695838d1b4133ae32e8cf7074a0e4c675531d8e4e1c7c3d0816f0f4533de67b83991a79298e34786850dfe3f6c98e8103010a48f40238fcb09ee3a7426d8a62a667010441b81369beb171c6fa53318b321e9254cca9715320212997c851100d4cb60b5932b820a07aa994c7310e3e1542405c06510162342993c7bb07754c869908808a64b040c991c16b03d54c8648c88c4a63f0bec042531d9fb61a3c01e8037099e3f0473d84a1149d4c6e02382e2a6332084429c91910a54c5e55c8abd01094c5607d8084a62747a41fb531182de02120c7c58f0aed06360c7801f03194c3e17986cb05bd155e1a68345023205840a6454f8a9e1c8c2ab530d881610142a6530b8756451a984c6a107521f12983c30f061a4a3a94dc7b90daa4a6a982c899114e237a981c7b90eda1b343f05301820607a245fc8e9117d4bfe23a92fd82de094c0838084a45b1ed40bd85b124594bee4538898a5f3243447c52718cee49c444a52f7888e18e297ac939111e1f6e3d887db0e260d9a979d21f125548ae3da83c502fe4bcc1b4867524554bce1e291eca5e3079478d52ef81f2037a976c6fd05ca0fea975c25306c54ba628884f6a5cf0ea417483faa5cb11cc0424841924e2102971c80b00c9221e48c88869117238c44552e183ee1a52401c80310cd4b7e35486f8a5bb1b2c37f52db920a19da96cc6c70fbd4b5e3b787de8ffb1ff449652d5860e49e2969c80312561f02968c26b0d294b3e06d84f8a59b109c26552cb84ca49ba964c5270aed4b1e49d88d4a58b01f404081e2a587111c0f352c18b5a346a3f2c6c70fc94afe3d786a107520ba43e292bd87f64aee496892f113d239e36492448fff1ffc47351f78f7647da943c3d9250d4ae63538694a56f1d4c2a8526f8f760c1c937452b8f760c1c1ec83828a5314a4295802aa56b1eec1f087e6a567035417e52b18f760f6c8ec52af8eee052c1a6457b829615d62bd872b0ae94ab63648694a5571244247802aa5531ec43df92a7a4ee4a963d8875f0d721f6a951c2550ccd4a8630086cf088e1dcc31e529f89124a0294ec7eb0fc14a6e1ef87e0a5330f943f052978496091430f52958c02181411649019006240433b52938cee24ac49d8900a5231aac92482ab05e608b246ec7ff11b9235e49788d6a51f1234245802aa51b009c0c5440d813e1034090802aa5170ed435a82aa91ef23dc49f52898c06181401552878f760c1c1c45285926622ee48688baa507149c2bc52818d6e491293fc7b10fb549f62ff87510d5a187a93dc0db04d60f7416f52798eee052c1a35277a4d224e293ac7390af923de49088f6a4e7097c1615271921a2412937c3d9070149b60b78362a4d72354934c93b1255499e4868874a4cb0fc41ac526386ba0194444880b9216202a930c4050895497e01d824503e2083a92ec10303d502e601b829b0171496e08b81150e7549663bb814ca4af00e4185813283cf1dd40f352558072059c04252538c0218d434a525183e2082a927c1f104194936026840909121122925c5ff0c0610a2924c247048a0aaa923c46708d2132a922c7bb04ca1a52921c6cf09121a52920c04b0492021291fc11302ce04ca91ec04d08da021291dc121031548e61509230a46f044c0995235a46202ec35b82aaa46703f40f05231806e02e2428c92910a133de32e8cf6a45f05ac0f448b1924e22c2916c36d24571c642d2522988ee0212913c71b06ce244c4908892a44b47ec33a84aca44722f433b87ff120d488636b84fca43f24ec447521d8296077a90dc50108fe12aa90cc4410055478e17491e2a3f71a8c8fd46138bee1d2434e8612a42f149c0a58576a42b17fc30e52139072246441052118eee1cea907c3c723f148364a283fb10032004452520b88e21e82904c3070e75481e3e2866d06cd48162ff84270c49480e3a386a1075e1f02900c7bb060e0e028fac3690e1647d28ffc93d23fb24bc44851fb81520a128fcc30106cd47de183826b0701184e0ff8612a3eb0dac33687c0a3e7207449388c0920719dc49e892f120547c62c1875d23df1d0c1a88780a3db1ecc0bf836aa3d70ba436083cb07ee1f6c8f4c89d23cf24ec49c51e58ea61f528f1c3a707f547861d380a92015477e1d391dd815206a20f3c6010da208ac31e41e583ca01e40f351db8812113a8ecc7710fcd) (ReplayFast.packedGroup 6 0x292c55985f7006e0b9436e82bd27060bfc1838a1f0f6a097c1c68367112a243448288a58cee11f4267869514aa0a2c24d849720650af63b58a3f158217dc01c803d069e1e7c48982bd0e72154a15ec7e115a2030c03a8067002608b44ec807300221cec1a682bd132e0534063856f09f6299a15ecac10f62030c4ec86bd00ea019c009822d006e005401d8077255e29f42268a210d2a0ac423e838b22460fd415e88a50cee229c4844a218d2613dc510491393fa1dac51f89d90bee4e044cb935f15a2178454744df93fa1dac06185a113b228fc9be93570cae2b0435e807500ce004c116863f007a292c55985f7006e00ec36d86f526f60ab444a889304b21a4c132890d1242287c47c890512261ed433b9227270646bc3f08ad10ebe4d2426f842b09fa299a8d7c739147e276419b91af132e031c533851126b22952913c9fd04ca287c18087b50ed6276451f937d0cae2b0431f879f244e1f84568875f26921c6c2b0842b0a3e15cc53e5227947e27649c092d907d50c4601e8a4b156600dc01d89fd03fe26dc91383111d0b4d9437f4311807a292c559937f0e9e27f430685a113b228fc9be93570cae2b0435e807500ce004c11685f705ca4e1c9c191530ed6276435e89fd270e1cec28f80710072003c033938126be0374568904b1d0a1d7c9b88311114a1c6c4538916a70727f43b587a527060d129c3c2ff060e287c3da825f071a0d9c162926711294e0619193810a3e1cea913c03d14962acc4fe81ff136e4d5c01b803b0dea0ab41598265077546be12c83e7244e2b4438893490ac210ac2be8a7ca16b27f43b58039007a1e949c390b5062e46ba9c3c9fd147e17dc01b803b007a4e0c17f8307143e1ed412f838d06ce223c49d88eb0c1e1a6c52a84cf0d264e161dd82b0a70701cc00880670e760d2428f8567029a4e061ec922704be287a913c3d907ce287c56887b5071a0c043af9226a6ff00f48ac537d87964dac3b28ad090e324ec438537b806e00ec15682b304b209941c58a1f0f6a0d9c9bcc30113f94dde0ff8f269e9b08c47a65339a67201929abc74f26ad4dd616582d107114dce032933901654dc618b831907e94dbe365826b07ae0b8a9b6c07100ea0bf29b5c3c107962b449b4c6c70fc14d9e01b803b0df64d9634482aca6c71b1431d5361807600f488d913da27a182489b53578b424d5c56887650d8e1e8c37d87e105ca28fc9afc3c1069e0f6c1f28a1f13b227f43da825f06020e341fa836726bb487c44e535795464d5c3b485cd14f94d6e12d82c2a6b3120c54753578f422a8c2e6858f14f939ee03880771cf614729a8ca3f074227f2525c5ff14954d3e18383449cf72a8c2888ab58ba2299a525c74d0cba18724f0c38b07f5168634885a1156a00ec01b89e11cf600dc01e868f099e4d3c52a49e1a6a22ad401b803d0b42195c4f0868f0d321d149ab84cf006e00f43dc8a4b269e295a525c037007a1eec9a78a511412292c52683c70b564aa29abcab5006e00ec2d086911cf54d4655a80370076168434893511cf71bd415686f51cf54d562c785729cf71ee473d89b9135b26b42e389ae9cf700dc01d8e7a9e7724344784e7b9ede3cec13c8e7aa6a7292c2e38a4ca6a32ad401b803d0d1e133c01b803d144e4d3e7ed8fc1094239ea9a6c7b90f760b441f5534b87a23eb29a4c6b90c55202648c880900c94c869908064a68f2f1c1e88beaa65f019499782009f97497c1a44f5191de24844984ab58e3e1c9c55a85a10cca1a147a886ff1f964cf478e534582c202129a1c2cd04594cf650389ff0f494cd64658835924e20d24ffc16b13fd3f2e342868f008e013427b93350f3e4cf47e59342922324bc488871a9f973f6c7e584db1d394d0e3988049009a1c9c2bc8a591fc6157c7e5533d80923b6a7a8c5a1156a4cf47a85341a66e31d41cc8c68a66f0e741d78ce29ea31c9c38f93370f4a1bd43328f51267f0d840424f519fc63dbc39887270d221a1402480470096013476d8e9d1ea20b747e585790572157c4e548cd919a20ae494882aa67b041478e533b8b823fa299cc813100d4cde99b85170b1e3e2a99bc79f0cca1664042933580960124393873306914c7608581369f171ee47c58fed9fda170c2e285c71bb93fb67f68de90bae381a7f6c5d90bba374a7c5c7b91f1638747d0cddf0bc637ca7c5c7b91b423d0e6fe85cb1bc536862e685d11ba135b66cf88879b1a17646c24879910e21e269ece431a57386c2ec8e0499ef3d4474e82b91edd33ae22684fc94c70124025834c94830e8c1d38c7094771d24517c92112261c6a467c919119d2076493881c944317342f18de69437230c409c9291025285e0a58348940f05b44ffc103010927961e083449387058c1a449a78092012c1a445a193c22ad439787270d0a1c7c37d86f90f464c7412981070b42270c0429241009a18ec4d38ac28b4316844e1c03b007a3fb479d86091f811eb61ce8399134116863a28699020e1c7c39387a304a60b9498e85f7010a49042d086850e5e1c9c31d804d0e8a1a6438f87a3069e1ee43d687bb134e286c5638393078e0fdc95d87c0934f3fb47a886291f951686342872f0e4e490431d8253010a01343dd8a071476168417989a7073a0ee453145a18f7229243af86b9145e1eec50387ad13860f4412f89e507320c041b388951126)) (q (ReplayFast.packedGroup 6 0x26e417481ff22f11e5e1ed93688933288415e86990bee1dac3a387af006e00f42d08a5526d2239c52289c10d821e5c502839904be0c041e88367111e225449d890d125624143e386770b4e11f42698a27093a126481e47978d321dac3d7803700ce004c01d8075060e09941c48381055a05c41c589591226195c36e86f5045a4914907834508fa1f1c3cb892b0e7624ec28f88d50b4a28b2489c3071382019c0098075216a0f544be8a2d0bb228ac957822d0d8a18e422385dd1451239e3b593690d321d1c3d783a51226239c4e38657158a274c50c83cb0d8245ae12f91518f8249a497a49c7874a1ebc01e89c725a645424e3d36705ca4da401e89db14460f0c8b5828b236246da473c76b26d2239c32b8ac513a60f2c8a948e784ca00f447391510796274c362863926c6494c37c84e5139a17744e35151a39e18248e548e784ca0c1c1c4936900e2003c033801500ee2b144ed88e70d8a18e492990b50df213941e480e10892266c0a581dc92270e943b593690d321d1c8a8935713b6288c48983c326ce18fc47a535794ce4b4e1e583c7137d244e1d286990bee1ebc01e89db14460f0c48988f5051646c630491b0a2a301d403380130c4e08b434c876b0f5e00dc01d830704ca0e241a282ad02e245344b588e70f2e1b7439d92450a3e11f454885b30f8e49ac2d2514d860e01d403380130c4e08b453383cb079a25cc95790b9939217644e648e782e20c1c34c87af13b625ac85a83c913364abc5408a910a4216cc3e3892b127623542d285d708fa239c53450b5a16a18248a850b5807a453252ac2bd0d321d1c3d783c114aa195c85a89d314720e9485c92d3143142e61d283c10e8e1ebc01b803b04ca0ab417292bd0f8142d652a863f07820af434c85f70e8e1ebc01b803d2172270435e88f9140a0e6412f8301216a0d9a47cc63f0d3217dc3d78071006e003c033803b04ca0f6c1ec82ad0562291406e897d0dba1bd41c5875f12b2483c3e38933121a23e49a4842b0bd213ec514520f806e00f42d385bb09aa289a85cca550c7e0f0415e86990ed61d1c2d083a514ce42e496c88f4a17f402c0ca90fc91eb1a642fb87470f5e00dc01e8a2311ea276c12f830106ce11f4447893b11d624ac30787c70b4e12642698a56a1730f043a387af006e00ec13283db07b20ab4158899b05ca0dd44b590b926e2227c552892f0b7224b43df50b98072422c0ba8a9094ab1dac15e8a5526ae42e4304936705ca0f0434c8039074a1d1c3d7920f217d42e63b590b926af28e49b183290e9e1e8a969c25f06020d9c953d2d3111d42e69b382e507821a6401c803d074a1d1c3d790b9241f1f0418b91d1926e20041fb516b94462b144ed825f06020d9c362863926c6494c44a86f909ca08544868a6910ea1b0c1614a5594aa45aa85ac88f112a24ec48688eb1256241430787c70cee169c24c847d1d0b134c5134a678f5e4a9c3e04913806e00f447a847d0d2a1b243718a69099e244a52ac07500ce004c313822d0c1515962b2873a922711fc52b48f59446276c12f830106ce1af4938460b8c12189c3b58067002a00f403b874f0f42163c226918f0c52474215ec2bd007a292c559860b151e26dc51f803b13fa07fc1d083bf1e4d182e51f82bd0e524d5c32b8ac10c7e00f45258ab300ce004c03a85a113b208b49b589fd0c1626dc434c1ff1225182e4ec86bd0e521a2c346863f00e200dc01d803d055a0ac437a838b099e295424b8a1f0c1639ec890460b8c163bfa24bc69b0e9217dc3da825f06020d9c44788951276243447589050c1e19dc24d84971ce1182e4ec86830d1601c4007806707b2265c06e84f914ce031c74142bd807a292c55982bd151e1b2c9ab86571582168430589fd147e26dc34e863f0bee1d241d0861111d61dac94c886912762b44172888f11ea24e43d8875f0d7218b410a8e8505b60964135920f143d3a161e092a4914b0c0418d460b9d0a0af64ec82bd0076168451f937d0c16460401e8a4b15664d5c31f89d9147e27f448989b7006e00ec73d88a500e64972305c03d14962acc9ab8657158216844ec8a3f26fa27f40ff89b7216a01d40338013045a0af4038803700761dac8908a1f0c161ed412f8301071a0ab41b3868911321f844538ad126b325149525121860e09941a68389068a070491750b5807a292c55989fd03fe26dc15e8037007639ec30588a587760aca305c5a113b228fc9be8a1f0f6a097c4fe838d06020d9c44a890d120a223c49d889d007a292c55981ff136e1d249ab865715821af403a8067002608b431f85f7006e0b9436e86f507ea0d3c3a790b50c16229273dc07300e20f640f048f1863623c44868880857b448415e8a8f0d964d5c01e8a4b156616843b5886905ca1bfc94c8ad126b209ac1eb869505be139c73d5359947e26dc01d8a1f071e489e1dc917e90d328fc4db869d0c7e17dc4fe874907421844477892110d20a0412c825d143e46be18383d722470efc1c05121857a3a1654789b7007a292c55981ff13f92a3e01b803b05e6098415642bd857a288601d912092271d242fb869d05d2096c1d086110c1b0a0426fc8ef124221a2188c2e926b50af6188803d14962acc9bf860d0c1600dc01d874f13fa07fc4db84df1d0a28fc3a784df13fa16844ec937d26ae195c56086bd00ea019c009822d007a) (q (ReplayFast.packedGroup 6 0x180411591caa6ff1d3432e87a0a6fb1a740ff8280a6f70c1c1ec92aea5ef1da436486010cae4bda9afd35f266301342ba520b8c0a1a3410782aca2d71d3c9984de785f63b624e1c36122d51ea63b5836113861ea230ec74d241618723d5cde70f554dae3b4874f26d3163c3d24ceb80461244675535f8ed215d42bb840b08954d6629385529bcf17442e38de08f57379c2ee8e1a8f531ea438e87aaa6af124406c80a0a54f05b40f5529b82c605843d252698b2a15e2913c74f0a6e1cea907c6c9235f122427c516b86be02128a8c76b0cca0d7c3d1401b80da006c107514da01a424c0d1914ea247415c7f781952095448688090cb035a418a85ac0170032062a794c6c90a221bfa76cc6c90a2e1bfa73dc76b06c204fc1a34a2b8d92198c28a86f891332264453935893a71ebc95349c78d321d1449cc25f125b0f4436089058f5e4542447c15724c5200e401888e91f31c8c2b387a4912317dc475887d0c220c6c31f834f0f4521d63a286990f831ebc3e044998c02472a166c2650559019e24c806713c50af63b2936880cf126401e8a4b13e60af40338a8f10ea23e43d786990e8a1f04495893b12720af44488067151e21d447c849913be0ee41e391b90ed60b32448c0670932168444848f987520e4c4d148918d9628043b2929890eb1dac15e85a100ce12644488a0104d645343d7803d149627cc3a286990f8224ac49d8939151e0b341839122859b0f0495289f70c020b3224cc067151e0af401e8a4b007621d451a89a5075e07fc24c922691231d9494d487580ce2a3c15e83a510ea12641dc8fa490eb0af40338a8f0b4212641dc83a5151e1b2c01e8a4b0ed64a6443a88911572285447ac3c7237122461d2803b112245fc8dc81ff078e268a440c88110d724344354875874a1d1c547803d14960f041668875074a1d1c01d86991122299c8bf81ff1365224601d89c7137121d655c90b513610b3636586570c760b344734797a2fe42cc18b91ac8933019c1358a8f0b4246ba033c2bd007a292c2d0849900ce1e5c4f187290c0201cc03889f3137a277c8b586990e8a0f0c500936907ce07a4934479780ce126415e803d149616843cb87470e521ebc51a89c1140a1a641cc88750f8e24ac49d888f23f20f041e89369148921d639a8721007200f42d385548f2f0af43a3806709321ca4300803d149601cc03885a1074a1e5c4e889d30d324d5c4ed936907ce07a478d4797857a0e9403384990e52180401e8a4b007616843cb936910ea2b1451183c31e523ea455c860911e921d61e58fb08f2f1264346803b006e019c15e83a50f2e0ee415682e50e8e1ebc01e8a4b00720f0475b8f39062e0fdc44f892f125a22443e091f90d3228523cbc6830e6a1a343908071007200dc01d803d00ea0ac476c82fd0df61e7c2a9460b892e2932033c87513c600f45258875146a019c03a8499252a1ca430082bd00e216843cb8a450c1623e4890890491f31cdc3948797148a27040338075252a3bfc1ea897d255e235651585d91459182e73d887500ce0af401e8a4b146a1d1424c8601147201d494a87290b42235447c8a210c163c5a43ac4990e521a3430082bd0b4221d4907535b9d3e3974938c1951db9453601b803b2299483e01e8a4b006e00ec3cb89f3137a27dc50086990e8a0f2c533914d87160ea415889a09db300e401d8ea91e4e0c5c7b94875857a0e943a384990e52180401e8a4b0b421e5c43a8ed907820f2c4e889d30d32453276cc03b1e7200e475b83171ef20e947d287470c0201c400780671f620f641ba832b01ba3bb476c8e9b035a263c907899090eb019c03a92950e521a0c345868d0e6e1804038801500ee276c55c887524e244841a683891dfe0f244cd92af039a2a042268a9109fa175c53452719cf63c6a43ac9db00e200ec03a82fd137207fc1748f2089330af401e8a4b0b421264938887513c645ae96987af13e626f44ef86990e8a1b041c9916a90eb278c93887af007a292c038803700ce005401d807500ee1dac18389f3137a1a643a283cb0d824d6c4fb86570d8a18ec47386390df2085417282fd04ca491415884e5071611244f487c1126624b4486892f10ea227c16383f7018e0d3c4bb83d924f14d6e93889bd079600f452589f30e8a1a6453392f58756254a938c76b25b22802934c9df0726003c038806701ba26f43d7801300ea08b43e09065125a24bc44f912705720fea8f4d1e907f1483e34c8a668f871ebc3e151f984be47e28e7d09b032a405a8e5c6570ece4d8a482c699120a07fc1d7803b077e45fa8d8c28b0d29126624c903d80e628a603881ea89331dac15e87470f5e00f4525807100ea168424c8a3513a20e9496c8ab9079640f450a8a2905fa26c447390b58d42299c555503d8d8200f4525825f06020d9c44a8899121a229c43a8945254a2aac32b936311ce295610a82e5058528a601b803b04ca0ac44b49153007200dc1ba8913a136405c0ca910289331dac15e8071007601d42d0869909320bf447388d50772244c48283af03fe4472489c6990bee00ec48983af138f07fc8bf49138026003c13987af1372268c4d2899f13661b1c1c9825f06020f0c35e869506ce11f493848d58d321e5c46a890503fe2882482c747134a267c4d983a50796299a473c6570d8a1bea46ac07100ea0bf401d8a4513b6) (ReplayFast.packedGroup 6 0x286e50d80aea86f1a7c3e254358232053295fc3c9257d50ce1e4825b280950c60f2818d220550be3b883db0fc147b612f91eca85b1ad43e8542b8d9e1dcc2238638a85307fc3a48610a84f0e6448c49218ee21b5449054258e961e92a11c3090459508613082aea83f098416f541d84c21a52a0dc5270e7550660ff831aa82f1d5439d541586f21ceaa09d15306ea440aa08d2ab0d29503e9c98386a7b31b3c9ec540b8e8e1a84a05540d811e00aa9e3c747278d502e1d787c6a8130ec4a03c7470f85501606386c30589500e4048820a80303f426753ff80f601fc0f153fd82ca154a9fdc1f900554fe603e8428a7ef15442a7875508514fd6293855090f321e417853f382e60da29f8c37503190a8e1518694a7df1ac431253ed86020db29f5c38f04ba0daa9f4c6d70d294f9e4778892a7cb09941c05321a64214229f1c6990e8a1efa9f0c09901c94f7e13793dd84e214a29edc09324614f6622384f2a7af1db436687dea7ab1a841d487c0a7a707948a953d1a4ee1f029e7c1f504154f362028448a7974bcc1b453c98a4e15329e3c3b10f8d197e235846d0f41187632f861c884b1abc2129214a78b09ac17153a38d5a4e8a9e1c09701b94f063a5931d08f21e929dfc74f0b2e1e929dec7fd12394eee013844aa77305bc2cd53b78e8219043bf53b5804e4ece0b38132a76309ac1c053af812e03929d6d25b02654eae403887b05dd4ea63fa881ea74f04e49d2c8350ff54e8e3a89214a59b1abc96653a1812e037a9cfc7650fbd4e762da869f0f7d4e663578755084e48529bac25f073e1f1c9b9d2f306d54d2636992d6a6871acc2df87cea66f04140f1531d8e961e8a985c80710f60bc2984c0f701094b6e34c87c6a53b160c3be52998eca4a4636987dea4d303e407144f58d0e13d2932c40508994946320877c91231d24448523b805e4dca903c7af240d48d60239398a41717fc9054ceb802e33aa916c4832459155e5318556a3f3012c94851f5807649428f5c037246927fe3d791f492771ec48f5461d8bfe1872497c5b9261524a611f9264924f0ea499b48f98e5623e2490c7b92531247e3dd937492331ed48fc491780824c7248ac5f92691243e0259342921b094c4ff490b8ed249a2484c7af261123b63dc929c91d3024491d436b8f6a0daa307c5f70c1d04a601881288c5717e431542038066080a102c033040908060198200882f00d420b4415806a105220cc035083102be01780ae816300bc05840ab805e02aa056c02f015902ce01780b28273010409c4137808204da09ec041027904ee020813a826b010409a412d806204b2064c03f0191033601f80cc819700fc06540d1807e0342067c03f019d086e021821a843b010c10e421980860862110c043044104be018812e883700d420d421f8086087a095c031025510ce0228432886b011421a4431808a10c221cc045087110de02284368c5b17e431648c7925e23b2407c93b101d2186485886090ab242c42a48179216205a411c90b104522d648588c6914f242c45a47f792321fda42fc91910bd20e648c8838905b24644164883914e220a437c8a710dd2136453884c917b23a445e484b91d2212a47fc90d25b523be490891e90ff248443f48af924223ba44dc89b115d23f644d88fe91a7226c46948c99136232245cc89b1171238e47188fc90f7238c43d486391c6218a42bc8e310ad1fd649487f491c324a447048ab925222aa421c92910851fce49387f290b7249c42d471b922e1c6a483c9150e35203e487871a8cef242433b480d920e19da032c80f00c9201e4068064900b201c03247fb900a0192006c7fb00191fe63fc800c8fef1fdc00647f58fea00321b3c7b506cd0dbe3da836e86d31ed41b4436d8f6a0db23dfc7af0f7d1f1e3d787c68f8b1ebc3e245a58f661692308c5f70c214e2e026938aa71b01349c64de78d56379a15ec7b905794bbe02392eea6c718049b1520f8a22483a794c6a91e5116863db85a0a61f098498747e58f721f9296cc7b925b14b5e3dc92d6a4b3012492c40b981fe02e28f2c7b723c94a5e2ff9296a4c30134930528b84ca4a2a93dc6d724f5493e122924ea47f00e491f5237807248da116c04b04591136026844c889f0134227444b809a112a224c04d0891476e02691da8fc71ee43f147e18f721f823efc7b90fbd1f9e3dc87e6a3b31ee48ec420d807608321c4c7bb07111f4e3db87d2817f00dc05f40bb806e02ea0fdc60503f5103e301840e826700e409940e1808e0382072c04701c918f6300863c829b01240a640e3808e038a06ec04701b9037e02380de817b00dc05e40c1806e030230fc5ff0c3d188e2ff86228c77180431d46398c0218e2105c03b0415084e01d8212841f00ec107421180760842214c03d08510e063dd838087071eec1c143858f760e121c3c7bb070d480e3d792028c4317fc31046258bfe18923eac7b70fa91f463db87d08f9f1edc3e75387808e4e1a00dc03b0035292e3528a4a951f1aac547529580964a52925c03d24954e6e13d8277203d1fce3f9800ca733037404c809b0d294e5e226860308161cea9cac73b02464e3a9c9c68d04e209bc39d93918a5a14bc015538f8d1a1a2c0509288a70f03ec2739386a71b13949c5c40908954e2639087290f414e1e04d80dea70709ac1eb82dea703011c02582dca397)))) (q (q (ReplayFast.packedGroup 6 0x105444d881aa9bb01fc2cd54db8ee20f9c3f154d980f2166aa6bc13500120862a6ac07d03d5534e33c868709a153462f791a0a99f1adca0e54cd89761542a65c16d0b35532604081eaa98f487ca62c89d07f1530e07e92a6a4eb1ddc0a59275255d53063ba86d1045618ea261c67f0d260aaa1a5c4b309861a521a1c34b0e5a0d0aa5fc1590216157c09c54bd8a66150c39d54bb823e02441bc8190a973047c39d54b7821604aaa5ac12b28aa245aa59c1f5041d52c630b820e9033018402e80630402215c41888190252000c05554ad80c201740028009295952be19983270e7552b60559445a88a04aaa55c52729531ddc2bb54a7821a065409554a580ba018c15c8089043602bc409885ca94733642ee8ccea943024405d549f813a062aa4ec089019602b4409881ea93702f435886950522187aa4ccd9f1af216d46d4549780f21472a4ac30b0055524e04480cc9c17382c4105491979e2f242e88bd6908b043c0c1813710722112a47c08f01ea037a3edd1e7243e1f6aa46c89f113a47f48f387daa9171cdc3948348a9131ed4a4188ff112a25043ed54838e1e1c5ca3fd27f28ef47fc1b35219a72224542b9814724315196126820ea5cb093c1064ead8ed60d12713c5af0b662d7a69fc103245d344e01e92e4967f00c401a8eac884b33e464183951a850ff636485110d520ff437e879b167e1b24288848909f21aa4689869507fa1bf412b879b1a7e389c265809905aa1092713c09905aa03d406e86a9098a0f9c3f891e5052648c26c4c5cd0bb2385269fc2d501321344212c5bf28fe1fc21fec6c90a22122427c8d130d521bcc1fe8695084a133c3648511091213e407c84f30d520cb4a3c947724c90ff61fe8b3f8f6e520a1fec6c90a22122427c86a91a2636240e580d904a64d0494082d101f21bcc279804d07fa519c3f787ed28f2270c2339465099e1a5405c8e271dfa34fc59f839316a134fe1cf83ab1a7d389e71d8e4d0b8e389aa3cc32d06524d8aa32c07d08ce0bf414684cea69b059c1b14e0d811a032a705c8390269142e119821e8a0b141402e850a9b0f1dd431e4d138912144436486010bfe344c3cd82570cce11b42794d138e52180430283fd0a221aa424494670d921bf4129934d241e011c9a080d90396074c279891524ca0f9c267829b1e1e519470587ef1df651e47068d87074a344a705ce251c96176470554658a22180436486a90dfa4d3424484f30e52519412980810ef20d8aa0bc6c104be24129a6c489269a505c27c548583de0872a40c5bf09a1505e3948601091203e4168947701ba499404784cea69b122427943fd8a22122436483fd09e546be03c83629b1303e4168934d24690ff628886a909121b241fe8d89282e1e6c37e94810d2a52148d781cb03a652247885485a69a13e2a40c6270ab2122493284cf01fe13e404782d101ba072c0e98f0f28f3157475d54178d521444244862707fa156493284cf0d92505c6c49481290a51e437e54898aba3af2a42c25708da199c2ff9484a90f157476854858d2a520e3dc87f0a8f351e43f854818d52189c2ac92650b7e132aa36ce410c8238daa0bc4890a221b2407a84f89b13144424486c909f21aa428884890c4e0ff42ac9265099e1a3434886c9084a1bf43cd825708da199c226840b065a0c8ca0b442584a651b21fec62709121aa428886c907fa362437e825708da199c2ff84f9084a1ee434a809905aa51fe1b183e700f20372212c5110d921aa46c486fd0912189c1fe846d04ae199c2ff832d06461fc43db87512836109248ad3910aed23de3af92a511ee2452a3ec7390aed4aa6091802a9b13144424486c925523622a3dc5bf0fe1362631386a90a221b24a3c8d88858b097c162547989121f7427c82d128ee4994267808f07ce0372932c46724c951de129804d0912519c21d808502c24b22a3ac75f254a4edc477893e9b130ff46c4547383de0802a38c297041936263f882530a221aa436487530b7e362275aceb506323cdaa37c38f07362c7263acc75071a0e541cb8af298eb51bc57883a318e951be1d683a1166551b614693409b13122426887d5053651b2212c7b7009a4e5c93287c909950ff602685110d521224a3386c907820d3c3f787ed0f361e4c37e82e5084a4dd44e1843b1b12384c952894510020ff29bac4890a221b24954442586c2144436486a90dfa094c026848928ce109421d8085255303e427c44258c4e144436486a90dfa094c026848928ce0f04212946f05e60bec4e18467248e133c2d380b505360a3427c80dd24de37d434c874525522e0c6668d551bfa05ec9ba4df59c1237d46ff546f891251b69a084f8884b48542129264a6830b4407c82fc924f4d044938393074a319aa35c3a9163951a61d883a515e5519e01e8037099d51963018735089a13e40e98576a8c70e8c1fc546187661a843e2545b84ca516ca1d545f8f760c1c908545d84ca0e12a2dc725070d51061839440a4ef49dc3e15309a6120b7aa2cc0fd0181515e36782290c7951564158836a8a71b3c34a54518122062aa27c0f50181513643f831ca8971cfc3e15449860e0f6c1c154478156511640b882ea8870c041c68368a8830f5c1358388895b120c256543fa5c650fa424d2c7109150fe4688588a87b1d2c3d0543b8d6a0ed43e8543984560d32287c0f10a1e) (q (ReplayFast.packedGroup 6 0x1f5c7f68fa0949b18044e1800f00222a6c4f889cf0d72246444a9267058a030c0c881d68c17094c19583c10e521a0c34587350e6e17fc30087210c7e1e7c37a857705e60bec9cb84f306c2270c52f8a9913e2519c4e786bf0c15125e1e089fb0e421ad43e7838b0e521a2c34685ff0c02181498e863f2102083c981803715362a5c4f88a8f055a1ae44e786f5092e519c52650818e421ca49df87a494273bdc77783171d3d27ee39086b50f9e0ed43948a11142627ec5fa908125fe4f043d29303277f01ec9538f1aa6071c8439487a50d061804981920b0dfe1304080851d010a02ec2ca80d919d54c0e39486010c0a1c8448782fb010a4a6ca4552ff9426284439486830e424c0c3d086f925fe1bea981c7290e6a1e7c19585770ae2355a840c3b50d6a27ec5fa8a13142234ec39b8fb1079632d473d90810d061a3498782f301a60b6c37f86fb08ee4902840c7290e6e0d1c0a2928901ae4c3a83ece9d264541ee17986fa93f706ac97847e1911a0ed4394868313f62cec6b587e90fc20f9c5fa81e5031a3b7483bc1751aad27ee44687290d0627ec83b8b9893f722344fd817b02e641ec3f48e1ca0f71ca43418e1d0fc20f9c61e49fb911a1ca434189fb20ef1fa43ef49fb911a1c8435a89fb0fde1f3a838c7350e421542834c11301224a22833c1eb02ca154274ec07b020603f49054d5380f607aa4fdc7cd1dda1f346cf89fb111a2ac40e281c31f621a0c39b83c319b239ec92e941e95631f3478d49fb876a07940c68edc93eb05ec70c488d876a359c6cd8b951a46180471c8729111a275c72092a5127a38648fe817b2885275e3f592d8911b0f041e183c719aa390436a91d890171d443ea478f8da6476231bd35d07f515c62ec85c71aa515be6a885cd1aad014e020805320a90156405858680a70114021907b20d215bc31986350c6e27d402987a10f1e1e8a029ce9b1d3a010c834804520f615bc31b89f50c66275c029907d06720894a5e92150c461ac48fa405393ae181c0219069065e41c4022907b0ade18cc840862700a20154029877b0c9e23f4446833b06ba41dc981857093af010c834832f20e23a6c74e804520f615bc31b89f5023a18cc840925f20ce275c83e877b13f655f418b8133209d275e021906924be419c74d8e9d008a41ec2b7863713ea18cc84083390e7652f429a89d693eb011483d804320d215bc31990810c6e3a7474d87250eaa0cbc92f907120ce560483e94bd0a8e275e83c89d7209d15be0219069008a41ec0248e9d1d360d0419c832f20e227d42b5856f26d641f43aa925f277e419cac0908093eb41c40219069008a41ec932907915621d3c3aa925f20ce4efc84095810c1241f44fa85472afd4efe12595829563011483d926520e2010c8348e9d272e020c235846d277e41f45589587a4be47d4ac2c6b124292ac6840907920ce188c558558388da199aac0c7550e9e2ac43bd907913f6152cabfc317209d2b36088813295631dec3048ab093af0c5c30489f48ae3010c834804520f618cc11590810ef62b341e589d68adf15bc2b8873aaafb05740b0904f062e41c29a1c753268555ee07f9230aaf30c341378380aaef059409951058c4a094490a509fa20a40740ca909eaaeb1adc158557382d248daab8c0ff020e133a3c5c78b0f261ceaa00c105280155be354956d8a3603f4268556b81ee4f0aab4c6ef0dc61a52ab3c049008e077aa8ed5632a3a2c62ab2c103254d558e36392b0aac31fac96b551daa3a2c4aaafc58f0f4154f624c88e72ab6091ca9e555d8e9650eaaadc6c50cae1be2aacc553098a1542423c823108d555e3b58346aaab1a9c381c7530fa11c0638186790e0150be3f5942eaaa71b1ca17555182be0532aa7d3bd0ef955369de8780aa97111c3b98572a4131dac90455498d66551e2df91e4aa8b1d3caa1c52728bd490e3009242a4131eec9045541a5f6251493f52058eaa4812a9fc7eb0fa1546634e835103fe5462a9ec10705f954ee93f867106cd22961a888a4aa731dc496c52d78d8e4b5aa9bc90110cd241e47f8906aa6b0d441808911123a1dfa479c60f095222f4479553384a2084aa92d3b30f49548658995212a4a2c5aa90d51d1632548458a87e90eca2c442e29291161d54c656a81e5031a05fc881552f86ca09d41db552d8fd61f3aa95d35d07ed54a61f387e6aa4f09741b355258e8e2c22a91c427149554863a18b08aa3f1dd439d551d8b8e2c429eec73929f24f741c3551b8e5a0e1aa8cc6112a2a1dfaa8bc5270b355456463891caa2705b499b5511a3ce49faa87c74707321f02a86c66500ce02123cac7950f1a1ceaa85c19d035a5272a84c3170401514e2268449249a514a3c7c79f0f1e0cbc31d411d823a046c39d5507811e03d491880bb291e0374a82c4890dae533aa81c8b9104d540636882daa9ff53c43fd54fd82c615ac0a654fb821604b226ac6790d0e133a266c4d50cfe1332264c4c909721a52a7cc30d04de0e1aa7bc857115953d6314821aa9e71ac430f54f1906a216c09a821903560ad406e54ef805e03c43fd54ed8c2a12f421454eb8c5e13c422554e98c6215a422654e78d021a4c26846db8dce1b6c34a54e5902622ac057841b04ea181c10954e38f3e11e433386250f3e1a9433344fb917220fa27ac4f509f5538636687e685db201c43d82eca9bf) (ReplayFast.packedGroup 6 0x1fac10c8f0b1a4e0bac47b8455100928a683e81e493f71ea457484970e6a1c8435a863f13f63bdc81e8e9d254e07acac181652b1527ee2ff86011142190468f83511b2d228669083511b311ea657484970ef20ed434185ff0c021ad41a78a292afa3bbcaca8f171f421ea46b28e311a4236643a086091e06228437c846f25fd2286180838b0c021f343f58f131c7a0f1c1fc88a1113e21fc8fe89fa8f531ad451484970ef2565478b8ae9076a17fc3208f1b1ac61ea46cb55958bfe1804ac6c2570cce02041b1557d8bfe18145264fa18bfe18045c9864117211ea63f5946d078e1ea26c7d21f10f933ae39a87210a992ba624b87790bfe1804abe8ae908ea33ac3788ba30ccd34065098edd163a338c0bd8cf299d755f457484752b1a125c3bc868d0e421ad413a8ceb0f9e3c5c680816f06c60924129824f045e3bcc77a8eef055a07bc6c7885d10a2080c30495971e05363e3008603043a086431482b91e0e3a0c68cc4eb0895340678984750ef217fc77b95950b363e841508eef2b3616dc2d68d0114260d442a28f030c12363a680c5ff1a0212fc78186091a31566e2ff86012b36567659586411651566e7778ef70bfe284c1a88545169e56663048f029f43397451895951dee11d439a868d0bfe180c39082750dee3bd415680ef24be3bcc0219599085215547d08132ab33397412184750d161804301849509a614442a2844b1d3e3c1c0ab84592475565623a87350e4201fc03981690aaa492c25f86f72415564e92f948a99d756345584ae9aafa125c574808308ee11bcacc4ae9ab1a1ad4abe84970ef21a0c39a87212b26565478b877b2b3633ac2a687cd15d2560a675c68d0d6a492c25f8ceb1ded566e78b877b0ef21cd43909599249616fc2a8934d1ded56663bc87350e4215342a987cd269a560aacbc4bf24955656ac68f0eab271ad497887350d1a17fc30087210de254ac333825525fe4d0c03f82ad0aa602ecac8c01f0265563e0b09588ab1b1ad4abe92f1092e1de439a85ff0c021c8451492a703d6020403f81650cce560cac5c7cd0aa1562639487350aed55f624b87790bfe180435a957d145240f474e92a703d6020403f81650cce41c43e695839fd655fe7f0877b1ef155f624b87790d6a55f4abf86830bfe180437c86ff05f211e4333557f8f9a55faac0c0d509f155fe7898d038bda3c2a680c5ff0c02340c3208d00aafb3c6c3e68f132afa3c3a7d0c7290e6e3e82a95c5ff0c0a094410753bf85f61bfa97fd34324954bc6038807b0202041c9055081a1023bca960c8e3100d42063148f069c4b040437f42ed85720bb270fc34f07ed33461e18cd092ab254c4aa808499a354ac48c4ba380f601fc0f58f1a973b12ec5a0c46f0851125e24b87cd25e21ad424b87cd21023c6a574c2f904ae1bea24bc497076a0e2c39086b50f9e1fbc3f592ff15d24efc78985ad1b220e2c57482f91e2616dc2d68b4100fe3bdc77a83f1173a48dc74f81a31cba0a8450992c0973b3bfc3008edd1a3638b47128d5d02e64a94621893d07c647f448c8cd096830be4341868d0bfe095c1278f170dfa0ab47778e1f1b72182425f8f02962b044c2aa4ae98bea17fc3008bab165a2d045a98b9d17461ec41e383010e921d7c952893f127a28bc8fe891928862c545c5817f0b3e2ba41f18faea77f1cd439093bf06c64d340b78550a77f4bfc96089a70bfe18141078f13142616dc2d68039277e55fa4d3c7290e6e269aabfcf131462482c78786f72afb17c478553bf807241a476e8db91aba05cc05a8c43251204447d85069807241a2960d2c11e254bfe0f29081945241f681e8e9d03d601fc0af8fb18e521cdc3008605068e0d241f1822c9d5b16b46ca488d897e15323f0c13302220d2224bc88d0fc21fbc24b4a9b838e0d1a518cf131cba06740d18edd2ae63a7a514d07d02d628a24fdd44303320c723d4c5ff0c02358c68f8b911c624a9449e91fd288605ec70a449793f6125c7d88a9b0536125c4fd86b50e521ea498e93c1146628c439486830e6e1c8433286ff0202021494d83468f5328cc14d8a310d061bec37f86630f512a6e35a86831d5a28dc54d4ead892e27ec39487370d6a42045318eaca10328c403d82fb24153ab684089fb092e28c434687370c02181435a92ff26064efc1168eaca77f1ca498e84970e6e092c756530382de0214675c25319d54bfe51887290e42270c3d24fb1878e3ec2518c07100e607ac5185081892e1ad417986830d1a17fc156925f05b528c651883c71dfd3e860a4834899d7093c156465f820214722c9c22d0691125e39486830d16182c24b93c10656164c32f8a3709e62a5a54dc6630df128de394872108ee28da32fc7290e42197a2c9c7290e6a164c2bb460b8e521a0c34587350092011c026857d09fa29cc2f18a60892f1c8435a87cf0fae0ed439486830d1a17fc3008605092e0fac30587a52102083c17986ff151e0ab426081010a3a02ec042808f0b2a33aa305c5ff0c0a0ca41af820f05e61a0c34682ad05ba00dc07a89c2892f17fc30284970c162936127820e8c17182c24b86b50d061a3415686ff006e1ea608089c28c17125c1e089fb0d6a0ed41c587290d061a2c39a87370c02181430187b705ca0a6c129890f0656182c3d483e324ba293408380f909f2112c2be8a9695331d24304831a952f))) (q (ReplayFast.packedGroup 6 0x5892b1ac46d089958ce23c859aac63082cac2820eac5f131405d562d81fa02eab15c0fd246158a625f851cac4f03c425080acac4b022c05655d58ede5752b11c257010958860b695bd81ee07a2ad4c1512b7a56a2b0fc0e909421374a4e5435838250d2b0ec08901d2032ab0dc65d0d4a1bea08ec11d02990cfe19b833f0e750af63f682bcac3311ac2245617811e03d405d5615839a578ab09c56308610cb619683230e755846128923cac1f26744cd8084ac1b095c1b1560b88ea166ab04c09123d5581e00880190109581600780170109580e3ce8fa1254d580623a81050a3952b6099874f24b5214e0318279295a080c4298855102a20bc0558003025557fe12b8666abfb1b3c31d55fb82420642afcc093012a1a52afbc619085157d615f80c8a3eb09148fa55f389b6032aaf8c1ad05720322af7c1ad1c19551e0189546abdb071ca8355eb967a2ca41cc8b9eabd3100c3148432abcf07449e140af8112128405753bf8d564efaaf2c7530fa5578e0b19434abc303d491855df8a4e15f2aeec03701fa021250dc45b01da12840448a1b0a11576e27384ed0d295766229840308621054aebc8ab1165575636987e6aba70e341e1891889e31cfc3e042d389de13c434a42cb85960b4c34a55d18abe04daae7c10d062e04a2143c029088608b213fc27f0cda0a1aae6c46d0c664e2a30bc61724bd572e0f788631116215c100821905d20d62ae4c04308b218a440395c790c60872466c159025623342c355c58f9a1fc2ae1c23103de0812ae0c257049e187aadfc5270b1e1d3c2a954b582a2042c0d88199296956f6a2a812aab771aa426955b981320b2c07047938f260d8a914c107245156de04680c8ab6b1d4410755b385560ac407f80baab63492448783469d4b025c9444ea3878e0f4c5ed43139d463c8c7b983191d490bae35a872105d61f443f78312ab5f1cd439084110aa556b625080f1016556ae0a895a9821604d2ad3c7290e6e072c0e3834cab3b56bc7de845b1fa93d36ad88f4d1e6d51ce18c9472aa8f4b8c417812aa54703d4680c08f01b927ee01d80370561140e04580aa862717fc3008d012a8e4a8c28186b50e420bac4fd87d52a8e1a34a3282b101fe4a9c78b85bf062551962ff860528c9551e2ff86b50e420bac3ea89fb0a82140c3468605055e0aaca95820f00f601fcaa394a103d63bdc77d8f171dba3a7c0cb83152b39340630185ff0d6a1c8417587d513f63404281868d0c0a020cad595a7041e0aaaad3c47508f2020c03e85ff0c0a568c78b831328e21504ad343139df63bdc34682b11dde52842a083131dba3a7c0cb959cab470204a6a4d2f81e603ac7494d0188e2492a4fdc5030d6a1c8417587d50bfe1804302860313f6568c92580831a02243c30185ff2496119c2398083010201f430086050a9207ac77b8f0f1e2e3bcc783820f1d461dec3148d2e9a03180c2ff86b50e420bac3ea89fb2496020c040807d0a061a34302820f05623404ad455ab8d6a1c8417585bf0fa956a60f58ef6a49716fc2144d018e6e1a3417583810d6a1c843ea850313f6568c14b80ff098a1524a50924b010207ac77d8eff07da3402ad1c68d0bfe181415782ab098a492c041820ea6171cdc394834493f7140c35a872105d61f4439a868d0e6e17fc30082752a8e154cad18ef71df63c3c781815b006a11744fd82af05563bd4acf83f3047e41a41c38edd2b523c5c12886670de211b47858f0701e6011498555a98ef656b46c8817b1a8127ee37982f913f5568e6b1816524ba0abaad0c1032b1b05940f54ea982be522a751d58d1d520c4c751558d862a0c5c79349fb8c0a17fc77b8f0f1e063c5c3bd820f1df63bdc2ff8eef062627ea6b1c16501fa07aa281c5ff0c02563435a868d05d61c843ea86830bfe180430295a90a0647e492494712b421bf407d808f0b0b130405d45038d6a1a3417587210fa2568c77985030dee55f415545038d6a1a3417587210faa568c78b8237008656a401b868304ea1bf47858253052e0bec2318eef2b6607bc78186090406213c42c885110aa216c47e889b105e087432986291e0e56ac0268f0300663bec34687370bfe0e1c76e95b5010a11ac78785031722365c1c88d628a0716144028503083556d60a781671d3e065c18c812eab3b17fc300959d165956ce2628e9d249556c611e82371e3d56be231845f1f694cbe0f7932eab5b17fc3008b53169e19045a855ab8b7e5282ad4c6b505d61a34abe82b0ab4f17fc3008efb1e2e397474f8f0b1e0606842508b652b4b2d8c3208b60ab4705ac0f5810301fa0abaad0c6830c0218141168329283d567e00b80690175566e39a87210aa5565e04780e0ab173c3c2f78f0aa64320ec09b51af91fe22541b6507d811e3a0a7d0c07b235d3a76040808306c538c60af8d9983920782694c0711d392e8e0e281c1068d2ba609b93350b0d2b3607492e2945348dc035906893f7182469448a182ba2b323f0c81d01911ea6302925f041e01fc566948a892f136499042eb8e6a17fc30087210d6a125c3bc87a913f628a478b82eb0cce11e42398f1b0f9a1532175c9fb0d6a1ea45148f170e521cdc03f824b0fc21ad424b8ae90f5227ec5148f172a563bbc1258ef303de010c12a8ef51dee08ec0198601114209d474f8a1302ae542467a884f10a20fc45d1885b0de2) (q (ReplayFast.packedGroup 6 0x1ceaa74c55f021e04e2a52c04102aa2022a29c2370c12511e0f78202a7f71d3430f538d8c66112a98cc4dd0376033a970c6c90dfa48a633f84f8a1db1b5c27b50eb821a0564874c1990255439e12190e582b6202286ec6ab0df9434e0ad877b0b15433e07f96709d9303e49e148538d121a4c27e4819862e04ba30ac101098252820fcc4a52939047e08f90e508be43bc22d81f8823f047c873845921de11540fcc61521d1007601e8101097e021400e842883eb0414953411f823e07d4030805d08a207e4861881921de11948758ec92002022c4298495097643b40ce80ad102a20b4a5385452109214e0fc90c308a207d408f881921de11948758ec92002022c030805d2d2a15144299085104220b4a534ec9897e53a2763c1012ccd214e26b84eb2d36414a282c255245107e608f8405009a00f42288ec91d8e14148008853210a044c2a290eb08ca43bc9fd94ed21ba14ec0fc802b0c63027c04e869483f3101422884290c0e1d5408f90eb08ca43bca7693fb03ea433c7648ec7004218c439d81f90d2a1394249463183da11449fd8ec91d8e18c498c938d25c2434a86ec451080a047c7638ec90a8a43ac23290ef29da4fec089804d007a12bc34a809d005607e42a5853b0e7618c4288844a90a72064877846521d6214c29e90ec90a71414800881921de11948759447023e07d4867804d007a018402e806308a2068c863816d28a62174a74849529d62054416812b025e002418b90dd121a490486b90d304f2214c32194a50436414c15a809703860372a75d663015a414c04384eb0386037aa74c4050852526e3aa9668a8a7018402e8451102620ac095812f00060c5c05590dd04f2243486b5447ad26047a98cc05d00c61144318844b0dea135c27590d720a609e415c82032632524a9fdc62f09d2112a40cc11f0c2b1bc48784505823e024425ec1012c91047e0fa8405009a00f42288ec91d8e43a4230846321d643bca7484bd085252f430a8505023e20648008091005607e4ad980be903343a423090eb080a114423190ef097a14f48768545210a10a430381f5219e013401e806100ba068c42990d704aa281c8634505a1d21184875853d21da1514842806100ba430c0cc810d025620bc40b85052002128cb124505a1d21184875846321de12f4764840508a253a476394bd08521514842853d21da430c0cc830900c204340958829103a1854026803d00ba0c2c01595f9011e18bc829844b09ae06d470644bd880a1144874846121d6118c87794e9007a3b2476384bd096e131ca5e830b009a141440c809327f5206634a862f241e112a25ed0e908c243ac29e84bc8a0b0134a75869503f2026401544bd83ea539caba90ed20021254874846321de118487590cf080a01342288ec91d8e151484281a30d521344a2984892b9a164486981ef097a095c12a90dd21ae0c5c13c8818897b43b42f69001210a068c68984bd20a60224b3084dd1036232428244bda1da400484281a301f2435c13c8afc83eb1014026803d08a23b24763949b097a43a4230846321d643bcafb861904a253a4a5e853d03ea58fca6994e7041a4a3c35b8694897b511c28884bca88f101422895f7288e5a4225ed69508a24f349308773080a12f47648ec7095e109cb4b925f26c55a5e128862f0d2a186e0f9820e897b12f430d8428a88f1014a4d9001009a00f4030805d08a23b2476384290a8a14f430d908521da5a5426b84e909d6139482986950112511c0f996972d3220a404e881d21865a6e0da80caa88f068c030805d04ea098ca239696ad330134030805d1d923b1c26b84e909d6139434a905303e60224b4b8829103a033406582b5037e06d413990e306fa430aa4dc40508a23b24763969921d2040425f84292bee1d5430d851d09d21394afc949aad331014026803d08a23b24763846108c643ac87795f70c320944a74963f297a07d410680b500555a5e0d194a70256430c084809d00555a56228851d2d2704148635691a1d61194877568f820e1472b46c0fb0a395a2e36484892d131aa434a56878602574c6c7831c89531a7c24185af09513dee0af8f7aad0b1fb496c53bd874a0d4443a93bd276d5a0e3548489241e0b2e16580f924695a0623f84a8acff180c30087350e5215ccb3ec469089517962f28c3b185a175c62345e58bca37742ef8dfc8bcb17942ed8de2acf705940f054d9abde043c70542e180fa536216cc2e10d120b62386c70f0e1a19dab3cccd903ce38f2405c6ad101559de07b93a0aceb0e5c1b4567381fa59c60489230acdf02d4b36c267014159ae36286fcab53042cad4561388b6100c26c9612a96f0544a5b56698d4a187ab33c4bf017957f62ce8b7aa9731124afe844c82430484a5c56658946068cb31c0892cc148163579204843f0afc10f4d5380fe354ab30c0e90159597e1488694acbb002c101565b869602eab2cc03508b64b8ab2bc40308a61052b2ac019002205a4b29c475010959462358084ac9f0234af9564d8946542ab25c1b32be5592625f80baac8f06ac0f245858202161210fc629043d591626e80caa673065404580f12672589aa6fc4a129be589a159c51b08510aa615486810565590e2ac8138ac8304e427d8434ac7f0094b1ec619041d58ee0b695dcaa3f0094116830b2a3d58e60e19506ac6f05bcb065625832a) (ReplayFast.packedGroup 6 0x4d8abccc30707ae5e245319288a8c70d44a315797aa2224aabcac3ab0f855e4ebbf83ab167524ee1d0893a8e37224cbc9466f8cde1c6c51792fb2f2724fca9d466f8ce619babc8c7cd21f932d61e58cb4af175e2cbc885e90bc2377abc8ce1d0bbe37a2bc7c1dd03b2025c0705649ac922462bc6c75924ef1b041e583ab24ee49fabc5cc51187a177461157898d964b42b4ac6cb2d2914b62bb85750a5a112abc3d59703ad5e161e383c319b15e0e12382fcaf035a0c794577f871a0e44593577da5760fe2bbdc3ab074a2c9abbcd075037643c2b9fd73f0711236e28888daaeef195437e56fd8d521444b7e57758a225dce24484ceaee30f9c8ec576f82e643f2bb6c6312e1d5dae0d09002a7cb0c1c1ed83b527c95b46b6883feaed30ba4668576782da07a29d8c3df2761507635a82eb2839488e9119680aecb0f0c1c683512ec7531cae953338fea054499957618ede0fa2bafc7510d5a1892baec03d0076189236ac63f28550fa636a83e90fcd5d6e034802aaeb30f0c5eb575783e20ab2b86c6a127aa0ba412d970d12655d560a4852f02455d4e3ba8344aa030f8ca8057518caa53026e5c6411b955d3e4418936ae9b1cc439a968aae971ca418383d9250e061c531818525115d2605181a8ae8f096c17496f4ae8b57e405f5743815240dc1ba903eae834a1c295973f84ca0efab9eccd3045638a2b9dc6cf0c715ce60bf8173171d105e3048416ae6f0654809438584d60f741c257358ece18e2b99c6c311fd5cc6025804d0c795cbe34982ac90c30864430883aa80b0f24a02572da4ca13cab95c1f104595ca61f8914e898f0c1c26356bd87b65af2b93c3c123b15c96132966089c7030c27157098bf25c22b55c3092d555c8e0bd971eae430f8ca1c571f8786097c1b551dd87224772b8ec0a9206d5c6e2fc86bb11fd5c6635d8900883f00a420f96b8ae2f1dfc3ad8e0eae2b169433a836a914b0e34452571381220642b88c1c503c145261f99148ae1f04840c8570d90d60a0ab85c17b188d5c263b18a2e8ff3215c3fc5707831a43f21b7c7b511b2237c51792fb0ce60dbab82c39117195c0e33f869305615c0601d803705515bfe36a83e523b15bf624484d0adf75bcc97556f98ee64d8ab7bc3c907f55bd605486a305055bce03f807905f95bc607f80bcaddf094c17e56eda0ba06ec86344938342068c8a34407880e124ab75c24906c55ba683181bb21955b9e87d81b121895b9684181bb20955b8e1d18be6adc3065c87d56df8da64ac2263c3db07121a2495844b7896e131c34a56dd89061692b6dd5f901755b661329690adaf56cc04882b0adab0ed496556d381fe0302b68c80112495b3eb67912ea3ef0f5c8fb528d80464a32b67d08d033243e2b66cc6106a22fa2b65c63f03fa187ab64c04d088a00aab63c6d525614d7e03e935eaa0308aca8054398eea50e2b62c2af2c2e507ab61c049008e0772b60c14500554bbe16d92ef05c55afe186968707114a5e94b822cad7b480434491d8ad7719ac2d256b98c4a441410556b785e649ea967c6d7259d48b613583dd0711236e24486a9241e57842684677890619dc47f92fb11b648b2b5ac091017d5ace35586fe94ab1b1437e8a5526c55ac6115877529820d1431f834f0efd5abe06a84f4ad5b04440a656ab84d2089c0fd56a98d321d1430856a7845207eab52c6ab2d47099415556a1ad0e53e2b4fc25f0d7a46be3da91aead3b0e44916569b871a07fca938d8f11495a661d082e904b64df2b4bc6cb04c20bcc35582db24be0aaaae6c92b0ce25732b4ac2610d561a52b49c46d08915a461838386ad0f0084012818aad0b1ec4360825f07a223fc44a88db06de1c642d2501d81520eb480e486f90de24da9e8d3d124fd5936a8792f3284d4fce180839727e5549e18083952a4d55061c89540aa1b198ca86540f8f76503a481c7b11205572e11d95caab9308dcae455198e9254629c9c7bb27254e5e026939699a30e3466850e788ca439a0fcc0e903f153660d694d8843f08dc10f564b81da592aa8fd2952a3d57c6076964c8ae30234af8456f8ae215baa85c0e92a15538e12b94e2a90711bc28e466f8cde520aa40c6b32901482e33d920aa9d30554a7450d388ca434a40cc15710310076237801c9ef701247bd55cf82ae573ab27c0ed2c9d57ce07695f2abd3117caf455d182aa5742057c0ed015d51ce11894728f27059c3c9549d81d25272a7ac23729e9542611d9508a8df0e54a374e278b56389aa34c3af28d14ede3ad93b6a71b11b49c6563d84a258f2a58c251296159be0b6960aabef1234b37549388e657da694c67b1a514bc633d92f0a8b70ed4a2d54578eea515aa38c0e92925245e1269470921f054448b48ed848e243a43bc6c711d91f8607582ef0fc221da585d51d1615578604795e0ab7303e4adc4053807e014aacbc0f52b2d1e3e1f3878ea9c31db4a7053cd88ce4f322d0c67d0b4149862339260a49f00ec92756678dae036c17149038bf2240c952566187b64802452c743114950861799420ac934bec49b87c2ac7f1d94b4255cda43e0d9aabac3db057950be363942eaabb1fbcaae5541878e05ecaa0836aa9ef19a4336947ea623094c98854ed88c203cc3fd54eb82020302311c7550c45514e22f8609017648c424a8275083653dca29454b871a5a1a29dc53b0a96))))) (q (q (q (ReplayFast.packedGroup 6 0x4b5cc3e58a1812200aac39c5b317295fce8fb8cd48e1b61cc3b08e030ebe38e49618de50d7e1b44a6086010fae09743898d9b0fe219541e387b70d4e5fcc719869525f61a7423e870cb0e71a4c3af8e390ec2380cc398de50bba3862bf9c25d06ce0e3c6cd55cd8e321c443848393078e53dea7b97f32b9a1f02c4fc1d9012e0772c0ed81d168a0eac6ba45138a2656027a1cfed1e8562760b896dcb04b1224c12589b87c25ed2c4cc043265d61161d59844a5774f5495d92e6a53b1d7494e589788da112aa10c6ab2841625603d80dcad1f1be4b4786fab1271a4c265578381f20b3cbc15677838659dac48c5d31bc5623e36784472ff2073427e588d87260f1c9e8586d8d8a4d8cc24821530d95f6e36097daaf3f0a140778280ad5308ecb54473d8e7a1c94bcf588b81524122c44c76116fd621e1cf8b94b10b0634a508265055d620e07f94a0a8af111cbfc93d928ae052495558818d2613bc171587f84be5ccac3ec5c90bb6380ac3dc2e904fd61e642a8888b0ef0f1c6cd52f387265c7c97984f0b0eb052cbfc5873a8561bc49ec58718baa30fac37c4410af961b61729272b0d71aa4bc44637a7d60e3c1748636b0d30d3c1a4461d8e9a1b1c3b2861ca5834b0432852fd89e6356e235844c97f32fe46ad4d65882215326a6d3ab047e09043bf4bf99aca35342e48bf88c3b1a9432e961b26fe187437c92fd0f45064e08c80970325588e23b9622b0cf0d443a1877eb0cb160c8f758638fd6536a6b8c76b0f4d0c8609283209a9b35346b898618d8e5dc26a6cd4d0bba356a30fc7550c3d61662d593e29a9b35343c78d7130b235922bdc14b0eee1b5c06d83e3109e0774beb9861044e088cc3189150af615dc04e843b0e720b7c4868346b0c705b4042846b08ea13d2c30c3e324ea4abcb33844104da5252bebc0db0dae041408197d6b0bf479cbd9585da9a614f426a418f8a4e063ac2dc021004a0642c2cc5c71ab5615e37e87010d4e1fc2997c231265d535e41c885f29ad615604480c8b0a70a6c8675851852a47d2c27c74b0f9d6136238803d008e03e4988582f876a60ba256c4830d4602a4255845b0959612e0b29236ad9f02fc06096b52da6516400f807902665b3ac24c6a9308f1fc437d5845aefa21d2c21d0090346423ac20c4890a22132aad9c01f00f204ca945c26505d60ed435387bb251656cc158983f8dc257e2c1ec6a9245a1cdc9839788a5bf144436492dea7d309ac9f4583bad523d449f15839912e212c2db817b035112b62d884ac85331b2c13082f305320abac1bc10b2a8d60d61cc839319f55f1634e97c4af131eecbc45747874e5d1a20bc45f082d107e357841ead7f09bcb5f531981da4c62b25c08d2c9515c60758570a9031a2ca4057778d4a5ddac19c76f0fc55dd63549774a83b1edca0e574b8d1a5d2ab53c3092d4d50a634e9428b06348f4042804709e953fe02194fe91e31a74a1481ff11e160be35a91e4b05b19549cc55158d3a1904a149515276d60ae117821ab0531c744eb582788ea147246cc411274519ce46c88df145e4bec339836cb04b1444279575d8d5a5d72310c6550c41608e06d9220a44711fc91158218a025a02c0fc25f06cd4f2e1c993cb0f8560761c8839317595fe63b997f8b03735f42e38d7eb0333d443df581785e64372c0ac38d0635604e1c8838d165d60462028428ab0b1d54ac2580f8e5a15da83dc6ab0d9641eabbbc6c52eed5046364941095d30554574567582f659d2c06c1f12c7960262fb869b3011602e4548414b0131ed4360825f11fd5f96bf28892afe323bc38d47f98f6e5fc2101c7f904055bc6a2796f1092213e2b62c2612d89601e3a098058d361842c01c6d7283d600613086cb05e60b6abffc5770ee64982bfec261076d5fee0bd96dd8b625b72bfcc4470af918e633f86870df50a66b0b82dc85130a2414c8694887f10fc31c57f784ca0bf2bfac39f16995fcea7b93d0afcf097cbf357f18dae5072bf7c17b18795fb63649780afd71eec1c387372d155fa635586faafcf0d9c97987c6afa31b14be857e590fe0c6abf1c25324a95136a268930afa31a94be857e188ee1472befc6310321137e26f937cae771dd4b9d562d812258b2beec301063d5f6e1ea927ea08f5eec82357d986021d64a3fc3d10d82097ca3f57d7a59e1a4c16f57d5a43e23aabe9c26d05c55f4632a86faae67121cb9957cf81b60772be6c689055d5f2e3529214af931aac156553ba3ce487ca9d57c78d560abab8cc5f92e315f163209428925b0e7412e86a112595f0e2ec8c30a6e74dcc3e157c184be0db2b24c3992c915efe1e7964cad3f17e4b4f51ed879e47b2a4ac30929295ef6bd58b3b07262e5abddd4eb2da61bfabdcc76f0e7554b6353952caf6f1f34880493b86a21d6449d57b58d8e1f9a81acf952e8a40d28ecc6c723b15ab60ae96acaf670f2cbd057b18d72240abd3c0bf2d6a09c49434c9faf4e327aa19c2e92865487635387d4993f327c1d58afc909f0f8c90e430581b60b62181c30506061fcc4278200af5f179c6f957ad86a25da2b4bc3e32d2d5eae1d583911ad15ea607e9322aeff098435582f32d8933a6bbf8ce8aef75dec69283a3172d5e9e1d483a7172d5e9636485110df919be3d8866eaf47036c90757a18d8249fabcfc3e32d6151b6a368e3caf3b1444967579b8eea) (q (ReplayFast.packedGroup 6 0x5bd617583ba9d4b046475256c18ad613ca984c6830d1a4c2494a56bb8d061a3411182dca8bf17fca2f443f8cb210fab49c4770ce934ce6998d2d0c8234c2b3acbab174219045d356518d021a2437d56118d964e0aaebd103033a405aa3bd4772135517e293875528bd550e08196eea62b11d498a52d587b24b543bb814b26f605bc96455118e7e49daa80d11f225e09e480954778346405aa13c6a109e14dee9bd83d925aa0924a138362a89b20ec09d5427a7525d2caa2541dae7e0e0a9f6c0290452112a914c67924514fae92e8f1aa7cb0ebc1d98954a7530f649bd92d5049201cc1b18039007a56fa48dd85f123541fe8b481c320fd4ba6a2687c6a5cf0e4c3e25211a92a4842959c6630cca0212949c7ef26854946035806f2c7e166c3b785271c654466364804d008e122497450bba08644640ca90baa43b1d6c92851dfa59e4aca8e6c46b08ea13ca85bd2cf172a608a204c6d104561024a0e503f8cae5cd27adc03b2c2139060968009040938fe1e592e69c731d2c9044e33809201342be4e19a752032a253c77706121cea24ec4a7093a23fa701c0bb01821aacafc4de589461374a4e4dc3809a59426cdcd9b188617547164d9b8b8e17246304d678d6a1f52691d1b5207e068485b4803860259d2338cfa126450b1eae988032d310b06163867105813356360871292071ae412e86a3120532761ba8346989b575c21a4b9588d21132490c7eb12412a863b889d687bf0f7c70c49f58452361a271c75324390f7e2718e4107be38e44fa8e030bc217746268de50a4e61d21efcd231b36138c72083df1ace0f1c5ca817b1132510a54fc49101b213f24fac4e30bb23902482c17b27d9138e27189051899274e3a9952c89c7138cc318e3e920b138c71f87eb30f918ee2fb8699252621d2271c63b189a6184271463b87be359c6cd83930c7623740bf987324564bec49b87c30f8a1c24b5d48bf93a60db233ac6010bfe199a271cd2307be359c271866d0cd239046cd8393078e573434c8e330d3e370c3de83010e8e19bc1b387570ebe225471c92672ea21954c368cd489c70f7c6b398871c820f7c6b3987709c518f679d942889c7390427186bf1bca1ae471c86c119aa4b0c31e44e39c821ef41ef8d670e26096433a825f04ba335464e86ab05e624144958e4123ce49fc3b08e03254a38e4365863b117e1fc437f84ff03ce08ac961842b05ba138c6f2490587be359ca878d22901b0f1c389c9050e261c2ca3b4713a4fe1c14482470d878a4fca31dcd231b360f7c6b38b950e1a38fc31d8943112e574c66a826105e61c4c3f58e41078e4fcc9528c4d2a0238e2389c8971b362e5470c83df1ace574c66a83012cea0f1c4908e408e1b2e546918935281216cc70c463b993a18ec64e889707be359c1c789430e1a33541e1981f2e3e1c4cbd98e4129b631340b98b948e1b225c1ef8d67124239041e393eb13ea2e5231dc89707be359c1c78943126a09743da863b19aa1c3472087eb1c7e4f5435088750e0e1c2c71983672ea22a7c71c8de51c321aec243880c8e1b0f7c6b383c70e1a4a9493f8e390d7e079c6f284470c7b380c2ec8e188c770f7c6b3838f1286225c49a83c3303e1c2c38993d52f6638fc3f58e40881318f431d84092d252a7e1ef8d67078a1e3c62646c38602509c1cc87472fc9107e128820c87bf107c1ef9440883f477c1ec91cd193a366c66a82e927ca107c7d096ef264644b220fcf5b1c7e348c5ca8cd50d8639043609511239a32746cd82e904b6477c1ef93e515422a7c183928724f209c41378e030ec25ecc4a0886b24ce5a64b7a82c31c66370c10a8751083e5b041a14f5b99aa1b0c72091cd193a366c9f292e68d87477c70c87b307c23354a8891cd193a366c174825b27ca1b0c1a78fa10f1e5bbc6f28f5b07ee228cb9986a1285e38fa361d1df07c23354a8891cd193a366c174825b27ca0c1c3c787711bca0d1436182150586499c45183faaa23473464e8d9b074e2e52973c6c125ce4aec44e87052a21477e6268b9503ca0f7c9f28e1902ea43fc1ed98a487bf38646cd91df1c82473464e87bb172a0e9caa1837d06ea0f841ef8c4d03ca335477d82e92256433c764900b20ba02a40638dc32d163792aa1d8ab23bf2a8454f85e10bb231347018185030e4a248ef94618ea6550a8efc5e1189a2e542ec8e030bba37948e68c9d1c7e0ecc2d991df11b62e549f291cd193a370cb5a9742a3bf38fc9f291cd0b821224293988f1c721ae43af9797172a518464e48499092477a9f2d7f31c8238649f285d91c054f969f28cd51b365fcc72083cd189a38645508a9f0af617746f257f3afe64734a1783beafe75fcc9f2cd9b07963904b5e91cd077e366c1e5942f1c8147368e68e3f076a099493793e5189a628c72051cd9a461ef48e68d9b074a629cb9287f103ca452ac53cd9b239a3134c5383cd07923904b7f8cd4b14f47340f298a7315262ae8ec8e40b1531ef43eb87f122a5629e8e68c4d172a07943de83db0fe2504c0ba8e18a78f16ec34f93c6a39b2e5469183b10e8e1ef413287bb15422a7c1ec92871b3605c470c91d91c821fc42ec85dd1c0637948e6857b19a9473670c85b30f8624ac96387bd24ee0f2c38896bb239962962f08e40a39b38fc70c8b950b6617746f28a67239a38e42e086b72485628e2f08e18b0fb) (ReplayFast.packedGroup 6 0x10bc6f752e983564c0478d4ac5958a19045654dcb9b96373a90dc2791cd93d3e31f8a998cf61a0cc2345a38c7e1a0c33d85a30df62a643f84cab875e4dda567ccab0c8232a254ccacf0c7e19ec34185a30df61bf454d868d2afa1e7454c8cfb1af221d4901838b055632126bcca49148a0acc6cf8cfb2afa1a641a7868d0cf624cc45d8321190a4bc415689c30146145428c8d812932486c6bc4321926221fc3a287350e420ebc0ff8320953318fc33d86830b461bec3ce8a9b159e1bf41a787350e423d3c9748a990072154a974c03d05652a66567834f15362a647a7c7290e6e298c1e0984512dd2a6654c863f0cf61a0c2d1957d159e1bf44e1810519c12a6631f867b0d06168c37d879d159e1bf454d846f1a8e2a649f14d478e6a1c84696c5a70a992a66341867b0c7e168c37e846f00fa55f45678a99245e3382190c3210aa52a6649988bb0d0619ec31f85a30dfa146428a846f0df61e74abe872115362b3c3a2869909fe0d3c39a974b15324ba46968d051e9e351a974c7350e4234346a78f4f8aa60e94180812525d134b634c868d0cf6608490d860901460ab449383b91e4d2a66498887f126622ec34c8d271ad637a46e383a506022a64b404acf8c7e19ec34185a30df61bf454d85ff15722af4567879d1b4634b4159c5ff0c0611bc15989c29a5b17fc6968747074a0d3c39a868d0e6e1c842a9854d024a169c91f87c3126224dc43f8801063a0c046b7838907820fe2567c63f0cf61a0cc2385a38b462a6cb5d8f4f0c025664567863f0cf61a0c37c94cd2e123e92a66c10704a61cd42ff86030e42617c9a68f390c123efc01e846f08524c44a6657098bfe1804ac7c3ab2ce93d3e31f867b0d065aec37c85a304a60b9454d85ff0c0218147228da31c8e1cfcac78fc90c523d3c116907b194e4f5449b880107520d3c1ff558f8bfe2af455c810704a61ca439b872f0c021c8423493172622563c9cb56bb8b461fc2ad8c5ff15720b9417b82fb19b6329c9ea83a9126e20041fb83c3079235bcba58c58ab3336943208da6959f2b1c3208ace8b470b941a78a9b0e6a19ec39091d10b4600f401c8067267f1e742a951d18e521cdc2ff8a4914062af453183a50782194e8e888748b470d84abe863f0ef2094c172834f153617fc99f807d08a256c413a82f3252a3d342d18da31a5a336c3298cd111f635bc428974b245e3bbca238ef28b47094c54d863f2afa0d84724879d0dee4cfc03e95b105e64a541a786990e8a168cacc974b245e5aec3008e3d19b231441e498b71dfd5666172970919de0e94acc570985ca0e4caccd5990f81168e34c807d19f632ecb848d45306a168ca875709ad76367a2d1c6011b4a24ac90f893112661af43a286990f5e1cdc2fa83012f7e097c48c836d182623fc1e092af1b165c242d18d94ad771e74ba5922f2b1556c6172834f2b625aec67d8c85075e07fc4408d451dde5d2c98056bb8e8a5aec9ea8875074a31cab5dc93710025aec63983a907fd5aee49b8801074a0ffaad8c5ff2b614cfe31f8e4904a60b941a78a9b0bfe270c48682f705f64a5499f95b19b4634b465383a50e8e4f54accc93710020ffa99fca9b0c021d1499f8da51a6232a466e93d510de5a6299fc79d2afa2a6c34683bf1c9e62dc9004e4f924e3bea724c6830cf61be451b810713852a6e31f87290d0617fc33d86010e4239245698ad11c9a19047278a9b0df21bec8a887a3146e041c99f4a9b953634d29c1c7290e6e1804302834711da522a924c54519c356647774a9b8bfe39243008e4d0c82393c31f8da90d1a19ec9c18a9b069e55f41b08ce1055662cc65683a11e4d33866d48ad10bfe3924172924926025d2c6ba838d19a2220467082f3195949265d683a31df52a6e39087290f4e2a6ca32831302d255942a088a102662eb451895b1003e55ea54dcda915a22b4c2ff8e490e521a0c34687370cf61bf423a986d02da2a6c082808503d25aecba58ce11aea0f0c163838d195a3dfc9248d99069162de2ff86010c063bbc77986090c523c0c783846724c20ff421453838bfe39243008e4d0c82393c56883bb2e96079463198b70f3a4e0c19583751d7606c476e5383aafa2b441dd974b18c60efc6d4868d0cf63bfc1e48ce105e64e0ac5bcad10bfe0eecba58c630e521cdcc5b8375068e0d14450925f142562de5d68edd02ea38bac5acf3704f239dac59ce4903fe32b2c58ce3d0b5638a2c57c0d909f16066c0c860eb15b3f0c7d984a11cdd35962d38d64a7070ab434187350e420eec9c19440b1570c041cc831a9ef33de467d58a98f9a3d9a7bcc1ff1e6d3db679c8f6d04f239e275bcf391ef20c5c75b58a784964a52c52c7290e6a1cdc3978721039207149ca58978c02180cc4b4a9b82da03dc394873703d2072c54d58a38b863652c47c5c31c45621e2d68e22b0fb0edc91b9440b0ef17fc3008feb1e723de475b83171a6556c6394868d0e6e19ec30086052b6161ce394873705a20b3c1a2586d9df63bdc1f98ef4b0bf17fc30282953047093410657f3a52a0794341868d07c63ec40e382deafcb1ca439b83450692057c0e486830d1a0facade82dc9a5334a4917579783fe3ce29c1d23f27065564b0b55b1ab62522aba1c1e1068a07241a4488186021d2412e81ff26fa220418d573f9e6a18247dd57358e6a1c84b99c4710aa1))) (q (ReplayFast.packedGroup 6 0x393c15683b9195a249c6b74e4f82060bec1dc8e4f19594f8e13a83b91f920ea46b7cf9f0f363e92472c2f502ba1ca439b88e507ae5104531923f1ade4c8c17a815d0e6a17fc33d86010e423c5c12b920127c6199a900c3610f3654326b7c6830bfe19ec300807d05ee584407b80fb1e2e1bfc3cd95fe91cb0bd40ae85ff0c02181447282751ade01f403d820d240257fc3cd83bf2932397477d827d1ddd5266341867b2a86041437f52018d0619ec78b9543020a1bf26b7c2752dde0efc6b74f739cba3bd413c8eee9adf1a34937922f1cba3bec13d8ef4993b181430180712eb5239664e838b11c932766b782f50d1a19ec7b98b07193a0aba7b9c15d1e2e1a3433d8b071ee60aba6b7c8e5075626761d18d3491cb0bd44728c9d2afa267264ec16b0e521a3439b825326024a541ec928713bb07041a6499d8d1a19ec15689b92e960792472c2f502ba1a342ff867b0c0a3c5c77d8257077e5654472820f0559239617a836102ba3c5c12b86830d1619ec17d86f50de6019c959923d2e96011c4ee84f7133a3a0c0638a6a85eb1a3433d82f511ca48046b78c9d277b0ab41df4c9d91ca480417a8d6f193a4ef417a88e5240235bc64e815d1e2e1ca439b83bb2882629c1a488a114254f8e2398aba993b00dc4d387290e6e1814301809100560eec08c8c9ca77b239476e803705ea23949008d6f07762cc468e81752e962fa29bbc75b27794c7e125822c915f22bc49892029adf17fcc368da31ade36a2938d2711d3d4c2623c8674a493091c94a520191ca0574840cf171ee71bcc78d48e58c0218147b993830206057c4728247045a0bcc84083bd288243b60e081e0a1033dcc47286010c0a091c11682f327060cec17a815d0d1a48047e489271f3e1bcc7d24fc98bfe36a46568d351aea0e3cc598f2691cb3dcc9c1815f0e521cdc47283449f2b0e3c6d44a9b8e521cdc54d83489ee73dcc39487371f2a0d1c54dc15f03ca40f40f5974b00fa01ec54d4f95867607946a98fb09ee71ca439b8345069207240f24f4f80fa01ec33a4ac5847608fc79042f585ea5194a958a98957711e42a942f58e521c8417a952b0f4d2a6e4d397e506764c2217ac2f5134e1a0c33d8a9b0dfa4e0c0b1859715752a6e01d89a70e521a0c2ff867b0c0a1c843318665083e1e649df86ff010a191e94d938285eb168c7b982f48b471ca439087a70de21e9217ac15d1e2e1bc478d415d8e521804390863f1536168c0ae87a70f4615fc32382f509fe1bdc5628f951e9e38f47b98ef71dea0fcc43a89350ffe62c42f94f73807611d44d387290e6e04140b68085048a5d0a7a7c7210c7e1ca43d384751ee61ca439b85ff0c0a3d3a7cac4750e521cdc2ff86010c0a36947b98f4f841a493c03d8f4e9ee711d439487370bfe1814107925f25e23d3e03f8345069227946cc90809adf1a3433d82ab1add2b16394863f0b461c840ae87a705ea191c56281f5249135bec368cfb195732ac6424ac5958a1ca431f85a30e4205743d381f505e92b1639487210c7e168c0ae86470f4e2b1429e8ce099633c843048f5c958b1ca431f85a30e4205743d182f50dee32c467d8ac530d932c62d18313158b1ca431f85a30e4205743d382f508ea1e8c37b868d0bfe19ec30183bf055a192455bc4bf0851192639a87210aa90bd654d864702ba1ca4390863f0b461e9c4d386830d161cdc2ff867b0c061bf49c181630c92279455d8ab7007a1514214853d09a2028c07f808505f20bd4123834511ca3bbc5628a1318e52b163a281ff19f632c41d4970c957717fc302803b049a4c7c1064ab78d0619ec31f86fd134e1a2c3008605156e091c11682f305ee61cc04290ed1402519c55289b914d207fc52b85011e5d2ade9c187290e6e0d144728ce093cb1804301856b089923960818d988c931ca431f85a30e4205742cb87a68c8f057439487210c7e168c3d385971536168c2ff815d0e521c8431f8e370c8e368c3d386830e6e19ec32486fd05ca4e0c0b188e5194e0ea4484893710022b142ff86010c0a091c98b82f70459239617c82fb262d192654d85a30bfe057439487210c7e38dc3238da315721e9c2bf84ff0c925d2c6b783930be623943fe87c50d3e163c6e48e090a22172c6f546478bfe191a324c15d0b461ca431f87210f4e17fc71b8c590b9e163c704415d8c7e057454c46478b722e821abcf950ef63dca0aec5a30bfe0574723863f06ae1fc4ac143578bfe057472386010c7e168c6d193831c8a19243238a9b0e521cdc0b18f4f156e4c5c17b82fb194e0ea494a89e506ad2ade341867b08ea1fc437c43578c0217fc7228cdb0d7a368c172873f15762adc65382fd0d424f5412d80e72b6224cc1ab835110d6499c40382810622215cae14f4f8bfe1cfc394873705f20bd41238ca719b60d141e092ba82bb168c54d87290e6e180434c8f4f05ca3f24725959927c60e2c2788937100205741238ac5868a0f041fd415d8c023f24725863f0b462b147a78a9b134e4e0c9bb86830cf61fc437c98772afe041c0ae9652a7c717fc3008d3306a20e947b953778c0217fcc2f95992b1e1fc47d252e982be07827e4c6410b463d3c9c18a9b0c021fc4acc8fc918c24ba40af8f1a9f9318fc33d86830df219043008ac50bfe180cba5814b1ae638441c98fa530be3ce43048fbf08de10a493285111f92) (q (ReplayFast.packedGroup 6 0x50c17580c1097e0c8424ed32303d6057c0f2807f1f610c862ff8605042233820a1c15d05660c840a185ff003a18fc33d86831c6e1bf417580c10a2237ac2e28e22864317fc00e863f0cf61a0c37d8e370566057417587290e6e1804302820d249e01fc127834506923664c3687cd1e26621cb3a41438bfe1a0c33d863f0dfa007437d8e37064214446f586010a32180c2258e471c8a2ae4446849d1ebe18a42178f3d1c12050c9208f5306a234ca0a1c7290e6a050a24ec01d05d617fc65386011c8a2af455c87290e6a0ba413c8cdb1cde18a4217849d1cc1223600e82eb0bfe329c3008e45157a2ae439487351e423cb41748629085e336c78f849d9c12088c0428143828616442bc43218bfe180c6e48b4105d617fc65383211e42397c795827b094a3c9c3e68f3486430bac2ff8ca70c020c8473182771cd21f3473a85b72ce90c8613c827d1eba3d5c25298a88567057400e82eb0d0617fc33d86010c0a01f403d820d0cce0acc19086fd0202146c082849d1ee6329a24ec5ff0c0601f4214860505d601ec1068601159e372c658849d1cbe02a4b3a449d8c12486a190c07d0c0217fc03d86670c0a0074175820d0d061a2c33d80ff020e1be41908acf06aa55c46e5849d2e7e1f343df86091cda09f47c247bf9e5e397c2508f2a893b0d7c304849f1e5d0d7e73684a31f690d5634585ff0cf6180c92584d108510c8603e86010bfe01ec333867b0d06041c37c82f7252a03e407f810305ca181400e82eb041a17d47228ca719b6096c35e8e511dde39747418ef304fa0afc77d83fb0f9a52044518f13093a372217ac35119a10ace03e86010bfe01ec33382f500fa18042ff807b0cce1a0c33d86fd020a3c5a0aec01d05d617fc3028da70c02368cacc815d0566107c6d2875b0e8232145218a4706420d7caca8cfb03fe50a4a8a8f2f1e423ccc79d835501e611844918d4d1dde0ad4c538a9a8efb3bd413b8efa86bf007417585ff1b4e18046d195991b4a1d6c3a08c850afe1df44918f3b285233ea190c01d05d617fc3028da70c02368cacc815d0566107c64286f12f2e33ea159c6011b4a1d6c2ff8da30e8200741758c850d3a1a0c33d86fd1ed61bec6cf82b30afe1df44918f3b0c2209dc7cf87cd1fca3ab45ab42b3803a0bac64282b30bfe18141908f37041a01fc0f58f1686430bac64282b30e6a1c8413b82791f3e39dc3e6888d01810ace2ff860500f6040410698b482bb18042ff8da32b32057415982f582063c5a159c15d0c0217fc6d195991e2e07ac991815f270505762ff860104aa199c379808127d5007639a85ff0c021c8417a8a2904ae0d7c190838b003a36a42ff8da30d3229145248a2905ea0574341867b06c24acc3cf879b19f6183437f82b325e235e454c8c848c1b0b9417d82f7190a32ec0ff942904b61832190c01d148a36a452485ff1b4628a417a87bf2afa0d849598cfb06420bec6554321803a0bd43df8cfb14521e6c3cf8a45149255f46d485ff1b460d3c341868d0cf61bfc15582b3190a0c8454ccd4728151efe00e8da90bfe368c3a286990c02369417a8a2904ae0d3c39a87211b4e199c7e48479276e24743fe8d2d0f7d28a600e8da91452007417a815d0bfe368c642957d1ef128a600e8a4515325d2c17a815d14512a6600e8d4502ba60d41dd8f9e945334a478b48e59b5260d46a2401d803a1fc4472815d1fd5239600e959505e90d7e3338fc908f24d342a9401d94522b4c47282f50d0619ec00e879b240203fc712401d94520bd469a836106be55f4472815d0d061cd42ff867b0e422a6475a8f9f27c61bf437d801d267d2a6651482f51a6a0d841af8ad311ca0574341867b20d22a649d993e3003e1bf472781012c0d393e03e851901752a6634687371f3e0e1c1c68d749453239417a815d0d1a1cdc54c8e4f14523a347c48f8f15764f8c7cf8387074a0e4c6774f8f88de11d46a38fe50b0a007c9d94f8986be059c34187350bfe19ec39094cd1f121bf437d801d0f3a15327c4c037069e0b9407f91d113853a3617a88e51532393c1af8167006e1cd42ff86030e42198c3cf94cd0a9a00742148abb01fe4f8c959923d008e280c88c83a514d63e3c7c484db1d1953360b393b3003e581c2c280ff1575393e72782572699393e341867b269a094cc234a9991ca0bd434185ff0c062a64a668fc91c9e55fc214950d04a66122abfc6830cf611bc37e829b08465b4aa86c2f5153253347e48e4f0716239401b834f0e521a0c39a87370bfe180c39084292ab261240b782e501fe4c4498b86530782298a7e4c5ff0c02095c7e454cd9532239417a87350bfe180c390835f06c2007455d93e31c9e11cc3cf9499aab210a255dc6830cf61bf43cd86fe9533239417a86830e6a19ec3908abb1c9e2a649f1933f0df52a6655d8e4f11ca0bd454c93e381fe0a6cc2996ef28820ef2727c15d1f3e0e941d58b3095770bd455d8d6f8f3e566a55dc2f504ae2aea472c8e51ade393a55dc7350bfe18043908abb0ccd4e167348f8509423e3a7e4c4730ccd393e17a815d0d1a19ecabe9595270a0ee47278fc89adf239417a815d0bfe19ecabe835f06c235bc9f1827507723f241d48f9f1e4e198c900931703fe280a9f1c8e505ea19ec346957d02ba35bc9c282f502ba19ec4dd83b9195a4804727c9271f3d35be346867b27c6) (ReplayFast.packedGroup 6 0x3a94402803710a239b413c8200839b08647ba94651e56573c77281cd30e63b22569c2191eea039c07980ed01e23d747478e6d1e0632f404781c71e8a0b3c06e4acf8a163ed442a8ad301e603b45678f5d1d1e3d14655c247059e4a52569c50b1f6a277410c8f7502ae00c4341867b25c60114021803f1f663d147478ad3010611b494a82cf0df92b4e018850b1f6a277410c8f7502ae4b8c0228fb3116a1804301844b13ca135c7dc85ef0a192776228846108aa32ac7dc40ab811603bc055450b9e06041424e435982ae08ec18b835884333c0c9968218856f0b44af342199e064c8c5698f5d0a163d1415b821910a22b3c40987290e6e03f407b8e6d1d1e32c404480ab032a3b944ee81e4856f049415b807100d203f407b98a503c90ade0b5850b1e8a2b4c7ae8233043221445678043056e00c4b8881e11dca07240e58ecb1d1e0544a018570997f03dc9174cb18bfe181413a827925ca3caa569d3251e052b3e7da85ff0c0a03cc07680f11eba3a3c7368acf122e2b4c7c28f2b04ea51ca285c2b71f6a092494a850b01e603b47ae82cf1d1d0ade22882b68a1732c41978ecb02a20ca47d48cdb00624b8c41d850a9963092494a82b506523ea41978ecb0bfe1814658883b104632fc7ae82cf1d1e06e4c2a80cf1cda135c26d89171f663cacc4b823d1f7932fe2ff823924be3caa10cc837043232c619783291d963ea4285c1bd2b5510b612b879f2d250ade2ff86011f6a1184ace8fb90f3e57fa10ccf4510ba10b41958cb11f7a08dc15b850b04310ade7d487290d061f9c00e868d0e6e0ad415f82b707aa0f2c1e88e8f1eba03e465f8389039a4f0a65fcbeb038e3c0a658cfa90e521a0c7df8f450d161cd434685ff0c021e6c37895ff0de63ed423684791eba0b6c7d984f30ae63ee415b855b09b232fa285c1ef2afa3caa216cf450086217441b80310e521cdc39786010e423b2c0a8810b2b5604e42ac8d051eba08cc69a8d3300fa039c6589397100a3a3c7d982b9085a142a69ac151021604e42ac87290e6e1cbc3008721010205bc9cb8fb9297e3eca658c7290e6e1cbc300872100fa039c07d939719622012699c1ab1a5b07a47814d298ab21804301855d0ac63ee46ad8fb29a0b06ac69f8f0299c3010c11b880499b7010c0208f45065e3b2a65ec215197a040c1a787290e6e5d0a65ec34f1d5132c67da84551f6532b63208fbc995727947d94c898de63efa63ec451148656725cec3bb03c2072c1c44ad3811e55ea567c08f01712af6b7a83b6957748349524a9b946a50a44d248819102012c341868d07ba4c6c440c73711012a6675d81ad1d05292601c86050c06025c089802a946f5ce4b858aec944b28941d883971ae928965d683991689280e4728fc2911b223478349bb8bfe180c5ce48e59faa18a47a4488d9de618a478b48818c8e48b23dfcce11e2d191e0c2818725111836c0e88e485ef072c917415d8f36095c3948721267a2aea0a1c143195a2c1c1cf8c7c8287050c6ba83b31689050e1ce8f94803b007439486830cf6050c3f7815d1492291417b86fb1c924c7217bc01d05d605746428a45149217fc30281430e421fbc8a8820d0d0619ec33182f70dfe18344e181011ed91836341867b003a050c3f782f70dfe198c175815d190a29142ff8da30c0a1c848a8820d0c1a3dec5018cfa8c1b057400e87290c7e0bac64285ff1b461cdc1a3948b0782629c1eb8d4519f610bea1497d52a4d0bde0a186630c7e17fc0ae8da3003a0bac642869d148a292439087ef0cf61f441c5872919f6183495989c30c8d057630285ff003a0bac0a187210fde4544106867b0e521a0c345888d1102269c9c193c10f461e940b189e525fe1bd44dd92b32ae203fc07c82f709ee00743f7872927824bfc39087a513ca18142ff82eb22a20834300815d1c8a37ac6e498ad085e4dac704415d8e521c843d1863f0c0205743df8d311a0a3434c56842f26d634520aed36b02b91efe43481ff0f7e32f24ddc68b0bfe19ec01b8ab913722804a3381ff0f7e295a440c88d0c0a17fc00e82eb02861c843f79151041a19ec39486830d161cbc1b089bb15321be451b8107262e5814b0382fd24ba2204bcc8a01140707fc777488186c200743f7867b0d061be451b85ff0e424544083931713760d3c17287d10716280c7248a2311022802501ca031102289254cc143111a0d84390801d0cf61fbc3e882eb153261f4aa18f1a953300740a187ef0cc64bfc6b74a29ac0a48c24ddc721003a1fbc8a882eb0e5226e44dd8e490cc64cf478d488d803a050c3f7867b0d061bfc44681051e3522360a1801d0fde28a2159c479148505763008ca9190e323c644842f3159050e0a182b3093a3c5c0ae82b3093a2234aca8f1b003a61b43e68f130de23c2c77b85ed07be0d446934a4784ae5a4a521c2550ce922361598143093a42020a1c143111a1bdc1598a29893a3c6a446c6010bfe59d40ae801d05d6290c1d381430c7e0acc341867b0df21274514888d0f9a3bea521c5ff0c022b3c653488d9e1618042ff96750d1619ec78985f11e1e290c2db84d11119290e789868b0cf65b4c86784cb1dba06642a28e9e945317fc300946c911b17fc3008dcb1b910c862ff86053045050e300801d02860c841758acf056617fc302849d04223dca190c67b003a0acc341863f0dfa)))) (q (q (ReplayFast.packedGroup 6 0x17fc3018721085202ec2a880812b2135266a48daf0b6636aa6a4c5b10b7637826a3d2a720e1338699187a6956f17fc301846f156d298606180010d061a2c3008ce114c2366404884bd09f2498466d87291b32346439a860100021a0c34580c3012212f427c92610afa351c07e967305d600f46a48d7502da36ec00e97110fcd36ee3eb8dad00013526341868b018613e43948a591ba2376c2d98eb31fa23b540dd890f183e20ec0e2864710461f9c7d78d4926320f4400e4d9980021a2c39a85ff0cf6180c3908d992e6a10a42a881f509a136b600e87290e6a1804930857d1fda36866d08a969b33030c00086830d1618044dd84f924c2336c6bcc0010a7a180493087350e5215cc6b78d75137617fc6ea8dd71ba635e46d686411bb21fb46cc801c9b5b000429e87350e52180493085730bfe37544dd85a70c0636b4239924b1bb6368e3a28da29b5b3f542f78fde9b3318046eb85ff1baa00042d3803d0c0636646ec87410c82368c6ed95a32495368e34c98189b3318046eb86b90ebe17fc6ea8a590fde07946bd8ddb0c8e1a643a2988d1a9135e67ec85ef1fc135d66ba855b0aba3b326bacfc50ac63b4a6b7c15f2869298667080c300021ca4341868b0e6a180474f8d3509f23c2c93084dd1e0e298429e8f0f2b1615cc2ad8dd29a8f17fc3018091098a4fe4b174a618c02498474f8d351e163c4c0d185ed14c2397268cc0491a8d298639487351a3229842be8d478232073269ac5ff0c0611bc4dd84291e2612fc0d18e5c9a671ca4390825514861bcc99e806b260134b639a85ff0c061c8423994989a531f342e04ce1800215246708f1314923416345854901861a0c30084f924c2336c2a287350e52180493085731fa23f742f78d1899c3044c00087290d061a2c39a8ce120d2024402690b51c6612f40c884f319b64ad452c8a5d0bb20072670c00119c215143008d2924c234142708a491e0d34a62a280c30e521a0c34587350c0213f493288a10aed3416b3f8d051a331ca43418dd3152e377c2ed801d2a52308a682c5eb14923c3a670c68b0b4e00042a280c30d0619ec30084f909a2498466d8ce10bd617b47e64ce19b5a16c46ef4cdb89ba13847e14cbd908e060a54ec7290e6a0124026857895172a2c54e85ab158532c6023940c995b0aec3f04c8982d2582a5b3c11125112d767138b6716b92e562ff86012b492d9e2d685b11b892d767138b970b522d9a285c4c129d50d7e5c685b516b902ae2db85b91b750006345867b01563eec2858ee50b3a000473684d3033a2e145ae85eb06be3ee40fa8f02800302ac7dd850b1dca1674345873500023aac01c87290cf618043028603172a011c04795e12c2e00ac17584cb02223b2c6948ba30afa11a468c4ba39be62dec2dc8dfa972b02ac0008eab0e521a0c3458735174613e427e810108d208646448b950aee05a46964c898e6a1c844f2854c97473a3c05587350e422e8c2a68c8909ba13847da8fb308ea2792644c0ab1f76142c772859d1bbe17b478181f51f692e8e2858ee51d1e06d40558fbb0b3a1cd439486010c063b2c6948b95187a30bc2f685770afa3ed423a844a972b142c0008eab1ac6075a285c68b0e6a000475587290d06044c444850b1cda41a40488049009a42d471981911d9613f495a8d291fda29ba285c0011d562224051850b0d1619ec05584d31d1e3eec3418fb509f20d7c2f684dd1b592b4e08084c101822b3e17585c08157142c0554a4982ca4caa444c047149108663008603172902ae78182191f6a000475587290d061a2c39a86010c0605940f281eb035601f407b80ab1d1e13e477284dd089622247d9857d1d96158c6e942199f6a000475585ef043122267da80011d5600e4341868b00923a940e08e8f09f2137461140ab80023aac7da803902e215047dc88890156232c40e883515a63b2c0248111159e4a2404780871d1e03b4b224ad3821e34a409b4acf82ca00e40248111271e27760e395bc91130004755815511423b2a10cc5411f7102ae7da80011d5611842c38d290156044476540ab80023aac01c86830d16180430185591a52156c7658fb300925ab422798af2511000678180011cda03f424e4001815600040ca8ee51e0608640e281e4843308640558001111206547728f0326161ca439b97f317464ffa444cf0305db040c24e40ab84323dd411f823b1eba519479540018a163ed410c8f7502ae0004765810b05da39b44448129015603cc9c18f5c911308647ba85ff0c0a0c5c18a8f2b1f0a0a8410842ed80023b2c085850b1f6a08647ba81570bfe03c40558129062e564c79540ab821601047da82191eea055c01886010c0620a4417883525c6114422a8fb32c861132000c50b1f6a08647ba81570062180402489dd159e22244178ad300023a3c01f880510a202ac79583172b9e04a477281090012080410281cd1cda09e47ae8b2b06b6322465641cd8c0a180c01b98a08157142c7da8ad313ba0004747821928ca3d7401f8f7502ae00c42ff860524be08447a2827505d900062858fb515a62b3c41789dd009208647ba8157006217fc30281cd1eba0004795803b1d4a3b940868129062a497ca9582111f0a3d147de827505423384736881301550006567882f039a3d742858fb515a6277402482191eea055c01883172b9e04a477280010012) (q (ReplayFast.packedGroup 6 0x33639a85ff0c061c8423789bb020a10a424a80cd293a06ac06897670aa103460b280cd0bfe180c2378429092a52740d59336819b2adc082803f018639dc22c80d11cc603ac12080cd1022057c8764811956e39644088e5702a260da408cab71cb210ac341868b0a8a39ccac4855f09fa2daa066c0eb08de2adc01e8e5b019a39640d695ef104220b441c88e0819b396c046824101d61164082803f018601247bd815f271e04240888e572a8e055c7329241049e398472f82b903de0334a7a850d90c62092068cab708de030c01e88111cb6023428680d100b2032c410882d1072238472c8049271e24340888e6502ae395a068cab7137639d408280d1056a492473082bf1cd638c472d850d011a3964422c59d0ac62112408cab708561ca4341868b0e6a36640e08e590afa13f42b18b6a81a32adc061803d1cb6143404680d1104220b441c88e11cb201249c78109022204ac72b450d820a06cc0d68e6b1c623962067c42b019e03a4075850d156e1bd473140cf8bfe180c2398429092a10ac40888151042598c28689bb020a2adc37a8e6316b2033c699c1ab19392d6615a82b9314e3982286c5ff0c0611cc21480c30d061a2c28648118bfe180c2398429092a10ac06186830d1620440d5949d16b2143627b8e71098a36ac4ae95dd04aa092c2868f6105723d225accab70de239e2470d4b7021e395cae88b58902310ac061881111c234cc044850d1b3326ec0828c9c9a67030c21588e1102217fc3018473085212543948601019a207c40980ad0a1a0414378922f03d201fc8b5866696b31514739450d8bfe180c23984290d061a2c34684f71ce213144ae8dab161e1434aee48e188e600f4699481188e600f415a98a710223d2415c8d331ec1204615a98a7156e1bd4408802f1cc20ae4731481191c2041415a98a7007e3cf45ac8f3f047e2044bb38f4a96b3041491748e1820a00fc15c86f511c248bc7a948e1846a2044bb38f649023115c872421f8bfe180c785846f156e10a472e8495005e022407480ad102a204440e80cd056a087cc538ef30572206e37a8ef4843f20b401f8f1708b2087c78785451d3e52dc75d881b1dee055c121880890370cbc77982bf06563bfa10fc45910be00fc8738ef72afa3bbc11e94a51d760cac1978eff043e3bca0bec42b14c2030c341868b09fe13dc0be881b00023c4c29e842b0bfe180c5b88b5911c218fc239924b1a0b368c5bb4b599e1e10ac39487351d7615e42af8b6a91c318045b985ff16e21ca43908f17111a19045ba832f0f4d206e0008daf1035232626288c1ab4610a240dc00114c205f4345842b0d06030c27f84f71036230429e87290e6a15cc6b788c59aea2daa460c68b0cf6134468288b490371a2c2158683018613fc27b800112ba00f433d938f1036230426888b491830004215868b0d06030c27f84f712ba00f49c7881b0e521cd429e88c11dd615cc5b68b6b036a176456e801d314a1f9a460c0010a7a10ac39487350ae6156c5b5481b88561ca439a8545022215e45b585491fba157c76a4509873a1f1a0bec42b08aa2984000817d1036142245ac7350bfe180c39097330851206e2d3868b08561a0c06184ff09ee00042ff867b0c06206c268842916b211c42518e730be22dba40dc0010b4e3662284c68b0d06030c27f84f701da17fc3018edd1036346475d895d20d23a7c460847108521254a5b882f116a1422460c5a720e1206e2d380ed09fe1a2c2ff867b0c06134472e84290112128c056847110363c3c46485f10a0d05f6345842b0d06030c27f84f702fa23042d58b6c91831a2c2158683018613fc27b8b6d02fa169c2d4808d0d1610ac34180c309fe13dc22a80ed0cf618043908b7316ee0bac3e787d515ee0e2c28488c10fd6207400e8b472c960334413c2e91575143612582dc82fb1a2c046842b0d06030c27f84f708aa03b40be84a3118a57cc41388c90a19231624a88c5035617fc3018429010201f45bb82eb0182078472e48c58b5e2db20bec42b08aa03b428388c1103a593cb25817c8b7b03f4b3d417d81da141c46188e1118a20b43458683018613fc27b817d0b4e1a2c33d85bd09a22d622dec1ab0b4e16f407e8c9d9b5607822dec0c315323c3c87588a11d3d05f60d585a70d1617fc33d86030a8a11c421484d10b7a05f46a48a991dfe3a7c095832b1939352607e9766993b055c77b4a6181860004341868b14c2327476e8dbb156e3c2c0768dc91e26066474f85451e1e17c42308d49092a376427b8f0709b6141c460881d2c9e05d46ef4a678d321d145334dd98186375e341868b0c02372e27c92609a932adc78580c30d061a2c2ff8603085201f423380c109ee3c1c1758d489b932adc34185ff0c0614f42a484c51a5a3a7c214819700fa3bec060829b21b936ee76e8e5d24e206742a48f12993b29840008dbb1b92152400080c30d161a34050803d0e521cd439b872f0e42372c0919395193a375603581ea9b97030c01e8049271e05140f24dc99b5653546e44d4989b635226e4c68b0bfe19ec301842909a2041495387350e42154433d868b0bfe180c2148a4909a136ae2ff8603010201fc03c816d1b5610a26e2c5ad174536ee0008daf81fa17fc3018d99098a53242144d9981fa4a9c07e8d9903d601fc6d5c7350e42108c2a881652c0e04ca6ccc73501fa) (ReplayFast.packedGroup 6 0x1a3433d8817055a3dcc78b860111ca11bc4dd8f1301f600f42a2888901623b7477b8167248222342ce8c9481a303440948f0b008e00f43028603040203c472e808f005604449c18129008e180c302803d1e1608040788e5d011e00ac0888ebb0a8a3c3c2a48f130be232ac07c87290e6a1804129925508ce3c1c44685790abe3802100c8171dde32ac77981ef01f204a42a28f0f11123c5c7858463047a00cc023803d0c0a180c1008e5d011e00ac08481111d760554a7f42019de6010c2a28f0f1e2e3c2c2318eef047a00cc10092e311a2206477b854921a617c478948199e2e3bbc7798033040207bc129925508ce572478342018a8a3c3c0ad8ef704a64954233888d08463b7430085491e26128c0ce8b6282533c5c78584631d3e04a472e80f101a208040ab81591dee61347874201902e3bbc6558ef303de010c78b823d006600f4402882b0402529c76e420199563bcc07c80470c0a180c04b8ea500563aec08494fe82533a7c341867b0252055c0ac8ef71e1e613437e4129808e180c302803d011e00ac08480f51d3e3c2c78b88171dde08f439a87370e4220640798ef519563bcc0f78825056a0b4445a8ea51dba247c4628a03025220a4417885b10aa53d41008f0704ea119c4f29559289d280e74f8eef0632284c77d825302c20a6c1b187ef077123160cc962f1e2522d665587290e6e0d32412ccab008e180c302803d011e00ac07a87290e6a1cdcacb80dd104a048caf3834c904b1a0c3458601028e5cb240cd6171e2e205c777823d00663c2c2318819100a20ac02386030c0a00f4047802b02123a7c2629071025a284cc2680d090331cd42ff86030e4201140208f071d76119c4f29498902f3c5c40b946501a1205eabe85ff0c0a205c13a8210902f3bdc121860111ca3c1c22c80450bfe180c2378429092a2adc72e80b10a8a3a7ca328d3502ae3bd4077923a816317fc301846f0852125455b8e5d13763c4c39a87211e1e15444448edd033a022c0588815119e17ac86940cf819a033c78d40b38a8a3a7c2ff86030852125472e803d103220bc40b8855016602c407780051dea5424c268ef690333a7c023868d0cf61804a5b88191d763bdc4f28163260649044468b00885b2adc23786f502ba397477a80ef0bfe180c21484950a8a10b474f8ef71a6a055c0598815105a04bca958a1282bb17fc3028275083e3dca067c001007a1ca4390815d116a23140678473104925764f58428918b000439a815d116a1c844dd8551156e3a6c4448fe71cf2067477648b5807a1ca4341868d0a8a14f445a89eb118a2adc4ae8c9d008e071c0e188110fbe36b49ab928893d71a2c33d956c91c318143018047011e23824aece7d1d2e068c72a415d800205740b6932b118923962759260918b14f42a288b5007a1a2c33d88c509a12386408802a918b03f40b686050c063a6c023808f0056078c408c7350e6e071c0e1812282bb000446288e50e6a1c8447085ff0c0611cc214803d0e521c8440887a502ba44644ae48e591ca033a485c0f70e521cd430092650aee071c97448e591ca0002470c9bb14921542462c8c511c22396082873513761c8483348e1918a04144dd8c9d118a00f430084d724c211bc4dd92ff0a8a0414472816d035623849598049008e39fcad48e7c91c3231430084d724c21ca439a966f11c23a6a472c16d020a1ca4341867b0e421bec48593110f4659bc4728e9a92171804023804b1d223a6474b8e870c522a2a472c7290e6a07a4470c1c70af9231626b803d0d161cd439b867b0c0a180c46285450a7a22d42688e9b008e523c04781c703864aa2462c03d0e521c84ad180cf104b20443d2816b02ba01a40f548118d0619ec52186fe819f1a0c33d86f8819b000406680cf0002204441248c18e521cd439b872f0e4201a407e9394904b180426b926119b520460008a49137604146a347e181121f82404c4d70ba25e2a322c4d70ba22a5a10fc4e11cdd033e30084d724c2138478340cd94c2000406680cf1e0e087c6ec43558d061a2c27c421f8bfe180c10f8f06819f00042ff8603019e11bc4dd8105156e10a424a83551cde34cca4e43558bfe180c10fc46f085218042889260819f030c00086830d1618046e580c30d061a2c2ff84f716e21a2c34180c309ee17fc00080cf08e61cd4300821f0cce0d540af816d121623121aac00108e617fc4ae8603085218fc3458d132bba55bc1aa85a71a09087e06186830d1a09541258f5f1e8e0b7415c8b0e819f1a0c33d80cf02ca05f692e86fc819f36bc0618dd71d5e3f1c2ff8603118239bc01880cf08c61a2c34180c309ee03b401f85ff0cf6180424a84d12cc614f45b98b71102a3f1432281591011033e06186830d1618046e58fc2819b29840618001007a1ca4341868b0bfe19ec3008721085605f410f80cf019a13dc7ea88110a8a2dcc5b8895d0c822dd43d386fd2b462432408c0cf019a1a2c2158683018613dc34686011d6220447d5882511c2280c7a482e3057e3312470c32f1d9e06e4ad448259f563ac40188fd508b21a2c2158683018613dc01f8f770486055c4128f611a5e0aec1f893aa904b3ddc7588fd5007a1ca42ff86010e42519479783171a12341c4f588e50c82091c68587a708e2281a408c68b0d06030c27b86010c0a03444768a0316e50346341867b0df9))) (q (ReplayFast.packedGroup 6 0x31600084110f7e0312058c4770496495405841d5904a007c2c28f1305423bec0cf8f070e521cd42be85632bf90316004801f0b0a3c4c2ff80c50b7216cc70a40c59e2617fc5c385ab1721013e00f85851e263b7400084110d1a1cdc2ff8605122e1bd405c87bf1df60e1c0cf95ea801b3b74004803701ce17fc30281e31d0603ac0468ef5122e1bd4777804f001a013410c8469105e5622027c6050bfe245c00084110dea1efc76e81e31532180492488ed288207545fb8ae502f630fa006c0011e0e100c78b804f00b600d4779888d03de00343fa88b910ba57a4062821a839b002400084110bfe180430282b71e1610540e681e30096013474180eb1dea245c37a87bf111a2ab220ac00100120adc785861502260bde2088648856f039c15b421f81ce087c17b8f0b056f03b40798e831dea0adc45a42f78012039c10f967105d6000420887350e42185458a8601039a078c025804d15863a0c44680eb1035087e0048001082217fc33d86050e42087c17b81e31d0603ac77a89170dea1efc20a82eb29d6130437b87ce882b3b7454c85ff03ae315a17bc7350012087c00f87370246161478980e724620bac76e800108221ca42ff87210a9a59542ce82f72afa3f2a17bc0e7001202ec24a9231021e016402e805b0002104477782f705363bd40758e83104a3c1c201841511521efc1258ef303de53c22cec5ff173e38842d68e3485ef039c918868d05f247aa10fc00901ce000439487350e6e17fc30280b39e1603b40798e831dea023c65581e3122e3bcc0918eef28a602cc78b41e3806e18143018cb08013087c07788c11192562410c80091ebe3b0c0778f650abe000420180e91d123bd407387290d06218444481651dc2078c08781ab039619142ce4009a706087c07480e7001232ac9918e8280134e0c46486f51182562410c821f01d2016402e805b01ce000417b88d11e1e3bcc4468f070806157c21a9641116e0024ae348d1a45e1bdcad38e9a85ef4e0c10f80e901ce1ca439b8ebb05ee39fa464c21f01de03a407880e71e163a4c7b0938319561ca439b82f785ee0d32460c21f118203c478580ef2aca3d82460c0e7254e087c0778ef50dee3c6a42ac001082233aa408c55d021e06c4574421f9182087c7378e5d0e521cd4300860311a215dc42a846b0896204472a80eb2aca398a408c04d1cba1814301881101b2036c01580751191234639486830d161cdc39786010c061c8410c844f272e13e4967808311934a54ad348c1843e39bc72e80e70e521cd446088c5aece15da460c7290e6e1cbc3008721258a4e5a10fce5900021ca439a842b0806215472b810b0ac615f410f88c1118a39540dd84e10b3923162b180010806016402e80e72742135c21888b9107e04e2460c21f0ac600042018e5b0362167461885c5185d087e2b18001080610ac72e87290d0606ac2ce821f1caa072c322c7e70c8a0072430d5af0001215672e883182ca039c0f540b3869a095401b87290e6a180430182d1016658d491e81690aed167602c805d0b3920be9889382904b13ac30086032cf916762ce81369033100c218481790c204d22cec83b114e10c2216d2e3107656aa214c45925c50806086954682fb168c33a415d84ae344a094c04916cd033611792951e9902ce341868b09e6565a058c7290e6e1804302822d05ae0d1a000c001016203340598dab019f03dc0f540b38162033405980cf00021ca429e872101ee4c8c3d386830bfe180cad1924b0fe207940e587e6819b000406680b1016605f409485ff0c0623240668001016204a44dd8e9302ba39f4341868b0c0239540ca8e8109f235e493084d91d2105f609489bb02ba39f40f281ab02fa057cad48e7e82fb1a0c33d817c825305740948d4682bb1524ac681298bfe180c03e895c816702c400085ff0c0611cc21480b30a9227acac640d1821e2ba2059c001019a033c05880b301a21bcc094803d0e521a0c34687371a5a057416f98a7068905760f281c9038a62944608dd481a311cc09486030bfe10a430085450a7a1e64a658e7d13d63a5c33385590496327498581c9038a39fca5a8e808167033c00084730bfe180c21480b1007a1a2c33d80f7016603440ae853d02da134447081e882bb000405880b30e521a0c345820127fe072c0e387e702b9080600080cf016202cc23980f7008e00f4341868b0cea02143f6815f02bb242c2798dac81a303dc02384730de617fc30184290d161a3439b867b02ca22242a48d1309a2578412882eb173a0aaa059c6f1019d02c606780cd00021cd43908e83016202cc379812901a226ec216855082531e6c7e440d18002033c0668e8301663a7c77b80b108e618fc39a872101a219d43cc87ef1a5a15440ae85a7025254ac77741298d1a17fc33d81fd062e0ab46388da318dd034677b8ef51e163a7c0ab86030bfe11cc2148047007a1a2c33d8605049609447798eef14260344787853d09a2023c0158109025a572c41840d180863bd40798e9f006215fc2308d2d02ba4cba059c5ff0c0602c42398429008e00f4345867b0c0a15142a48f0f01663c2c268846101ea023c0158109022204c475d8d132a560554117824b04aa3bbc7798ef5006607bc07994fe81671bc4058c0d10dee11bc07d8ab71376205c77787350e423dcc0588e9f0aa234d405940b1956e) (q (ReplayFast.packedGroup 6 0x247ca3f830113ce11fc4f4491f939e0f44360825f291a1d5c3af931d1c3e28e247fc01300ea005411689cf11fe0c04a3f875f14d21a6c52848ff93ce1a6c4f944b18d8a195c4738499207e556c145925309ca12c4b4748d593421a9c1c589cf002a26941e588d5136a1fbca9e89b3254a24f48fe89191346253c0398071007200dc0f591cf282523564e789a5079626841c5875906a223268f497b28f5b1fbc3e8464987a228322cec8d111aa192400a859d137a267c4e881ff002a267c4de87bd006e00ec4c589508b3b235450c87ad119226c44d089af10ea24ac8f388ff0b3a26aa47fc039007a56fc9d489b512e21d64bed48c991aa28643d68039007a23fc50592031256479c46487590ec22abcadf8a7491935f6c4c793a9119123fe039807100ea01dc9f2825b0d8219243d8807300e201d403b88750c7624cc79d88ff0152126c309895491ff21d4499886b0c92096c36087b10c76120c34f828503fe27ba3d6c6490d3e247c3d689a311fe28523d6c7ad127123fe2fb86c10d3e1ec412d8981125a24cc4ef8f3b10d623fc1d781ff0c26126c142491f8c921a7c3d88015005a251c4de899f13a226fc4e483af240607fc2fb825d060224cc4988a2f1e7621ac43f88ef2b9a184ca1482812f3e62ac18f84130486055c6a6926291ab192434f88d5139e286448f94172c9a0e4c4f1491f8d56247c1c589fb04ca28141d289de923f28644e786c111aa192434f87c127a224ac49b8759100226ec8f3891f140a264450e491f8d5601cc01b803b04ca0ab4172891f147a4decb7b899294331d143a38a0a939f00544e685c7139d272600a8039007a1d643b089d52b7e272246ac01511aa0f441e389c091ab005446a89bf13820f344b992d5217123561e583d5140a25f496a88d4941b097c66a4901806e00f44808a528c9319249a94a0b91a227ca310c6a50c4126468f3801525a64a9436097b30ec2264412f83930fb5264650c8a0d25ee282c2e88a10923f4ea448f875f2f665f6c4be491fa752296c4c892f7123e17744c34a5b8bc217a454492f714b5188601d803d0c4126a635486ab135129a601e8a4b09322aaa530c6a900cd297e0a58342932f29f450f92d5132d29761d1895694b31a9c40d4a3ba8163d443094a13807200dc501d0bf212127ae01e8a4b156527963b386570f4126ee4dd8a710b8e29b24ddc5cd0bb22a1a4d7c3b1129d262e1df901c9303480c3e0839d13bd25961e3952692bf01049d3495d83fe60ea48fd3a91301155e1359441060e4b0c11587752cce155a485c1ff203d2406bba8a650bba2a32324c037007a5dd432448e180e600e401e80770a9e545c2aa401580ea01cc03880770029234601d803d0eaa18923ecca91007a00e4adf87d9150123062fb8a3a916b07fc80e46258d4a18923c0c5830eba1e02429c1b120a120c61c998128e571c743958554905f05ec0ba897885ef425cb9b9100856f285420b8a1e802b5814b0382b7010a0bdc45a80db002a20c4b7f8a8115221f662e18aa4802b0adc04282f7116a230400a464581b61b5c1f182df05b21a4c11590b6802b1ec406d86d707c6005401d803d2dfe2344115844d216e13d4429867f0d1e11f4345848909fe0b7c9a982e5151e1bd437b862311921a6c322882f03fe1f6447088e504ba15bc943926f06f205c40f583bf03ba1d4c3e783410e76169c28f890104fe02a44b285cd12bd2406433886d258e22f42d284ab01522582472c5f71202219c9be48e187160e841ca91f714091f663ec918091a3036c1f180152cce0b6434990b7259e1bd4a6046458c8a26aa464cd8914e9230617b88b501b60adc04296052c0e20c6418884e916b0adc0428649056e0214b7f8a69154a171454846498c922a1c2e88a5a90634ea40c8482f940220964f885c713dd206e3f7984e8c93171c2ee8a5e8c8b26e42cec5cd135d137ea14839509bd105e3a8975c85ef0adc04296ff05ee2a444c385d5150d0bde15b808505ee5bfc4cd85c915490bde2f085c713150adeb7f8047009a0bdc15b8a6b2442105454a83e32c1e172455442b7809a5bfc17b804b056e583c1f19275150a175c54a44158096011c349868705c50bde17b8415082e29642ec8a5c882f178c2ee8a6e882b013402580490eee15f439c834d07c610542f085e914b910564c185dd13110bde026804b008e012436b885305c60f8c17b87772bbd0bde17b85e70bc229ba17bc9850bb2262215bc5df1529087e304965d082d086607d84eb0a3907be233981083c7020c21e822c83ab0614187922c839b00bc01f8acc818b02cc65d83c5196d02ce1e983cd196502c63db932680ff14d42a3873a809f0a349ed400d8b8a2ce2004c0b1001a3aec004803701ce1ca4390932303d60794953808100fe059433a817d11c21e94379804e8163003400480e7000217fc3028ed701623b3c07680f31cfe3b0c0478cab122e3b04a298ebe8163003475d80090162130456794588163003475d80e7254e215202dc2f70001003602d800d01ce000420887350e424a9c2a9405b90620032027cd2f1d1203b47b0400d8012039c00087290e6a1cdc2ff8605039a02cc004821f039a3b74087800d0e6a1cdc09180e7003e48c43de804f1dea03ac74181d51dde006406280b11de607bc00088251e0e100c05d849500b2017402d94f13015) (ReplayFast.packedGroup 6 0xee63558259002a2764039803700760c5450f8265055a497488d43158602574c6c798148073005401d827505d207fc9b6916e802309640168015007a292c0088ad113b22acc51f87ed057a019c35589b7058e0f6c50f4011807a292c12c801500220c5401c87ed057a019c35489a9149e271416383db141100e601e80392b7e00b401b8a572eea3d0c552431584b200b45228a270fda2982008c69f0e9e00f45258259005a00543b5801113b627444e087ed057a0e94033955307821aac4df899f0602549c0ff921f1121004601e8a4b04b201cc0388011001e0c543f694db00ce554c3558927077207a40c48a1312b2255c4b482c7129d0c6643791fa84b31a9c12c83190e0512168cc902704fa45e218cc7eb0631096612c9539063112063e786b5076d096612c848506320f6c24045f387c20af2242c3190fd2536c18c87e9090a1d2c3db8077076e1ad425887ce890b01cc03881e9001e005406e838b007200dc0088013007601d4116848107820624242897912ee252c4be89731232487c891889d130e05ec87a90f70c22422a242c00f002206240098075002a08b4039807103d20c643f484850be6255c507882f220517ce039807103d2003c00a80dd0c5a17cc516462d878201cc03881e9001e005406e8039006e00ec2f98961139a4fcc0b99123243e43d487b908b113a184615c93708be700e401d817f21ea422c82b831721f60cac2cec1bb218112164f885c913dd120615e831888ff1d24a0c4319805a280418c87ef005a29144b583a300e601c40f58319007200dc03a8acb06c60d4484790092266068c20bc7cd22750c66016807300e201d418a8acb140229141b1835103d644fa18ac02d0fb10c463d98676858b065488542b786320c5c814402d8b3a0adc51f82c5056e00b40398039006e00ec03a8311071609dc13d82171fee278c1b1831520350c4620b82b7146a00b418887ef13c607fc12c803b00e601c40f5911c86230adc4f18417056e28d401681ff207a2882162c2b7005a0b141c58311082e085c4128275002a01cc01c803b00ea4db451a836303fe45bc18a909c86231674162935100590b1615b859d058a28fa181c30128fd0b1615b89cf005a096c36087b10d4e105c13a8015006e00ec01e936d13c628d434e81ff11ca45c48bc901922ea11f43e6849b1d090ade15b802d00e601c403a8077058a0e9c4aa42c5939e0f2c01682c50eb25ecc174920c858b0adc4fc859d139e0adc1e5802d05d20b14bd989fd128a20044f08216858b0adc2ce89fd0ebe0adc0168275002a1a9c16287ef2a7a27da162c9f9056f00b413a801526da273c17483cb04b61b042ce87b100760e8449d82b70ebe0b143db84170d4e0c0c5578abf0d3a0b1c0ff86010d8a239450e917122e611f41b9869486071a9c20b8275002a4db401d87ef2a7a45e40ff8aaa858b2b2456089eb09325a6410a886710e20c4215bc9cf005a0e8417483cb241a5eca016c9cf0b3a00b415b83030d4e0b144d6970113f60b941328a1d13be28143ac83cb06a25ecc4a2880114ba0fda162c9cf056e0b144d089b506021d64a3f8397129d0b164e782b7058a278c51e83010eb251fc1cb8958858b16744e7802d056e0c0c3539701006e00ecb818417007a0b144f989f90eb25ecc4a0847f0dee133c4f39809090627ba23fc02d139e167415b955506050b1617289cf07a200b415b86c1060233441c695d306a251fc44a87570ec21d7c9338a7b157e0b14939821526c64a8437986f514ca13748e14303936e2b24b8086ab05ca27ec51f826513fa0bd450f42b7805a167410b89b72e021aac03389fb147e1bcc37b82b704ca287a15bc2170b3a27f44e7825f07a21b042ce8301071a574ca3f88950eae1d7c9338a551581085e353874b0f5900b64e7859d071600b44db86ab042e2b245518a3f056e27f4180947f0ec21d7c53e8ac125ee2ad215bc9cf07960e2c2ce80370076287c13282ad05ca0fec44e91e72f4217543b08996842f1aac1c589cf0b3a00dc01d8759042e287c1328a3f055a27f41e597b305ca0d4498942178eb20e2c4e7859d26f251fa016c8d5005a085c12cc7cd0f96238210bc3b50716273c10b82e504b2287450289df0eb20d441e593132f41096617289cf0d820f4412f948d04b20c04a3f875907f628f212cc9cf04be1b041e8948d07f6278a10bc6a7082e273c360803700760ab49b382590c7e085c15b89e312a627e43ac954113dd0ade4e786c107a21f6c475948d00720c04a3f87050eb22abc51e83f9056e40f484d42b7862e60144804217939e167450e8a05056e277c3ac874106a2246c3bf402d91aa0ed435387b70716273c01b803b00ee1d2c40d87ef096200b45fc8a050ebe0f2cbd98943128a1ffc400876b042e0b94156868907f20b9437f84ff0b4e0d3c3d2857f0be6284210bc9cf07962aea016c0770f6e1a9c46a881b0fde12c420b838b006e00ec23f82ad2ca218fc2df8039007a23fc01687610ebe56fc53b402d939e0f44360825f29121f6c475802d2f4251fc4a0870b06024be44f3894913e627dc24284810c2218b410b830288ff273c12f83d100ee1edc353881b0fde12c4175841707161b0401b803d051611fc36497750d2a23fc23e948888ff0b944e7825f07a21fbc353881b082e1edc36085bf11fe522423e86950dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cc1e499b801e60c24cbc00f2821264e00794949323003cba5498f801e5b224c5c00f1ef514160078504930f003c9814981801e4f7a4bec00f27b925e6007921892ef003ca074915801e24524b9c00f272125c6007939292d7003c9054969801e4e52206c00f0819258600789c292b3003c503490d801e24324abc00f25552556007928e8a53003c2944953801e4a224a8c00f2481253e007923c8057003c0154085801e02124a5c7bb0319252681d827922fd251e1ba83ba928b1d1496d49438f725ee24a0c00f0e660c3c1868265282115ee007857a927356d43e8492d82a604d248fc4dd0bda06ec28391f32c39246e3b7989a805b1184016421f847a087a008c301002110263ba8408920300ccc4c4637878618da47fc7b330fd0a66355829887ab1eec9f440b387aa02ca0bec47702f923c63a398aa8a131a8428440ab8b5a02aa404c7d71011129e30284a68a27122428948e58dae6202256c5b1095919ae07d866a9033114c40c48e18752509a2abc3d70aad10fe362843e91bb0c2cbaa48d5838655aa468c6c92d0522be1809814912f1d1cb244891ae5244ba438c00f08f20954503486f8c2e18cc9cb482f837605440858563000e4c82016c5ef005920968a981bf20c91b7636e83b307560ec4634481b873e4dca3ffc7fd23fa0c04a87866d06cd1f6e92b807e8fab1d2c3ea44df8a4e163c26f47d9a026457c3d8c4a122ad13de96f8f290a221aa424486c90c0618040009635082213dcbba95711a020bccaf04595801e4b7c79482550a221b24244920f09e65e0407c846d247a1c8439a87290cea165494d85768f5f4b7c79482550a221aa436484892dfa132c07f841100024a7cbc482fc8f5b2fd45f685b517f91e8e0079495255d14769c380e301be147404c86cb2d111db626b88092f16171462346e5801e588a009c013175238ac2d88dcc8027004c2dd85af17151b76a34946b15dd001e41188a70196001c218469d8806114c20c4677805e03a43fd466b89d6037a31dd4eb01760a7cafc462f8a4e1da49aa46238686508c1a3462181b61b5c1ee93c48c37539ca6984cd055a186486e45e98bc617a461744df8e9e154224dc49b1c8616dc5d6449b8b6a16ec5cc42858ed21d3caaf4201872a097418081ff0e921a74499893112563cec435887f243e184c140979f050a62ac18f836d08be08fc0ca8157040110be3a4839504ba137c47883f1085d0ee60078733260e4b421b1c38f2a4e0d44a6342cd8046009c0c84259a2a60fc489f40c78d6e099c05a82ac80ef1dac9a6407582aa04da039c89725f6237449b85a50cd61f12038c6b50552186c1574067a58e487c915403d801e021498882550f4500ee00781070a0a4c443d140398d4a19749fd4037889252e4226862f09f100b60ac855d0376161c99a890e802b003c024934480272d942d98db880231d1c1cc97e6801f004412c800f13fa1ebc00a89bd13c600b4500803d002627e452587ed0cae27cc03389f70e8a1aa435586e90d7a279c4d0825b05d20ea4b86863b09364672009c00f04b227f400986991415004e01b82e5001e278c00a89bd0026277c1e1825913fa0e4c95e84f0806f004c12c803707765c0201bc00f13c600544de801313be0f0c12c89fd0e7e4aec4d0401384b2003c4fe873f0022004c0168a010d8e00544de89e3007224cc498926711de554c1ed86f30dca27c401b929d134227b412d82e92ee257544bb940513d100e600789e304b227f49ea89a10d5609944fd838b10ea282a008c259001e00444fe401384b2003c4fe863f0023004c4f9802d14021b1c00a89bd30c225dc00888751256487c95889df23da27ba008c00f13c6096497a89fc801f0964016801500e601c403a807700220d8c00789db15a22b2c5228351074a00ec31f8013262e00e443a89b9125624dc355921f1002574c511803705ca0ffa01dc02d159600ec55c86210cee004a01dc259005a2b4452283a506a21d1c00a89db007221d44dc893112561aac477921f0efe574c3ae8a23150200dc96a82e513360f24329400f80220ee4007803b11a228d201dc6230c7e01d403b86070cce031c50295530de61b9401b89a5115e2a6a01bc03700760b32063c76d018d188eab18a050ee2004c51a80c78d3200544e0964d0d8e0f043f34013807600f4311400f807600f40638623002201d403983630772003c36e8013002a08b44ea8aaf0d321eb450e83c32c991eb63b883db269d1b7600a89d5074a1b1c3108aaf10ea24ac90f95d325622872063c011002a01d403983630772003c4ea83a5006e00ec31f88d1155e21a443a89b512561aac90f95d3143a0994aa986f30559003e1d2807500ee0d44007860710ea24dc40080c70cce0fe41e094e0818f0d44007807300e261840f49360801f00ec01e800f0c460d441d286c72ee200544e8807300e207a44c783c9226a0fe444f91fd2ba60f6c50a400f802a003c46889d0801f1d1c1a886c72ee200540398071006e003c01e80dd03d219dc310898f079244dc89f90092576416c37880c7143644e233bc07500ee234433343b984b20ee44688ab28c230b9466843b9802209645648a3f06a21d0c03a807306c600544ec8039136e0ee43088a1f071a18b61e197628c23096400a89d9147e00e44db86ab006e00ec01e8265055a554c379903d2279) (ReplayFast.packedGroup 6 0xdc72583450b86383c2e28ded0b9231740a592d517f21d4c3db8777003a1a9c114941a848b0914b9542298eee2b1c00e873906160c242be8d31132e1104bd6899304ce32a201bc345006e171c2e28fed0b9230b46c092d51a9e0bd46c082b505061dd421f82291bde4b546a783c316f205ecb8f921f113a0fe41a88d0c84531a9c3db87ef042e08a452c42f587222de2160c7b70d8a4ae2141d2d51a9e36046f885ab027e09ce1c9971f25f601cc49b87090f8504fe0bd8b78806f0d142e385c50b92170c00e8099187600dc1398d8a817b627c4c94037803a026461d8225081e10f43ba86cf2e6213bc3088085027e053c6da85a91b1600dc1418c8f05d20bd47b491a721b202f4160813b0ef225843f791a5107a4644709888b11c6090c1ad864b0ca2104c51d42f5803a026461d8d8b191e0bd417486cf0c2212c47ac9199017a1fbc2e044b19a5212c2308c5172b0112c66478db50182409c0548b82817b007404c8c3b1b16323c17a82e9044a10f43ba86cf2e621fc435382c10dfa13ac28b8085029e04fc05e86110f9a41ac86b84b12045184683690d9204a12c609d92132c3902f6afc80bc85eb0e9c5c142c18c7e195470488691a290a0e00e8099081e10f401b84ef1b6a16a411284430eea1b3cb9886ab05061bfc37d97d11db213ac3198e09010a33dc00e869504ce264c3084283803a02646da85a91b1600dc35584ef0d9e49146aa82c11c2208943f887b70d2a098c1338282844b089432d979a85071dd43679731081e110c4c987b7003a026421e803709de0a0c27c977701aa22bc04242838f6e362c28b80851a2a574c3a1835111260a0c45742c18786239c3f78e130d3e2392114c4b12a7900de3ba86db05ca007404c8d8b09de103c221843d0d9e0b04114979b09321bd43748e11006e477c9228d1505ea3552160c7750db613bc00e82b5013236d42d4840f08861b3cb9882c10c6e00ac06c84f90a2e1bbc17e826711ae1a5231bc7750db6007415a80991b1613bc36781450c6e0bf435592450ca6355246bc7b7267518de06a86368db7095412393628ca70b9400e809911d6362a160c2e5003a02646c584ef1b6a1dd436786f30dee1bb49b184f9042a030cbc192451aaa097c1e182c110e6235c8fe86da89df007404c840f0eea1b3cb98869309ca13bc329936325c208a417289571b1623ac6aa8185250d23ae1e18b83072234541fdc3fb26ba246231bc10305f6075c6478171030a18dc6aa48af9b6a16a4704869b115e384473d87ef07820f647098d5511cb004468a48af803a1de43f887530a521cea329c7750d9e5cc420784430922264c277868f003a02646da85a90c66195c32a8e090c22384431f86930d1e120c2d4801d1b16194c0a2895703f607f4c1d98071c2623ac3a992c7243e1cec28f85a502e24a1c6aa825f0db75a745c14653ac1a0d22308c69b003a04fc1a6834907820f640b58d551a2a075c0088e130ea65c3a207c01d056a02643ba86cf2e625cec4fa8d87153e092c30886570caa19647088e09304a36d42d484830d36103c347848f12ae547c4c981452962345432996af1336362c09887530246384c0b8818525e63552329c1450d2619fc31f86f50a2e02146c5813110d2048c64794a10559103ec128db50d361d0431f8a9f09fa13cc06a84ff0de20214479813f0822103c01589930262048c0e195e722d20d1c2e0816f0c8b1d4c2a946118d9e2a7c4fa87752e6214a204cc7750d9e5cc49508447285608a41fb873112e612449ec84fd01321b6a1fbd42b2542092c11484470eea1b3cb9889a10ae65fe40a4816312ae26b427e43458b8a17242e385c3068a1dd41b686cf2e620fdc6668bd72542111c0a58229153e25cc2be43f78d9e53040f3822b2586110c61d83e30c8a036c47286f509f10db62e285c90b8e3fb46168a6b198e0f8c0a581e704561b44a1c84451326035cbe9434599ba383c5638c5d0af637b2144c0a902f660e41b6428391de21fc45781fd007249f4708863f0caa5c5a139c4890a224b3c666920f01b2030c36484f30a261aa4542801d088610f43ba899304e6323c9228d550506384c3db968b04c600ac0a282890c66196c1a68349010a0d3c0b783fd1a2a184437f42898f6e5a2c28884890d521b2437e875305120a34b3496fd24965dd2141c3c307260a0c10a86330dfa0b9416088730ffe3452141c7bd0eea2a1424c93630fe2195432d86ff1c1202141728653027e61a2139c4890a224b3c66682731c260a0c6fe427384ea483c06c8a85091214443ba92cf199a00743db968b068a355413983c3045212649b18e110caa3824b4d8d14868b1b24244851109e6110c90780d90a2609bc4da802a8507483c06c86c909121444279851304b626cc542801d07521a842d58909126624dc435926710020a0c051977524ca10143ba8993068a0f0c6aa87bb136a5a2c137802a868b030c1fb82c1069e08541a481d3068926d60c2830f07b21dd40a28347264607624d9c48905d25e7466648bb8d4621ac45d80a9244926c6294840e935f1d1c4d7470b87260f1c93f893d23fa1ff43e1870b240d26be019803107325f72094cb5d0156386a007c00f025126b600793149103003c4404647801e191a4d5c00f314926a600792b2934b003c6e149a3801e48424d0c00f28ad1876007861c933f)) (q (ReplayFast.packedGroup 6 0x1edc2e0853d2801063e398872702be05b42bb413f8d1e1a1409f85cd0b8e078c0c7814b1012256427c41e38f721a3c34287bb13c216542b792cf09f233240e5934a831f04fc2e885c70baa1cc4393868f0d0a15f42bb816d08d6078c0c784f910123f6c0f48fad078e606a0f4c7b70f561ee4342867d07820f8cc0d87f119820e4c3cc86c104be5234976418f88d605b439980f7031e07a20f1c7330d1e1a143dd8d4b17e613e40c7c1cb01ee49e44a892ae827f1ee439987270d1e1a143dd813f13da35842e485c517fe353c0a584f309f20b7c21d8347069a03dc522413f8f72078c7d682df118a0db40e28ee9031e171409f418f83c63eb416f88c506da07247688f8b0ab20714774810f027a20dc42181cb1d2a02343dc87270f6e38bc0c185b9073e3f4c7c88fdb031e5712462c7b90d210b7e3dc868f0d0a13e40e580f7133638c439887271189078e3dc87330e4e1a3c342867d0e3e0f0416f84f309f203dc52792cf038e0d1c1a6816b049225444d2894f03c6119c21d8fcf1fae07c47db9215290e3cc43048e08949f1a3c34282df09f203dc27983c10f721ccc393899b087625641a3834d148b05ac4a8495981ee4ba216fc7b905be0db4348c5c931210db63dc8a4485bf3e2c39387330782298c3dc87310d221a1493c814b255e05ac2be8577049211ac4d2895927da03dc7b182df045a3a5415d862706da5cf2522c76d185928fe22d9338947b19ec34584ce947317bc7884a3589b6593ca818818945f28bc51a82410466462251aca2f230608dc8c94a2f846a090c11f9184945b462c1199194944f058c4d244fb8abe574427d8436944731d458d8aef071e2c72429c19703363fd2001c2b9000520be270882e8b3b16740da88528b3b167482b445588aa13644174a2182aa53624a4c9491442412424f90409443128425191d49293474c82184a523ad21de0f2876507ce21da242c48527362522162c2c5204d287e5a48a1d8b862d2a50dc5c716f5286620e802a942b472ca9e476791020f5230ec7ed0c390d6e3b3835a942705ac08286e487731cdc1dc4a118f9a440a4d6c04713590a461488a0f83e6082a506c46101a1282e00f814501b928260ab83171c81281e25f810108de059425e94eb2b3e0214011820916812816080846f2c510fee1e1838d07f528068aa84a5202127f633d87ce93f7055c84149f9946e2ffa4fbc7d713de273e4e78c9093eb2df44f9c5d9170927c666585d9199d27be4f785c70b9a322a4f7cc990b86323a4f6cd550b8635824f5c195212527a607c808493cf278c57197ef17e9278e4f190771675278e0b9817f170927864cd89bf18a2381c2ed8e1c93bf1864a9949db8092012c1a149d9aace077c0ec80f701092756025824b010927462a09524939f176464649cdab7e07bc31749c9938a171c2e68d0e938b345c2ec8d109387349c4e0cd1d0b8634524dfc9bd2f5e30f24dec5e12f8526ee2ec85dd16d526e680691410342424a4dbc27d136b182443449b38ed2063a188c39b0621266e4cd85d50b9e17246fe499b9336268662385c31875266e2e685c7185d16567f68594901320242e385d5184123ceb029607032116566d08f431c390c4612e86a306210b5616a93870d2913de2ca84f72fd923ae3ac986691c70e5c18148d78eb223261e588c8913b18fcc334869993621a465385c7192521a664088e30fd6227465288eb18ca2bfc43483ab03560f240f283bf2281227644e88d691d72274b638c78913b238c44e8c9291cf079487f48e5a98e510a471cc9b0ee21f8c1f38bbb0b92324a46bc3db18f122be12f83d106d50d9e180838d06cd227664087eb2c7e326c6528ca30b560e4c39f87c31256019c434d8611775206e39d854d102f1044000480da3de4f9ca21442f860210ba1c1c30f030a0e0a3ffc92b25cd1c66368826b07ae08aca20855725de025c171470987520974406400b80160872374c45d08311b6e85b83e30d26255c11396668da70c0446046cf8b9a171c6fd465b8caa5f2a329c5cd0bb2386a1b4c22b06d119461e3927f23fe510a31bc10105221546afc965a89df00bc07792e289630104a7484572749110e1c394f90e6e0c3c4cb443f87321ffa21ec7e92691104e08781ad0305103e20792d50ebe1d846fb85c71c01103e3af8c410b8e312a1fac1250aa1032612196a8800b1ac49fd40038466535c41080c90006001440b43698d9e361c22180db07c60b8c1368269132600ac0a29720843311a410c435b8e96195c473955b2e624c743d0847502de00ea1a2c71906d10bd61da92df1e5209549ba82fc84e705ec2d9881a8453149c1fb40378b92171401b96ff04521b34bb892b105ea2f246018bef154230ac2d5827302f62b7217ac6cd2ee218043b885c90b86026417a89d718710bd62e485c32dfe1b34bb8860101322f2c9588bf1180a16ac139817b15bd08a601b96ff0ee217142e482290da64a443c792b117a230345fc87eb18b616ac139817b15cd0a0ebc891008453618461340378b8e00dc6d280370b86171c70785c918ba4b545fc8345045239342d5827302f62e9a114c345006e170c2e38e0f0b92317496a8bf90786097c2e28ded04521a9c3f7821707164b545fc8777158e2e9c0bd836b243e227414182e507ea0d3c9b5428394561b2437d8ed9135225848b542298b8e) (q (ReplayFast.packedGroup 6 0x3fd2248caab21290826248966c800b0824002488f8062223a617c02103ee47aa613d1010362432a60dd103036243325f6c0fb2785249eaeb9168884b249c2124a9781222a5a5accb5921352fae07680f320dd2f1ea5081d69513459c5449098977751dc8b444ef88b213ba5d4c2d524692e7624087530775120624083ba96eb08ec11a916c96e305b49804b679fde3ff4001900496bb128c24f900e96b306948a54b3f86262c7258ad13120ca43340019126961f0bac0904571a0f215c48c74aff834a066487e4ae7978e2fac608889717b51ade35b82930d2929860239507011e2982572c195032e40ea56fc6b7055d2afe55f8a22874f31d41d38c66959303ac5644ad18e961f4a168c2d124d126d64da9130955b2ab48a34acf8a8e2402546c06f00d6166a091c72d024529ae09482f6947f0a6cb6945af847628fa07cc5af14d6306c2d58c16807b03e401e435f82520d7a29fca8d0a7e14c429e8a3d0e752a3602d8a8c959b4ac40c64a6dad0e42d40c5895714d906e686581b920c52b2e895900703424232564c15300052b1e0e795e2814312340504ac3833e069c8014ac1a5620ef255fc39107560e9c63d4abb8cf61a2c2654ab987e244aa55bc67b0d16134a55ac6dd160a0e845974ab392aa28644d84aaf86720b8a1afcb5d06be2e12094c0ab025216ec2d98db694c31cdc39a8a6094af065c8804593adfe164a528c29d236108f65288a5722de08f48c94a0387620e8c1cb8d4290a7280c429976b2115020e04194dc84ab09544f44aada026066c8804aaba022068c8af41afa196453c0d79100954b05bc74e859a951744bc545908c954748dca0e83ba856319ec34682b095374ac41dd4a9982420dd4bef429f851a0a7c34a4a9782260642548d725031919e633c97cc89272a442498ff5034e425a249c1a50926404a548d00b09264242547c3e103b90a8e14782a2951b52f4266490182d24eb23c2c31712011e0e04895fa8e0b1e0c38287849517068c8034a8983464052543c25d235d0a96152965e950319fcb974a65adfe0f9c53249b1936200aa53ec7992c6529eea32824d052a4f3c39d4a778d5a5ae253ac031006a00bc7fc4a53ac6252cc5294a399472420c0a9908e94a3295c5284a7180020aa47318f571ed626dc7904a6d812e13e22d7cc19187a16bc6274a6b8b5216d46224a698d02624a532c7710c452986091895287d35bfc3b883e90f1e4a8a52ecbe106a2310a1f4c0f5011e0fa4a474a5ba3ea561492f444d89ea123c226437186e21cea52bc241047208fc517917c94a328bc5284a538c0a1cea517c22f2b0e28ba528c23b048645da40ec27710d119de33b881d28e1293e02582470109291622d94de9473055c0a890c4944f116c20c49e9808e27a2512c04b010921160d8884493f727ec07880ed1fdd27ee80880e920c110a6237842889534a142544429820210a24e4c15313f526d64da914a93871b44b9849b587e644fa45fc4bf29251eae026846701091d2613c89b48cfb03ac0778fee8a27042c09c44d9a79a1124205855487d30fa40704429ac0a3b1a022c0450851106e2d585b9171d074e3549840827f1edc3dd868f0f7204fc78e8f0d147217b478a85c10a8214f424a8ea11e0a116c0e98ebd02a2042c26c867d0b8e17244878837105622ac095812d0836144c51287491f1627844f68e13259e05ec1808699199a097c45f467d89b204fc78685ed1e2a28e43db85411d42074c75e810b02a214f4782845b0b82125478e87b90d1e1eec33e85d5121e20dc41588ab025604b420d85131f1627846fd8d51259e0ec434c86491991144e3dc87b70a2519f63dc87b71bfa144e2c787f089b304fc3db8f0d0bda3c542e0868f0cfa28e429e84cf1e3a1ee434287bb0ab217342e188c51f1627b471784f9073e023c3d58efc83a704fc78685ed1e2a28e43db853d1e0a1704347867d099e3c743dc86850f761c7c4e181d30ab217342e18f8b13c227b471784f309f2144c1cf81e3011e289c77e8799220a48e478c8e230c123bc20e9c9c3027e3c342f68f1514721edc29e8f050b8212543dc868f0d0a1eec0e985c70b8a5764784856b1f1627b427c817b2c2a3b7a0e9c13f1e1a28e43dc868f0d0a074c6fe856b09e63c2426c8de283a704fc78685ed1e2a28e43db853d1e0a170424a87b90d1e1a143dd85d12bb23c242b58f8b13c2354427c92cf03a633241e88f00938704fc7868a390f721a3c34288c513862e3c5bd85d10ad613cc5b649c38f7204fc4628f0d14721a3c34285c70b8a2de4b608b82918b1734421c5c3171d1eae05c836c885b27244e141e9921e5154a5b41e388d615ac0b1859a827f568c0f1813f03d210b43dc87310d1e1a1433e871f0f6e1fc437e86570cca27842ca84f30c2249949fe894e885b1ee4393868f0d0a1c7c3db87f10de61e9c486804709f23e2a0f4c13f03c61ee4347868513c2165427c91cd0396071ca65879d0e661c9c1a3413f827e07a40f187b90e4e1a3c342871f0bde27842ca8fe3035613cc27c91cd02da150429e804d01ee071ca658eb91f822cfc042803d1db6116c1178f6f00820544079842c83c707940a587310e4e04fc2bb87ab03d2078c95347ab8e4e1cc42bb956506d910eeb2c944c86db1ee4342867d0f6e1fc43cc86fc85bf559437e41e98bda3fa20f1c68f0cfa) (ReplayFast.packedGroup 6 0x37c497046798cfe1a1c37e444d8d9213e497086570899153e2a7846f27ed185e9e6924d2b750aa633c82a928421aacbf4861724be07c4be892969c4f11cc4ea4e2582aa05648434e218d021a2437e4ab98bde4582423c1b1036e43221f6c3ed22822ae489944138826211caf74e1f989e16cc61e4df593e233626f8c46d09e906e60dc914e9b5b36b47214defa016067487e4ded8eba381a6f5c07b041d126e24d8dc6853f041c14f463b820237aca75429f8c760a7c6f5d3db069537860e9815d19b9283e8fa8a0f2ccd1c9e38f87270f4d2d665ac91689bbf1e443c3873a9bb70404a504dd984560d0a6ebd1f72a393736c1f957a998f1a84663442f90aa10ba6afcc571abd372e2e698a28da71ed43694c6998ea51bc6344dc39b86451a6e4cbff071e2f02217c4e3085d36ee6dd91689b5f5dec6ce8b4d1b270ec467a4c838d721c26350870886530ca46b84abf8dba2d5464183ad19f1109655f84249abf458c2f7915e8a37146c28c80849a8f0204a4b43f384c600aa1f7d4af1ae10fb61f983ef07da44a21f9d13507e644b262bc5eb0bda4572217cc57085e451a367c7f1238d10be367842f193f327c6ce8c7f07662d32217c42f25962782367cc57228e1b3c4fa83b10859315e1af842f18ae350e46d859498af1eec132860dad161652217cd47228e10bc30689c79686350c1d18cec8c1b271c2178d470c1a451a367c6cf18ae384a306c60d2e0a364a306c5c70c19351e21789c71b5e357c2d68d469b5f271c6d785eb2289370e8a285f12285315e2e18c569b5f271c21788311b5d36ee2f591649b5f364c2d68b54885f271c21791471b5e36ec1d2892f163536ee6a285c71a7136be2178daf0726451a6d7c42f228e0e7c5ab839f1747171c5a5442f8b7216ac5d18b8e840308042174ba38b5617345d149c79ad2451c69e8dad138e36ea6d6cdaf1c39271e6d68d691b860d7c4f08595241e548c06d8e15138e333a6e1c5b30bb22df26d7c5b3173136b66d68dae9b77355c2d98b3a9b5f1fc48a54dadaf7a35b26d5c56f1ad535a66b497932fea34ea6b4cd691a4a0e346ce4da581f6609a68ac6df1a29368e35592ac89ab1354a214da18cfe1a1c37f4d99818e2aca6c7d5e1017e53ac04a84f89b13170453295e1241d29962e0853d2ee91b36bb8814b0d9a29926c0cd8d0b6636726bfcd271ad633641a88743062935e64ab86109a9f32e467a8d9f2fb234ea6a6c34b0dfd351e5a185ab16710dde05b851b06ed34d66e385b11c3934ce6e380a9194129a6c2186ae9123413c15c90a28d5f224489d46938d5e5ae2269c6a90d2609c453484d30a3648c2268c4d10dbe1a52698c001094a127c7384363878a0d8a697c759078e0c04bf891ee8a3b03ec28e4d2d97c630246278c4926ee312a694c16f25d534563758694950307bcbbb92608a7f01ec30d956f150214fa64dc26120f61b2c64d4d0d88f211d437e4d0ba0aa0ae486a4d09a25e03bc8094d0788f211d438044d5912621fc45243778d521352187c047009a13d2186c30d061e0ddc4cb49038906240a682c3bd068f0be417d8084817b02f41a34d018b7250225e2c3c707962f1267bc1dd06ea075a069c6cb01a6507a675cf290f32337635497a499ab0f0cc0f49458c2219fc76c44d589aa1bfa47fc9450d3223fc4994cd18092075a3f0c2bb0fc1332e2088a3a998f1a64434463d9266080431e4cc597d23a8c5ec403d808e00f2661c68f2ed9038624680e086e302c41b883ba998306d482f4cbb98e2330a65bc14b03c90b1616290a68f0b422487090f321a2435422d8784800f243c003883a99672fcc2e28bee879f20241e74add95ba2de42ea8b6e99630464a284caba96e20a4289c8350a2532a64c983468bbf32a45b785df170932a62e485d316d920264048ca7973217845c248098b9217545c7476d8eda5e2c4048c2c92831cdc4a049ab839626aa399c7250e6526f62e389bc8c231b24308435b8d4e0d6a2f4c5dd0bd108c6118948495db0544a7d451382a2144a358c79f2c6d0b0630082c08d2308c4a2346618d926092002c661000900ee23a803a8c371ac430d43cf95c22bb42e38ae2818b5e2c40486908167031405983cf0792351235bd5f90d6d32960ee96c3023200aa651d3432c2d32766cf8d7f0bba36324fec72113f92a06a598a809937275416d425984b244c2587d25f055928be3db83b5161e064211eca2f047932563dd941499273ff40d1908299031eec1bc86470e7531ee7f781a32095319e6338c798b8a17446ca4c7198e217442e38cc098e3334c2e28cc698cb31946388b790b8e2db2638c5c50ba22e3a637cb57168e17445a64c67b0363602632cb9916de17745c24b15a26241940758b14882702342094c5b812259c41da81908d6f1adc9184c578d9e38ba0fdc69303f6255a399c7330e6e24024f7c9f713de32824ddc04d005614a420285548007432c83180032249178e62b89bb16da178c5bd4c5797062e3c2eb8b78987337d46c4988f1c6d2d76a4792a32c2e578424487f895ff180c300868b0d064bf2500cdc71b6e17646d947d98fb22d745004a1b93265d4a4fac9f5118b2e644628b8293eb27d44628a1a94af30e452b9097033e422a52bcc3915fe295a61cd09115fe451a555d0cf09251ec63d8901285ef0bdc55590030346422a555c19d0332)))) (q (q (ReplayFast.packedGroup 6 0xb84aa494a10b2a1b24166985b13721adc31a433d80360b8454680830f5e1edc353833d0c8e06141da837b08fa0bf427cc59509cf265c113862088fb1ebc19e957300362a94170818518b60dd41bd8a8d0c8e19fc23e8d6d1516293c8a6447d8d4e1edc17085bf0f9a341c2cd816313d21b2437f869509ce33da19ec7af0d4e1d4c19e866503a211f43e786f70de6165427ac2cd09ea13e43ba8d5a88fb19943d7801b067a1d4c170808307be14f42df8d6d0b2a1b241f186a70f6e0e2c0b8857f05fa0a541758625153229443ba847d1b56280461c8df5085a1a6c69783012d3e38f2332c7af067a27ac35387530f9e1b8437b86650b2a0b34c2d86a70f6e006c33f86b715fe18d4bef8113229927ae3d7833d0cfe1f344f582f3076d1ade06d8ca52f9e078c54f433d8f5e1a9c00d87530f6e05c41ef857f0d6e0f0419e85950d9234342cd816900b62a646d58d6d101b1d5c406842c867b006c3d786b703a22b1c35387530f6e020c33f81ab0f9a341c2cd814f0b2a1b2437f86fb2d262a6419e8b148d6f1ebc35387b700360b845198a65128a016c2ca86c92dfa122435b4a658f5e1a9c00d8a3305c219fca5085950d9234342cd8169229a18d406d930f076d293e1f88a6894671ebc353801b05c219fc2df87cd1a0e166c0b189e92f9e27ae31a915293d3609c96e978e8c6b18d472747af803619fc1bb87f106ea35b44a398530b2a29943d78e56928f341c9dc8258928b32242a281691b42132a1bbc9450cfe0dda4a2c01b0fe10a1e14383428f071d4c2a087cd0f06214a485c789124d0dde01e83768c6b18d4bc28cb48f3f1b2c17996b28f1b1d843af8e008c170bdc3e6885286ef0eec8a5430f8b7633fa103c3b51acd07ee24d8d332d6a40da01ed7ab1b3a0e7c69d403b9be616cc702401bac7e27d4187801b0cfe16642cb87ef042e29643539343147e14c429e8541149600ec9ad8595140230e4364837713de02a401e878d0df2041c10381fb0109081e126890b085900f63a587b7007a081a1bbc2f9068e07ee4f48cd080770c3c52c85310fde165c2cc874b003619fc2ca81fb0e520074305803b15fd07ee364821706ee1a9c3f787b70f3e1cb43c686f9020e293c0fd8e3911e507ee036824d076e06141bd81fb0d291e7e10b874b192a0eda3c1c7b70b7e14c4060961705d6081a332d85301fe5524a50430f8cca006c33f85990b2e16541878783124e03fc3ca89a9068e4b7cb694795a232567a3c1c5c10f063622187c6c90b2e16643c486f715fe0c3c1a38d8911b60d7cb788aad14d634143dd8ace8ccb199400d867f0b32165c2ca879514ca5bf41af8d6d1a7a0eac50091c706ee622c4f7437785f20bec1bb83468f2b433c07f94a10f0744641a3466580361bdc2cc85970b2a0c3c1a38c9f219e0efc6c496fd09b118e687f89eb201916860ed832b03ad00461e1801086db423c804819521f5006e33f85990e9e006c1b687b70fde296435385310b2a3c6c36489450df626a4023820686db27d41b685a10cfe006c2ca8f1b0d92251467585c11c06249a1b6c9f50cfe006c3c4859519d617041af8f1306da3c54567436d86be17043648a6b2c2e363c22686ab0a2e3c54b6d420783b60cfc0eb401b93ea1d3c2cb85990cfe006c3f7821714b24d0c298853d1496081c1b686650b2a25144d4837791e60dd4b61436d8d4e085c3f786fb0d0638e41db42078d4e296410b87ef0f6e50ec175836d30b6081c3c686652eda083c9b242078e0218e4b288da3055a37acc13401b80360ddc64f8795040e1e0c26c4795877e0dde00d867f0d561e541bb8a330f3e59444a382ae946726d46b6494781221d3c38096511bb612fc4a395730aa9251e93795fa86ef1aac2cc8377128e1c04b288615055d251e3cf89a9136a28ca3cad57300361e5433f805b0f06168453e879f06be251c72c4a7d8c7259446d185948f2b17043c1cf290b290db62d0861529761c04b5986830f29006e2cc867f14fa006c64f83bf06da150472d84d986be5ad465c903686db081c24995e12d6a483c2ca42079b12165200dc7890b3229f43a785970cfe3204730836d0f7606140c3801b12020074305864680371aac13282af2d4a1d3c3c18cdd2a4602dc26c801b010a081c55947839bb6585c72a436daae6124c02d80910f0606442aa8121097a0db2730c59914fa396c2e04c818f12166453e879d0e9e0eec33f83752d8632042988e5906be396e66e85949cb31abc6b64e5786be45a21bbc53d06ee170205ed6c30179395622685949b43368453e86788cef00fc33b467f83ea19fa661d151010932e650080a913dd19feab292a701ee0b84226963f0b2906ce1f8823f036518d669d8d9f07a232e227cc4f508d62bfc16694b91ab618d427c867f19853946342868f8d1e13e2727ccd91b3e0f0c6b549b192ae26c2726d0292152065488645afa35647048779113237640e485881530b5d392e70e817b1ad5392687e81b1218d211e42390ff037a4302672cce502fe343a723d05d036a43f2722c235047e461a71ac74f24120c1c71a4a3d8002104451e4e418a524ada71ac9810711206e39087370e6a206a718c23f048246aa715c24f04152ae655c9164995b1c8439487a68ddf022c0468ff285974e1c37786e3059506ce04681b3195937c694b925e92a32544a5c444d889a) (q (ReplayFast.packedGroup 6 0xbccb4a930f30024e041dc8955283a07c40e182ad1a9a0d2c26487f10cf21e6c72c436b8b2a10b46b68df524861d1c3c69276867b00f41328daf06be0dac695832986520cf4495436bad6e165219ed2c7085a35b45008df50e8e49dc3888761250e62746f94329a86e502467f43039a223814354920f2bc20c0cbba8ccb1bfd0c0e2138302861b1aa432985950bb210b49078511091257842678411084e28ec70a43038eaa5ae217ec4890ecd0a2e1ec8307132238d43b58a62844f47142ae90f084470d8452c403d9b5600f400d828b07be088c7038e4b1c3a14846cf82272a920edc7038e1d0a42007419e87b705c2349c6cf86351afe200c0fe8893240a1b4c71b42278722387400e87530f6e371c69a96dd11be213497d91dd2e3e328466c836106dd088e1118391072e33d2111c03d05160f7c19e87530f6e006c18195490b7e0edc17582fd13e20f8cb4a830d2a0a600420a848d23b6089c11185291c822acc2a688a1022604c421189d886070a2c1ef836b076e10b401e86a70f6e0c0c36583e306e605ec2ec83291b0a3234ba883c72d3637fa1b9cd8d1b6e32441e380a91efe5d14818436b807a0a2c1ef833d0ea61edc00d82eb06d60bf44f8836f87c65a54c00930f082a089c06b80db0a52101c2a6436b807a0d84181842c86c31a9c36583e305e64c3cb6280d301b61f34b5997e120f50c0e19e830313e10ca618085d91b66323470084830d4609742fc86b9235d0c3e3da8672861b1dd40f394c113860da4236930d08910a2e01e828b0716085a145c03d0ea600f400d87ef13ca085c353876b0f4a1e841db83610cc60a2c1868aa913520d1c76c8594861b1e344f882fd860610b2145c3e305e6034c64d427389022b42100c729103500f66d5803d0402381413983e31c861d841458d9d07761fc447a428b9a4a472c6ce8e3b0d720c3432842739c8600f466b83d10ec25e8449e91fd06dd080610083c104e60f8c66c825f06e60e7c145892b243e392c1b5428b90ea38dca91849b286e371a100c2731a4e08041ef82731c0e0a2c71e8763073e0c3c71b86a50eaa0bf4498887f11de367c45296cb30cd0bf617e83de861f4ddc6cf42fd9b5a512a100c2730036367c3a7839f1a4e0eec3a382fd040200e432e952303fa35c424d834f2f2a5d3c47842019a4e2a9c71b969710ea080465042fd99b218d444b964d09361a64a918e368517006c139828b07be1cfc19e862715520e7c1878cd92cf20da41be975129824f3439287391c6e18fc2c5869905fa2472187c2731a4e0c04703839f1c9638746d697c10a4201ca145d1cb19b218d46938dad112d09ce194830f0f1a0f0413983e30f1a0f041cf84b705160c04265869f0d3233fca918d1e86530c3c00d83c106520f7c19e847c86531d3c24c865706510df639f975104565ac4c00891d0ffa166a187c39f06fa0c3c1ef833d081609cc1e38d6c84e70f7c39f827288171cfc00d87752ea253040f3822b13861964c008369279a1124205859b126223bc2c5459b90ea1f0435088688b17530431f873d0efe154c1a788a11bb10c3e1be91cb0f1a0a2c13983c7110d09ce1cf94f709960c0433682731a2d0a2e3a3828b1a4233d4a9186b9061e1c2a265d4f727a20c0435c8d2086fb0df43c6839f0c6a12dc1808caf19ea345c360825f2a8112dea3f94f70e8e32ba1bec01b03560df41ef833d08fa0f444f8447d87be1cfc1cf94f7060227121bec4990cae0eec31a839f236646dc2328f810ef21dd4300874f0f4e0d8419794ad1c4a438c856858b266a56aa1b9c3df0e7e09cc70e436f915e0c360bd8e1a85fb1d1446387fd0c1e35943e342e1aa0a1652145c7470e8a347a143c3bb10a5020e06092310c76132425b86a9012a132a00dd86100362df44f98b988037006c170867f050e020c14586a70e061e0c8f2428b8106006c33f847c81070a1c00d82e1151a020c33f837306fa1edc353859505160ed417e8881061a48b2145c67f00360a1c1b9837d076e16543db838b07be0cf42bf82f305d60a2c31a968b06de27c43608d4f24fe24fc47791ef08590dbe19e8e071ad638746e38d271c961484bfd874306020dba05cc6a70f6e28fc05c829b0b7e4d0c04a86f71b9a205c265437d86fa0b845468083147e0a6c1de899f05f90dce143801b0cfe19943dd87cf0d4e0ed435b85950d9234342cd816302d24d6c30586ff03b20dccaed81d68d6f1a9c1708a8d0d6d1f3e332801b0cfe35b43f883d9128d1996143801b0cfe0eec35386650b2a1b24686859b02d21ebe30589128ccb0eec35387b705c22a3433286b7818248c49ed85bf0042007c4a2805b132e1652332c3bb0f6e0b8417582930c1a380c310c6c90b2913d626085c088fb1fc46d7914a86fb1fc44898541124d0dde39f954f28950cf63ac8dec850f006c1708083067a0ddc143926f06f709acbfb428786ee061c0c2801b151a0cf4041867f06f611f435391e50a7a150456585950d9249ec686859b02c605bc143837d055e35b44f782e91be90a1eabc802b050e26c223ec7f11ada341c9dc89b486f7006c17092cb2ce10dde19e83770ea61a9c381859508fa1bdc379837b03a213d223ec67f067a0ddc353801b0b2a1b243a987b702e20f7c2bf8d0d0b3605bc1bd83c11b5635b4c36880d2ed90dee00d83770d4e19fc19e91e50a82) (ReplayFast.packedGroup 6 0x4c40ed8f430d925eec2e189ef19a611f41749017204e5bcc92e41db8262034c00e86a707ba108a069c42d02620b842a6801d073e0e8c0ed8d550512323c0fd8e1106a218b43a987b706c20bcc1f1836f01a62a94953913a83f704c40ed82e10512323c6aa8dfd02f636d42418301073e0e8c10b835b0fde088c7078ccd2d3e1a6c70485c50a621b246ee41db826227b41fd839f07460b8409881db06d21d74c3285c30c2624720edc3fb073e04c417083a30a9a1b2c2b080db0b4a160c1f181fb03b64c3cbeb92a709f2110a2b0c1311e850fee1cf813105c21a9c1ad87ef04460fea298c039052a586a1fdc9ed0f6a0c047a186c90b8638a466987630d7a574c1fd889511260b9497c961b0df6388c31f88c10ac218aa170c42d02620e7c1d185311aaa4a4c70883512a920edc170862d8c5a3332298c39f02624a4c29885a50b061d748f7891d13da170c309d1fd2ba6334a170c01d0f6e0b82298c131003a1edcaa482e1076d04c6216839f0d4e1edc1d181310b8e17342ca833d199214c417e8df88a630f2c1ad955d1bee209c4fb433d94de220419e4423af121054109d55d0fde29643a59441241214c4109433d84d6075427342fd86a2235a098c1310b8e173417e856f19920cf4471835b0ebe37da17ec5cd0b8e0e7c1d182230ade37e417ac75906a20c041e3953b298904c609886130b8e173417e859505ea108a17ec2fd0b29184eb6a81318b1617342e387b705d60b8419e81310b290bf635982fc8c1f2e74af2460d8b6e16b467e45bb84ba1ed4b8c43ad876e085a1adc7ef0d8a0d6a111c21704460eda1cfc39f075a35ec00d85c51b050eb600d85cb073e006c2e18d7c873f1e3c1cf4289875a36d46aa8dfd06020974144428b891e0a2cbba982d0822184c61c45a58b8638b22a6c5b70b5a36f227cc5c308f9110e35387b7206a110c3e6904688870804ba290448817144488c86c904ca4a7c3238a3d05365faa19ecd5119920cf46fc41318d9212243db87ef042e0bac5288f28816f1aa428891190d921eec132929f0c8e28f42a68443016e0a6c4a98ceb19ba218409889a8873f13e400d839f0b8e360a1cfc01b0b9a13e218ccce3073e33e213fcd611c5e32646de825d0816169418c425b89b2102c499886b0b8632646de847d0b4a47ec13f825b05ca49ec66945a583fa07fc01c8e2288fb11f464c458b876e55222abc2cd13b606440a28ca88a9b0364afb440d881a36a227cc01b3146362a26cc5b90b5a38ba265d5492d6902fe05f95b3018112de87c912f033a401a255d13b095643ea256d843227512ae0ce900889370bdc1ba914c86fb1a8c2fc825b0d7a0df2247c6c92bc2483c6c7447d815236f214ec557053911261a781dc853b0f64183941d030a264493d86d723ee1b6c1df848f053a4912211ccc91bf2343c6c1893b191510361d883ab19f5102ea0593c7190d101e174825b05010fd66668db52e8e323a1f0c99d1b510c466878db11bf2360c66487470b765e32187c48306220e6c1874385977655cc493437daa6e5d1a139c74b04e50dce1c88c6886db05ec24185b12d0a0c3e383830e86d741248e381a121790d163648e032c2e1a3a0eec1c50382555a0edc3e301b65b0c0ed834503b90da66d38dcf1c5a337cb918521260a5fea0fdc77503f50d1616681190db50cf63ac88e283f7270c1b44073ab9a0f1c03989ff24d607ea187c7150e1e1c5c18785a486531d64bd0431d87225c8a186c7432a690c0e1f091d885175dd4932866084df1d54be541fb868a5c5200dd861003500f628f83f5063900ee39687a4803727d401e803b2daa00ec186801a807700ec0fd801b1c0e00f4ba08e1d0bae37a4244801d15521eec0c281870d525a2c907851104de578450c84ce83f7006c01e803b04ca00743dd860c803700ec01e83031942381c194852b007634d400d803d1c0e07ec1818ca106521a9c19e828b2882349c6cf83df06a2371c70e84831c0e148469a8ca10d4634cc66c974710ce21b496388bd2dba12b4255859509fe1b246c786ff2de64bac92e902b06da20444508ffe851700ec01e8e0706063284194828a867b1fbc3e694411a4e367c1ef83511a66328466c82e92d9e4094b7d902c8653367c6e381711c3a34d429088492db90c0e01e96d503f700ec01e83030b82390c65083b31b8e0efc0fd8d9f1942390c69383bf278e0e144998cd910d65d1a181c03b1c0e00f46e38e1d0a42390c1328d27278e24ac963837d2db9084e35397890e9638e43b59151081a4dfc10996aa807700f401d83032daa0c3217ac7ef05ea085a186c5bf1a850c0e01d86a7007a0c0c18683dd11025e2420a81d504d61eec27c430d910e1a9c21689f7140237d449d974707be219c3f791e7142a1e34bd94303807a5b5401dc03d00760efc194830d0606169c6a1430d910207541ee986b2af210544aa4303865200ec01e8d3d0d52273c3dd836b04de16541868302865300ec01e83bf1b5e170419484d907090ca669e803b077e00f41af8daf0b823e644e787bb06521a043449745206e02a4500403b9b5e00f419e83731b0234f401d87610f7616cc68b8407199e220417044078e8e1b041e597b327a224fc34c88ef1c2a548c9cc889d07bd0dce19e86ab007a09943dd837306d634aa1bec171250d0dce35582650f7622040ea83dd0d96))) (q (ReplayFast.packedGroup 6 0x1fc432b84d91142071c907821287bb038437886d907ba28f422188a109cd110e35481df003a182c4298443077e0eec25a924489cf077c00e85bf09b326cc3f843dd8b7e0f72148c2910c4a199a1eec4c503be00743f884430ed20a2e293828881c3139cad18d5301c2077c00e828b07ba12ec52485bf088756fc3f843dd8d521bf422186cb0d8a1464116802903e2052c1ee927d24950a2e6a986a901fa130426286fd0d961b1426c822d0f9a0a2a273c01d03be0384273851b0a4613e425d852489f3110c28c84f886ff0dfc4b8451b8d5213042628e210dfa1b2c36284d9098a1f349d1925f2c1201ec11692d530b5139e27380e10d52146c450860b10a60efc1dd939904ca2c3a28dc4e701c2012c0ef801d0b7e1fc43b485270b1e1d3c2bc87a70492146422195bf02ce146a28cccdd0d5212ecb35926089cf130427340e1803a052c07042878c160a1a070c6a901c21b2c28c86fc8a4b1da42c795bf0e9e48fc3d340e181c2146628c84bb003a5be466e85230ed2149c2c795bf0e9e15e43d393b50895148e0ef947a81c30074b7c8cdd01c2148c35486fd19ba110c93085248a47568ca6187770a590f763f8985d0ed24a0a070c01d2df233740ef8523003a5be407086a90dfa131429887c925aa1a0c34283dc8a6300740ef84d881c31aa437e8cdd003a075cacb80e10a4b61742ba45238886498427cc5270b7e14f43f887690ae5139e00e81df0d521bf426285bf09b31a0c34287f10ed256fc3a7858f295a059c3d342a58f760a94b5144c38eee188a226c8610aa61c7cafc444182ae110212dc25b22890a96a9582a488931ddc96a976c88871aa433c84ce8883054c842435b86b633a467a42a785260a9c34a442d805625ccc37427f8bde09fa169c575009a2452091c44101b20b4c131812288471c743918576882f4b5406940238046112a20ac3511b71102e5568ac31bdd0fee87f819921250fd62b4856487cf1f2c51783b687b35b0c0a5877707b10f76b8987770241038693080e1099e01f49c5412392e625e4091802a87b3627c0a343cb8eee0c62070d77301c2133a1d3c14b00390e7e0a589b2828f616c48a814703210d861c88ce906c233ba1becc6719390dce020803f20a50dbe6398c6d0b8e31aa1b4d2d507750bee0a582fb03b10d862e38ce686b70e8c1cb8d3a867b0e8c1cb8c791a6d088e63a82228633052ca3e927886232afc36e8a4085f7052c1f1978685d3430c82c8ac9220d0b8688890af032a40ca14eca170e76012c4b9828b83e230ba069ca0301a60c62144c8a10a8215da13fc46100a9096e2f7914284470dcc1d38ce2842756fc930862e83bf00743c783e702965d8410981df2f1d084e1f394e10f1e052c3b7807d00f614b4366879d24d9077e1f394e10f1e052c6a986cd0ce21e749af9322809f03fc02784c8819f22840b280cf03bd0076c30801c83db42ac8878195205d06160c2911483bb05949d641db8cf61a2c000849d082250020ead0a520460654884418595ca42ca05bc18518ae02da0c2c4ff1abe1f342f79144816f457c3e691428157105c89940a99a8e4caa00ec01b015627041cf80a9003602ac0ea8e1309b2502449a884b1256487c6fe83a3003a0eec6aa817b120a574c0d4825d199a028ca108c8e803b02ac054801b1e86075470984d9281224cc79d80b701560e7c054801b1e86075426c83a30b8236d400e83bf191e123cb8e401d815607546da839f0152006c2e087bb1bfa17147a18e1309b2502449a884b12564b1c5428a8314fe0e8c00e81ab04ca1aacba08171030a5b740d489970a4a148c05180a703da1fdc0ed88210fe2587483f41d581520e7c00d80ab09b20e8c00e81d51e86170c7178a95281224cc49889351e7623bc42580b70b8236f48f88e2d04b65d040b8974903b70f6435589410e9e48240ee8a2b1bce076a0eece7b03ba084c28b85150dee258435742138fb214cc6af41dd838607740f5879b0a2e0bec97040b7816e0a2c4f741db87b239ec66141d581520e7c00d80ab09b20e8c00e83bb1e86170c4f68e2f281224ac90f95d319a61b5c06d97a30b823e6c367827f0d565a541799421098618dc22641318d965dfa055c0ab0859034e1c883ab19d902ae055839f0152006c2e385cd13de16545378dfb240638fc4958cc9243e0a744b2856e81570e7c1d180a90036034c3dd82650262170405585c70b9a16546fd8a6f281224dc40086ab067a25041888cc907960f64943914f08920fe2098c0d30152165405bc0b708161fc479440d3873e02a41dd83a30036034c2e080ab0b8e17342b78dfb078e225c8da83e31991034e1cf80a9003616542e68dc50b8e15bcbd18dfb19920f1c44b40a9803610b40698131073e0e8c0ea81db1c220d44b6a8c8f042616fc6da80a9044633341fa82e910d6228c1ff4223a3ee5e9c3e6902f0ce2405a109c13103aa0e7c06981db1c220d44b6a8c8f1bfa16b400e86a70f6e0a246da80a904261884ba24213a05a19c480941db8262075454280d3003a0e7c52c835b2aba383c6478dfd0f6616fc6da848306fa084c66641d5873e0e8c069813103b60754b6a85c304450a26069982f1a85088e7168cd319320d443ae986505d25b420fdc0691ba9075609886a701a60f7400e9789082a09ac0ea87b709ce3d0a0edc0d32aba4a4c3f786a7073e) (q (ReplayFast.packedGroup 6 0x3541888fa7235a3e948cc9115019e07240e590f120ea054c08780eb011a04dc41d88230196135c26e84e1238646fc52480230309035600e81410a4e06440d980cf80060074067818f030a071cb0b94c301a906ce001801d0282149c0c89199235a06ac0e481cb21e241d4564918d0552530ca544191803a034c1b9826528ba530c1c381c9301d063e8d69199222a41d40d991b882df18540914141803a105c001914a8253065c8814123a296405c0d0909a81eb46b483a90f1207642cc0748089121e20f441d888b10460d64afa917f23ea463205dc2350175035629384232ab102ee0a9895e80f301e48d040a18c021dcc0ee4079a33e41bc8ce8a352215013e36492290dfd008e23481010c7648c436280228007000c0279325003a000c027814b01621bb437080a10006013c00e81df00f102c63ce8d2881431ddc21185770e621cd4224407984a6052c37686f30b4207649a0807925d63a740b3877728f249b402385750aee14b43988735024501e63f784d8809f000c00e804f00f2559404ac1c5079501e602780030dda1b840ef801d012a052c3bb92d52706028403c80b1077618c41f340a1803a4b543bb814b009e000c07f90cf01220be40c8985b0a5e0b4c2be85911349025600e814b003a26cc02780030dda1b840ef801d0fe21edc3e48094809f013c00e814b0142000c081958d2aca0b82050c04f000600740a587772706028420582f701620ada050c01d0296075c3bb800305f60354af0961714ae0a340e9974d0a8a15da027c003003a013cad181032aca354c0fd8085028252aa038c37b2a360a22027c0030dda1bcc37081df003a028496a828702964e0c02787b700e1013e07f804e8143007404fc777051502766bb8cf518fe22d46cb4095a7061122038c0710fe1024e0b392ea80e3163c3a78d70809f013cb6d4003803a1ddc0a5800300e2580c9644071803a01c40018093012a4b543bb814b03560c644ed927902da1ce4184830b24ae354cad192a70afa35e44ec80f7059a155c04f809d089655bc160812901a60eec17440958eee03f4a6193230631024e001801d25aa01c40ef80930ce202543f783ba812700740ef800301260f8c0e581c525aa1ddc0a58071082a02c41db83bb0f960bac0fd81dd11ba02840fa92a70a4e577c1bf853f094e35e454040a18d561ddc0a585750aee1ce450b80bb05a61104b36820904ce02840548678817707dcbab409589c60752049c0fd264603f41f181cb25aa1ddc0a58093076e0eec14992a70aee07ec6a995a30e72285c05d8021012a0b0411640bb8aea1ddc48a80bb241e4fb2049c0fd07c61ddc0a594c31aa612740f58575084615dc0c78739142e0a740108095012611041168d150f4e1b14c2b4003803a4b540a5800301ea5b0c0ec989f059a0f643d1879d028f05bcb7540f58006007496a8777029601c40ef80f530b607440a3807901620edc1dd83e70d561fbc3e582eb002e007c04e8fa11d3a03844cb89870a59051e96a82cd0eee052cb898091003214bc0a3857d0f3a49b42358fa1044a112c90794a081eb007496a8777029601c407a840b05ee02c41db83bb05d60ada07ac01d0296075c023800300e2035417d961701ea295c0b38de08007007496a87770296000c0ec82cd0179000e00e92d50eee052c03881df03560f8c20a80b1076e0eec13a86ab05d61fbc3e580d5056e0bdc54584ad1472616c0e883e70892038433e8087013a1b2436f86d929a60ab41be8491151237c400183dd08c62d9c251850e856f2b3c96440d5a5aa0eec1db82eb01621ddc14982b701aa02441f340d582960bec0eb968b01aa0d1203cc4e300f11106319931e882b01c4271801d0296077c26c43dd8b6e16b420a860c856f1a9c3db82b686ff149c2aa407980f2124a174c2e91a450dce069831106c30994be342e9a32e46a41f882e8867b32ec63894a285d346a48cb9073206e08fc3f042e188464fd215bc6df052304042a842898aee108c39c8976847b22844d941d58fe2136445084de80f3228426c407180f201c42e087cd0f921a9c3db801d25aa1ddc0a582cd0a4e577c2bb846b01c2112c36484490d160bac3088223254e3bea070c6010d8a1122038c29100f2077c00e81ab00e21bc40a5877725aa17043db87cd0f92149c2538577051238cc23c85910d62182c46e81eb1aa6039c07b8d7913b225a419a823d05c20754726844101c20ba40ca8ff120021374a6c423d86b60df419e836080e30a4403c801d0356052c3bb92d50b821edc3f787cd0f92149c2538577051214f42c8860b14ea4e8c0f58d530ce207d4529807101ce03dc11e86791c42088c42782c105c20dcc0ea8e4d213e110411682e90b5e03842318195056e201cae59020854b22842a09577277615d2148c01d00f217043db852702961ddc14880fd2986358c24e8e030c8a15e436486df15010a4600e814b00f2585c0eb40e1a10a42848268ac9214901f6b70908e80f300740a580e10de201e451e83dd0db21aa40ef801d09b21edc3e4844880f30f7407081df003a1b6425c82910d521ddc96a80790f6e1fbc3e4976d00fa0bacb3842918f9a02c41df83bb0fe20a9c3cc8a9d0c8d01f626286a900fa01ec034867509920a443b9837f2ed901e63f884c5097256fc91b8a9700f20a94b3843dd87ba00740ef80e10b7e) (ReplayFast.packedGroup 6 0x41467080950402284c6a9817c8403025439487210402094c99287a684a70804394872104a61bcc3d24253812a4c94100c0950e521cbc39082530f4e4e2410087cd2f520822129c7210e52094c3d280950e5e08046a987cd050e0ada129c79b012a0bec129434580023c9c3048f9e867b1efc5944319856200042ff8fa51fd639e44db8f38854b61b459f427b8d1a19ec1558001082217fc7cc8f671fca3cd4b9f881c84ef1a0c37e42398cf61a0c37d40f384ee09ec72f40959e3602543f6858f01b227d204ac0950b461c8439480950f4a32b4379831901e6218404a8cad2a5608e43bc86010c0622847878ebb00820a942ac855f2c6a3c1a04ac86102ce48dc397809504010aa677787bf0efa21a204ac09510c255f42ff8ad305520ac419e879b0dee29c41b9868d0e6e0e1c10b8424867b218404a957d0e422b4c1548efb0cf61f44158868d0e6e0cf2154cad305521f3437b836a85532284ac481670266006439487210f421b9428b8344812b218491f872f04020254430957d01b23c6c3cd8e5d030e0c64abe8167000200d439b86010c0a22843e68aa3077e0dac00482a911da09d47a6829d06d1061e15880010bfe061a04ac72f040255f406c800108221a3439b85ff1e361e6c3df8095070e3bec59e8b4f07260e3c5cf82eb10d102563e6809486e700042ff8e691e4e1d247cf436b8d1a19ecabe93bc86d3201440980010a0656b477343598d1a19ec1558a2281e73c2c0798ef4868b0364341939f0bc50cf61c3842485830ac400084110d1619ec26785ff270a3c9c5b08b1f03fe2bd211cc2c1158a08e479143198002116c22e8fcc85f7264455e42e98d0619ec37f40d981b2163cb1f801d13c103660cd80d8850f358c430419b803a079206cc86101b222240cd8cad0b461ca439a958b06aa625c2b9801b2d5a35d46e98cdb1d05066e430923f01b1061e7778efb1cba26dc78b40d981b22184143819b030e1f3400e823d0776131c4f0418790c21a0c9cf801d047a278206cc8610e521a0c34587350e5e036444490691a3201bc0268e331aea13f41008a73019e562a06cc8610e521c840c387a5195a1bc439487352b16023c00d85730aee625c00780d906a9023e394873505d2003cb56808f0ae60d54c4b42e9ab161ca4341868b0e6a180430185772c6a13cc6ba948f0b3a30c20c3c18710a90a960008035054a50fa0c3cf1b10c2061c17587cd017d061e78d879b0d1a1cdc04a8387030d025600084110d061cd433d83bf012a0a6c2c290dc859b26ac3f342c1958a3d4a129c16b0d0619ec12942b792d60efa10fc8511156087a154cf0f054b055475d429d80860104760428da8820eea144cefb1dba065c74f419b9df639740cd8edc850f3974789819d1db9094e98086fe845b00740f0419f9e2a3b7c0cf8efc844b1a9ca9f420980021044345867b099e17020f6c6830cf607b437d41f780de01b433a41ed948e1bfa0efcc0f180a160c60441dda8aa2bb205fd549017d07567228a2c83a31cb439941b38eb254420d0ce5d1df6068474f41a7946208020c8cc7b20c5063e0108017003e099c4cb418781a63bea094c469019d048e35586c72db604049df40f582f62fea070c6e114a103568a581292135033e260865e818f08fc11c917a817b008410780c6814302845fd40a9a48e112a050c17b1885026643084c8812b007c9d9844c8123387c2d685b91889007600e839f0005008e4d982850c5e11b400a4003804619c404c800301220e1400e80230122000c04a80d4813302442a0801d00064b543bb814b0046024406a80950f6e1d4c293891302460edc1758a2f065a627a04ac14b0b1e3e849a19617178d024600e807d8eee485a027c07d2265008e00e8777029602446a981fb1f62008c0e2804f0af60264311404f803a1ddc0a580910046071493c87390afa0f2c0fa956514be000c96a82cd271a1c02011c01d029602446a98fb103f6000c011857b0132130c0e587770a4e15dcab281f5009d008e00e814b0122354c7d895a300064b5c96a877700461edc2ac81ab0a4e4d0c3a9860f0aee1cec05480952aca530c953816d0a7a42ec16281ed01ce03dc4ec8a75047e213c19a833d1122342c0ab810b121e257c41d845b104615c488b409181c200740a58777019e03d496a80230f6e000c2ac85270ea6577c3078577059a14f405e81d101421ad4175942d145e5db439d809109d245844fd915904ea44fc0918a390356074419a8053030e0a5458a418796ea10ec3c240e1803a052c3bb80cf01ea4b5401187b70a4e1d4caef8577059a11ac05e844b01421ad407040f58a4e55cc2bb40cf803a000c3bb814b0046075c6518003003a249c14589128143008c00180a10996048a050c375076d025605082a480e31da43a5936880470e9c00e836901aa07ec01195651aa6040c00e809506f603d4038409580460354ab2801d01a6025406740d5803a4b5400183bb01a905061b58141034e06947fd418584ca4f6a0a0d03b034642ca07ac1c5030e55e41c0872d05a50356069914a819f000c7d28fa7003a149c0a587770aee530c0b687db0309008e00e8369003a000c2ac81ab0282008c0e081c53096070c06783112ce646b48cc91b907e203d2067c1410046071400e80cf29860f2a067c01d00060aa452f4023803a000c0a085590356))))) (q (q (q (ReplayFast.packedGroup 6 0x41a5429d800248d2145c001244d0a26000925a850f0004940427d80021a5213dc0010e7509de96a801a84a70004aa24239960e502c598420187260802111c17b061d087e3659816841b1a9437e420b9ba2179c610420998821c645e6420180ce1ffa0fbc17513f107b60bd807283b700040b393ac83a7074c5c185db171d074e2f085e716f506de55a8abe834f00041f741a1875610320c3c759311105f60be81b7037e415a0beccc121fd03fe000833e81e70004904403b8e4a00ea06cc0d92dc6304206cc3b107562f6a011c02326d503361c682f480e70e4c03940c1adfa185a05fc26509a5023e251808e81630e3469740a98446288a04ec6ab128102660aa84b0812b11b4437408f81e2247a02dcaab14ad003e4ed8a1a8013115c27d400384762822000c009000607d40004003800600241298000800700240008287254d000600084110006023c55b8abb092a002404a868b0cf61804301805b03a6322405485591e0e576478387290e6a15f4270907d001d023e00180b101320004397809d017e397425281a7011d027604c80b1018234c4681809c818318fc341867b06be0bacb6986fc8133026478b40bf817e53aa04cc003013202c437889fd06bd026678b80090132094404a800101623c2c24f82b300061a34397867b01823dcc15681a715e9030614380c1017f0bac1af40b180063c4a04ec09507be17fc3008dbf0c82370204cc0952611023e5ca809516c9002642a80038012000c0349323134d0026001809503ee013402580490e521cd43008e33151a35d44468a788007002400195a1001202641758321013a023c0c340999e36002437b8f1b013a023c04c800900060254ac583df016202fc64f83571f3d02fe78d8009013a026400180b1017e0be439480030e6e180430288a10b2502fe04a87f08163562c04a87290d061fc43f3832b0162327c77d40b1aafa0364158409d8012000cad0827c811f026400480950e521a0c34587350de61bd452187df08da15cc27985948013000c0048a490cf609dc0be8009811e002417585ff0c0a02743e6821104150276047823881331504001408f800615040018009011e19ec39080990fa21bc451e82eb2b1618142ff841f012a5654c36809d169902665588008811f0bac341867b0a1602fc3e686fe8013000c0478a4900120822047c0090d1a19ec04c82af011e08e404a85ff0c0a1fc4108868d0cf60abc2ff8a7106e65af42124099812a000c0478239001217fc1b587f10f521a0c004867b0d1a0ab4560408f8012076c78d40098006358c001854109ea1a0c33d86fd2b16000c8348729011e0a2c00d400380120bb400485ff019a026417580b103420804538837301e60bac00140b18cf60bac341850b0161026606680090d1a17fc33d8099055e03fc1008a7106e603cc001c201012a0a9400181e481ff026407f81db8de2082207fc67b012a002434180ff0dfd0266341867b09ea1bf400480fd019a0254346867b2a560aac24788610132000cbb340cd8d0619ec06687cd0df603343e681db05d602542ff8605083e07b410641db8f9a0bac28582e8819b002404a87290d0603340d082392b8a0b340f241a182fa002207fcd532d250336341867b09ea02c60be86fc801303fc00481db04fa068406682eb064202c418980950bfe18045948b2b165a2bbc1a2864104f502c633d872101621f42066c0ff001209f406686f7041103360ed94650631002607f82a90012433c144868d0e6e0e1c5118efa801303fc2ff8605122e0aa40ed800108221a0c33d82eb09ea1be40588313067a03fc2ff8605122e0aa417584f503b61a0c33d86f905e602c406686010d1a47e404a8001082231f413a803505123bdcc418d1913921254004829d1e2e3bbc10f8804855303fc341867b0536142c0ed86f90f9a0efa0edc0950566218207fc68d0cf603fc13e81db055e080410542a58bfe21a404a860115de2c0c58086411d69076e07f86830cf60a9410082eb03b50a9613e80ff0d061a3433d82ab0a161bf207fc27d0bfe1a3433d860505520abc0d0841f01fe0a92154c0950bfe180415482510cce11e443042a984fa0a1c394868d0cf60aacb04848f051202644eb8c6481331a3439b82872c120e1c33d82ab018257842d380950002104434185f50e5e17fc3008721013211e4a7186750626092c5778b2f16522c9458d8b2105ba0e7447f8b08850f02547a7427d812a3c6c3e687f10d062a6a106c68d0cf60ab434187290fbe3adc7b6836e830f08340c3427b9e6e09f473b420daa925b4a058c0b110c102fe17580be82fb02540be420b8d1a19ec1558001082217fc15442018bfe181410841db89ea1bf20bed5a31aa619d207fc0952b29036607f85ff0c0a245c30086f30e6a1ca42bb800108221a3439b86032fc611ec22791f906aa0d341fe9616812b03640fd809481b302540ed81f503b60254ab281db01b205f40008411157619ec3ea809505d21e64346867b0c0a530c6a982af04160d7c13d40d983b60254ab2817d03b6025406c868d0bfe19ec30294c303ca354c157820d0582150410041db90aa05f410b809503b61702100c17d012a0364346873713560e041ac417d812a08040fa817c840305f4100809504a71a0c33d82de840305f404a86830cf61e6443886fe82fb025439487210402) (q (ReplayFast.packedGroup 6 0x275c3f38c4f01220eaca25892b243e008c62886c715c60f949588bcf063a2fd2039c0232c7e3142011cae3131a01cc1118023189e024461e8c0903da17742ec8bf5184630c43dd809d0819008e3eb87ef187a26f4bc58de70045088e03983df04462fd460480cd17c5088e11187d705b1088e62483df0eb22b8c604827f179e5ecc49e87fd058a088c62742c58d320eac278427fa3ee1c641da8d2c80e72ee40398bf504fe0f7c1628c4f05c231241b68bcf15c60ecc39f83dd12663cec38c8c4b2f8a2f8a1b6cbb91c7e3022170c7d700e62fd416cd45f13c10b160398bf504470bec111427f80e62fd43eb8198844730c42ec8c3c80e72b8c1118c4f06ca02444f38c3d00e63022111c3650b162ee460c86a315c60e6c3eb8c3d0b62088c1b686bf0d722f3c6118c4b258627820ccc25313c1030e00d8ae2815b1184a77408f8d92197a040c01b0b7900b689881e5005a44c203cc1ab2b51018e00e83f4805b130c86d84d1035600b48d1816d00c6442c087807920de011c07b89ad134a02148d0919f08e2158c8ce9613117220fc09e407980c6442c01691a302da130c86d84d100f215642b1919f009a11ac4d2963b01ce041400d91a10bda170c2e591a70826150416240798186018c01691a30356020423a847108d601e2040c4c321b6018c885802d234605b426881ab01020214b1d81f501ce409c8d084dd1c1a57c441091a71072243c265408180c6130c86d910b021e06ac0268069233e1384040883b09a64c8c8ca40819046229cb0e964f1032409c8d082e12339018e01691a302da130c86d84d1038641bc03191a109ba02048538541234e151424f85ed233a006c22d85590b1a023caec9027233e0134aee4081838641bc03191a109ba2fac01691a30986436c26881ab02a2042c22a919f009a11acb1d90271c165872031c1c52336070c837802d234605b426190db09a2041423a89a5144a02148cf918705b2158c15f9275139500b626190db035615740cc910b038641bc0318165214e243c0168837107646844098823015a020481340ad83560224074961d09ae351c24a801d0159018ead181fb0332442c26190db0aba055402084d10992018c0f595dd1492039c81391a1005e09fa0ccc4c321b615740d5813b2342130c86d810f00ea20dc41581712b4629240cc849c827715742f78a0c80c7018c26190db0aba05540d584c9027620fc4698a4929a2161a264c1c52336070c83784c321b615742bf84d1214e042c01691a1020a13240428a250876461c16c82bf13951366045819d1089134e26190db035624b2268cd5322610b8650286c905c1132e2a090a68333442c8538f6f03320b1406791a68993429c228847508de11a48d1919d233e056420184e10ab610c445984c59056007409544c3897241bc0af81e503d6228485381c1221606ac07380fd020a409c16291a109ba3794b0f8e0d234e4674410853d105a468c0ac94a68973057c4ee44b18222057c09940cb997a032a251c47713a9127e24a84a3093d01161218044895b20544678586894b068ca229664893f58b4813449da96e429a248c82b296d0e661cc8b3288ff043446642e19ede040425f8312810302047b780cf05c2469a067c5850a16033c23dc6ab00010b86b23815f024a169c86d857f0bd61574170801b186111e612b894e818b03143b64295a40a4e64aa493430b7e0a8414a86f10c35113ec1482248897112c226c83116a9112e1c98399163911261e883c316ad110e51b8d6085130a244e8411da5360472220d3e730cd07760ee890e875f0ebc23f443b80924cc2038c7390e4a1ee43f49833056e01c201ec3c70079107e35d85f9090e1ed4350825d150e16ec483892b0b3e1422182c65526c647d4b34403d816215fc180838d0e3621fc3a18351007a19ba126ca0f23ea0934182441787924aea20ac415182a36cc2e48db0882b00745ad440d8ed21d3c293827a87eb2c441fa8b190b8e2c4a1fec3c511cd0fd61fa83fd0fd62c5a1fecb1116262c2ca9085ab161a0e4c3e1892b00ce618456a43f5aa3a2c2c58894db2a610fce3b287e90fc50fbe2dc890887cf2e642d48b8e87bb1a843e04187830e2e0c3ae8baa87b3099c1f943d581fe2aba0fbca37168a07dc6b043cbac3246fa1d8c1210315082e2f2820b0bca17a42ec85e1183d0e9e3cf838f85d64e1c98743858c7e53045c441238d8e048cbdd438187225dba1aec3b52d421ad4132945b2dae24e40b7c07b049a621207ac17501e903560b780d4850b08fc43c835c841717a4105418f81f64e82011c28526d6095c01140018002063a148c0010521048e000812281c30004070437d80020fd2153c001054d0dee00093ac86e700043ed40838002020a165c00105950a7e000829e86e300046ef436f800234521b5c0011b450da6000878a86b300041b84357800213421aac001159d0476000811c869b0004b6d434b80022ea2151c00105450d16000890085ab000416a433f800258e219ec00107a90cb6000851c86430004a5743198002250a03fc00100fd0c4e0008e02861f00044d142fb8002518217cc001132d0bd6000978885db000431842eb80025a52174c0010a750b7e000968a859b000446842c1800257b2090c00102410ade000832c85670004ab442b18002541a157c001299d0aa600084c8854b) (ReplayFast.packedGroup 6 0x2cc43f78bab16ae109c53b975f2746196c0f881fd0c7e1bc43798ba7099a1d6c05195e130ce0b74491951d10d661ea05fc5bf084e02fa24fc2f304c25f221f0c4f701890c365d58ba72cea1d6c18641a183420f8224ed79f111e0c7a140c3f1050112365928b4b15f624ec5c5416f84ca5b5cb50816f041d0ee6b4c83b8867b122419e448388ce61c470a44678b8e178403943dd87ba2782106c65d0419115665985c90ba6352a227c5c300e5113639f954d27a9111e293874f01fe26ca0c8c49b037e0642220c01d07460e445ec42a585260a9221dc43b181e0f4c6a0443b879a0f1c5fd442d964a0d445c541a5834a5bb2207c36501665d64207442b845227821fdc3fb229d065e87f8197212510860598bc5081d104e03587f8881f02cc9a38c1287fb27843bb82d287f3057c99b434b81f60d2a1eec01d13e90f660a5972082370f1408d43d586a20f14a63870c861f07f44524085810a0c3a1dcd4c107e90ece13283b52d210e6e1e7837faac62b6c1bf8399adfe0fd2157c069055d0dfe56c8ae100e60f0c5508aeb0b56225c56b4017802e0f621bec01714250db600b8d98868f005c1a3415d802e05721adc01707710d5e00b963a8693005c438431d802e26a2187c017061d0be600b857a84ff005c30e41fb802e0be20f5c0171325075e00b95dc8367005c2824189802e26020c2c01712f9035600b8d12810b005c4b9406f802e2582036c017121901ae00b895680d3005c4aa404d802e14a2025c01724a900ae00b802a8093005c042404799121caa00cc0d516b1005e0fd801706da42d200bc27f003a011c02481d700321674023804b26de005c0c4827f00d601a4036806f2c1e25d44ca897f036616cc4c4401983ae0c1c13f806b00d20064099804d070e0614429404d83ae0124023838b0b3a012c18380490ed60d241a7804726de013400b806b00d201b4037960f12ea25fc20788c883af06243de83bb002e09fc03580690032011c024806d00de04cc42987950b3a0d5c03985d12c1d005e035806903d6494421d80470092005c0eb859d063a01cc2e18988802f01ac0348019002e011c024806d00de062c54788f2858b006c0394189808e01240c481fb06da0b144cc418986fa09fc00c835b002e0db40c4806900d6078402380490b3a25fc4bd8989072205ec50890fc86fb09fc00c835b002e0db40c4806900d6078402380490b3a25ec039898902f616b4880436d803a09fa1adc27f003a01ac00c8133060e42d4034827f00d607843d7806b00d201b40378a29030a0ed41c3431d808e012418e4357808e01240eb859d13050d163af94f6866f1044254939c863b075c2ce898484ff09fc4b789670b8e258a162d0b50b390136026804b0d8a361a13fd86100d601a40f5894d216a011c024859c84b31afc38441ef8d4219241fa41e38eca1fa4a1241a78eca1fa4a1e417d8882574a08dc43f113e0fe2058c33505b9027e069809f089a271c04fc0d3013e0e941c98b1a813f034c1cc80d31639026e68d83df013617245f2409b803a2cb2048c5750846149cbff93c880171164314800b086901c62d68c46809f013c4d987b7081a0cdc03881e502f901c602785270f6e26cc3a9840d05f601c4317858f034e18fc21580910baa2fcc1e388f71882552c0624091809e1edc4d9840d05f601c419b8d61188e110c1fe404f8eee275c0278d9b07bd013e0278d1d17c2175468b404f8a4e1edc3a9827b06160bec719804f0122311c6b082c506c65d942108c9919a60c3c1ec82eb0d96026c0f283d50b39024617d8091019a2fca048c2fb019a17546ab404faac21ddc048804f0a4e1d4c3db827b1c6615ccaef809f02360c1c2c68591094e0c843db81e5068a0edc1a38259018a0f3c3648957054e182a027c5270ea61edc027877704f615cc183857f01622fca04fc52701fe577a048c0910856013c0398c43187e113c62385d11842111c620864111ee0f1c17d8bf2809f013c22783ce809f07941c0809f009e0bec6ae835119cd027e29387530f6e09fa027d6e71142013a048c1ef063a0bec0f287cd0ea61edc04f93590afe15a40f1837d0122306c058cc4317c2275c0588c46863b07bc3a987b706fe4f242b4835481232fcc6ae8ce701220d44b7341ef880a119c0f7924b26861acc202804d0a4e1d4c3db82fb061e101402683b7091a007c1ec80b506ad0b6645083450aed0b1668e975f03fa311c6b083c5146e135213bc5270ea61edc16c403d8b922d2a000c001170a2df42ed80c2800300f41e78001269200f42ef8072807b0004a6d839f07be2e645a6852702960bec3bb857716762c9c2bf80b0800300043f58c6480031edc3a982c500361fac5cc827705c21cb418e83f51676097c1e8803d2a922d7c2938967170a120cc3a8b9312065ec457e869702960c2c184800108590c76162801b12ce0c742bd8b6e863b2e143f585dd17310b8629382d98eee09ea13bc277058900f6162801b25aa2d3459d8b270f961f34a9687ef17320f7c3ac803c858b1fac404807282fb05f403983cf170a177c2ed95d516f905f6039817d16ba211c45087ae84ff0adc190884684470bec4f041eda1fe43ec4f08527056d02763f5955306b607944f3818d21fa274c3b887cd25b102461918327108d01ce0118c510ee230f4571807307be30240118c510d8e))) (q (ReplayFast.packedGroup 6 0x3d5421482791ccd00a62fe85f900063d0410e85f7001e008443288fd10c63a9c01880131f0605840218051100e039c0ae864d1f3900860098f83001e0ccc1938e5305d1004e007832b1efa05840018f4100ae3e4c2fe85fb0bf217dc22e8095046e08cc7ce8f55083222b445488631162088415f8e8b04aa11b402f400f80063d0402b8f930bfa17e47b88235043a2174455800f00263e0a007cf7100063d0411a85fd0bf2087442e882b00ae3e4c43288fd00c23e744508ea710a2031c792812f0c3258f401480250042010c02885f7024e2e6c095800f021a3b8c0e7818a824f58f430c8025004200c42fe85fb0bee007409387f503163b8ca7c817902ee3562097d63d004a0084028812d025e043400e818b1dc5031e2fe85f7062e081204ac5fd0bf2000c7a0821d10ba22ac02b8f93002717ec2fb86e88007228419d8f7d065e3dc41a0833900ae3e4c0288ea70026221447d80031f0601847ce824b08e66034792831712523d5477c815f02060122030c5f90bee1dec12184650c9d000e02b832f06720d0400988b31d4e3dc47c98e530bf617e42fb841108ba1064456889b10ae20cc0018f2524be296c3aa9359012a017e7c3855b0869004e7538f711f26394c2fd85f71056214445580031e4a497c3aa827b00261ba47c140138eaa3dc47c984270a6e18647cb880b1f3a1e9c3bd801280af3be44508ea700a2394c2fe85f700be3e741a48f5500c2226c02b8f830a8614cc02c832101fe3c940638f711efa0c5c10298791251018602f8f9d11423a9c72985f7106621640b18ee31ade159c0308f830a8601641908f2500063dc2030c119038253f47c38d6f0ab217ec2fc805708a6313202fc06111423a9c09e8f8300ae22a444d883302c622c4771805f1add058e028810d294e04ac733801d1a9104f672985fd0bf2150c29983211ee2090c10e8f4106720d0413d406191423a9c0288e530bee2174432882b10a222ac45c80571f06150c29e85331f2e0c847b880031e4a01647ce805f1ade3b8c08690e880bf17ec2fc85590ad63e1c22c843480b311c41a4963d13be094401481f306ae2b7ca49405782c617ec2fb8419144e1a74228845f1f1a3e1c7ce81050ad60c74a6540519df201447c9815902aa3a9c4508ec480a3015c028805f1ca617f42fd85f900c23b140a88ea700b204f47a0821d10ba612c771810f0fea02340458e8b0562399a09ec0611d8a054c7b881511d4e053c729813c80b3018476281531ee20544753814f1ca601647a0813d86620dca02cc1ab02a63dc402b805100be053c2fe85fb0bf217dc10e885d10be218c4288821107a016474580f703863b8c08787f5027a021c04585631cce3e1cb1589a504ea093c3488f2480b305447538059011a0526c258ee280b306ac02c805700a217f42fd95f50fea3df408781c51dc5018602c805f0bfa17e403081ab038207240e38ee31efa3a2c04681491e82087428695f48293053c729832f06823dc40ab83731d4d018602b805100be17f42fd85f902923a2c0308109023204447718ea7011a055c3fa8f7110ba0cbc14ac21d1e810186030805f029e394c2fe85fb0bf25544a7e92590ab23e1c21a88b710c60874150414980c2017c0a78e530bf617e407b81492aa253f492c85591f0e10d445b8863052a0a867a0832f06723dc403f81571d4d0526030805f029e17f42fd85f9004e007c0a48a0b0222037c15a8ea709ae055c7b8832f06663d0410d8865117210cc7c3846b08f2254214ac5fd0bf2087213ec073180e16ac6084267879a0f241e28cd9288235aa115c76f2f6a0f6c11580c30002027403989e3031a07946b490fc8457030c000809d07b60eea103cd931b39030e00e8001818606ac1e78001073107c69d886a906b500060618ca70002558c59d4001964e07c412f8b4d0002030c1e48367112621fcbdf8b4d00021a6434f8b9116be09fc1ef830f240907c665380c3818601cc96a820707ea07c409280c2840f081c1ef80c3073e01ca103c1f117322cec1e88001065224f421f8b2683e3618403941eb8e9e1da49b5937f03b627320c3c5c316d904961e782f918c9035e368822b03ce0f64171844501ae07aa000c001172d02fe1cd92d513e902e62b6876b2c1502160d194b680cf02d45c180bf169202e45c08b37016a2e0c5be8b7b072616aca25892b072616ac033808506fd02e605a8b83017202feb1f8b7e81732d2459b80b907ea5d9459140b9816a24845c140b58fae27d2042c78f16f617145b54017817e2cc43f78bab16ae2e64aa48085076e2d1400b86c50d962e9cb3a83f50eb605f2042cba117560bec1da8b83030e2c1c8f89519124618fcb3a886b0771005e59887ef17562d5c5cc87b70e860d4405f8ba10bee1d4caa485bf040e2d143da8301002e02145c191f1123a24442908b8e810b1aa43bb852704f6129c18582af00d20fd413e80e10546152c133836d024a26ea00bc7ef0b7e1d4c1038b450f6a02fc5d085f716ae1edc35487110eae061c1868527010a09ec253830b00d209f4add841d002d02163f78b31016a061c0429548816b1fbc5d58b570f6e1aa43a995490b7e02e410382a7054a1bf45a284890c7e05f41fa8409010b02d43db87cb054e0a4c150848b2d4e021205fc2950b7e02fc34386df259902fe2df880b076e02fc583838b0ea2) (q (ReplayFast.packedGroup 6 0x445401281c720ea006c00e90b3021a47140ac808d035604ac414884103020d94028401b804a471400d80438bde009e52491c2804b32dc0af8d6f222a00940a681ab038e536c83a8027216615142a091bd238e010c81d819d03f2135c2ca4043804a35bc0af814d038e009c8598541238e3e9c04083730bda02e48e14027a98644540869075011a14ac0d5903b15ca0162012cd6f222a0444859805700be588481d802720ea06d4012961d09ae13841e54025a07641d40748ae5004a208440f8043102646b42818d3f04ea38ac242405f9ade445402b903b011604448598ae5021206ac0e381c9070641d402cc0e90002019c2e585c30195015e0a28d4880a3060c00085c300cd010e416810902ae04aa019d1ad0476010c8bf400bac2e40ec01784eb237e158c276804109ae3e9c08781b1026e20f441d887b114e20648de8051235a002c165802d00ae03bc8dc804506961b9c8e4400b89ae13ac8df8563021e06c409b883b114e20648de883d10c621ecb0b81cb01b646e402b86f52392090c22c800b086210dc8c684010c4e09140194057a07600bc01680ef07e208fc02282f1013247242428059238901461be806d239200b412084ee809b053c6a98048808746b411a8243231a60348e44033a9362d02014c32f2319008622b845d237e10148de4013884e123cbba400f84722eb2004c10108de12fc04793290625000e77c81e5035617ec2fe80031d8a00cc753810b004201040218f9300ae01d441b87f5010e003c7c180131ca617e402884d700123e1c20284eb09ca3a2c014808d1cce3b8c25f8ec70c2a153c1b58263009901462fd85fd00063b140198ea70216008402087f51056003c7c1801308de2814733808501123e5c74584bb2d19010e77c806500c23a2c02f8f870086399c0078f830026000c76280512c0259dc25d8ee309b23e5a032c01300c23a2c07d805f1f0e010c73380031d8a00cc753810b0042003c7c1846f008217f42fd85f909ae158c21c88b3116e22e43fa8863107e022c4878ee3035606f477c8bed1efa05b415a82d7009260ac7a040618bf617f40018ec500663a9c08580210082010c73380890fea20dcad580130356544c77c405f8086399c0018ec500663a9c0858021001e3e0c02085fd0bf6101401496190ab2017c745808903764cca02fc061001e3e0c20280431cce004c01496190ab2000c76280fb2906125402f81ab0362063c77140618086399c009800f1f0600a472980e701de03a4a418f551d1612bcadc82b280bf00cc75380031d8a243c41b88131df25894b3b8ee28053000c76280331d4e042c01080130082135c2758e8b01d202240dd80288087003c7c1801308de394c25f8101011e0c4a019c00f1f0615147c98ef90066399c0a480570042000c76280410bfa17ec087808b0fea20dc0d880748067003c7c18021002611bc0018ec5008217f42fd85f7097e376c771810f1df2059450381d7097a5164792822f010e09d410140218026003c7c18031006600bc7538f251cce281c77c40139df2003c7c180211f2611c47c680031d8a010402885fd0bf605b402f8ee3021e0184733802f01161fcc41480431d1603dc0248013294e3a9a021c0031d8a043c0d68042802717ec2fe80031d8a017c771810f00c2399c017804101161fd442e8f8d01e2003c7c180211f2611c4028807b045e201400984631f39018601094c31f25017e0108f9300be530c733405f80423e4c0078f830a7a3e5c0018ec50a8a3a9c085816d08e23e3402080510bfa17e407881a3094a04ac745882901ee235442d8049056a08bc10d95471e82118c7138f9c80433be4b238f8d001e3e0c0108ea70a923be47c680211d4e000c762805f021e052202fcf8d1f2e17c423080031d8a2ba402bc0030aba3b12021c0ed001e3e0c0018ec5008201442fe85fb0fea00a441b84d709b604dc7c38559279900a62fe85fb1c3100860018ec5021611842ae85ef15d1003e00785fb0bee00847ce845f0831008600785fb0bee106422d8f8d0de23e8a007c00f1df1004e2fe85f902d2275414a400f915a218c00785f908ba116c22f84531f263e347ce8f8702da04142518f5b1e8208c4792400f913620cc45588c3115222c401a80031d8a01042fe85fb0bf2003c753810b296e1fcc043801d00263b8c0108e670112029c0528e8b2cee03dc26b84331f0e19ac7c685070bde5d9c7c94021801e226c41980031d8a3a9ca5b85fb006a22a402085fd02161fcc576801d00263b8c0288e53067e59cc745923302d63dc418b8f25052e3d5411f80eb00c9004e75380031ca605c40ca808d1cce2984745400f915220d401a80031d8a01040288e530bfa17ecabb810902261fcc771808d01163a2c73382b1035604d2001c0031e82003c0b080131f060084117823704663e747aa80d502063be2010c0211d4e00c40098f83001e05840018f410086015c7c980510bfa17ec2fc821d10ca216c43188b90052093c02f8f5500c23e3423094ef100e399c07380ed0f563be47458f87038e523c26b843280c311bc083801480bf003c014824f0bfa17e40018f41043a216c0108ea70062004c7c1804300ae3e4c02894ed1f1a11bc4c58ef8805317f42fc80031e82087442e885100263e0c007816100ae3e4c2fb8f250d2209d4014846108ca3e347ce81b304ae) (ReplayFast.packedGroup 6 0x3cc24040299f420adc06e87530519009600d84ab004a458c0ad800b1142432c0878c27005a157409b915f107600c41628029005e456a014c469005100c6450857508d213ac78a801d065900be0ad8dbb20261bdc378802f22ce3424022402da196309c09d4025803612ac78a8019001614d41aa85450e3a03fc865810f02a6455c012802d22b6100c22980310ab2309c09b8837107622ac45396570862125426b8da48063006c00585451e2a0d544858046805b11d42b4802981820862012c00b0032006c78a83550052456c2b480248053006c005853500323c541aa871d01fe432c255856322be102c2a2915708b600d40a9810f0082404c3d880f1017644940148496804b249c3ee83dc8037006400580f702ca072c0f0401980162284012801b0016008478a801922c600c401690128063059c12480770f260dea00cc01b004a00640108f150016074403f8789028e12ac01480250042002c78a90cb0062342425b81d100fe1c7429a8169021e06bc25586af125a20f443d801d026600cc15a82ee8067007cc4a951e8063074403f871d0a6a05a412382cf2a3e04ca016c0250032006c01084ab0052432c08781af125a20d40a98041015a457c37b801b004a00640108f15219601042558153021e06bc4968029106a02b48af802d107a21ec25b8d090d5e5404178402da3ea0074147938706dd00a611d823f223e614425b40198016006420540278a4e0c62012c00b114200940b38342804b002c45080211e2a006c0998117022a00941a183691f4100960058115022e007c0108f150816228400e801b01be037436b834306d2024ca2097fd05b5008600c800a8037002c493801982ca03dc116400b83360bda003d14b000e039c7d3800b20ea03b407480eb238640ec8cc86e3062612cc14f400b800e017401491c5003643c401290b302163e9c005833f0562585c88a81ab044e01d441b882b21d6471c26091c30bde0342005c029003643c401290b3044e07940d581c3222a2b940f440078052471401080070bde470a003c00b20ea008401491c5003643c401290b3021605440038019237e089cbbc85eb00ea452c8e38837107620fc08281291056234c0f481dd2076010c2c481cd06a6007491791ac8033002c83a8029238a006c87880252166115c41740078016006c01491c521e2009c8df855f09ae41d401290b300325de4003402789ae002c83a80210052471400d90f1004a42cc0858fa708d2089cbbc85eb00ea471c41d88232c3a033c81d40198016008401491c5004a42cc00d90f10b020064bbc81e88017008401491c51f4e17bc8e1804d0016114422b80510659002e01491c5004217bc8e1804d01f617ac8e3914b0036089c87880252166042c0a880310082014c26b84eb237e00b42188819080246f423784bb00662d0400587fb0d4a445441a802700e900b6014801b044e471487880252166042c0a88031008222cc45888b91056232c41f812d0b1201d401691ad06a61fea029c0252166006c8789677291e445457281b103d1013601491c50036089c87880252166042c0a881ab00ea131441b403388de00ca021c01b21e20094859810b02a200640954033845e00cc0b58048804300a400d8227004100b60d58cbf2295008601680190052471400d90f1004a42cc0a885870a26232a00cc029238a006c87880252166042c0a8846108ba119401091c3237a472400c837d027220dc41580430f2e2bb2021d493117e12ec0a0402d805a006c8788025195642ca016c0290036089a014c029003a0094859801b21e201e4014d14b2c4200a48e1801b20ea5de407684dd00e617b48a591c702da48ccbb3903b27fe040c044961d103e14f440991bd015e116c25094e5090900a60fa914a804f06ac00d90f11f4e59dc46a84ed05aa06f48dc4025a296009c014914b003643c401291150086039c08180f701fa00b483a903b035a014c8e2815508c2015426b84db237e4f348de804d106e20ec4098823039a02bc17395b6809b009488a8043229603dc83a8053238a006c87881550099015600d8a2121e1014e01291152296010c07b80fd0dde40ec83a84ff0052006c87885450a8246f44a491c72a16067426b84db148a46fc2009618809b043c0d68134808756348a54029a296612c01491bd009a471422e801b21e24454408804d238a010c8a5404d809a55cc88a404d8a82471c00d90f10362043c2a387d30b1a00a48de8559229605947d3835f092a014c8e18105009a04dc41b88ab2cae46fc2b4837280a717b40618072805315142a4801b0846452c8e387d31ac60244b7e835e804b612c8a5401ba29612c400d801d00ae470c014907509ba0092014c01b21663e9c160805515ca4452012c025238a42cc0ac8057238611840af81e1260203dc07e802d20ea40ec02991b9057619dc11f8233005246b2029c02d06560cec8c681d5057219da00dc025003615648e28057238611842f790b300a611fc88a4053804a015c8e290b302b2470c23085ef003615640e081190736514481d8055095a014a02ac1c111aa47dc0c9405380ae470c0788025238a056401884610bde006c2ac805320ea02240df9627237246f4195803300a9015e1fc814b0035014627591be8037006c6b79115004a471402891c30bde01cc0da84b920e901461fc801b9ade)))) (q (q (ReplayFast.packedGroup 6 0x1d4418087b518261d0c3db94c129e631740fe85f90eb6229443e880f0a3e0adc1c74021802a013c6098bff2eca2f5c6098dc917821de403087b703ca0e6c1db91330d4e1b2c7d0802123c247942df8c1c809f0054027809106c6011458340a7871a05fc04ec3c511c9013e00a8c851a8a0e546a28b5703ca0edc0b99706802b17542338031019a013c49d83510ef20e6c01883a10f6e2fcc5e680430d5a1d4404e8e9d1f4257041eb944124da005436596bf05da0ff204ec1e5227e02ac06285b7067a305a027c0cd009e020e2338bf2809f0e6c1d182fd08ce2edc1da91f71799010e0278083008635741a8809d1ac2029c00e818d03ca2fcc3f587e5227e0cac60d40a7809e010c59c409d9aae2ce400e85d517e5010e04e83b52596020c02187d7013a029c1a883cf076a5a840f282650f6e0e8c0039133018a293416f928a814f0f7c5c5801d1b350276021809d07be2e2c00e85d5188502760418043014e0d443ac80ad003a2bec246809c815b1d641a887d707ba031405683cd0baa51d41148e16815b0d445db95152a321b5462040a7970e007424140a5809a0002021c083285e388c7168351014a3264a8a8e29171e007402140a5a85e1a9c18387b7076a0994965838702de0b7c0624083809e34e46c680a505f6020a052c04f285e34e2027c0a506ca36440278b8b003a310a052caa1014a36345a58d95003a175460340a586ca013c0668b8f003a311a050c3b70152001a04ec3f52a2a0e14a8c4095878e025204cc3c71132259204ac3cd17b1024e29c842e812317246b0408f8ed60cac08e88f901fd013e0d5808f07be06342e7804f1bf1023e0229765019a0fd44908b8e80ef01dc6214029803a079412d8029077502361e290fe81171104018408980863102043c5cb030d003e00785c0810b1eec9c380fb05ea0122015c7bb03f609c401540839b96360c2e38d8a81032bcc1e38af080af0eec02b407f840e0e8c1d58d2480ef0074233405b9b2a367c2e48030806700cc1ec81e704d209b4185898e806300b42338c06805b304c3dc802d006230443a986a70fd608949a18041073607943f293f11226016c3b281db03c5016e0188c110fd6079401691652ac2077a018c0311806301c2e2807280631ef40188c052baa0f0413e956307ca2b9a018c44f180d00b60398c0700fe00b43a986a70fd6274c11293430a820e6c0f2804112264fc43f2402d805a020c602402d8062302c0168c11180e021413f8c0f0e7e1a943aa84ff180e4d2428886f118020cdc90a4031982215fc6039859126223bc2e285c32c7e300c6028c0f045200c4606402d9822301c02d863f005a302c3a29859126223bc0408c05253a01da040cc07182200b46059859126223bc2bf858f181e00c460685c50452300a016c05b0c7e09f4608857f04fe19546078c0d0eb600b41bb405b8d8e1ee40408083180a149c2c8876f010e302c3aa86a5242a187c37e853d0a8a29ec1a38b7100b60e6a043cc11010630142c78c0f0afe301cc2c893111de00c4606942b010b1714601407780ee303a041c5c3180d0206603858d089e301203fc0730b8e304a03bc073180e163c2e18c0480db0c1c0c6402d805a0e6a032c01d03d10186b668c1280bf02cc2078bfe80bb1aa42674059803a014a028c00f11b601dc009c00f11b62db40098b8f0ba20002009cb6d15f6003c3638b4b13a62e341df83a9000e1fb45c588e11266499cbb88053085a0e6ca198050801f003c5a58afb0b7e2e3400985a700b22e3c3638053085a0efcbb8839b257e014602383f500a22ce2009c00f15f601645c785bf171a2d2c1d483bf00c1003e00785bf077e5af400940518d8e07c2007c5bf077e014436e8053002601642d38b07001e2d5c499886b000e1fc4a918ba12d32375a028c5bf00a1004e2df801300a301645d6800100ba01445bb40138f6601642df85a7002601b4032807f12da050c5838bab16f21a8412e944b090e24ccb8d8ba7305a017c5d0407f8002172403cd861073501de02e8af680cb01b40098059000216fc03280758b8a2de2032c5c515ee0e74032406d80262cd402ec5c50001004e009800100b201445a240138b4e16fc02c805d00da00041ce85c907361e3c5d5944b108624cc5c18f3b0a4e0fdc0099675174250a4029406d960e2bc43c7839b031a05fc21283bd03ca43f202ec0590b4e004c663805d160e2bc43c7839b04022bca02ec0590b7e01745a2842500cb0ef4030c7ed000d01762d3800100b2004c02e87450a1217241cd878f12da017e31e805280bb01445d0405980b200043eb85c71672175405f4059800216fc02c85c71719016602e805900021f5c57d8b6d073a07bc2ea839b05f227d202ec5dd15f609645a540598b8e0002029c001164a014c2e38b3080af112c00340538002014c59085c5164901563c7839a80a7000459280518f1e17241cd404d81860272024c0e30d920a72023c38d023501161c683d4808710ac06240418f72048a01dc197228100d624d849280670f8c06b40318e824872017c7d7084100b600e80d8805302dc55c40258b2e16640244021a7b6020a00fc0a101ea05cc6ae401b8b1e1ee420687ed057a0c8c01d400b80160074158801983ca3c52005c00b00424402005c00b0032006c2058f15004a00749d9801f022e045401483690e9e) (q (ReplayFast.packedGroup 6 0x312061c19b00863874063801501863c741f040c78b7245a4061c08f0b1e2782046cc471ac206340fb808c818300548b440bf9b2a010c1f783a904ea2a4c04780bf002a548c7118d1d003a002431e81ff03ca358488e96a1042102fe0218d9504ea00740f28009125d02ee0478006817306ec82f40b784d64f8200dc01b0001004e00085ab002501b6058806d074a2cca007c8a12241000e001800e8167000c0db40578006015a03fc00300fd02c6001844a813f000c04f40af80060682056c003062102ae00180d2814f000c1ac40a580060d7a04ec00301f10256001941c8123000c3d6408f80061fc2045c0031855021e0018bd480fb000c62f407780062e3203ac003160901c60018b8080db000c5a1406b80062d52032c0031749017e0018b7680b7000c62240518006318a026c003175901160018bfc8087000c717403b80062f9a019c003177d00b60018b9e803f000c1dd401b835600b200ac0030b8100261df80039542005400e801b0012000c00f80730bc2345a00fc0090036000c2ea85c717c1006e00d801f0012000c3bc80330b92347200fc01d0029006e00480031a4d002600a801d0036007c0048076803f002400a801d00362a84019401b802a007400483df1b3655840364009ac7e00540048217076e00740cc40158076005400d801e802b0054020800915f100ee00a800900d62c0a00ac041003e0054ab08066802b007c029800300820bec00a8b7e803f00ec0208b83003e0bec5a2401f8076014c001801f175500ee000800900a6000c02180a10fde00ea021c2fb01690106000855913ea021c2e78054803f0d9400f402980a22bd200fc217076e0026004802907b90026b1f86b50012007c1da87eb0e050026004806b001200a45bf8b8b0bb22eaa00fc0290012019c00080530006016a004c029008a00a400e81e50012278400f87eb22c9007e014801d003e27840c681e500861ad43f589d300821504489401f803a0ed413280292cc22782004c043003a002401483dd0fd60d72004c01d03ca00a40c68009003e17ac03890fd07460e4404585c919cd010e014805f00ca010c026401f803a007c001858319ca2f7a038d7b72205013602f8029008b01341ee4043803a01140218d0f0b9e2f82022c01d0b92170c61b800317bd0026014800919e601142e18cf080db173c2e48df880cb00a402f801d13c21d44032405f80be01ae001805280cb16fca96405f80522dfc000805b8b862e2a014c05b1366052c014405b8052558402c8003003a0004025cbab0077171c5c5402980520f3c0f28029000200ec2c7804a8077014c001839b000200be2e48b8a805309dc03682770e4a1cb439c80650052016c1d981e500be00ec01783090616104c062405f84ee017c062405b84ee1c9401487eb285900a613b87250e5a1ce403280292ac20ed402d829b018a016c5ae81e500be600c017915280b70794062805f0c72016c01740658f6e0b6202fc3eb00b71fe4184830b00d500a61da81e504ee1ce439687250f6e1f343f58a5900520b641fd860b018a0fac5ae829b05261b24058404fad0e062c08c82d28097069c21e87e90e961dbc3db83f327ae2ae404784770a5901160048cf4805b174c56e4029805200b2019cbe900063182016ccc5005a00cc0048cfa805f00bc02f403387a6338a016c09517d20f1467740298006002421d8c61079a0f146b94017a3ee2f4200ad42f04ea0eb2004c003001200541ef8da7005a2d4a00ac7ef002a00cc014801d002e00c2019c015005200b600e85d5006100a600e800900b5005e2f08d8c802b4d0c00a87b70b1e07aa00aca1f000100263db942f00121d2c3b287e904e60a2400a8b4b25322d1c2eb8b4927ae084a00ac0090eca1edc3f4874b285e09cc144801d031a1f5c01687e910ee1d2c3db83f3011e16741f4891280131f5c00183df1b222d4c00e85c90059000e00198630011000e004801d00061d6400b83dd002a24fc47791ef0afe01f200ac7592f66005200bc009003a00045d18003801200745ab80030c7e00740008b8f0b862e0c01b801d25aa2d143ad817d002b04941fa4003801200745ab8001171e00545b485c31706149c3a983510e861edc96a82e1094e2d141858003002e00a41fa841300e900a6004801d174e1d6c5ab83510ef21d0c18a817d03fa49f4b3a4017803a2e0c96a8b4502962d5c0d594c107ea0f0c2a5979b00ca0cd419290de8007002400e8b5700022e3c2e18b8325aa2d141f387b306a22c1c1d086a3076e0974bb4800307ea00cc17c8ba716f2545435d8501174223649114015802e4d0a004c0090002012c0048073008a05d40f280150ea61edc0c6802906a2099c0f6404b802a088a022c015001201cc3bc80431b1a38740228d5728be26fa014c4671b3d008636480c4802b0294004caa1044600540048091002a00841cb838d16ad0086004801500422d5c1a8809d014e110a010c009002a01142e48d948013079400a8779182601845ff839b071a002489f8071015500263bc8021073600546098bff071a1ad402587512b8249b40048028809700546098bff071a0e6c0f28779008628dc0c685ad050650c2004c7791f423a7400a8c132eca2f5c13086b50f6e1d44ae0804b009e1bd405693ef055a033c00440ad83fa18644528883124a47c49ac8c3a809f) (ReplayFast.packedGroup 6 0xc45f08a5d010e5bfc5e6408780460f0c44b964d0d86027434c81fd240a30fa040c02306ca00c4021839b031a07940bd801f21f901f601180310086001c1b2801e807f01cc0118043078e171c5f08747060253dc3af8088801b00fc0068031004601cc2e38c83011100fe0068031004609d41b280a117d2023c01f81ff03fa00e462c400d804600c4021952f000e1fb40358937100224ac90f825d06ca1dc400697b52dfe0f041b391e3178501e65e18bd323e22f2a01dc09b002f005c018803b0d8e008c01992031256487c9588bfb2e4e549a01dc0230062010c03c4017807600c41a880230066480c49888ef0e8e01cc3c08c3500fa00c40118033240624cc435945f18a65a64004801680fb00c41a880230066480c495921f126223bc3a38bf92a4e25941e08c5d00e61e0461a95d5006e1714620403b806200cc03e80a10046480c49888ef00621d6cc33863f06a211349bb892b243e21fc3a3804300e6023c2c1803b004e008c3a38bf72a4e0c041e095d5006e033461f4027a9361d540fe802705fe0c6a01dc02317e230cc01d803e80fb008c0188033240624c4477875b30ce18fc1a8844d26ee24cc021807d00e6160c619826f2732526c208841503fa16d445d839a80fb01f401b8023006201cc2e89377010e4b5c0404087aac6023a040d45f18b101f6011803100865b7c03cc0090175016e00491f6807707f4a4d402380b6008c01d40778f760b7c16684f70312029c66e406d8e7e1d1c04d406b91c20342033d687041d01960de80b880bf02ac0364057815a02ca028c015018a12d4bba40458086512a01dc03b00a100ce00580328077558c022963f00fa00c4b7f80872eca00ea01bc057006e094c02f403780ae017c039808b18523084018945f184a2f749bb803680af017cab1805680bf00c402f8c2d17de01941e196ff179101965f7808b00e630842d58bdd0e8e0c049e5817b0735017e03985c71841015e6168c1f0bb23082023d7b30bba2f22005c04700ae017c2ea805f00ae1724005405f808e015c0218ca1079a017c0f2800901763bf4223914080bf011c65080570bce3232023c06500ae017c64685db008d0196115805f80ae1724023405780ae2ed402f8bc1089e011a02bc057198e1a7c5d8805f17821ee42938755084e129c349405780be2f0403980470b5601945d7806700ae2ef2033c043017e1f12032c05f1782011c1e080732baa17145d9405f976e008e2e38022808f618402b8c97176e31ac1a880472ac631da02bc7ed2aea028202ac009000d012e764836080870e941d58052805f019c0088a1d000100b60358011801a004403b8001001a171402f40118022015400680298002172403b40118022023c02b400d80020044014800d009500a63b88005005200360068393018600340298351008e01e2014d861005e0e6a008c76b000b003402b87ed00020014054801107ea014c224891925f624dc012806b009a01d41638099005a01943a68304804b1d1c065401180ae001405480010fda1de400691cb0022014c1808747004a00e40fe8029007e2c1c5808081068900fe9018933126224ac435887f243e0234a93402980022bcc5ab8b5104ba1a842ea86b90e260e6c1e0824d18dd00963a3800d060202a4663859b126624c44958f3b10d621fc90f80250052256c5798b4f16a209744ae83af03fe0324321849c805302a4006803f160e21a4580808114cd0096495921f126221fc499886b0b6a00a4012803f92ca010c5d0402592b618f45a74011a39601ac026807500ca0264029400580ae00143f6804d0002171c03b4005801a02c400f800500ae1fb400680110de21b643cc86f30d560004029802507ea0984a1096970556079492f8dc305323bf4154402588920092008c00d00ae1fb40028001007e1d3c3d3834f002203544fa401180a62d5c20d8ba1008e1a641cd801101a503562ea839f0735034eb4b83f4807f163c02b87ed13e90096b2688970d3216ac5c340058d5609d402b87ed0ef20034303874d007219740fe8053003e0c043a380050c4e12648e5821507ea097c224981f0d86593421f8893069e19a4439887f1ae20b0c1648a55063e26bc1728e3101d600fc0fa8157050a45241f6864b25820cec47d8491023d001602b801f00a6001432e8a4b0d561fb400680d30d920354130821f2842145428b829100de009439340d580a6015c3f6800d07ea1124b268897087e1a7c49e80d5254a548c5b140d588360002069c00101a62d5c06a80d707ea106c44b40d7843e2814a1040d587820f0c06a40d381a60f041e880d587ea087ca1084bf0261034e3a3830129ee1d7c2e88b7280af015c006c00101a62d14006878f0736172459c400d801a2cd2069c5c7167101c696a807081a3480c04d40cf8eaa0c12066c39d083d004e00980a481974e749018028816f02dc9d783888187007c05d40bf86a25df2053c371011d023612e86a1074a0a04478404383fe0e9412e952711e20fc49be400b971e0074005400f8b7245a2005c9e10196023c70e80c3188e066c3b4808d0ba6378c36480430b72005478a8c471abe1bac28b834d202611f423d804f0016003c17b408d811e387406284890d921da46ca8c47033602fc3a7852719320a1c6b0818d011a029c1c040cb808638742dc80c30336030455c80c78a22))) (q (ReplayFast.packedGroup 5 0x8c3dd830701e6510403b818500920b44072800900f602f2015c015005500ce0478c1a805702946134017802e019486440218e9e048413d828b00d223a402e401b83ca00bc3f6800704ca1eec01583750062008437b829b01c21b84028801b05be29b405281190371008601787ed0d561eec01086df05da27842c78769009d006e003801b041608f40c84021805e1fb401086ab005e1eec17690dd0f221e1c1d8403186ea0de4355802f04ca1eec04282b100621a1c01980491d9201ec10680672f9100ce179849f3002083492f402b8f7600ac1589421009500ae01787ed0d5600cc08c928d2d4200ac0624033800e5bb401787ed000e00cc2ea80af16ae010c026402f805e558c01b80c480770694b744037aac6023c01781e504ca1eec16f80a5018100ce03f8000806309943dd836b05d602da017c30325aa0f72013d1f700c5008e42381d9000d0016002800f831a003a00fcc932195005e03281bf20a1003e00f800f013e3bf4007809f002e00140038e491c8e22841588852802f00440028007007a0002007c1e5000b007c007801d005e618400280ba801f017c02c40058ed20012006c05700a9001e003802717d2119c5f040078736009c0038031004601cc6808935126e212c400800d0782518c6cd400d804600c41cd81e500e6001c013808f001e16e40068307002e09943dd8043074e0e249e981710352028c028836b006e524405b85d120ca018415d83fe802f00c400380170076003404d8023006601ac499886b0e321dd45e99699019e315200bc0230062001c019806b126621ac0068027007e005c38c8775008a2f5cb4c80cf18b1011631380310046001c035892b23ce24c4477893b11d618fc022942b00f201ca022c759001a00c40238208807f00c40118007006601ac49591e7004e2fa43ac97b31786016c0064027a3b20f6c006c073001a009c31f803f17e2170c5f9403f801a2f64018800717f60d44011852700fa01145f9893111de1c14c33857f0eb617145fc954b006d009e006806f17fe008c018800717f62f64021803f126221fc036835100e623bc8f88bf1004e2fdc9bb8bf92856115203ec0230b562fca01fc00d000e2fec0188023008621d4a258bf727320242003c03f2aea00fc011803100861fb400f8006807f066401f806f801a020a01fc073001a2ffc12989a0801b020403e808f001a01cc01f80c5027e145428b86f100de163c393403f933601ca006c07d0102023c0398031001a00fc043840d1335021e0398023188e16ac01986ab00860bfc184830b17d2501c495921f19aa2f5c13081fb018900fe040803f00610206040807d0fda) (q (ReplayFast.packedGroup 4 0x5124003400f803a0794089818d293e5984003c74f04a6024c0794003803a001c001800f1962005cb7283750075003e0c884928007002c00e8007012e57840c580350232000a005c00b003a003c0cc800480170074009800b1521004e00596d90009003e017801d001d002e009801d0032003c1ba8031003a07940054013803a006400d800e802315040cf400b904a001a001c1bd003d000600080030052001a001c001005a000402080708003000405a800300224b5400380010fae2022001cb4b000a4b542338001800a00040018a1f0016000c5a5800112361724003400b96ae000e00980090006002c00380530e8e004420b8dd680270044017963f0006001c0e9801104a600ba001c01100064b5401540038086004400480250ee2004c00184c70046451a012c00900a62c1c35080430022000405d8025126621ac0198ba1007207f42038026806724cc43580112d32009a015c011005e17cc462400b80162bca006c00d0009008e0f281c52f69002e0058074801b00bc0064019800a0064011802b060e00cc04a402b8e7200ac04a403387b603fc3a7802f011e0032015c3db0a4e278200cc7b9018a00ac288801880571ee43dd8023027e279c0628e5112b23b7a00cc015014a0062011c005000e079401584c70066548c354874f0b3a) (ReplayFast.packedGroup 2 0x20024002801d2aea000c00a80c700121dac0078003002a002c00287bb003a5a1c0104003800e0014005801d03ca000a005c01d0031002600e800d0031001e0058009003a0064003800d801a007404786c71599001e00e81e50ed6001c1aa894b0021003e1838004800f00740f2800f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40319 : (runProg 6 (evenMask 217) (s40319,get4 s40319 0) p40319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6043 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h16 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40319 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,Z6754,(R u1 Z9 1)⟩,⟨Z885,(R Z4310 u90 90),Z885,Z885⟩,⟨Z1659,(R Z4979 u96 96),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5797 u112 112),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3568,(R Z7036 u64 64),(R u68 Z172 68)⟩,⟨Z1098,Z4618,Z1098,Z1098⟩,⟨(R u53 Z1877 53),(R Z5121 u96 96),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2741 117),Z6038,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3801,(R Z7303 u16 16),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z4763 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,(R Z5357 u90 90),Z2032,Z2032⟩,⟨(R u120 Z2910 120),(R Z6316 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z620,Z4078,(R Z7538 u64 64),Z620⟩,⟨Z1495,(R Z4874 u78 78),Z1495,Z1495⟩,⟨Z2247,(R Z5607 u96 96),Z2247,Z2247⟩,⟨(R Z3075 u64 64),Z6536,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3385,Z6808,(R u65 Z29 65)⟩,⟨(R Z943 u27 27),Z4416,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u106 Z1746 106),(R Z5004 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,(R Z5826 u109 109),Z2609,Z2609⟩⟩,⟨⟨Z225,Z3616,Z7097,Z225⟩,⟨Z1119,(R Z4664 u112 112),Z1119,Z1119⟩,⟨Z1937,(R Z5177 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z6112 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3861,(R (R Z7410 u16 16) u64 64),(R u65 Z431 65)⟩,⟨Z1314,(R (R Z4788 u78 78) u90 90),Z1314,Z1314⟩,⟨(R u57 Z2095 57),(R (R Z5398 u90 90) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2932 121),Z6354,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z669,(R Z4126 u90 90),(R Z7677 u64 64),Z669⟩,⟨Z1511,(R Z4893 u78 78),Z1511,Z1511⟩,⟨(R u47 Z2306 47),(R Z5641 u96 96),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3099,Z6564,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3441,(R Z6862 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z4464 u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1802,(R Z5031 u109 109),Z1802,Z1802⟩,⟨Z2668,(R Z5851 u112 112),Z2668,Z2668⟩⟩,⟨⟨(R Z280 u78 78),Z3689,(R Z7173 u16 16),(R Z280 u78 78)⟩,⟨Z1150,Z4702,Z1150,Z1150⟩,⟨Z1965,(R Z5260 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z6182,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z526,Z3884,(R Z7444 u16 16),Z526⟩,⟨(R u91 Z1387 91),(R Z4823 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2175 106),(R Z5518 u96 96),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2948 57),Z6409,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z732,(R Z4202 u96 96),Z7757,Z732⟩,⟨Z1553,Z4920,Z1553,Z1553⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z5688 u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R Z3180 u64 64),(R Z6628 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3503,(R Z6940 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1053 117),(R Z4528 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z5055,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,Z5978,Z2707,Z2707⟩⟩,⟨⟨Z330,Z3743,(R Z7247 u64 64),Z330⟩,⟨Z1180,(R (R Z4743 u78 78) u109 109),Z1180,Z1180⟩,⟨(R u47 Z1995 47),Z5312,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2894 120),Z6246,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4018 u78 78) u109 109),(R (R Z7478 u16 16) u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1430 91),(R Z4843 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u47 Z2200 47),(R Z5565 u109 109),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3011 57),Z6470,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4260 u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1595,(R (R Z4944 u90 90) u109 109),Z1595,Z1595⟩,⟨(R u47 Z2417 47),(R Z5730 u109 109),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3259,(R Z6686 u64 64),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R Z6782 u16 16),(R u1 Z15 1)⟩,⟨Z903,Z4374,Z903,Z903⟩,⟨(R u65 Z1698 65),(R (R Z4984 u96 96) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z5806,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z176 1),Z3585,(R Z7052 u64 64),(R u1 Z176 1)⟩,⟨Z1103,(R Z4630 u109 109),Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z5147,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),Z6054,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z387,Z3809,Z7333,Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4768 u78 78) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2053 u56 56),(R Z5368 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2917 57),(R Z6324 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4092 u109 109),Z7586,(R Z646 u78 78)⟩,⟨Z1499,(R (R Z4878 u78 78) u109 109),Z1499,Z1499⟩,⟨(R Z2266 u42 42),(R Z5623 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3084,Z6542,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z6829,(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R Z4426 u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1761,Z5009,Z1761,Z1761⟩,⟨Z2623,(R Z5831 u109 109),Z2623,Z2623⟩⟩,⟨⟨Z248,Z3632,Z7118,Z248⟩,⟨Z1123,(R Z4672 u112 112),Z1123,Z1123⟩,⟨Z1945,Z5186,Z1945,Z1945⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6130,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z461,Z3868,(R Z7423 u16 16),Z461⟩,⟨(R u91 Z1372 91),(R (R Z4793 u78 78) u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5405 u90 90),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2936 121),Z6366,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z676 u16 16),Z4142,Z7693,(R Z676 u16 16)⟩,⟨Z1515,(R Z4901 u78 78),Z1515,Z1515⟩,⟨Z2350,(R Z5652 u96 96),Z2350,Z2350⟩,⟨Z3103,Z6570,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3451,(R Z6880 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4468 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,(R Z5036 u112 112),Z1813,Z1813⟩,⟨Z2675,Z5862,Z2675,Z2675⟩⟩,⟨⟨Z302,Z3696,(R Z7193 u16 16),Z302⟩,⟨Z1155,Z4722,Z1155,Z1155⟩,⟨Z1970,(R Z5277 u109 109),Z1970,Z1970⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6196,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u91 Z535 91),(R Z3911 u90 90),(R Z7451 u16 16),(R u91 Z535 91)⟩,⟨(R u91 Z1391 91),(R (R Z4829 u78 78) u96 96),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2180 106),Z5533,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2955 57),Z6426,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z737,Z4218,(R Z7768 u64 64),Z737⟩,⟨Z1561,Z4926,Z1561,Z1561⟩,⟨(R u47 Z2405 47),Z5697,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3196,(R Z6650 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3530,(R Z6970 u64 64),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),Z4550,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),(R (R Z5075 u90 90) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z5990,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3763,Z7251,(R u4 Z335 4)⟩,⟨Z1184,(R Z4748 u78 78),Z1184,Z1184⟩,⟨Z2009,(R (R Z5333 u90 90) u112 112),Z2009,Z2009⟩,⟨(R u120 Z2898 120),Z6272,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4026 u78 78),(R (R Z7485 u16 16) u64 64),(R u68 Z587 68)⟩,⟨Z1470,(R Z4848 u78 78),Z1470,Z1470⟩,⟨Z2223,(R Z5570 u112 112),Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z6480,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4270 u90 90),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1599,(R Z4951 u90 90),Z1599,Z1599⟩,⟨(R u47 Z2421 47),(R Z5737 u112 112),(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3291,(R Z6700 u64 64),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z6787 u16 16),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z4394 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1712,(R Z4989 u96 96),Z1712,Z1712⟩,⟨Z2582,Z5815,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z206 65),Z3591,(R Z7072 u16 16),(R u65 Z206 65)⟩,⟨Z1108,(R Z4646 u109 109),Z1108,Z1108⟩,⟨(R u117 Z1913 117),(R (R Z5165 u109 109) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),Z6074,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,Z7356,(R u65 Z415 65)⟩,⟨Z1296,(R (R Z4776 u78 78) u109 109),Z1296,Z1296⟩,⟨(R u120 Z2059 120),(R (R Z5383 u90 90) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2921 57),(R Z6332 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4102,Z7639,(R (R Z650 u78 78) u109 109)⟩,⟨Z1503,(R (R Z4883 u78 78) u112 112),Z1503,Z1503⟩,⟨(R u106 Z2272 106),(R (R Z5629 u96 96) u109 109),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3089,Z6548,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3418,Z6839,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4442 u96 96) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,(R Z5022 u112 112),Z1787,Z1787⟩,⟨Z2647,(R Z5838 u112 112),Z2647,Z2647⟩⟩,⟨⟨Z253,Z3642,Z7135,Z253⟩,⟨Z1127,Z4683,Z1127,Z1127⟩,⟨Z1952,(R Z5207 u90 90),Z1952,Z1952⟩,⟨(R u117 Z2786 117),Z6146,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3876,(R (R Z7433 u16 16) u64 64),(R u106 Z470 106)⟩,⟨(R u91 Z1376 91),(R (R Z4798 u78 78) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2163 106),(R Z5411 u90 90),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2940 121),Z6380,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u47 Z718 47),Z4166,Z7733,(R u47 Z718 47)⟩,⟨Z1519,Z4909,Z1519,Z1519⟩,⟨Z2357,(R Z5672 u109 109),Z2357,Z2357⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3489,(R Z6902 u16 16),(R u4 Z145 4)⟩,⟨(R u68 Z1012 68),Z4494,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z5041 u112 112),Z1818,Z1818⟩,⟨(R Z2691 u56 56),(R Z5895 u16 16),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z307,Z3729,(R Z7214 u64 64),Z307⟩,⟨Z1163,Z4730,Z1163,Z1163⟩,⟨Z1974,(R Z5289 u109 109),Z1974,Z1974⟩,⟨(R u117 Z2845 117),Z6212,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3982 u78 78),(R Z7459 u16 16),(R u4 Z548 4)⟩,⟨Z1407,(R (R Z4833 u78 78) u96 96),Z1407,Z1407⟩,⟨(R u106 Z2185 106),(R Z5551 u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2977 121),(R Z6448 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z745,Z4230,(R Z7802 u64 64),Z745⟩,⟨Z1568,Z4932,Z1568,Z1568⟩,⟨(R u47 Z2409 47),(R Z5717 u109 109),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3206,Z6658,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3536,(R Z6991 u64 64),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z4594 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R Z5086 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z6006,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3780,(R Z7256 u64 64),(R u4 Z347 4)⟩,⟨(R Z1208 u56 56),(R Z4754 u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2022,(R (R Z5343 u90 90) u96 96),Z2022,Z2022⟩,⟨(R u120 Z2902 120),(R Z6296 u16 16),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z599,Z4050,Z7502,Z599⟩,⟨Z1474,(R Z4853 u78 78),Z1474,Z1474⟩,⟨Z2235,Z5580,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6493,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4286 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1611,Z4970,Z1611,Z1611⟩,⟨Z2465,Z5752,Z2465,Z2465⟩,⟨(R (R Z3313 u96 96) u112 112),Z6721,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z6794,(R u65 Z25 65)⟩,⟨(R Z938 u27 27),Z4402,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1736 u42 42),(R Z4995 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2602,(R (R Z5820 u109 109) u112 112),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z213 65),Z3596,(R Z7080 u16 16),(R u65 Z213 65)⟩,⟨Z1115,(R Z4652 u112 112),Z1115,Z1115⟩,⟨Z1929,(R Z5171 u109 109),Z1929,Z1929⟩,⟨(R u53 Z2758 53),Z6094,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3854,(R Z7387 u64 64),(R u65 Z424 65)⟩,⟨Z1305,(R Z4783 u78 78),Z1305,Z1305⟩,⟨(R u120 Z2068 120),(R (R Z5391 u90 90) u109 109),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2928 57),(R Z6344 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z659,Z4116,(R Z7651 u64 64),Z659⟩,⟨Z1507,(R (R Z4888 u78 78) u112 112),Z1507,Z1507⟩,⟨(R u106 Z2284 106),(R (R Z5633 u96 96) u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3095,Z6554,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3425,Z6846,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R Z4450 u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1791,Z5027,Z1791,Z1791⟩,⟨Z2660,(R Z5844 u112 112),Z2660,Z2660⟩⟩,⟨⟨(R Z275 u78 78),Z3651,(R Z7151 u64 64),(R Z275 u78 78)⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨Z1959,(R (R Z5240 u96 96) u112 112),Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R Z6168 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3880,(R Z7438 u16 16),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),(R (R Z4818 u78 78) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2169 106),(R (R Z5513 u96 96) u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2944 121),(R Z6398 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z722,Z4186,(R Z7740 u64 64),Z722⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z4914 u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2364,(R Z5684 u109 109),Z2364,Z2364⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6610,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3496,Z6922,(R u4 Z152 4)⟩,⟨Z1023,Z4520,Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z5046,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2698 120),Z5962,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z322,Z3737,Z7234,Z322⟩,⟨Z1176,(R Z4737 u78 78),Z1176,Z1176⟩,⟨(R u47 Z1982 47),(R Z5297 u112 112),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2890 120),(R Z6230 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z3998 u78 78) u96 96),(R (R Z7467 u16 16) u64 64),(R u4 Z561 4)⟩,⟨(R Z1415 u27 27),(R Z4838 u78 78),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2189,(R Z5560 u109 109),Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6456,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z754 u111 111),Z4246,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u91 Z1591 91),(R Z4938 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u47 Z2413 47),Z5722,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u47 Z3231 47),(R Z6670 u64 64),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3547,(R Z7015 u64 64),(R u68 Z168 68)⟩,⟨Z1088,Z4604,Z1088,Z1088⟩,⟨(R u68 Z1864 68),Z5109,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R Z6026 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3789,(R Z7295 u16 16),(R u68 Z366 68)⟩,⟨(R u120 Z1221 120),(R Z4759 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2027 u111 111),(R (R Z5350 u90 90) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u120 Z2906 120),(R Z6309 u16 16),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z608,Z4066,(R Z7511 u64 64),Z608⟩,⟨Z1479,(R Z4858 u78 78),Z1479,Z1479⟩,⟨Z2239,(R Z5597 u96 96),Z2239,Z2239⟩,⟨Z3052,(R Z6530 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z854 65),(R Z4302 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4974,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5793 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,Z6740,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3341,(R Z6764 u16 16),(R u1 Z12 1)⟩,⟨Z887,(R Z4312 u90 90),Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z4980 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5799 u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z173 68),Z3570,(R Z7038 u16 16),(R u68 Z173 68)⟩,⟨Z1100,Z4619,Z1100,Z1100⟩,⟨(R u53 Z1879 53),(R Z5125 u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6042 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3803,(R (R Z7306 u16 16) u64 64),(R u68 Z377 68)⟩,⟨(R u57 Z1253 57),(R Z4765 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2045,(R Z5358 u90 90),Z2045,Z2045⟩,⟨(R u120 Z2911 120),(R Z6318 u16 16),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z621,Z4080,Z7567,Z621⟩,⟨Z1496,(R Z4875 u78 78),Z1496,Z1496⟩,⟨Z2248,(R (R Z5617 u96 96) u109 109),Z2248,Z2248⟩,⟨(R Z3077 u64 64),Z6537,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3386,Z6819,(R u65 Z30 65)⟩,⟨(R u91 Z948 91),Z4418,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1749 106),(R Z5005 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,(R Z5827 u109 109),Z2610,Z2610⟩⟩,⟨⟨Z228,Z3617,(R Z7106 u64 64),Z228⟩,⟨Z1120,(R Z4666 u112 112),Z1120,Z1120⟩,⟨Z1939,Z5180,Z1939,Z1939⟩,⟨(R u53 Z2763 53),Z6114,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z436,Z3862,(R Z7414 u16 16),Z436⟩,⟨(R u91 Z1368 91),(R (R Z4790 u78 78) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2100 57),(R (R Z5400 u90 90) u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2933 121),Z6358,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z670,Z4134,(R Z7681 u64 64),Z670⟩,⟨Z1512,(R Z4895 u78 78),Z1512,Z1512⟩,⟨Z2313,(R Z5642 u96 96),Z2313,Z2313⟩,⟨Z3100,(R Z6565 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3443,(R Z6873 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z4465 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1803,(R Z5033 u109 109),Z1803,Z1803⟩,⟨Z2669,(R Z5852 u112 112),Z2669,Z2669⟩⟩,⟨⟨Z281,Z3690,Z7178,Z281⟩,⟨Z1151,Z4704,Z1151,Z1151⟩,⟨Z1966,(R Z5261 u112 112),Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z6186,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3885,(R Z7447 u16 16),(R u91 Z529 91)⟩,⟨(R u91 Z1388 91),(R Z4824 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2176 106),(R Z5519 u96 96),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2950 57),Z6412,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z733,(R Z4204 u96 96),(R Z7758 u64 64),Z733⟩,⟨Z1555,(R Z4921 u90 90),Z1555,Z1555⟩,⟨(R u47 Z2402 47),(R Z5690 u112 112),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3181 u64 64),Z6630,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3505,(R Z6942 u16 16),(R u4 Z157 4)⟩,⟨(R u117 Z1056 117),Z4532,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z5056,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2709 120),Z5982,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z332,Z3756,Z7248,Z332⟩,⟨Z1181,(R (R Z4744 u78 78) u112 112),Z1181,Z1181⟩,⟨Z2000,(R (R Z5327 u90 90) u96 96),Z2000,Z2000⟩,⟨(R u120 Z2895 120),Z6253,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4020 u78 78) u109 109),(R Z7479 u16 16),(R u68 Z581 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z4844 u78 78),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R u47 Z2207 47),(R Z5566 u112 112),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3013 57),Z6472,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4262 u90 90) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u91 Z1596 91),(R (R Z4945 u90 90) u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u47 Z2418 47),(R Z5731 u109 109),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3260 u111 111),(R Z6688 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R Z6783 u16 16),(R u1 Z17 1)⟩,⟨(R Z911 u90 90),Z4378,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1700 65),(R Z4985 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2579,Z5808,Z2579,Z2579⟩⟩,⟨⟨(R u1 Z180 1),Z3586,(R Z7053 u16 16),(R u1 Z180 1)⟩,⟨Z1104,(R Z4632 u109 109),Z1104,Z1104⟩,⟨(R u117 Z1903 117),(R Z5157 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),Z6061,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3823,(R Z7342 u64 64),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4770 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2054 u56 56),(R Z5370 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2918 57),(R Z6326 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4094 u112 112),(R Z7587 u64 64),(R (R Z647 u78 78) u109 109)⟩,⟨Z1500,(R (R Z4880 u78 78) u109 109),Z1500,Z1500⟩,⟨(R Z2268 u42 42),(R Z5624 u96 96),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3085,Z6544,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,Z6834,(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z4434 u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1765,Z5010,Z1765,Z1765⟩,⟨Z2634,(R Z5835 u109 109),Z2634,Z2634⟩⟩,⟨⟨Z249,Z3633,(R Z7127 u64 64),Z249⟩,⟨Z1124,Z4674,Z1124,Z1124⟩,⟨Z1948,Z5191,Z1948,Z1948⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6138,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z462 u42 42),Z3873,(R Z7424 u16 16),(R Z462 u42 42)⟩,⟨(R u91 Z1373 91),(R (R Z4794 u78 78) u90 90),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5406 u90 90),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2937 121),Z6370,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z705,Z4154,Z7695,Z705⟩,⟨Z1516,(R Z4902 u78 78),Z1516,Z1516⟩,⟨Z2351,(R Z5655 u109 109),Z2351,Z2351⟩,⟨Z3104,Z6578,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3456,(R Z6886 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4482 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,(R Z5037 u112 112),Z1814,Z1814⟩,⟨(R Z2688 u56 56),Z5867,(R Z2688 u56 56),(R Z2688 u56 56)⟩⟩,⟨⟨Z303,Z3725,(R Z7198 u16 16),Z303⟩,⟨Z1158,Z4726,Z1158,Z1158⟩,⟨Z1971,(R Z5278 u112 112),Z1971,Z1971⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6202,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u91 Z538 91),(R Z3974 u78 78),(R (R Z7452 u16 16) u64 64),(R u91 Z538 91)⟩,⟨(R u91 Z1392 91),(R (R (R Z4830 u78 78) u96 96) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2182 106),(R Z5534 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2973 121),Z6430,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,Z4220,(R Z7775 u64 64),Z739⟩,⟨Z1562,Z4928,Z1562,Z1562⟩,⟨(R u47 Z2406 47),Z5701,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3197,(R Z6652 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,Z6972,(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),Z4552,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R Z5080 u90 90) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2724 53),Z5994,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3775,Z7252,(R u4 Z340 4)⟩,⟨Z1190,(R Z4749 u78 78),Z1190,Z1190⟩,⟨Z2010,(R Z5334 u90 90),Z2010,Z2010⟩,⟨(R u120 Z2899 120),Z6274,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4046 u78 78),(R (R Z7488 u16 16) u64 64),(R u68 Z589 68)⟩,⟨Z1471,(R Z4850 u78 78),Z1471,Z1471⟩,⟨Z2224,(R Z5571 u112 112),Z2224,Z2224⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6486,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4272 u90 90),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1603 u96 96),(R Z4966 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u47 Z2455 47),Z5742,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R u120 Z3292 120),(R Z6710 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R Z6789 u16 16),(R u65 Z22 65)⟩,⟨(R Z916 u90 90),(R Z4396 u112 112),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1724,(R Z4990 u96 96),Z1724,Z1724⟩,⟨Z2585,Z5816,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3593,(R Z7073 u16 16),(R u65 Z207 65)⟩,⟨Z1110,(R Z4647 u109 109),Z1110,Z1110⟩,⟨(R Z1919 u109 109),(R Z5166 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2751 117),Z6078,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3837,Z7360,(R u65 Z418 65)⟩,⟨Z1299,(R (R Z4777 u78 78) u112 112),Z1299,Z1299⟩,⟨Z2060,(R Z5385 u90 90),Z2060,Z2060⟩,⟨(R u57 Z2922 57),(R Z6334 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4110,Z7641,(R Z651 u109 109)⟩,⟨Z1504,(R (R Z4884 u78 78) u112 112),Z1504,Z1504⟩,⟨Z2276,(R (R Z5630 u96 96) u109 109),Z2276,Z2276⟩,⟨Z3091,Z6549,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,Z6842,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4444 u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,Z5023,Z1788,Z1788⟩,⟨Z2649,(R Z5840 u112 112),Z2649,Z2649⟩⟩,⟨⟨Z254,Z3644,(R Z7136 u64 64),Z254⟩,⟨Z1128,Z4686,Z1128,Z1128⟩,⟨Z1954,(R Z5222 u96 96),Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z6154,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3877,(R Z7434 u16 16),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1377 91),(R (R Z4813 u78 78) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2164 106),(R Z5416 u90 90),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2941 121),Z6382,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z719,Z4170,Z7736,Z719⟩,⟨Z1520,Z4910,Z1520,Z1520⟩,⟨Z2358,(R Z5673 u112 112),Z2358,Z2358⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6602,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3491,Z6907,(R u4 Z146 4)⟩,⟨(R u68 Z1013 68),Z4502,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z5042,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u56 56),Z5914,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z315,Z3732,Z7217,Z315⟩,⟨Z1165,Z4732,Z1165,Z1165⟩,⟨Z1975,(R Z5291 u109 109),Z1975,Z1975⟩,⟨(R u117 Z2846 117),Z6214,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3986 u78 78) u90 90),(R (R Z7460 u16 16) u64 64),(R u4 Z554 4)⟩,⟨Z1409,(R (R Z4835 u78 78) u96 96),Z1409,Z1409⟩,⟨(R u106 Z2186 106),(R Z5552 u112 112),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6450,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z748,Z4234,(R Z7807 u64 64),Z748⟩,⟨Z1569,Z4934,Z1569,Z1569⟩,⟨(R u47 Z2410 47),(R Z5718 u112 112),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3207,Z6660,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3538,Z6997,(R u68 Z165 68)⟩,⟨Z1070,(R Z4596 u112 112),Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R Z5087 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6010,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3782,(R Z7271 u64 64),(R u4 Z353 4)⟩,⟨(R u120 Z1212 120),(R (R Z4755 u78 78) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2024 u111 111),(R (R (R Z5344 u90 90) u96 96) u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2903 120),(R Z6298 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z602,Z4054,Z7503,Z602⟩,⟨Z1475,(R Z4854 u78 78),Z1475,Z1475⟩,⟨(R Z2236 u111 111),Z5585,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3039 121),Z6494,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4290 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1617,(R Z4971 u109 109),Z1617,Z1617⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5789 u109 109) u112 112),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3317,(R Z6730 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z6795,(R u65 Z26 65)⟩,⟨Z940,Z4404,Z940,Z940⟩,⟨(R Z1738 u42 42),Z5000,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2605,(R (R Z5821 u109 109) u112 112),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z214 65),Z3613,(R (R Z7081 u16 16) u64 64),(R u65 Z214 65)⟩,⟨Z1116,(R Z4654 u112 112),Z1116,Z1116⟩,⟨Z1931,(R Z5172 u112 112),Z1931,Z1931⟩,⟨(R u53 Z2759 53),(R Z6098 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3858,(R Z7400 u16 16),(R u65 Z427 65)⟩,⟨Z1310,(R (R Z4785 u78 78) u90 90),Z1310,Z1310⟩,⟨(R u120 Z2072 120),(R (R Z5394 u90 90) u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2929 57),(R (R Z6346 u16 16) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,Z4118,(R Z7659 u64 64),Z660⟩,⟨Z1508,(R Z4889 u78 78),Z1508,Z1508⟩,⟨(R Z2293 u112 112),(R (R Z5635 u96 96) u112 112),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3096,Z6556,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3427,(R Z6847 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R Z4452 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1796,Z5028,Z1796,Z1796⟩,⟨Z2661,(R Z5845 u112 112),Z2661,Z2661⟩⟩,⟨⟨(R Z276 u78 78),Z3675,(R Z7162 u64 64),(R Z276 u78 78)⟩,⟨Z1137,Z4691,Z1137,Z1137⟩,⟨Z1961,(R Z5246 u96 96),Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z6174 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3881,(R Z7440 u16 16),(R Z518 u27 27)⟩,⟨(R u91 Z1384 91),(R (R Z4819 u78 78) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2171 106),(R (R Z5514 u96 96) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2945 121),(R Z6400 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 Z723 47),Z4188,Z7746,(R u47 Z723 47)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z4915,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2368,(R Z5685 u109 109),Z2368,Z2368⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6614,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3498,(R Z6935 u16 16),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z4522 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z5049,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2699 120),Z5966,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z327,Z3738,(R Z7237 u64 64),Z327⟩,⟨Z1177,(R (R Z4738 u78 78) u96 96),Z1177,Z1177⟩,⟨Z1984,Z5302,Z1984,Z1984⟩,⟨(R u120 Z2891 120),(R Z6232 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z3999 u78 78) u96 96),(R Z7470 u16 16),(R u4 Z566 4)⟩,⟨(R Z1418 u27 27),(R Z4840 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2194 47),(R Z5561 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3001 57),Z6457,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z755 u111 111),Z4250,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u91 Z1592 91),(R (R Z4939 u90 90) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u47 Z2414 47),Z5723,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨(R Z3233 u64 64),(R Z6672 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,(R Z7021 u64 64),(R u68 Z169 68)⟩,⟨Z1090,Z4610,Z1090,Z1090⟩,⟨Z1865,Z5113,Z1865,Z1865⟩,⟨(R u117 Z2738 117),(R Z6028 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3794,(R Z7296 u16 16),(R u68 Z367 68)⟩,⟨(R u120 Z1224 120),(R (R Z4760 u78 78) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2028 u111 111),(R (R Z5351 u90 90) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u120 Z2907 120),(R Z6310 u16 16),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z609,Z4068,Z7512,Z609⟩,⟨Z1481,(R (R Z4868 u78 78) u109 109),Z1481,Z1481⟩,⟨(R Z2240 u111 111),(R Z5599 u96 96),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3072,(R Z6532 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z859,(R Z4303 u90 90),Z859,Z859⟩,⟨(R (R Z1630 u16 16) u64 64),Z4976,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5794 u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3327,(R Z6747 u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3351,(R Z6780 u16 16),(R u1 Z13 1)⟩,⟨Z888,(R Z4370 u96 96),Z888,Z888⟩,⟨(R u65 Z1689 65),(R Z4982 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5800 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z174 68),Z3582,Z7043,(R u68 Z174 68)⟩,⟨Z1101,Z4620,Z1101,Z1101⟩,⟨(R u53 Z1881 53),(R Z5126 u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2743 117),(R Z6043 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3806,Z7310,(R u68 Z378 68)⟩,⟨(R u57 Z1254 57),(R Z4766 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2051 u56 56),(R Z5362 u90 90),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2914 57),(R Z6320 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z637,Z4088,Z7576,Z637⟩,⟨Z1497,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1497,Z1497⟩,⟨Z2261,(R (R Z5618 u96 96) u112 112),Z2261,Z2261⟩,⟨(R Z3078 u64 64),Z6538,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z6825,(R u65 Z31 65)⟩,⟨(R u91 Z952 91),Z4420,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1750,Z5006,Z1750,Z1750⟩,⟨Z2611,(R Z5829 u109 109),Z2611,Z2611⟩⟩,⟨⟨Z230,Z3619,Z7108,Z230⟩,⟨Z1121,(R Z4670 u112 112),Z1121,Z1121⟩,⟨Z1942,Z5181,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6126,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z440,Z3864,(R Z7419 u16 16),Z440⟩,⟨(R u91 Z1369 91),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2102 57),(R (R Z5401 u90 90) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2934 121),Z6361,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,(R Z4138 u96 96),Z7683,Z671⟩,⟨Z1513,(R Z4896 u78 78),Z1513,Z1513⟩,⟨Z2320,(R Z5646 u96 96),Z2320,Z2320⟩,⟨Z3101,(R Z6566 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3445,Z6874,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z4466 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,(R Z5034 u109 109),Z1805,Z1805⟩,⟨Z2670,Z5856,Z2670,Z2670⟩⟩,⟨⟨Z291,Z3691,(R Z7191 u16 16),Z291⟩,⟨Z1153,Z4706,Z1153,Z1153⟩,⟨Z1968,Z5263,Z1968,Z1968⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6193,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u91 Z531 91),Z3886,(R Z7448 u16 16),(R u91 Z531 91)⟩,⟨(R u91 Z1389 91),(R Z4825 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2177 106),(R Z5520 u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2951 57),Z6418,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z734,Z4206,(R Z7762 u64 64),Z734⟩,⟨Z1556,Z4923,Z1556,Z1556⟩,⟨(R u47 Z2403 47),(R Z5691 u112 112),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3182 u64 64),Z6634,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3506,(R (R Z6945 u16 16) u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1058 117),Z4542,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z5067,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2710 120),Z5986,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z333,Z3759,Z7249,Z333⟩,⟨Z1182,(R Z4745 u78 78),Z1182,Z1182⟩,⟨Z2004,(R Z5331 u90 90),Z2004,Z2004⟩,⟨(R u120 Z2896 120),Z6262,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4022 u78 78) u112 112),(R (R Z7482 u16 16) u64 64),(R u68 Z583 68)⟩,⟨Z1447,(R Z4846 u78 78),Z1447,Z1447⟩,⟨Z2217,(R Z5567 u112 112),Z2217,Z2217⟩,⟨(R u121 Z3026 121),Z6474,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z4264 u90 90) u96 96),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1597 91),(R Z4949 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u47 Z2419 47),(R Z5735 u112 112),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R Z3261 u111 111),Z6694,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z6784 u16 16),(R u1 Z18 1)⟩,⟨Z913,Z4386,Z913,Z913⟩,⟨(R u65 Z1703 65),(R Z4986 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2580,Z5809,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z186 1),Z3587,(R Z7070 u16 16),(R u1 Z186 1)⟩,⟨Z1105,(R Z4638 u109 109),Z1105,Z1105⟩,⟨(R u117 Z1907 117),(R Z5158 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6062,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7343,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z4771 u78 78) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u56 56),(R Z5372 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2919 57),(R Z6328 u16 16),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4096 u112 112),(R Z7596 u64 64),(R (R Z648 u78 78) u109 109)⟩,⟨Z1501,(R (R Z4881 u78 78) u109 109),Z1501,Z1501⟩,⟨(R u106 Z2270 106),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3086,Z6545,Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z6835,Z35⟩,⟨Z966,(R (R Z4438 u96 96) u109 109),Z966,Z966⟩,⟨Z1773,Z5011,Z1773,Z1773⟩,⟨Z2635,(R Z5836 u109 109),Z2635,Z2635⟩⟩,⟨⟨Z250,Z3639,Z7128,Z250⟩,⟨Z1125,Z4676,Z1125,Z1125⟩,⟨Z1949,Z5192,Z1949,Z1949⟩,⟨(R u117 Z2784 117),Z6140,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3874,(R Z7425 u16 16),(R Z464 u42 42)⟩,⟨(R u91 Z1374 91),(R (R Z4796 u78 78) u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2123 121),(R Z5407 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z6374,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z716,(R Z4158 u109 109),(R Z7696 u64 64),Z716⟩,⟨Z1517,(R Z4903 u78 78),Z1517,Z1517⟩,⟨Z2352,(R Z5656 u112 112),Z2352,Z2352⟩,⟨Z3105,Z6580,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3458,Z6891,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4486 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z5039 u112 112),Z1815,Z1815⟩,⟨(R Z2689 u56 56),Z5868,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z304,Z3726,(R (R Z7201 u16 16) u64 64),Z304⟩,⟨Z1160,Z4727,Z1160,Z1160⟩,⟨Z1972,Z5284,Z1972,Z1972⟩,⟨(R u117 Z2843 117),Z6206,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z541,(R Z3976 u78 78),(R Z7453 u16 16),Z541⟩,⟨(R u91 Z1393 91),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2183 106),Z5537,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2974 121),Z6442,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z742,(R Z4222 u109 109),(R Z7793 u64 64),Z742⟩,⟨Z1563,(R Z4929 u109 109),Z1563,Z1563⟩,⟨(R u47 Z2407 47),Z5705,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3200,Z6654,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3533,Z6978,(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4590 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R (R Z5081 u90 90) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2725 53),Z5998,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3776,Z7253,(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),(R Z4750 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2013,(R Z5338 u90 90),Z2013,Z2013⟩,⟨(R u120 Z2900 120),(R Z6290 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4047 u78 78),(R Z7500 u64 64),(R u68 Z590 68)⟩,⟨Z1472,(R (R Z4851 u78 78) u109 109),Z1472,Z1472⟩,⟨Z2225,Z5575,Z2225,Z2225⟩,⟨(R u121 Z3036 121),(R Z6490 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z811,(R Z4278 u90 90),Z811,Z811⟩,⟨Z1607,Z4967,Z1607,Z1607⟩,⟨(R u47 Z2456 47),Z5746,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R u120 Z3295 120),(R Z6712 u64 64),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R Z6791 u16 16),(R u65 Z23 65)⟩,⟨Z917,Z4398,Z917,Z917⟩,⟨(R Z1734 u42 42),Z4993,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2598,(R (R Z5817 u109 109) u112 112),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z208 65),Z3594,(R Z7076 u16 16),(R u65 Z208 65)⟩,⟨Z1113,(R Z4648 u109 109),Z1113,Z1113⟩,⟨Z1924,(R Z5167 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6080,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R Z7361 u64 64),(R u65 Z421 65)⟩,⟨Z1300,(R Z4781 u78 78),Z1300,Z1300⟩,⟨(R u120 Z2062 120),(R Z5389 u90 90),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2926 57),(R Z6336 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z657,Z4112,(R Z7642 u64 64),Z657⟩,⟨Z1505,(R (R Z4886 u78 78) u112 112),Z1505,Z1505⟩,⟨Z2278,(R (R Z5631 u96 96) u109 109),Z2278,Z2278⟩,⟨Z3092,Z6550,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3422,Z6843,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R Z4446 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,Z5024,Z1789,Z1789⟩,⟨Z2658,(R Z5841 u112 112),Z2658,Z2658⟩⟩,⟨⟨Z264,Z3647,Z7137,Z264⟩,⟨Z1129,Z4688,Z1129,Z1129⟩,⟨Z1955,(R Z5228 u112 112),Z1955,Z1955⟩,⟨(R u117 Z2788 117),Z6162,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3878,(R Z7435 u16 16),(R Z514 u27 27)⟩,⟨(R u91 Z1378 91),(R Z4815 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2166 106),(R Z5417 u90 90),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2942 121),Z6386,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4178,Z7737,(R u47 Z720 47)⟩,⟨Z1535,Z4912,Z1535,Z1535⟩,⟨Z2362,Z5679,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6606,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3493,(R Z6916 u64 64),(R u4 Z147 4)⟩,⟨(R u68 Z1015 68),Z4506,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z5044,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2693 120),Z5954,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z316,Z3733,(R Z7226 u64 64),Z316⟩,⟨Z1169,(R Z4734 u78 78),Z1169,Z1169⟩,⟨Z1976,(R Z5295 u112 112),Z1976,Z1976⟩,⟨(R u117 Z2847 117),Z6218,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z3988 u78 78) u90 90),(R Z7462 u16 16),(R u4 Z555 4)⟩,⟨Z1410,(R (R Z4836 u78 78) u96 96),Z1410,Z1410⟩,⟨(R u106 Z2187 106),Z5558,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6453,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z752,Z4242,(R Z7814 u64 64),Z752⟩,⟨Z1573,Z4935,Z1573,Z1573⟩,⟨(R u47 Z2411 47),Z5719,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3209,Z6666,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3540,(R Z7000 u64 64),(R u68 Z166 68)⟩,⟨Z1076,Z4598,Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R Z5102 u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6014,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3784,(R Z7293 u16 16),(R u68 Z361 68)⟩,⟨(R u120 Z1215 120),(R Z4756 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2025 u111 111),(R (R (R Z5345 u90 90) u96 96) u112 112),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2904 120),(R Z6302 u16 16),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z603,Z4056,Z7504,Z603⟩,⟨Z1476,(R Z4856 u78 78),Z1476,Z1476⟩,⟨(R Z2237 u111 111),Z5586,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6502,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4291 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1627 u16 16),(R Z4972 u112 112),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2507,(R Z5790 u109 109),Z2507,Z2507⟩,⟨Z3319,(R Z6733 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z6796,(R u65 Z27 65)⟩,⟨(R Z941 u27 27),Z4410,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1743 106),Z5001,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2607,(R (R Z5822 u109 109) u112 112),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z218 65),Z3614,Z7083,(R u65 Z218 65)⟩,⟨Z1117,(R Z4656 u112 112),Z1117,Z1117⟩,⟨Z1933,(R Z5175 u112 112),Z1933,Z1933⟩,⟨(R u53 Z2760 53),(R Z6100 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R Z7401 u16 16),(R u65 Z428 65)⟩,⟨Z1311,(R (R (R Z4786 u78 78) u90 90) u96 96),Z1311,Z1311⟩,⟨(R Z2078 u112 112),(R (R Z5396 u90 90) u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2930 121),(R (R Z6348 u16 16) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z661,Z4120,(R Z7666 u64 64),Z661⟩,⟨Z1509,(R Z4891 u78 78),Z1509,Z1509⟩,⟨(R u47 Z2299 47),(R (R Z5636 u96 96) u112 112),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3097,Z6561,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3428,Z6848,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R Z4458 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1797,(R (R Z5029 u109 109) u112 112),Z1797,Z1797⟩,⟨Z2665,(R Z5846 u112 112),Z2665,Z2665⟩⟩,⟨⟨Z277,Z3677,(R Z7169 u64 64),Z277⟩,⟨Z1141,Z4692,Z1141,Z1141⟩,⟨Z1962,Z5257,Z1962,Z1962⟩,⟨(R u53 Z2819 53),(R Z6176 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3882,(R Z7442 u16 16),(R Z519 u27 27)⟩,⟨(R u91 Z1385 91),(R Z4820 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2173 106),(R Z5515 u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2946,Z6402,Z2946,Z2946⟩⟩,⟨⟨(R u47 Z724 47),(R Z4190 u90 90),(R Z7747 u64 64),(R u47 Z724 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z4918,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2370 u42 42),(R Z5686 u109 109),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3158,Z6622,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3500,(R Z6936 u16 16),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z4524 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),Z5050,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2703 120),(R Z5970 u16 16),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z328,Z3739,Z7238,Z328⟩,⟨Z1178,(R Z4740 u78 78),Z1178,Z1178⟩,⟨(R u47 Z1986 47),Z5306,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2892 120),(R Z6234 u16 16),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4008 u78 78),(R Z7474 u16 16),(R u68 Z574 68)⟩,⟨(R Z1419 u27 27),(R (R Z4841 u78 78) u109 109),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u47 Z2196 47),(R Z5563 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3002 57),Z6462,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z756 u111 111),Z4252,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1593,(R Z4941 u90 90),Z1593,Z1593⟩,⟨(R u47 Z2415 47),Z5724,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3244,Z6674,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3563,(R Z7030 u64 64),(R u68 Z170 68)⟩,⟨Z1093,Z4614,Z1093,Z1093⟩,⟨Z1871,Z5114,Z1871,Z1871⟩,⟨(R u117 Z2739 117),Z6030,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3799,(R Z7297 u16 16),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R (R Z4761 u78 78) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2029 u111 111),(R (R Z5355 u90 90) u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2908 120),(R Z6312 u16 16),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z612,(R Z4070 u96 96),Z7520,Z612⟩,⟨Z1487,(R (R Z4869 u78 78) u112 112),Z1487,Z1487⟩,⟨(R Z2241 u111 111),(R (R Z5600 u96 96) u109 109),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3073 u64 64),Z6533,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z864,(R Z4306 u90 90),Z864,Z864⟩,⟨(R (R Z1631 u16 16) u64 64),Z4977,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5795 u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R Z6749 u16 16),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3352,(R Z6781 u16 16),(R u1 Z14 1)⟩,⟨Z891,(R Z4372 u96 96),Z891,Z891⟩,⟨(R u65 Z1692 65),(R (R Z4983 u96 96) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z5801 u112 112),Z2560,Z2560⟩⟩,⟨⟨Z175,Z3583,Z7044,Z175⟩,⟨Z1102,(R (R Z4622 u109 109) u112 112),Z1102,Z1102⟩,⟨(R u53 Z1885 53),Z5137,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6050,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3808,Z7322,(R u68 Z379 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4767 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2052,(R Z5367 u90 90),Z2052,Z2052⟩,⟨(R u57 Z2916 57),(R Z6322 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z639,(R Z4090 u109 109),(R Z7577 u64 64),Z639⟩,⟨Z1498,(R (R Z4877 u78 78) u109 109),Z1498,Z1498⟩,⟨(R Z2264 u42 42),(R Z5620 u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3083,Z6541,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,(R Z6828 u64 64),(R u65 Z32 65)⟩,⟨(R u91 Z954 91),(R Z4422 u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u106 Z1755 106),Z5007,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,(R Z5830 u109 109),Z2613,Z2613⟩⟩,⟨⟨Z237,Z3620,(R Z7117 u64 64),Z237⟩,⟨Z1122,(R Z4671 u112 112),Z1122,Z1122⟩,⟨Z1944,Z5182,Z1944,Z1944⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6129,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z446,Z3866,(R (R Z7422 u16 16) u64 64),Z446⟩,⟨(R u91 Z1370 91),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5402 u90 90) u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2935 121),Z6362,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z672,(R Z4140 u96 96),(R Z7684 u64 64),Z672⟩,⟨Z1514,(R Z4897 u78 78),Z1514,Z1514⟩,⟨Z2348,(R Z5651 u96 96),Z2348,Z2348⟩,⟨Z3102,(R Z6568 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3446,(R Z6877 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4467 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,(R Z5035 u109 109),Z1808,Z1808⟩,⟨Z2674,Z5861,Z2674,Z2674⟩⟩,⟨⟨Z301,Z3692,(R Z7192 u16 16),Z301⟩,⟨Z1154,Z4708,Z1154,Z1154⟩,⟨Z1969,Z5267,Z1969,Z1969⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6194,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z532,Z3907,(R Z7449 u16 16),Z532⟩,⟨(R u91 Z1390 91),(R (R Z4827 u78 78) u96 96),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2178 106),Z5531,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2953 57),Z6422,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z736,Z4210,(R Z7765 u64 64),Z736⟩,⟨Z1557,(R Z4924 u96 96),Z1557,Z1557⟩,⟨(R u47 Z2404 47),(R Z5692 u112 112),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3183,Z6646,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3527,(R Z6958 u64 64),(R u68 Z159 68)⟩,⟨(R u117 Z1059 117),Z4546,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R Z5074 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,Z5989,Z2716,Z2716⟩⟩,⟨⟨Z334,Z3762,Z7250,Z334⟩,⟨Z1183,(R Z4746 u78 78),Z1183,Z1183⟩,⟨Z2007,(R (R Z5332 u90 90) u109 109),Z2007,Z2007⟩,⟨(R u120 Z2897 120),Z6270,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4024 u78 78) u112 112),(R Z7484 u16 16),(R u68 Z586 68)⟩,⟨Z1469,(R Z4847 u78 78),Z1469,Z1469⟩,⟨Z2219,(R Z5569 u112 112),Z2219,Z2219⟩,⟨(R u121 Z3027 121),Z6478,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4266 u90 90),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1598 91),(R Z4950 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u47 Z2420 47),(R Z5736 u112 112),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R Z3263 u111 111),(R Z6698 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R Z6785 u16 16),(R u65 Z20 65)⟩,⟨(R Z914 u90 90),(R Z4390 u109 109),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1706,(R Z4988 u96 96),Z1706,Z1706⟩,⟨Z2581,Z5810,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z202 65),Z3589,(R Z7071 u16 16),(R u65 Z202 65)⟩,⟨Z1107,(R Z4642 u109 109),Z1107,Z1107⟩,⟨(R u117 Z1909 117),Z5164,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z6070,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R Z7352 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z4773 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u56 56),(R (R Z5382 u90 90) u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2920 57),(R Z6330 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4098,(R Z7611 u64 64),(R (R Z649 u78 78) u109 109)⟩,⟨Z1502,(R (R Z4882 u78 78) u109 109),Z1502,Z1502⟩,⟨(R u106 Z2271 106),(R (R Z5626 u96 96) u109 109),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3088,Z6546,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3417,(R Z6838 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R Z4440 u96 96) u109 109),Z970,Z970⟩,⟨Z1782,(R Z5021 u109 109),Z1782,Z1782⟩,⟨Z2645,(R Z5837 u109 109),Z2645,Z2645⟩⟩,⟨⟨Z251,Z3641,Z7131,Z251⟩,⟨Z1126,Z4682,Z1126,Z1126⟩,⟨Z1951,(R (R Z5201 u90 90) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2785 117),Z6142,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3875,(R Z7430 u16 16),(R Z466 u42 42)⟩,⟨(R u91 Z1375 91),(R (R Z4797 u78 78) u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2125 121),(R Z5409 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z6378,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z717,(R Z4162 u112 112),Z7697,Z717⟩,⟨Z1518,(R Z4905 u90 90),Z1518,Z1518⟩,⟨Z2356,Z5661,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6586,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3488,(R Z6900 u64 64),(R u4 Z144 4)⟩,⟨(R u68 Z1010 68),Z4490,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1817,(R Z5040 u112 112),Z1817,Z1817⟩,⟨Z2690,Z5872,Z2690,Z2690⟩⟩,⟨⟨Z306,Z3727,Z7205,Z306⟩,⟨Z1161,Z4728,Z1161,Z1161⟩,⟨Z1973,(R (R Z5285 u109 109) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2844 117),Z6210,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z546,(R Z3978 u78 78),(R Z7457 u16 16),Z546⟩,⟨Z1394,(R (R Z4832 u78 78) u96 96),Z1394,Z1394⟩,⟨(R u106 Z2184 106),Z5541,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6446 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z743,(R Z4226 u112 112),(R Z7796 u64 64),Z743⟩,⟨Z1567,(R Z4930 u112 112),Z1567,Z1567⟩,⟨(R u47 Z2408 47),Z5706,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3205,Z6656,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3534,(R Z6981 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R Z4592 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),(R Z5082 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2726 53),Z6002,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3778,Z7255,(R u4 Z346 4)⟩,⟨(R Z1207 u56 56),(R (R Z4752 u78 78) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2016,(R Z5339 u90 90),Z2016,Z2016⟩,⟨(R u120 Z2901 120),(R Z6294 u16 16),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4048 u78 78),Z7501,(R u68 Z592 68)⟩,⟨Z1473,(R (R Z4852 u78 78) u112 112),Z1473,Z1473⟩,⟨Z2230,Z5576,Z2230,Z2230⟩,⟨(R u121 Z3037 121),(R Z6492 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4282 u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1608,Z4968,Z1608,Z1608⟩,⟨(R u47 Z2459 47),Z5751,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R u120 Z3301 120),(R Z6716 u16 16),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3376,(R (R Z6792 u16 16) u64 64),(R u65 Z24 65)⟩,⟨Z924,Z4400,Z924,Z924⟩,⟨Z1735,(R Z4994 u109 109),Z1735,Z1735⟩,⟨Z2601,(R (R Z5818 u109 109) u112 112),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z212 65),Z3595,(R Z7078 u16 16),(R u65 Z212 65)⟩,⟨Z1114,(R Z4650 u112 112),Z1114,Z1114⟩,⟨Z1925,(R Z5169 u109 109),Z1925,Z1925⟩,⟨Z2753,Z6086,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),Z3841,(R Z7376 u64 64),(R u65 Z422 65)⟩,⟨Z1302,(R Z4782 u78 78),Z1302,Z1302⟩,⟨(R u120 Z2066 120),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2927 57),(R Z6342 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z658,Z4114,Z7648,Z658⟩,⟨Z1506,(R (R Z4887 u78 78) u112 112),Z1506,Z1506⟩,⟨(R u106 Z2282 106),(R (R Z5632 u96 96) u112 112),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3093,Z6553,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3424,Z6844,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R Z4448 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1790,Z5026,Z1790,Z1790⟩,⟨Z2659,(R Z5842 u112 112),Z2659,Z2659⟩⟩,⟨⟨Z270,Z3649,Z7141,Z270⟩,⟨Z1134,Z4689,Z1134,Z1134⟩,⟨Z1957,Z5234,Z1957,Z1957⟩,⟨(R u117 Z2789 117),(R Z6166 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z3879,(R Z7436 u16 16),Z515⟩,⟨(R u91 Z1379 91),(R Z4817 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2167 106),(R Z5510 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2943 121),Z6394,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4182,Z7739,(R u47 Z721 47)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z4913 u109 109),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2363,(R (R Z5680 u109 109) u112 112),Z2363,Z2363⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6608,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3495,(R Z6917 u16 16),(R u4 Z149 4)⟩,⟨(R u68 Z1016 68),Z4510,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z5045,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2697 120),Z5958,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z321,Z3735,Z7228,Z321⟩,⟨Z1172,(R (R Z4735 u78 78) u90 90),Z1172,Z1172⟩,⟨Z1977,(R Z5296 u112 112),Z1977,Z1977⟩,⟨(R u117 Z2848 117),Z6226,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3994 u78 78),(R Z7464 u16 16),(R u4 Z560 4)⟩,⟨Z1413,(R (R Z4837 u78 78) u96 96),Z1413,Z1413⟩,⟨(R u106 Z2188 106),(R (R Z5559 u109 109) u112 112),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,Z6454,Z2999,Z2999⟩⟩,⟨⟨(R Z753 u111 111),Z4243,(R Z7839 u64 64),(R Z753 u111 111)⟩,⟨(R u91 Z1590 91),Z4936,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 Z2412 47),Z5720,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3211,Z6668,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3545,(R Z7008 u64 64),(R u68 Z167 68)⟩,⟨Z1087,Z4602,Z1087,Z1087⟩,⟨(R u68 Z1863 68),(R Z5107 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6022,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3787,(R Z7294 u16 16),(R u68 Z365 68)⟩,⟨(R u120 Z1218 120),(R Z4757 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2026,(R (R Z5346 u90 90) u96 96),Z2026,Z2026⟩,⟨(R u120 Z2905 120),(R Z6306 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z607,(R Z4058 u90 90),Z7510,Z607⟩,⟨Z1478,(R Z4857 u78 78),Z1478,Z1478⟩,⟨(R Z2238 u111 111),(R (R Z5591 u96 96) u112 112),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6510,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4294 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1628 u64 64),Z4973,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5791 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,Z6734,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,(R Z6805 u64 64),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),Z4414,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1744,Z5003,Z1744,Z1744⟩,⟨Z2608,(R Z5825 u109 109),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z219 65),Z3615,Z7085,(R u65 Z219 65)⟩,⟨Z1118,(R Z4662 u112 112),Z1118,Z1118⟩,⟨Z1935,(R Z5176 u112 112),Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R Z6110 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3860,(R Z7407 u16 16),(R u65 Z430 65)⟩,⟨Z1313,(R (R Z4787 u78 78) u90 90),Z1313,Z1313⟩,⟨Z2083,(R (R Z5397 u90 90) u112 112),Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6350,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z662,Z4122,(R Z7672 u64 64),Z662⟩,⟨Z1510,(R Z4892 u78 78),Z1510,Z1510⟩,⟨Z2302,(R (R Z5637 u96 96) u112 112),Z2302,Z2302⟩,⟨Z3098,Z6562,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3430,Z6852,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z4462 u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,(R Z5030 u109 109),Z1799,Z1799⟩,⟨Z2666,(R Z5850 u112 112),Z2666,Z2666⟩⟩,⟨⟨(R Z279 u78 78),Z3686,(R Z7172 u64 64),(R Z279 u78 78)⟩,⟨Z1146,Z4698,Z1146,Z1146⟩,⟨Z1963,Z5259,Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z6178,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3883,(R (R Z7443 u16 16) u64 64),(R u91 Z525 91)⟩,⟨(R u91 Z1386 91),(R Z4821 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2174 106),(R Z5516 u96 96),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2947 57),Z6406,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u47 Z725 47),Z4198,(R Z7753 u64 64),(R u47 Z725 47)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z4919,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u106 Z2391 106),(R Z5687 u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3179 u64 64),(R Z6626 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3501,(R Z6937 u16 16),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R Z4526 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),Z5054,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,Z5974,Z2706,Z2706⟩⟩,⟨⟨Z329,Z3741,Z7239,Z329⟩,⟨Z1179,(R Z4742 u78 78),Z1179,Z1179⟩,⟨(R u47 Z1992 47),Z5311,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u120 Z2893 120),(R Z6236 u16 16),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4014 u78 78),(R Z7475 u16 16),(R u68 Z577 68)⟩,⟨(R u91 Z1429 91),(R (R Z4842 u78 78) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2198,(R Z5564 u109 109),Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z6466,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4258 u90 90),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1594,(R Z4943 u90 90),Z1594,Z1594⟩,⟨(R u47 Z2416 47),(R (R Z5725 u109 109) u112 112),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R Z3258 u111 111),Z6682,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3566,(R Z7033 u64 64),(R u68 Z171 68)⟩,⟨Z1097,Z4617,Z1097,Z1097⟩,⟨(R u53 Z1874 53),(R (R Z5120 u96 96) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),Z6034,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3800,(R Z7298 u16 16),(R u68 Z372 68)⟩,⟨Z1235,(R Z4762 u78 78),Z1235,Z1235⟩,⟨Z2030,(R (R Z5356 u90 90) u112 112),Z2030,Z2030⟩,⟨(R u120 Z2909 120),(R Z6314 u16 16),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z615,(R Z4072 u96 96),(R Z7530 u64 64),Z615⟩,⟨Z1490,(R Z4873 u78 78),Z1490,Z1490⟩,⟨Z2242,(R (R Z5601 u96 96) u112 112),Z2242,Z2242⟩,⟨(R Z3074 u64 64),Z6534,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z882,(R Z4308 u90 90),Z882,Z882⟩,⟨(R (R Z1632 u16 16) u64 64),Z4978,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5796 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z6753,Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40319 ok40319)
