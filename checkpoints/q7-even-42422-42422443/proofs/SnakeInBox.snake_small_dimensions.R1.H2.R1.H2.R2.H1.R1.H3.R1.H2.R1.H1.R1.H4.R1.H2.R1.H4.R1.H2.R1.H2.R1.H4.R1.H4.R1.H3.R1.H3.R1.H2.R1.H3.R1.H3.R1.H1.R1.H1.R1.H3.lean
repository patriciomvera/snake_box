import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s18408 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 138553095848026) (lf 155659) (lf 155659)) (node (lf 11215841098488869093392) (lf 96767358402586) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1826911) (lf 9408965512754617893054)) (node (node (lf 14027202705) (lf 1022408384944848918) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124557991190806554) (lf 12348522552) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 136904835916005) (lf 3490135)) (node (node (lf 14765162636) (lf 7674485122781442850828) (lf 14765162636) (lf 14765162636)) (lf 7047094345) (lf 17114734831) (lf 116559775957036)) (node (node (lf 7046832169) (lf 828743699054985236) (lf 7046832169) (lf 7046832169)) (lf 9003002018649834291348) (lf 16980549813) (lf 9150611980239078457396))) (node (node (node (lf 1384593) (lf 9150566961834990714964) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 999900278654697504) (lf 16174686377) (lf 16174686377)) (lf 14967087313) (lf 3227925)) (node (node (lf 1243039680132481045) (lf 124809065988128) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 69823216705583) (lf 14764703804) (lf 69823216705583) (lf 69823216705583)) (lf 9150666052578913616040) (lf 3424613)) (node (node (lf 6375858203) (lf 7010438366023221690382) (lf 6375858203) (lf 6375858203)) (lf 14698504331) (lf 132507057660081) (lf 9298276000423524368428)) (node (node (lf 11745468587) (lf 114359142055956) (lf 11745468587) (lf 11745468587)) (lf 135804653068439) (lf 16577781975) (lf 2031736))) (node (node (node (lf 13624270987) (lf 9298194966416557129828) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 8560036937906308562980) (lf 31339638464533) (lf 31339638464533)) (lf 107598678076773038304280612) (lf 3211569)) (node (node (lf 3825410071) (lf 16845684774) (lf 3825410071) (lf 3825410071)) (node (lf 13624713411) (lf 127557308317776) (lf 13624713411) (lf 13624713411)) (lf 2056431) (lf 3482023)) (node (node (lf 10773348927599102173218) (lf 936826793187606542) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 6107603027) (lf 679987) (lf 117659421818926)) (node (node (lf 97318390243469) (lf 990874387567869974) (lf 97318390243469) (lf 97318390243469)) (lf 14564384921) (lf 1121531563521933528) (lf 139652607492186))) (node (node (node (lf 1187857) (lf 1022401787338113038) (lf 1187857) (lf 1187857)) (node (lf 1405154423310975000) (lf 8560118003799113007142) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 131407143297191) (lf 3244349)) (node (node (lf 6107389979) (lf 15235317828) (lf 6107389979) (lf 6107389979)) (lf 6912811079) (lf 16175177901) (lf 3441021)) (node (node (lf 1324114368224616482) (lf 104463134605326) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 51133264076821) (lf 1728691) (lf 126455917625396)) (node (node (lf 131403519221927) (lf 108861718052886) (lf 131403519221927) (lf 131403519221927)) (lf 9224371956933029675210) (lf 114852565098911132447113276) (lf 9150566947541339553850)))) (node (node (node (node (lf 548899) (lf 136354743648356) (lf 548899) (lf 548899)) (node (lf 97318524526737) (lf 104463939911706) (lf 97318524526737) (lf 97318524526737)) (lf 778331) (lf 3178761)) (node (node (lf 10134659219) (lf 124804904779802) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 120958627840056) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 132506789404841) (lf 3342681)) (node (node (lf 6375612443) (lf 9395503116) (lf 6375612443) (lf 6375612443)) (lf 14564270279) (lf 17114718383) (lf 136350985551916)) (node (node (lf 12416524455) (lf 7674584206371291693076) (lf 12416524455) (lf 12416524455)) (lf 103367511432038939215151174) (lf 9298276040562678857908) (lf 9372080995515052818484))) (node (node (node (lf 1646761) (lf 9150611997831264501844) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 491552) (lf 3959857203) (lf 3959857203)) (lf 14899970256) (lf 3162391)) (node (node (lf 14295441557) (lf 1022408385884373028) (lf 14295441557) (lf 14295441557)) (node (lf 17114325179) (lf 122058542137406) (lf 17114325179) (lf 17114325179)) (lf 909387) (lf 3424615)) (node (node (lf 6375858191) (lf 8559964868217642598414) (lf 6375858191) (lf 6375858191)) (lf 5436399631) (lf 1085498367919390896) (lf 8043591159733843034158)) (node (node (lf 12550791339) (lf 693636808134836246) (lf 12550791339) (lf 12550791339)) (lf 9076770979996205891734) (lf 13872496543863466164312) (lf 119860995244116))) (node (node (node (lf 147335631970314) (lf 9298276032309361573990) (lf 147335631970314) (lf 147335631970314)) (node (lf 99517816152213) (lf 96768029491236) (lf 99517816152213) (lf 99517816152213)) (lf 128108474179749) (lf 3178809)) (node (node (lf 5972893717) (lf 15235153968) (lf 5972893717) (lf 5972893717)) (lf 14161633475) (lf 1859755) (lf 3473779)) (node (node (lf 125906229436579) (lf 1044913185855111182) (lf 125906229436579) (lf 125906229436579)) (lf 14295916739) (lf 2007267) (lf 8043735274921919152174)) (node (node (lf 1062946280693907620) (lf 90170020102166) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14564368537) (lf 1121530463204868280) (lf 116560715481146))) (node (node (node (lf 5435957263) (lf 16845488142) (lf 5435957263) (lf 5435957263)) (node (lf 12416622761) (lf 122056931524646) (lf 12416622761) (lf 12416622761)) (lf 9076870067985174806694) (lf 3195205)) (node (node (lf 14698111115) (lf 15235334214) (lf 14698111115) (lf 14698111115)) (lf 126457260597442) (lf 1135039063399366828) (lf 3383707)) (node (node (lf 1035923583082487970) (lf 114358739402766) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 119311307530437) (lf 8121131109) (lf 117659824472116)) (node (node (lf 105015105904807) (lf 120956346138646) (lf 105015105904807) (lf 105015105904807)) (lf 9224371956382669815962) (lf 2089087) (lf 119860995244116)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (node (lf 11879702673) (lf 8560289133987883630618) (lf 11879702673) (lf 11879702673)) (lf 8523604055) (lf 3293449)) (node (node (lf 10403111059) (lf 16845586458) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504365) (lf 972885277557686332) (lf 33539064504365) (lf 33539064504365)) (lf 136904835899593) (lf 3473755)) (node (node (lf 4228128783) (lf 9395732492) (lf 4228128783) (lf 4228128783)) (lf 15638012101) (lf 13577312605488510992464) (lf 116559775957036)) (node (node (lf 15637749925) (lf 7674674278363839266836) (lf 15637749925) (lf 15637749925)) (lf 122610110881991) (lf 8523800679) (lf 136351925076026))) (node (node (node (lf 2885787659) (lf 9150666041026793046100) (lf 2885787659) (lf 2885787659)) (node (lf 12550824099) (lf 13288128544) (lf 12550824099) (lf 12550824099)) (lf 843875) (lf 3277089)) (node (node (lf 1252047977019793426) (lf 1022431475628900388) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12819308721) (lf 120959433146436) (lf 12819308721) (lf 12819308721)) (lf 614443) (lf 3359083)) (node (node (lf 11208532131) (lf 7010456380421731205134) (lf 11208532131) (lf 11208532131)) (lf 1712209) (lf 958563) (lf 116559910174766)) (node (node (lf 6862972516324592599178) (lf 8191048005539336503318) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 66526426865737) (lf 13872496542763149099064) (lf 139652204838996))) (node (node (node (lf 11611021453) (lf 1022399588180606988) (lf 11611021453) (lf 11611021453)) (node (lf 828761849185206420) (lf 936838887815741476) (lf 828761849185206420) (lf 828761849185206420)) (lf 9003056068993060733092) (lf 3309881)) (node (node (lf 10268893333) (lf 1044959920468590648) (lf 10268893333) (lf 10268893333)) (lf 125908377182403) (lf 1941613) (lf 3424633)) (node (node (lf 810742502202319010) (lf 792711603769704462) (lf 810742502202319010) (lf 810742502202319010)) (lf 14430134419) (lf 2023651) (lf 9298194936729743179822)) (node (node (lf 1062946280693858444) (lf 8191183113528157863958) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1794139) (lf 1007675) (lf 126456320278586))) (node (node (node (lf 3288604689) (lf 1022418280415428628) (lf 3288604689) (lf 3288604689)) (node (lf 16711622825) (lf 104465416306736) (lf 16711622825) (lf 16711622825)) (lf 66528037642343) (lf 3227975)) (node (node (lf 14832328853) (lf 15235416144) (lf 14832328853) (lf 14832328853)) (lf 4899528773) (lf 7584210991) (lf 3506559)) (node (node (lf 2751782949) (lf 122055320911886) (lf 2751782949) (lf 2751782949)) (lf 134704738771141) (lf 8389566549) (lf 138550545711156)) (node (node (lf 7010555477762724118670) (lf 84666422132762) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14832853205) (lf 14093884496544365527102) (lf 138552693194836)))) (node (node (node (node (lf 598033) (lf 139654083887216) (lf 598033) (lf 598033)) (node (lf 132503030833321) (lf 1044926379994693664) (lf 132503030833321) (lf 132503030833321)) (lf 17114587351) (lf 3260685)) (node (node (lf 14161240211) (lf 124806918242336) (lf 14161240211) (lf 14161240211)) (node (lf 1423171021246464044) (lf 999913472794427452) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 9150666052579048063144) (lf 3277149)) (node (node (lf 4228079639) (lf 81373390077966) (lf 4228079639) (lf 4228079639)) (lf 8560262142083443769540) (lf 132507192074417) (lf 126455380754476)) (node (node (lf 3154485291) (lf 972858889278554132) (lf 3154485291) (lf 3154485291)) (lf 119311441649815) (lf 16712130791) (lf 1785946))) (node (node (node (lf 11476770955) (lf 9298239994716249522262) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286643) (lf 14764703776) (lf 33538930286643) (lf 33538930286643)) (lf 1859747) (lf 3162407)) (node (node (lf 14362542231) (lf 1022418281623388198) (lf 14362542231) (lf 14362542231)) (node (lf 12752191664) (lf 122059079008326) (lf 12752191664) (lf 12752191664)) (lf 2056429) (lf 3375473)) (node (node (lf 12013854883) (lf 84671925010446) (lf 12013854883) (lf 12013854883)) (lf 16174948497) (lf 974931) (lf 136351119769646)) (node (node (lf 33538393350157) (lf 82467398877206) (lf 33538393350157) (lf 33538393350157)) (lf 12691900403601361141784) (lf 136905641238745) (lf 125358956118106))) (node (node (node (lf 95667176464522) (lf 1022421578413490188) (lf 95667176464522) (lf 95667176464522)) (node (lf 1098977826827436180) (lf 127554355527716) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 108203214782563847118798918) (lf 3473723)) (node (node (lf 14563877013) (lf 2056252) (lf 14563877013) (lf 14563877013)) (lf 1026937276696404162) (lf 8389501029) (lf 3219847)) (node (node (lf 1026919682631073957) (lf 936826793187835918) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1744981) (lf 2056403) (lf 1474612)) (node (node (lf 91277957943850287122169870) (lf 10066821142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 104576584816600607743361050) (lf 2056379) (lf 7896161328929044070458))) (node (node (node (lf 11879456911) (lf 16845537300) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665770) (lf 118759067680816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66527500738633) (lf 3244369)) (node (node (lf 120956615032972) (lf 15235514460) (lf 120956615032972) (lf 120956615032972)) (lf 5436416069) (lf 1040495) (lf 8043591158634331406380)) (node (node (lf 3288670245) (lf 7674521155976508391444) (lf 3288670245) (lf 3288670245)) (lf 8117540287063797563540) (lf 16712114389) (lf 9298113875234985246772)) (node (node (lf 8781505959783715618958) (lf 1044919782924877850) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16980353243) (lf 1148555360443678942) (lf 125358956118106))))) (node (node (node (node (node (lf 286731) (lf 139652607492186) (lf 286731) (lf 286731)) (node (lf 11216124826914795094032) (lf 101165404979226) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6376087639) (lf 3416479)) (node (node (lf 936845489248256140) (lf 1022435872735952918) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015911276699) (lf 108863999754296) (lf 105015911276699) (lf 105015911276699)) (lf 128108608659625) (lf 3211609)) (node (node (lf 2214813719) (lf 78074720927756) (lf 2214813719) (lf 2214813719)) (lf 7047159881) (lf 16175194287) (lf 117659287601196)) (node (node (lf 7046897705) (lf 936830091722489876) (lf 7046897705) (lf 7046897705)) (lf 1761367) (lf 16443547861) (lf 8855473082258443518004))) (node (node (node (lf 1646737) (lf 9298140914424935563348) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 12348489760) (lf 16174686353) (lf 16174686353)) (lf 14967054545) (lf 3277077)) (node (node (lf 12147925139) (lf 127558583386144) (lf 12147925139) (lf 12147925139)) (node (lf 8523341883) (lf 14898937916) (lf 8523341883) (lf 8523341883)) (lf 909421) (lf 3457381)) (node (node (lf 4228046863) (lf 7969669057857863204878) (lf 4228046863) (lf 4228046863)) (lf 119860392116362) (lf 132506789224625) (lf 9372080991117006307372)) (node (node (lf 11611234467) (lf 118757188632596) (lf 11611234467) (lf 11611234467)) (lf 9076798002144061571270) (lf 1144050661371723990) (lf 2064508))) (node (node (node (lf 11476885643) (lf 9298240002412830916708) (lf 11476885643) (lf 11476885643)) (node (lf 33538661720085) (lf 91270471270436) (lf 33538661720085) (lf 33538661720085)) (lf 130307766132933) (lf 3244337)) (node (node (lf 5972893719) (lf 124806381404208) (lf 5972893719) (lf 5972893719)) (node (lf 14161584323) (lf 120960775323736) (lf 14161584323) (lf 14161584323)) (lf 1958091) (lf 3359091)) (node (node (lf 10773348927599370633253) (lf 972855590743441422) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 6107619411) (lf 111830139851395718072385586) (lf 119858445107246)) (node (node (lf 130304007577765) (lf 999881586956828694) (lf 130304007577765) (lf 130304007577765)) (lf 136903762043033) (lf 1121531563521933496) (lf 138553901154406))) (node (node (node (lf 1140973581) (lf 124804099473422) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289616048152) (lf 101166210285606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 9076870068535266394310) (lf 3277117)) (node (node (lf 12550627475) (lf 1022431477910601798) (lf 12550627475) (lf 12550627475)) (lf 6912925767) (lf 16980484325) (lf 3473789)) (node (node (lf 96218610196643) (lf 107761669537806) (lf 96218610196643) (lf 96218610196643)) (lf 48933972254741) (lf 9224480056518695862450) (lf 138550545711156)) (node (node (lf 105015240155279) (lf 8560226081394077073430) (lf 105015240155279) (lf 105015240155279)) (lf 9224371956933029675162) (lf 139105000128748) (lf 9298276008120105762874)))) (node (node (node (node (lf 1204363) (lf 138553766936676) (lf 1204363) (lf 1204363)) (node (lf 132503030849709) (lf 114359544709146) (lf 132503030849709) (lf 132503030849709)) (lf 8523604059) (lf 3211529)) (node (node (lf 10403094675) (lf 1022413882771505178) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 122058139484216) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 136905372803301) (lf 3359067)) (node (node (lf 2214780943) (lf 90169349013516) (lf 2214780943) (lf 2214780943)) (lf 15638012103) (lf 1144046262788341934) (lf 138550008840236)) (node (node (lf 15637749927) (lf 90169885884436) (lf 15637749927) (lf 15637749927)) (lf 103367511432038389123694614) (lf 8523817079) (lf 1523770))) (node (node (node (lf 109962438312080) (lf 8855473099850629562452) (lf 109962438312080) (lf 109962438312080)) (node (lf 12550840499) (lf 999903577189629984) (lf 12550840499) (lf 12550840499)) (lf 14899937488) (lf 3227927)) (node (node (lf 14295670933) (lf 1022413883442593828) (lf 14295670933) (lf 14295670933)) (node (lf 17114325167) (lf 8560181070686570725444) (lf 17114325167) (lf 17114325167)) (lf 909355) (lf 3457383)) (node (node (lf 158331889188880) (lf 82472901722126) (lf 158331889188880) (lf 158331889188880)) (lf 6376005647) (lf 1085498367650955440) (lf 9297969756748374245422)) (node (node (lf 11745452171) (lf 693636810013884438) (lf 11745452171) (lf 11745452171)) (lf 9076798002144061472918) (lf 13872496543863466164280) (lf 126458065109076))) (node (node (node (lf 147337511043085) (lf 9298276037806919712880) (lf 147337511043085) (lf 147337511043085)) (node (lf 101716973625493) (lf 7674674287159932289060) (lf 101716973625493) (lf 101716973625493)) (lf 9003074085041039229124) (lf 3211577)) (node (node (lf 3825475609) (lf 11812167728) (lf 3825475609) (lf 3825475609)) (lf 8338874188302428700867) (lf 2056395) (lf 3252619)) (node (node (lf 99517413531813) (lf 9529720846) (lf 99517413531813) (lf 99517413531813)) (lf 14295916691) (lf 2007251) (lf 9150539919346505515054)) (node (node (lf 8707655931444491223180) (lf 91269531746326) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16711885001) (lf 1024123) (lf 117660227125306))) (node (node (node (lf 2214731789) (lf 1022399588717477908) (lf 2214731789) (lf 2214731789)) (node (lf 12416622745) (lf 127554489745446) (lf 12416622745) (lf 12416622745)) (lf 1908841) (lf 3227973)) (node (node (lf 14698373275) (lf 16845946950) (lf 14698373275) (lf 14698373275)) (lf 1035945575462789314) (lf 7584211047) (lf 3408255)) (node (node (lf 126455112851618) (lf 118756785979406) (lf 126455112851618) (lf 126455112851618)) (lf 119311307530389) (lf 8121131093) (lf 125356405981236)) (node (node (lf 105015105904783) (lf 8560289131788860375062) (lf 105015105904783) (lf 105015105904783)) (lf 1810525) (lf 14093884496544902529118) (lf 126458065109076)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 122056126218266) (lf 16174686383) (lf 16174686383)) (lf 1040479) (lf 3326217)) (node (node (lf 12013723795) (lf 124805575901216) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 990899676335603772) (lf 68723570860085) (lf 68723570860085)) (lf 136905372803273) (lf 3490139)) (node (node (lf 6375612431) (lf 114358605185036) (lf 6375612431) (lf 6375612431)) (lf 14564335817) (lf 13577312605488510992432) (lf 117659287601196)) (node (node (lf 12416589993) (lf 101165002326036) (lf 12416589993) (lf 12416589993)) (lf 135804653084887) (lf 8523800663) (lf 138550948364346))) (node (node (node (lf 5033271307) (lf 9298276022413756923988) (lf 5033271307) (lf 5033271307)) (node (lf 12550824083) (lf 999913472794427424) (lf 12550824083) (lf 12550824083)) (lf 1876195) (lf 3293473)) (node (node (lf 10201784466) (lf 1044959919126413348) (lf 10201784466) (lf 10201784466)) (node (lf 12752191664) (lf 114362497499206) (lf 12752191664) (lf 12752191664)) (lf 109412288176133264657432618) (lf 3391851)) (node (node (lf 11476967587) (lf 7969687072256372719630) (lf 11476967587) (lf 11476967587)) (lf 7583965201) (lf 958547) (lf 117659421818926)) (node (node (lf 1417261) (lf 8559982887014198624278) (lf 1417261) (lf 1417261)) (lf 66526426865689) (lf 136905775456473) (lf 119861129461846))) (node (node (node (lf 94567664820362) (lf 1022401787203895308) (lf 94567664820362) (lf 94567664820362)) (node (lf 1098979476296319140) (lf 11006345252) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9003074083391570215076) (lf 3359035)) (node (node (lf 12416393367) (lf 15235219512) (lf 12416393367) (lf 12416393367)) (lf 125908377215173) (lf 7584194661) (lf 3449251)) (node (node (lf 1026915284316102818) (lf 96766553096206) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14698569923) (lf 2023635) (lf 9298276001523035996206)) (node (node (lf 1433647) (lf 101165136543766) (lf 1433647) (lf 1433647)) (lf 104576584825608357357961290) (lf 2072827) (lf 131953878499386))) (node (node (node (lf 5436088337) (lf 124804502355988) (lf 5436088337) (lf 5436088337)) (node (lf 16711622809) (lf 107763951239216) (lf 16711622809) (lf 16711622809)) (lf 62129454243881) (lf 3457359)) (node (node (lf 14832328845) (lf 14496325720) (lf 14832328845) (lf 14832328845)) (lf 5436416071) (lf 8523735143) (lf 95669054717996)) (node (node (lf 3288670247) (lf 127552879132686) (lf 3288670247) (lf 3288670247)) (lf 119311307415701) (lf 8389566517) (lf 139650057355316)) (node (node (lf 8781505959783715651750) (lf 855768595756744730) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16980353243) (lf 115457101795695841518534718) (lf 139652204838996)))) (node (node (node (node (lf 598041) (lf 139654620758136) (lf 598041) (lf 598041)) (node (lf 11879686289) (lf 11140382752) (lf 11879686289) (lf 11879686289)) (lf 140202699612375) (lf 3326221)) (node (node (lf 7748434236364146507923) (lf 15234203680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1423205656064114732) (lf 13959299132) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 6375563287) (lf 675618011578810382) (lf 6375563287) (lf 6375563287)) (lf 1663051) (lf 132507191877809) (lf 136350985551916)) (node (node (lf 3959791659) (lf 990873288056471572) (lf 3959791659) (lf 3959791659)) (lf 135804250415255) (lf 16712130775) (lf 1867876))) (node (node (node (lf 13624254603) (lf 9372081014206750490710) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 1044957166320730144) (lf 31339638579237) (lf 31339638579237)) (lf 1876069) (lf 3309863)) (node (node (lf 14362534034) (lf 1022431475763118118) (lf 14362534034) (lf 14362534034)) (node (lf 1507504) (lf 127556637229126) (lf 1507504) (lf 1507504)) (lf 1941707) (lf 3408241)) (node (node (lf 8338730055520019054755) (lf 828740400520101902) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 131955422724240) (lf 974899) (lf 138550143057966)) (node (node (lf 33538124849165) (lf 855766396733489174) (lf 33538124849165) (lf 33538124849165)) (lf 14564384981) (lf 136905641238713) (lf 126458467762266))) (node (node (node (lf 9664848010) (lf 1022431474018287628) (lf 9664848010) (lf 9664848010)) (node (lf 1098979476296204436) (lf 6789194543922755797030) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 108203214782563847118798886) (lf 3506491)) (node (node (lf 14564139161) (lf 16845881406) (lf 14564139161) (lf 14564139161)) (lf 125358554259650) (lf 8389500973) (lf 3375485)) (node (node (lf 1368103) (lf 999877188910546958) (lf 1368103) (lf 1368103)) (lf 51133264076883) (lf 2056371) (lf 116560312827956)) (node (node (lf 105015240155307) (lf 8191210135125922136086) (lf 105015240155307) (lf 105015240155307)) (lf 104576584825607806998102042) (lf 2072701) (lf 8043735281518988918842))) (node (node (node (lf 14026940559) (lf 1022401787874983958) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665754) (lf 120958090969136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66528037642281) (lf 3260753)) (node (node (lf 14765211796) (lf 16846143582) (lf 14765211796) (lf 14765211796)) (lf 5973286981) (lf 8523735087) (lf 9371756731943835041836)) (node (node (lf 3825541157) (lf 7969669061156398088212) (lf 3825541157) (lf 3825541157)) (lf 9003002018649834406036) (lf 16712114357) (lf 9371900851529957670964)) (node (node (lf 8781505959233624260750) (lf 10335027226) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810645) (lf 1148555360443678910) (lf 126458467762266))))) (node (node (node (node (node (lf 548875) (lf 126459138850916) (lf 548875) (lf 548875)) (node (lf 11216124826914660876304) (lf 10335256602) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6376087639) (lf 3514795)) (node (node (lf 1543675923) (lf 15234940950) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 114361557975096) (lf 105015911211163) (lf 105015911211163)) (lf 136905372803303) (lf 3227993)) (node (node (lf 2214813711) (lf 82472767504396) (lf 2214813711) (lf 2214813711)) (lf 13490512069) (lf 17114718439) (lf 119858310889516)) (node (node (lf 11342766245) (lf 972858889278324756) (lf 11342766245) (lf 11342766245)) (lf 48934106587207) (lf 16443547829) (lf 9150620987438333214772))) (node (node (node (lf 1384601) (lf 8486529211176512684116) (lf 1384601) (lf 1384601)) (node (lf 8855234388183685070992) (lf 108856349261856) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832836817) (lf 3293461)) (node (node (lf 14295408787) (lf 1859616) (lf 14295408787) (lf 14295408787)) (node (lf 8523341871) (lf 15570108476) (lf 8523341871) (lf 8523341871)) (lf 893003) (lf 3359079)) (node (node (lf 6375530511) (lf 8117243010447808053262) (lf 6375530511) (lf 6375530511)) (lf 5436432455) (lf 1085498367919587536) (lf 98967723868206)) (node (node (lf 12550774955) (lf 122055723565076) (lf 12550774955) (lf 12550774955)) (lf 8191327264458147414166) (lf 2039929) (lf 2080894))) (node (node (node (lf 13624369291) (lf 9298276031209849946212) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 6789194542823244169252) (lf 101716973740197) (lf 101716973740197)) (lf 130307766132901) (lf 3260721)) (node (node (lf 2214797333) (lf 1044959919931719728) (lf 2214797333) (lf 2214797333)) (node (lf 13624729795) (lf 122060286967896) (lf 13624729795) (lf 13624729795)) (lf 1958059) (lf 3391859)) (node (node (lf 99517413499043) (lf 990869989521358862) (lf 99517413499043) (lf 99517413499043)) (lf 14430150867) (lf 2023669) (lf 126455514972206)) (node (node (lf 130304007577741) (lf 1044917583901622294) (lf 130304007577741) (lf 130304007577741)) (lf 14564368585) (lf 1121531563521802424) (lf 138555109113976))) (node (node (node (lf 2214731791) (lf 1022413881966198798) (lf 2214731791) (lf 2214731791)) (node (lf 1405189058262794264) (lf 11140562982) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 9076870068535266394278) (lf 3350935)) (node (node (lf 14698111123) (lf 1022435875957178438) (lf 14698111123) (lf 14698111123)) (lf 12027736550504451858498) (lf 15906676909) (lf 3506557)) (node (node (lf 127005338427555) (lf 8560181040999756775438) (lf 127005338427555) (lf 127005338427555)) (lf 51132995510293) (lf 2007157) (lf 7822257255745224917044)) (node (node (lf 131404458762415) (lf 114359276273686) (lf 131404458762415) (lf 131404458762415)) (lf 9224371956933029609626) (lf 139105000128732) (lf 9372080998813587701818)))) (node (node (node (node (lf 1335435) (lf 131956831289446) (lf 1335435) (lf 1335435)) (node (lf 11879702697) (lf 118757591285786) (lf 11879702697) (lf 11879702697)) (lf 8523604055) (lf 3227913)) (node (node (lf 12013707411) (lf 1022421579353014298) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 127555697705016) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 132506789388489) (lf 3391835)) (node (node (lf 4228128791) (lf 96766418878476) (lf 4228128791) (lf 4228128791)) (lf 14027399365) (lf 1974385) (lf 9150422824656682041388)) (node (node (lf 11879653541) (lf 91269397528596) (lf 11879653541) (lf 11879653541)) (lf 122610110882003) (lf 8121147495) (lf 117660227125306))) (node (node (node (lf 1006739467) (lf 9150621005030519259220) (lf 1006739467) (lf 1006739467)) (node (lf 12148170915) (lf 12751192096) (lf 12148170915) (lf 12148170915)) (lf 14765719760) (lf 3211553)) (node (node (lf 954862087250813074) (lf 1022418281489170468) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 140200551866543) (lf 108864805060676) (lf 140200551866543) (lf 140200551866543)) (lf 811083) (lf 3506535)) (node (node (lf 1335331) (lf 693632410088325134) (lf 1335331) (lf 1335331)) (lf 12322920488879407054862) (lf 1085497268139327664) (lf 102266258800686)) (node (node (lf 12550758563) (lf 7010456384819777716246) (lf 12550758563) (lf 12550758563)) (lf 1777753) (lf 113643491687329514818043960) (lf 136353669906516))) (node (node (node (lf 9731940491) (lf 9372081032898448162936) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025317) (lf 8560118002699601379364) (lf 134702591025317) (lf 134702591025317)) (lf 9003074085041039229092) (lf 3227961)) (node (node (lf 5972959257) (lf 124806918275128) (lf 5972959257) (lf 5972959257)) (lf 1613893) (lf 1663147) (lf 3375481)) (node (node (lf 125905692598437) (lf 90169483231246) (lf 125905692598437) (lf 125905692598437)) (lf 14698602707) (lf 2007219) (lf 9298113871936450363438)) (node (node (lf 1062946280693907596) (lf 792716001816215574) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16711884953) (lf 1040507) (lf 119859250413626))) (node (node (node (lf 3288473613) (lf 124804502126612) (lf 3288473613) (lf 3288473613)) (node (lf 16711622837) (lf 8560118009296671146032) (lf 16711622837) (lf 16711622837)) (lf 62129454243941) (lf 3342661)) (node (node (lf 981886983751221386) (lf 1022435876628267088) (lf 981886983751221386) (lf 981886983751221386)) (lf 126458200129735) (lf 8523751535) (lf 3441023)) (node (node (lf 126455515512999) (lf 120955809267726) (lf 126455515512999) (lf 126455515512999)) (lf 121510599237829) (lf 8121131061) (lf 126455917625396)) (node (node (lf 105015105872015) (lf 122055857782806) (lf 105015105872015) (lf 105015105872015)) (lf 68725718605909) (lf 14093884496544902529086) (lf 131955623329876)))) (node (node (node (node (lf 1597603) (lf 136355548954736) (lf 1597603) (lf 1597603)) (node (lf 132503030849681) (lf 127553684439066) (lf 132503030849681) (lf 132503030849681)) (lf 14967070935) (lf 3195149)) (node (node (lf 14161207443) (lf 124805710135328) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 13153894460) (lf 68723570860077) (lf 68723570860077)) (lf 136905372803241) (lf 3539291)) (node (node (lf 6375858209) (lf 127552744914956) (lf 6375858209) (lf 6375858209)) (lf 15638077641) (lf 13577312605488510795824) (lf 119858310889516)) (node (node (lf 15637815465) (lf 882786895388966932) (lf 15637815465) (lf 15637815465)) (lf 122610110881943) (lf 7986798679) (lf 1736788))) (node (node (node (lf 9597722763) (lf 9372062998708729348180) (lf 9597722763) (lf 9597722763)) (node (lf 837768498751226002) (lf 13959299104) (lf 837768498751226002) (lf 837768498751226002)) (lf 1892579) (lf 3195173)) (node (node (lf 117657945956498) (lf 15235055652) (lf 117657945956498) (lf 117657945956498)) (node (lf 1556664) (lf 118760544075846) (lf 1556664) (lf 1556664)) (lf 1958125) (lf 3457387)) (node (node (lf 12013838499) (lf 8117261024846317568014) (lf 12013838499) (lf 12013838499)) (lf 1513271052884049936) (lf 958515) (lf 119858445107246)) (node (node (lf 33538393350181) (lf 84672461881366) (lf 33538393350181) (lf 33538393350181)) (lf 12691760790363645214744) (lf 136905775456441) (lf 136353804124246))) (node (node (node (lf 3154255887) (lf 124803965255692) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319124) (lf 118758262374436) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1892455) (lf 3391803)) (node (node (lf 14563877015) (lf 16845832248) (lf 14563877015) (lf 14563877015)) (lf 116561655931074) (lf 8389533805) (lf 3506553)) (node (node (lf 1026919682362613922) (lf 8191183109130111352846) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 14698569875) (lf 2023603) (lf 9372062977818008420398)) (node (node (lf 26941189316623) (lf 936831191234347030) (lf 26941189316623) (lf 26941189316623)) (lf 104576584825608357357961242) (lf 2089211) (lf 138550948364346))) (node (node (node (lf 5436219409) (lf 1022435872601735188) (lf 5436219409) (lf 5436219409)) (node (lf 1116994424494424216) (lf 108863462883376) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 66528037642341) (lf 3490127)) (node (node (lf 14832279693) (lf 15235481688) (lf 14832279693) (lf 14832279693)) (lf 5973286983) (lf 909415) (lf 98967589650476)) (node (node (lf 3825541159) (lf 675621310113693716) (lf 3825541159) (lf 3825541159)) (lf 134704738771093) (lf 16980582645) (lf 8043735278220454035508)) (node (node (lf 8781442908838841073806) (lf 990876586591125530) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1810651) (lf 140204310257855) (lf 138552827412566)))) (node (node (node (node (lf 1188989886728962064) (lf 139654889193596) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 16174686381) (lf 96761050169376) (lf 16174686381) (lf 16174686381)) (lf 139652943790294) (lf 3178773)) (node (node (lf 1243022086067363858) (lf 124807857881120) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1564735) (lf 990910671452045372) (lf 1564735) (lf 1564735)) (lf 9150634525732254580904) (lf 3514795)) (node (node (lf 4228079631) (lf 6789077437138304417806) (lf 4228079631) (lf 4228079631)) (lf 745547) (lf 132507057856721) (lf 139649520484396)) (node (node (lf 3959808043) (lf 9932603412) (lf 3959808043) (lf 3959808043)) (lf 122609976631447) (lf 17114783975) (lf 1884262))) (node (node (node (lf 10403045515) (lf 9298239996915272777818) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 14898937888) (lf 33538930286629) (lf 33538930286629)) (lf 57731139018789) (lf 3408175)) (node (node (lf 1677910037) (lf 1044959919260631078) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 120960238452816) (lf 4765294659) (lf 4765294659)) (lf 1941675) (lf 3441009)) (node (node (lf 1351717) (lf 78069352366094) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 811091) (lf 102266258800686)) (node (node (lf 97318390292645) (lf 936831191234117654) (lf 97318390292645) (lf 97318390292645)) (lf 14564384969) (lf 136905641107641) (lf 136354072559706))) (node (node (node (lf 11678122127) (lf 15234859020) (lf 11678122127) (lf 11678122127)) (node (lf 1515577) (lf 8560081975002093977638) (lf 1515577) (lf 1515577)) (lf 131407277777095) (lf 3522875)) (node (node (lf 972878684850667668) (lf 1022431477776384068) (lf 972878684850667668) (lf 972878684850667668)) (lf 125358554284229) (lf 16175177957) (lf 3391869)) (node (node (lf 1324083581899038754) (lf 9529950222) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 48933972369477) (lf 1859795) (lf 117659824472116)) (node (node (lf 97318524510351) (lf 104463671476246) (lf 97318524510351) (lf 97318524510351)) (lf 122610245066907) (lf 14020088513050675347548) (lf 9150539925943575281722))) (node (node (node (lf 11879456909) (lf 124804636344342) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550600218) (lf 122057602613296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 108807751456828358694338600) (lf 3342673)) (node (node (lf 14765211788) (lf 15571116136) (lf 14765211788) (lf 14765211788)) (lf 7047028805) (lf 909359) (lf 102266124582956)) (node (node (lf 7046766629) (lf 82473304375316) (lf 7046766629) (lf 7046766629)) (lf 9002984002601856041108) (lf 16980549861) (lf 8486529193584326639668)) (node (node (lf 1450033) (lf 90170288537626) (lf 1450033) (lf 1450033)) (lf 2072797) (lf 1148555360443547838) (lf 131956025983066))))) (node (node (node (node (node (lf 548883) (lf 131956697071716) (lf 548883) (lf 548883)) (node (lf 11879702701) (lf 8191210137324945391642) (lf 11879702701) (lf 11879702701)) (lf 8523604059) (lf 3383707)) (node (node (lf 1812111379) (lf 16845553686) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 118759604551736) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 132506789404873) (lf 3277145)) (node (node (lf 4228128795) (lf 936825693675978764) (lf 4228128795) (lf 4228128795)) (lf 14027399367) (lf 16040911023) (lf 126455380754476)) (node (node (lf 11879653543) (lf 9932374036) (lf 11879653543) (lf 11879653543)) (lf 48934106488855) (lf 16443416757) (lf 9150666023434607001652))) (node (node (node (lf 1646745) (lf 8855464092651374805076) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 122052099407904) (lf 1466419) (lf 1466419)) (lf 14899970264) (lf 3326229)) (node (node (lf 12147957909) (lf 2056224) (lf 12147957909) (lf 12147957909)) (node (lf 12819325103) (lf 120959030493246) (lf 12819325103) (lf 12819325103)) (lf 892971) (lf 3408231)) (node (node (lf 6375858199) (lf 8191029986742780477454) (lf 6375858199) (lf 6375858199)) (lf 6376005703) (lf 1085498367919587504) (lf 98967723868206)) (node (node (lf 11745452195) (lf 127553281785876) (lf 11745452195) (lf 11745452195)) (lf 9076798002144061571222) (lf 66527500640313) (lf 117661971955796))) (node (node (node (lf 1206988890464952330) (lf 9298240003512342544486) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 101716973740181) (lf 8560081973902582349860) (lf 101716973740181) (lf 101716973740181)) (lf 134705812644005) (lf 3309873)) (node (node (lf 3825410069) (lf 11811971120) (lf 3825410069) (lf 3825410069)) (node (lf 14161600707) (lf 127557845188696) (lf 14161600707) (lf 14161600707)) (lf 1859787) (lf 3424627)) (node (node (lf 125905692565667) (lf 999877188910317582) (lf 125905692565667) (lf 125905692565667)) (lf 14698586323) (lf 2056437) (lf 136351119769646)) (node (node (lf 792728653582860428) (lf 10066591766) (lf 792728653582860428) (lf 792728653582860428)) (lf 16711885013) (lf 1121531562716496056) (lf 139654620758136))) (node (node (node (lf 3288473615) (lf 15234875406) (lf 3288473615) (lf 3288473615)) (node (lf 11511308765289616048152) (lf 118758396592166) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 8781695141208057757862) (lf 3547567)) (node (node (lf 12550627467) (lf 1044959921408114758) (lf 12550627467) (lf 12550627467)) (lf 117661167575234) (lf 16980484269) (lf 3359103)) (node (node (lf 95668787273890) (lf 108861181181966) (lf 95668787273890) (lf 95668787273890)) (lf 121510599237843) (lf 8389599349) (lf 9371783757939645825076)) (node (node (lf 131403519221903) (lf 118757322850326) (lf 131403519221903) (lf 131403519221903)) (lf 9224362949183415074970) (lf 139105000063196) (lf 117661971955796)))) (node (node (node (node (lf 1597579) (lf 136354877866086) (lf 1597579) (lf 1597579)) (node (lf 132503030849705) (lf 120956614574106) (lf 132503030849705) (lf 132503030849705)) (lf 778327) (lf 3260681)) (node (node (lf 14161191059) (lf 15234973722) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 12751192124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 132506789388457) (lf 3440987)) (node (node (lf 6375612439) (lf 101164465455116) (lf 6375612439) (lf 6375612439)) (lf 14564270277) (lf 62129454063665) (lf 9371783753541599313964)) (node (node (lf 12416524453) (lf 96766955749396) (lf 12416524453) (lf 12416524453)) (lf 119311441748167) (lf 8121147479) (lf 119859250413626))) (node (node (node (lf 1812045835) (lf 9298194957620464107604) (lf 1812045835) (lf 1812045835)) (node (lf 12148170899) (lf 13153894432) (lf 12148170899) (lf 12148170899)) (lf 827491) (lf 3244321)) (node (node (lf 1237015) (lf 124805576097828) (lf 1237015) (lf 1237015)) (node (lf 139650796044462) (lf 118760409858116) (lf 139650796044462) (lf 139650796044462)) (lf 811051) (lf 3178857)) (node (node (lf 2617548835) (lf 693632411967373326) (lf 2617548835) (lf 2617548835)) (lf 12322920488879004368910) (lf 974965) (lf 1425454)) (node (node (lf 12550758539) (lf 8117261029244364079126) (lf 12550758539) (lf 12550758539)) (lf 66526426882133) (lf 13872496543862660726840) (lf 138552693194836))) (node (node (node (lf 11610988683) (lf 1022395190134030348) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025301) (lf 101166076067876) (lf 134702591025301) (lf 134702591025301)) (lf 8707908163813707907236) (lf 3277113)) (node (node (lf 5973155865) (lf 1022435875017654328) (lf 5973155865) (lf 5973155865)) (lf 1459212463588810818) (lf 9224444023323630321834) (lf 3408249)) (node (node (lf 125906229502117) (lf 91268994875406) (lf 125906229502117) (lf 125906229502117)) (lf 14430134467) (lf 2056439) (lf 8486484154289517969454)) (node (node (lf 1062944631225090188) (lf 96767089967126) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9150562459341049888920) (lf 1007707) (lf 125356808634426))) (node (node (node (lf 5435957261) (lf 1022407285298987028) (lf 5435957261) (lf 5435957261)) (node (lf 136901614280873) (lf 11811651632) (lf 136901614280873) (lf 136901614280873)) (lf 66527500755045) (lf 3162439)) (node (node (lf 10403094669) (lf 1044959922079203408) (lf 10403094669) (lf 10403094669)) (lf 1646665) (lf 925807) (lf 3473791)) (node (node (lf 1384489) (lf 8560289127390813863950) (lf 1384489) (lf 1384489)) (lf 121510599237781) (lf 8389566565) (lf 136351522422836)) (node (node (lf 131403384938639) (lf 127553416003606) (lf 131403384938639) (lf 131403384938639)) (lf 191321265094740) (lf 14093884496544902398014) (lf 136353669906516)))) (node (node (node (node (lf 106663500726410) (lf 138554572243056) (lf 106663500726410) (lf 106663500726410)) (node (lf 11879686313) (lf 11006148640) (lf 11879686313) (lf 11879686313)) (lf 17114587355) (lf 3244301)) (node (node (lf 12013756563) (lf 124806381305888) (lf 12013756563) (lf 12013756563)) (node (lf 68723570810925) (lf 13288128572) (lf 68723570810925) (lf 68723570810925)) (lf 9150666052579048063176) (lf 3195229)) (node (node (lf 1812127759) (lf 7674512145478718750734) (lf 1812127759) (lf 1812127759)) (lf 15638143177) (lf 132507192074449) (lf 125355869110316)) (node (node (lf 15637881001) (lf 936830091722719252) (lf 15637881001) (lf 15637881001)) (lf 135804250415303) (lf 17114800375) (lf 1753174))) (node (node (node (lf 10403029131) (lf 9372081013107238862932) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 14496235552) (lf 1482805) (lf 1482805)) (lf 1859779) (lf 3227941)) (node (node (lf 117657945956498) (lf 1022413883576811558) (lf 117657945956498) (lf 117657945956498)) (node (lf 1556656) (lf 120959567364166) (lf 1556656) (lf 1556656)) (lf 1941731) (lf 3285391)) (node (node (lf 11476983971) (lf 8191048001141289992206) (lf 11476983971) (lf 11476983971)) (lf 16174948553) (lf 974947) (lf 126455514972206)) (node (node (lf 26941055082509) (lf 828744798566613014) (lf 26941055082509) (lf 26941055082509)) (lf 12691900403601495359512) (lf 136905775325369) (lf 138552827412566))) (node (node (node (lf 385039) (lf 1022413881831981068) (lf 385039) (lf 385039)) (node (lf 9002839869819446395028) (lf 122056797306916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 57731273252903) (lf 3440955)) (node (node (lf 12416393365) (lf 1859644) (lf 12416393365) (lf 12416393365)) (lf 125357748953282) (lf 7584194605) (lf 3187075)) (node (node (lf 1026919682631049378) (lf 101164599672846) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 8043744303020015894674) (lf 2056419) (lf 102266661453876)) (node (node (lf 91277957943850287122169894) (lf 999881586957058070) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 104576584825608357357895706) (lf 2056411) (lf 139650460008506))) (node (node (node (lf 9731956877) (lf 15234924564) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 114361021104176) (lf 1531963) (lf 1531963)) (lf 62129454227497) (lf 3211601)) (node (node (lf 10335977612) (lf 16846094424) (lf 10335977612) (lf 10335977612)) (lf 7047028807) (lf 7449927727) (lf 98967589650476)) (node (node (lf 7046766631) (lf 6789077440436839301140) (lf 7046766631) (lf 7046766631)) (lf 9003002018649834406084) (lf 16712114405) (lf 8412670159695316156468)) (node (node (lf 8781505959783715651726) (lf 999883785980084250) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14832853205) (lf 140203773386943) (lf 139652339056726)))) (node (node (node (node (lf 1253521) (lf 9298122900026426048596) (lf 1253521) (lf 1253521)) (node (lf 132503030833297) (lf 11811553312) (lf 132503030833297) (lf 132503030833297)) (lf 14967087321) (lf 3195157)) (node (node (lf 1243039678253408274) (lf 124808529051680) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 4228341807) (lf 14496235580) (lf 4228341807) (lf 4228341807)) (lf 9150666052579047833768) (lf 3375461)) (node (node (lf 6375563279) (lf 675618013457858574) (lf 6375563279) (lf 6375563279)) (lf 14698504387) (lf 132507057856689) (lf 8043735273822407524396)) (node (node (lf 3959775267) (lf 108861583835156) (lf 3959775267) (lf 3959775267)) (lf 122609976533143) (lf 17114783959) (lf 1966192))) (node (node (node (lf 11476787339) (lf 9150621013826612281444) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 15570108448) (lf 33538930286613) (lf 33538930286613)) (lf 107598678076773038304280644) (lf 3457327)) (node (node (lf 2214797335) (lf 15235072038) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 122059750096976) (lf 13356277955) (lf 13356277955)) (lf 1958115) (lf 3457393)) (node (node (lf 10773132750418941878306) (lf 855761998686978062) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 5839167571) (lf 811059) (lf 116559910174766)) (node (node (lf 97318390292621) (lf 972859988789952534) (lf 97318390292621) (lf 97318390292621)) (lf 16711885015) (lf 136904835801273) (lf 138553095848026))) (node (node (node (lf 11678113930) (lf 1022399588314824718) (lf 11678113930) (lf 11678113930)) (node (lf 66524279119897) (lf 96768163708966) (lf 66524279119897) (lf 66524279119897)) (lf 131407277777063) (lf 3195197)) (node (node (lf 1269787) (lf 1044959921273897028) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 16980517101) (lf 3416479)) (node (node (lf 10847144907794660253730) (lf 8191210130727875624974) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 51133264076869) (lf 1859763) (lf 119858847760436)) (node (node (lf 105015240155303) (lf 107762206408726) (lf 105015240155303) (lf 105015240155303)) (lf 122610245001371) (lf 14020088513050675347516) (lf 9371900854828492554298))) (node (node (node (lf 14026940557) (lf 1022407285433204758) (lf 14026940557) (lf 14026940557)) (node (lf 94905178115550791936065562) (lf 936849882932019256) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506789404901) (lf 3424599)) (node (node (lf 120956615032972) (lf 639588115048153100) (lf 120956615032972) (lf 120956615032972)) (lf 5973352521) (lf 16175194343) (lf 1409068)) (node (node (lf 3825606697) (lf 84672327663636) (lf 3825606697) (lf 3825606697)) (lf 9003002017000365523092) (lf 16980549845) (lf 8855464075059188760628)) (node (node (lf 62125695688749) (lf 91269800181786) (lf 62125695688749) (lf 62125695688749)) (lf 16980353237) (lf 1148555359906676926) (lf 136354072559706))))))
set_option maxRecDepth 524288 in
private def p18408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x128a09bc043026d15f62ea857c8bfb17542fe45fb8baa17ea2ffc5d50bfd17e62ea85f88c03175430043e58bae0f921f1c5d707c50a3e2ec828e87d3175c1f443e18bae0f821f3c5d707cd04ee21c813a859710dc1654469886a11a2226c43308991146219845088cf10d42334465886a1192231c43508c50a262ec82888cab172c32a444f8866113a229c43308a5179e2e985e696cf175c5b345e3852a03842f18acc976306e40da890a975f016401f80418082133a5d6c9ff143604144a74bab92e6041450a4ba9869e0d4400b43b981920ee25d3c10101f62e9601b805289e713cc22d4ba380f627d6020805a8b9315dc24585c0850b0a14267444b8aee2b9c22545c78b8e15142e449c1885a1c3e1e5870e928b27d44e08117128917b62e585ec974315bc26c85df8b96177a5ccc43517312e7e2cb8b80973b165c3334b9b94a626741208a80959f0c745674add833a2b725ccc4850b322db25cbc485165b13fc29345ed8bbe2cb42f646738d8219ca1dcc36307710e3e1c78562972b08d42b14b93898a14a25c8c63f0cb12e3e21e88fc971b05c445e4b8b971600725c3c01d1716012a5c0c5010bf52db627f84648d47140c10985268d071b04351460d8d96183400e454f81a600aa260c683098214a45c0854f0a8e088c5b98afb079a1712584c1df02d118a636b86288e1f0f3401546c58dbe1b142a1468396da2e0419c854f0a8e2e1c57d85c48c1f183c00e43b98772027c341861f8db2187a30ac6151612081237dc6fb05261c3a1dcc2fb07712e2e5be860a8d0b1a143658b898c5e04aa5c3c49517092c7e58f8614970b0f345c1c33900551b1e36986c70a8519de33b8b7d8db218525b6cb810a9e13042a385270a4a170c5be8b6c9703153c2608547092614945bfc3130b812df62a785470b82036c2e14b7b9122040c443460f8c1e027c35b862288bf007422f86868c6f1b2c31b4b7980f600aa5bbc0db00552dd610982b896e7088c110802a96a3066c14a827c8cbb2b3c2b884a50bb90e0613e865d07b50de61bc854b0701199e2ea850916a1197632e86670d292dc62ea859d0a0a17ea143c2870bf519fe369867e8ceb1a7433a4b6f81b62db60c986e7810200aa355c6670cb9194e36086aa8bdb1b9c32985cd0bda14ec13c4b6b95ee1b6a5b4c59109e617aa5b3c4c70aba0f9a578c2e308b12b2603c805a89330c44015428d8bb212641468ac9046208cc5a445e58bb217942f3854d15e12d9622f801c8933176426681ad035e12625b1c62f0c9b1b2c32646518d361942303c4ed0c0d0a1e2aa828696b713b42f546b58a0614a2259c6b509652d0e28085f88dbb0fcc2f2854b07c11a2e2cf85f88c07180c36e428b8bb206a4153828a8c0f173c5ad8b430d1617ac303852f0db617725b0c6e90d152d0e2e783d707aa12a45a145f18b9a17c21ffc57f07fe17925afc4f90be12d7628085fe96b7172c37386eb0c0e180c36d868d16b52c9600e8b2504cd2d6e1eb83d5094a14cc2ee4b59812202ea5abc5d905150eae1a4834b002d0e961d5855307492d562e685dd166e2d4e2e6859109e617b25a8c2ad0bf51ac621a843902d11a4e30386b1096518163028692969f0f240154b4d8bb20a32575c4070b9a2d342ee86db0c0e1a2c3738aea969b101c18e84f90b9a14bc29985eb15ea0f4a5a5c6df0d192d26190831f002d2bd657a868c968f139c0e44b458d521bb25a1c5390bd52d0621b8439002d10362c9840d0bd52cfe36e86df0d752cf656586b8967713b459cc5cd0bd92cde59686e68d531b4c3544b35898a12d40e44b33898a130414341d78be62cac0eb4b3181aa02ca2f5c5cd0bd52cbe3458b2d8dd21b6a31fc6c10c7d2cae31f86c10ddd02d602f805d0016007c05a4b29811202b2593c1670a0e2c02132c265003a2c96327845f8d6e183a0f0c45f03c205a212dc18502620552128c2510a9a096a591c18703be059a590c61f163f1b64316408f869a0f8a046c08f011a158a58ec22b050d2c6e183833a96330e341c98562962f02641b483dd06ad2c5606b802a88c310d423084ce894704c40a941e9852a128a0d8c2c505cd04de0f48285026e06c250cc17303022862589c18900552c460bf8260961f000c586c17b027d2c2e1ef84ce96131b643204b07861600aa582ca3f0a1e28d2581c4350baa16742b146358db218d2580c185026205aa57fc1df15fb061c0b6466f8dae19ba32dc5d50b2e15f22f1c5cb0ca6196c30386050db61a4c1ea83d70a6612942f0457d8a120aac2fd44e38ba6138c2be85e28aeb174c1fe85750bc92bee138827300552be618a802a95ef1ba43294af58c061baa568c5d915a12bce27381cc95e312f41434aef84560962576c43308952bae2e684f9063a17ac29c83d295d309b412a4ae7861e1702572c0e105012b7e2ba8ad98ba6179232ac57309b60a5c2ef44a38b9a2b7c30386db15b2195430186eb0bde17c429784a30bbd2b6613d853515b12b8e3758ae18dbe195256fc5cd0ca61b9c13d853b0bdd2b76114827895b7174c2f14ad984fa129c2ef4ad78bb20a1a56ac311093d2b4e2e6868b0d1a181c30186db0dd6177425185ea95a3069414546b389661bac36f86b2959f173c1a083ed07a52b362e780e104f92b2e37486e695930f9c2b0828c89330f9c1a98355002d125e24b80290931) (ReplayFast.packedGroup 6 0xce4211833715f6171a361c4310d8533362ee8b2f16a1332e15485fa97b717745ed85a897cf181426a8be697c313bc218847117c1332606980b8971318345c44cc789ca0732662c33108d61442661c23d08813306376869b0b51023e20a808e997f08bc0468258997b11fc27f8524997714043454ae785ba0c4457345f9882e17e265cc31105ad32de0988166996b0c7c16b4cb38322126a5efc6ef0dda1a0c34d84410b5604f45ef4cb18aaa094a655ccab0ddd0e8e20a83a28dab1b543764caf88ea10fa051c22f01460952656c34707ee309a655c6a10a2532a62b982930bbd329e1468742987b139461e4ca58b7216cc2b14ca3816e328604a80930ac5327e04e862584c21944312415f88ae057a64ec51d0a2e133a64dc24b015932361888c8c9933137424e4665884a14a215ec2bd059d186e16786650c351b4e3698ac6992f0c2c1764c958a8a154c1bd4c9385ee1832648c17b01822d92647c197062e16fc250437186d20dc42b145438ca6150a646c44305ad31d603b8c749917025c2b14c89810a027a643c13502a9321622484a0990702740008046990316fc13a4c7f8c2e011a63ec087013d1b4615f86d109020b6263dc03500ee016a63ccae304f131de0c6815498eb00d402946d58d3616aa340c6810da9184e30986cc8da30c14368413f825e04fa639c1c102a531c62a68b4c98df045c49f4c6d82fa2d925abc2a916ad2f3e2b88bce96af0a245ab8555098a17ea614c2ad185119de03783350cee011a635c091016d319e0cc8c328de31a5430286ab0de2319a0ebc4fb03ad31a618b84a098cf0a8c2f885ef095614ec1404c65854a319235bc2930d6d319627d85f0985b0aa46158c2d15b5318e2c686c698c3160456d46bf853e067435f4c5f834207da62ec06b009509fe070827e98b70d041ea4c598b2e315e1e385c098ab053c12c4c538bba314659b85ee989f16145764c3b8ae6136c61d4c4d80ae25c45ea8a12966717f42ff85551665312e2cb85fc9893136c2ee4c35854e30d2623c207056d31162cb8c438af609b42e24c4181a202ca61fc22b169930f60a7844c98770a5c2f04c3984560a2236bc4fd0dad30de2c380ab06f930d60d48b1c9867015c27e81d895d315ec5744c31899a0732196c31d00ae13f41964c2f81aa02e2616c4b5097a0a1a615c5450a9a2ccc2fd4c298a1206a41434c278b0e02ac1bd4c2586f60de4611c58305ad30860d68ad6983f08ac12a4be3867e2f8a60ec61f0c15306e0a78c1989ca114a60bc1a515ad3056115856287a7162c2b383d29827180c2ee4c1189b215bc2ee4c0f807e017a606c3411809302e1fa842698130b0c16a4ad38b3a14142fc44a5854e2f321e9cad307a6129425485dd166e17aa602c57107da197456983d30dd63012603c26d0b85301625485ea980711ac16f846298030d1c1bb4bff966e177a5fec13502a10a36075828c84f708a4149827a97f70afc173427b8bbe2dac13d4bf98a0a1674184831708c52fde282859d08d2118c5fac18b09412fce08189dc97e303cc0414bef946a2fb6518832912952fae09c8be98316059a5f3c6e50bb92f96167866500392f8e1d7838897c31b0c2d4869d0d99124651b8a31070e271a225c49108952f7e12e825297bb00f402c4bdb8c061b3a356c0910d4f034c0594675832e126a1c5c1a516990cbe18e83430d4e1ab45a586750d020f6c197811707152f660fb81f9034e05aa5ebc3890cfe1a3a5eac03d00bd2f4e51f8a370b4e288a5e8cb2f0bc12f3e26d85e0979b06a456b465d9696180c32e4bcb816218a430446df8b062bb21e1c59b004a0f0c2e386df0b892f2601e8ac8978f00f402d4bc58a122f0e2cb85f897830844106802a977f0aac5dec5090bfd2eee2cf857c977301ec02e4bb7929604344954bb5831a05625d9c19509352e161a08b51863a0f4a58bc21b042e00aa578c01301652b9604880b295bb1844323820486a30e941d1835101651ba620a834d07c11b7e2bb849a8dbb065424f46d980f2017236bc19909651b4e533845715691b4615f82ea8d970ebc2d443818ba20e020ebc5cd03ad178e0cd85e28d930cdc5c2465d8b961972225c43308951b0e2ca8af08d83175c36e42878baa0a1a35fc5d115c913ce21884f28d6f174456e46a58ba22d421c6c38d162d10fe217843e88b310c422c45ef8b9a17ba22dc43108b5184e37486128d3b1ba435246198d6e1862322c6b70c8919ee35b867a8cd71b2c335462b8d9618aa310c6cb0c4119c636586708d031a7434044b38d8212ca350c6c10d7d1a6e36986d08cdb1b4c35046658cca19b2344c6650d1119f6332867c8c8f1a6c323463b8d3618ea34bc6d90d2d19a636c86688cbf1b6432f46398dae18e22a1c6c90a85184e3618542803b184c00e46118c220072305c60b00391826304801c84fb102c15180e104f615042e6827d096214ec25585f30dd61a3636f868d07b52d7e2e68b5e84f3174413c42818ba20a0213dc5d104f509fe2e8827e8bbb172c2ee45e18b9617822f9c5cd0be50f5e2e783d687b7173c1ed43d38b9e0f4a1eac5cf07a90f662e783d8888310bc2204b9f8baa2e7a5c0c5d517012db621a8b6c96bb17545ae4b438baa2d0a345c5d50d1507860c381e0964f061459343ff8ba60ffa5a3c1a5168d023e2eb808e963b176458e44a3830a)) (q (ReplayFast.packedGroup 6 0x11c42c685aa9b3b11c43ce484b81c2212a6cdc4ef0a2535ee2188d7a972b004c00a8b948d2713d434946cb8ad6163c36544ad895a1b1a6bdc5950d8d1aae1168d7a8d2b14142ce8464895f022c05642818ba21a3c34a86c70d5612bc1404d99861e0b52197c2e3065e1b0a6cbc04f01f9252651d8949024a27126bdc1a31af52f865f080ec9b2b03b404581009b27004c0764d4b991603b262ac58518a9289e03e8052944303bc0e749d7875e20ea4e8cc3310962d2c31e495b81de092c0e34955927a26e40928a26927724ec6a589d69277043c085895a923b247451089b7024a24ea48ec95513a2044c48e484b8682102418e83da9087212c421846f108d212623a88489b231a9c05980a704a913c627885129b1f040403e8ba685830b0416a4d8d81b202b205bc0d5016d0f661a083d885930b241ab4d8b99ae127c5764be1801e0d5a229c56b17c105462298cd702a1362634986b89b0f08746c2c4e10a5132c62a28cb09b072f5402f803f1699360666480b901a209521f2c58b0f590f8e1fa835586a6339c1f183e506aa35fe190801686a70d4c18f83e09afb00541638be89af7051409d4d7984560e2a6bbc4e11aeb06940e44d738daa33926b8c197094132ae27684d319ca11d46554d6f8b2e17ea255c1a109c2133a254c40b01c217c42f784ab095214e41c04d6d87ea0a326b5c3f3082e1b062f384bb0d812e0e19b8b829ab713542b9858b19ca11d437786ed0dd61a0c34d8603088216ac11e85de8d6f32a45b586b6904b11d44124d47832a356a265c4cb1a8d340e0bb8d02849f035c1274c9f818e327a197c409065d34ee2c58d3a8787009c1e14be98a0a2fa228fc1950a3d07e60c981f89a0f031c6834cef89c233ba0afc17702bd1b4618886d08cbb0fb432e4d2d832234b263ec18f18f934460688d10990b06446424c81832e320209fc171027d32be2698cae9937035c64d46c389ea1b0a65ec4dd197931ce0c68c7289e716442794b09830e2c221c6c2c3071932de0c28cb69837161460d44c189721302593c131164d2fa62ce8be89a8f322c02280ec92ab042c0878954845f08bc6a3432d88120cb26b4c5971685348e6918462850f0aa41434d6783262dda6b2c18d02a1358e18a85231ac306542504d5f86260f3a6aec30705d9356e5b9849e9a5b0c446964d5981861832627c151189e054a28fc51f038608920f7c1ab03de01026abc07b178d3556067860c9aa701e45ee46998c321a626a8c50d06752fde5fb84969a9f01fc0294af9832a2be26a6c0450086133a6a5c113123d352604081950a4608926a3c22d002d35162cf8b80982b176460a4d4381ce038c5a04d4183ba2ebe03c8bae9a7f0c1c17441f9831e071a0f8c1f9098a07c269ec4850b8d0b6621b843305b1025604a8c6b07cd2f862ca83af17c134ee2b38bfe991302f46444c8b8132322a69cc02d00c6012269bc2f916c934d6184802a9a6716dc2de808c9a6300bc6904b8b97163482697c31509ca147425041d180f6016a0e3c1c7097a0742696c4490939320606d8c809a570c4416c4d29860e0b9a66fc15119be0552693c0db0b7e0c5c1e74d2586160b9a691c2bf060a0b52690c06f0091347e01780489a3b065c0154d1b87ee34661a383e69a2f122c26e8526849b0be41268d129a2b0c241734d138c5a04aa688c089016d19a60cb82ba849b2df4334824c859f0d1c1f1424d859e00140244245849a09142b14c8396fa320a687c2c105ad31f61228154849f02b4123824f0ac500ee0628c7c807300e401d84ce9a1b0e546854cd9830a33622bfc57f15b1342e06a8c6a83bb07740f384ce9a1301fc01d80529a0f021c120809c990b0c446424d058c2219441304d0385ee115c308863b02c1189e04380c906c2189c04f4095873a025405b4cfb81222cc20a0c171025e05025fdc30517f52be60408af898ef0c5419d48cd85f62d92456c03d168121be43788ad119a090c438486d90da032445048ef8a922b6a412c4711049237e037804a901f08fc063809c8eff10d43bf88150f0311b4407477f88ea11bc406477d886610d43be878108e21dfa46ec8dd11be0be44774b8d9a062e344594875819a031443a48af80ee33ea327cb650b4e193c1334873805e011a3c3c433087231da3c2c7870f0921be4578873047a21ba457c23f048222ba681c17d02ee22a246ec30105fa237267fccff0c15216e035807310b53406306860b0c2e320e30f8c8299ff187c0504cfd849633aa67dc03500b122de45b88c502e622f245bc18102ee22da679c30919e520b604383b8905320a4236882c8f0f11b43c34ceb886610e46754cf991fa23d42d388d299ef06440e54cf591c20d8c47a4cf3886a10dc1c882ea99e30c3416b4cef8432065c2934ced82d607ca12dc25b03e52dfe2a88549062a2dfa675c18f02a933a6105852699cf03a4072801699cb13b42c58b38987b161461e445f88be0ed2588c6110ca22c42671c4b5097a07da670c25b19b2337e2728aec8d130c241e746278c4e1a241da4cdd994202ea66dc18902d52ca60688b2899b304c40a84c21846230825f4c46917d2118a66bc45303222bb2657c569195d33562cb8cca99a7148428d84ce96bb0aa45ae4c058682101c6024cd1843a149a5ffcbff0bd5333e66785c707960f34296cb730a5714b425a852a999f) (ReplayFast.packedGroup 6 0x1bb434d87410ff61a0c21f846b0a8a387c5b685470b56056c38a81fd0332075a3a0ce210aca15ec2c5858509b203ac62983eb181a2c442a587410fa22e8461a874e8e8316142bd858b0bde159471084d918a61bbc34186ed0d3610fc235882b07d6303458885e90a8a329c3a08db38706396a653c7cd186a329a3a0c3eb0a8a36f43a084150dd2130c2328db302ca0f8a6d9cca7055d1d063a08db30f9536f62f58dbd0f9517ae20a8aa881d715ec2c580eb0dda17aa075ce210af6162c6068b110b0a151472c86eb0c0630441f5882b054a395472d8e5d011e03ac3c54e5d8f1e30d439a4e5b8f3e13fc1c487b3051a1e3272cc57b1caf162c2f5c4f90bd539563e88c350e6d371e3e88c5187ea2e860758dc7187d0e8e2a5854507452c46588857b0b1616141518b3718a22e82723c0cb02562d8c1304b118b022c443d14e0389fe13847014b1185462c442a3857b1c4215942c5858509b2314c2f7882b0f3d2c4614a86fe87670ec41d98b108b5716ac15d4b1182fe01d45884e218b0e1e5259bc5810f4517c659b85f08a8f152c2a485470a8a08747238e209b4b06746d247ef87da1fba710c4e1043a3882567cacf07da2f42140c28107b5394e2708b350a5139461fa84288af715ec3d04e4f89da17c2726c34107da3332197c595065d392e040833a965f16145978b849c93172c21783ed1b4a1b8c6084b2f87da2cba723c2bb048a2cd2722c30b03221282721c3ed0ff118061548b1d098a180270ec5010bf132be2a58545082e38742fc48318a1217ea2c2c5850f3520ae37786ed0d061a6c657482985461e4236ac58b0daa377a413c827106211bc4154825904a20a2422c47108da2112720c3c70af217125b7c57716dd38fe245852a96df14042cb8b6e847708ec6ef4caf8b1632ba206c4ed08190bae18482ea9c7b08746ea4e3b81de0dfa5b7c4dd0916345c2e4844b0a4a2dbc2e14d4b9a9a352a71cc03d01d938de054837896bf104c5af4e3598f6257268ec3151a3938ce4b8810b13d90f861a383f107c1384e1e3842c8cbb17c432e86ea98270efc70946cb8ad613541f68c130d9538c65178a3706c6261a147c233051d38be055858704b138b61a1840316a1183e042860e84fb0a8c13e46b588661ad26e5c55f1b9531662bc8c5898fb04d463e4bdf8ad22f7a715c021094138a620b84b50976389e2fc855307c1389615d8e23843a2e9a710c2bb0a521b0613486c09c3f0fb43fe4e1d87ea130c1f04db78b3a36da677c21d19dd1c8e14887229c2f009c70b4e1b8a02361a70cc18d0575385e00f833a9c2b0ff47064cbb883232ea709c42b0b3e0e94183834e8347068c0b34e11857e0b5a674c4e10a0633a25a7c4d90e2d0b4e2c1837f06f60b4c5a74e0f86f60dfc1e282d68b570974134826b0b5538362c08ad89c170ff426f4e09861e0dfa57ac5f3080e2bd2571c2cd06fd1b061358b8289530fcc360427d84fa2b8c2544e0787f60d141dd8c268be713e420385f29c0b036407c4e039b0e149c2448b829c0337f415d4df79bf6036c2134df5882a0fd46fb8df49bff12ec26185269bfb008400f82749bf7109c6af84289bf306f40e184ce9bef02042144df5882a0fd42138429077a0cea125c24b020137be15782b68b5737bc2d54df385762c8c15a4df1811636326f7c46b170614aa6f6c2b51bd7084c1574db983fa0aea06ec0a701b9319e0ff8c66998f0694663434d869a36e21aec69b0ad610bc1ae46c7833a2daa1aec35d0d8d32be2b58cae8127024c05d4b6b84f22dac2f04bcf89fe2f3a273c4e70bcd37a62a584bb07cd379e26a85dc9bcb064c58a4de3803e08926bbc21d1aed300e0d08c0287f30fe426f4cef831e2cd46774de18a061a8c0f8818b17b1304e60986ce979f13745e7435d8ad611d41ae4c61963a12f4630416d831605b26efc58b16b5184e2b5833f0c251ad621a849711f9195e10986b4847711d4269858b0ad61bbc37686570d061a6c220823b0b55195e23a842f0b1617342b586ef0dda1a0c34d835d0d8d137e26f85e6895b03842e886bf0502195c25683da979f11fc29343e9852a0fa45e74da5863a36926eec21d056d376e1a083d49bb313140e64dd789ba2bb26bfc3531afe0f826eac4e10399300e10381cd18f6317a349c4310d252bde20583d28cff136c62943898b1e0ebc19f867f0d360e2460186ca84ff2bdc13f4dd381f6040401b80ec9ba3353407b4dcf853e1ada6e6cc7b01ed372e2a484330946094a6e4c1350ac51a9654f8aa50b4e2a021a6c4c30699106e20d8cba87d32dac352434d869a106c1f44dc7899a0f9a691c5550c011bc627f847f1a462bb21eac0e108161bc41ea4dc5959633926e1ca3713ce040c5064caf88ea32bc1af85a895eb2bd45a84dc192ba044c5144dbf953e2a541b1899c8957162c60243a78a0612aa1a7c3a7074a0d3c1744dbd81d630e26ddca3712d6042c4f34db988361a2a5e6c05712b90ab61568bcc9b6f141423146138b1e184c3654db5861e0b726d9c0eb035230fa6d8c0eb01f910fe2d4835f087d318e2188c62965f2cbc6084daf87da200a6bdc5710b960cfc6bd4dad804e0cea6d5c403159d0f661f683d89b5315dc0a84da7860218326d2c4fd09650d762d4835d195d2e161f684091709368e09881689b4313ac238858d08b5113e272844e9b3f))) (q (q (ReplayFast.packedGroup 6 0x30560758c14814703ac051425981d6096212ac0eb04a91626075858897bf03ac5ef44ad853e12b265fc0eb1b2132a60758d808de3137437844cb8b1635ca263c4c709952aa60758cbe813b021404e44a7894e28b451e81291295129e2538aa9022225c2253c1150226258213cc60315c208a465484a704f12bbe6bc80eb0156039c57781450755347e4f4896d021628e2492c105124933d6088810d124d095e0758256965b0e5461740d381a602cc05c83a1194112262448b2c88df04bc0a0846f02c133c617c80730196182a161c37301b20c3c1e785b705aa0b0c1274c5f8046008424f48218ace15c44104b358af20dea593c06b1a3d2aae17c8301155507c61038c5f03e22c9c59a425381d6094a5e8c02b1ace06542e143d98ae20fb45e883d8826b03ac158825104aa063409a815299a3121c2924cc3896a13140e746c78ae60a4c3634cb98ae6379a657c41905cd329e524890d037629ba29ac2950a6932260758aee98df0efc2154c0781d6301a62bc4ed0a252ffe15382b697c7166424285c096d715e462b4b5b89da13545ff4b55823e045c4e148ad928e046c48d485b8a8a154c1bf485993e631bc4dd485389b62daa428c3fd15b1213e26a8b548dab0ff4273430580f60cea100c3051c2107560ea820089b311d427684d90b162d6c3778d3b0daa1a0c66147838d462292174c30905d11a8e035806517c6216c42786a310a2355c3c146a380d62f8c032884f115a01ac5f1885317c601ac3518065109e216c644810710b132260f18bb897c7019463d8866974310d421b8d3e80b3078c02c4883862a2e82351c88318f61a8a470c07102550b6e4708be305b531e66068c8898a30bdc5b24c4183c622ba608c0a1181b187c68948cf886610e445b8c731719057e03c815e85b7238446783fb05b522ce0c0817902fe22cc67e88d096db0bd45c448cf91c22db4216488380e201ac42b4785819a02fc44147838206214a358c0cb119d03fe0b786b1171900d601a803d01fd1df621a877d0f0a218c23a87828f0b10d43c2877c97c710cc21b830f05ad183e05e860e974310cc21a8ba097570bd46aa4ba18a462eca5c8c433086e32e24cdc8fd133623c221fc091087d2dd634f83a8887f10e421b843e8d9f1b3c2d4415f83c62f72004c15f08ae00241724b3782ee182a548c0ab0f0d000e001804690cb157c2a482550f0d20ae1778b3711b91a8e032807110c905a625f84b702d21a8c54885268d472dd425b86a30cae062c4154b758aa215245b48b750b85218e237846d1029217e4318103020a217a59fc513167e161a4a8c551086610d42a489510b852de621a8439030e05aa431c87d022e218a5b5c19b16d52dd621a8439031605aa391c6fb0fca1c8c3c448ef896e23ba5b6c433086e33c25b3cb6711f92da621a843919b52d9e45f845711d12d8e47e88e1087a22d2416c877105a223a54ec4c90abe2a725a9c317166d2d160cb882a966f06542ef4767886610e44cc46fb8df60a5c14a876685b710cc21b82da90f733d443b486190f62184085888882d310d421c816886fb0b341be41698442084c0b443d7863a0f5a597c5510a921712588c52305752b361b982d89573169c1324a9d9a862d32549c17b1711273621c84371399232645a88c9036e2172548c18b0d6127366738b6685b30c3c16c499b8a1e23224ccc18d02a525462e28317176522b604888ac90570c542ef4813883217f23fbc31316f11ba6249849500551b3655f8ab9065225c235fcbab147d1a6634c83ee831306240b342cf87e20b3a34fc08918811a7615287388d272a4c4cd8363153909f6149827c8cb3064c112445b8b26116a300c10512bd13ce5a98b4509e517b61558b7487af10241eb45eb833a30cc5c88acc8bbf10d4219849c8b572d8c09545358bda16ac29a8c788b572ce429785ec8b0f13542ef458588d211941628d248b03065c13a457b8322054a2b2c9cd021625422a3c9d9021625722a0c2d106fd116e2008bfe850f1404143443f806e005a16fc4691c8a1192075c58501d6388416f8b37087e1b6c5b08daa86cb26641b28a9086ab067407089d081d716043d183551c42161426c80eb033a392416fc2df0f3103ae3cb80eb0a8a1064300878a8747255c4e9810b14450d5607585450afa1cba18dc4d303af174420481d685bf32bc07541d781c20c746d286590d22056e35f854107b503ae2c380eb0fe616142f584d9105603ac2bd85650b56204c2c6815b0d3e1b3436d81d682b71a742bd80eb0b56204c2c68b110b0a17ac26c882b0b0e15942a586c30fee056c60886e10d3616a41d683a305be13d422c415b882a1a742e583eb0a8e0d5437487d7063613d4349845b0336056c355871c962317ac07585851b5e304436d8b61170a200a415c5850af611bc07585ab10251fee2708cd08e83163c5f145eb81d6160440e45ab81d61e942a285050b5617e43cc45ab9c422cbc59b454787d61fcc5d08dae887f0fb460840eb88262cdc2bd8e210b0a159407584d90b1611bc5b486ef0dda1bac341869b0c06075e21f8c1081d72c442a581d71b8e075c3a081d301d62c442f4854b0a8e16ac2f58c51055d16ae6b687ca8a8f15ec2c585ef0dda38842c2856509b2314c41583eb181a2c442a28db283af15ec2c58e21181a03ac2b2858509b2314c2f7882b0dde) (ReplayFast.packedGroup 6 0x156c500461995d21554621455b943e040c4e7447b976e2584516810b13b911de0c1864e806b0fec01a4473801a004407644438d9a2edc42c431180e60c42134c0c7018a02f44db414988f611dc239883e8263188c30c8d38806b02ac0a48035007304c40804035829202ac08080510296241c0a286ab01d600e401a8e090886036c15d403981560524080805102961aac07d80390ab60aea0a5c14b04d2094201ac03507551aae05581c1120d04c602780ab184e0d241a581310d55241e075825904a2158406d89019c1200aa47fc8ff15820bdc55948ff86020bcc55d406f9202241c037806911fd241e483806312812406035807300ca24020a4c9830291002617b8008822f27ec4a58117138d260e01080ab174d05260558149020125de0928a328c1f25a408589e48bbf032c05f89768ab71ab4026444380ee00aa188c06512d10b5e50c8986829302ac07d81490072381c1e283c918d600ac03e807700990526613856101560de408080fb04b200dc0a48023174d05261a483ab02920b5a117c4d50ace2cfa026c953143e042c4e740399b7209b401c822f06d214343078db9191e306c1b3856101560964080804d174d08be1fd860f0a1a396201cc60f1b72065c2868039191e036c18883fb015603ac1bf810105a208ba188c3fb0a1a02ac30780eb1c5a0dfa01cc0390c1e36e40fe80ab0a1a30dc642825904560c446b882d1032e02ac15b826b045e03dc6a682ae845f39ac24c403987f6183c6dc8197045e0c5c2ef850d191e02ac075837f0886260c01c8100845f183c6dc81970156143461b8b9106222b546b8850708862fd42ad822f007237425facc371307183c2868c851c5d25e65b885fb092e12d46c54917930625e40858916845f08bc7378496845f141c5fa40398ab6128424f82d10a0e00e41174a0b9416389c51a4e6f85a208ba5fac555062208bc15f82d117ea11a26a6c5d5032e02ac5c88311190a2b546b882590a0a110c1688d4d045d39b622184e8819303140644041835601040fa404d804601346b88149075539ae026822e9cb302ac61383790ac238b664282589c4f040c4f2460f8c1e02ac11b8359160a389c28780a1134106e60bc8b86809706e40254e27934e02845824da78016014a6aac08501610b1e5fd82e7058e0dfa033c07100cd183e1fd860e98ab27bc08589729643044c08589ea826308bc00b813104b1032606480bd137d25ee05f80cd12f5019e033894a943325f408589188d571aac02783aa8c1f36e459080db0156040403f80fb06b2381c6358c5501b60c4c589823704d202843fb8d35143228fc51889c712960bdc033860e98ab36e405580fb1642036c7038c6b0846261c4d2810f12f92c86055810101f600dc61383790ac20d241868d4f18aa0b5a050c0c501422c844704c11818a3042678c1ed196d193e181864e999b187c6784ca7873e02ea051c0a301651896063862501412bb6272857715d90a86150873494c303ac124856294bb07045134a5b94ba296c0c0817314c1296e52e8a5b02ee29b252ec175030605fc52e4c4982622c8a5d8c4cf07be352a549c0cb15252d5606a8d3493e3060c6d349b9854a1cba493ce4f1bbe1a72456c93d13e2045c4dc4859935a27cc08589308d9b1b3408e81070232246a366c859020a040c490461b87722d540818109124d07ae0f58c0e87730ee45aa88ac877324b44d4812513ed0cae1dc83630002001c30d43278d9a0cac19389668a67329c5d88d5489fb136c0cc85cb063a13f466684b30d221b8c5a885331891333629e853119992f5e1a18bd71c59378e03e86588d93396419b83390d922bec11082b89a1f068463bc43309ca133a29ac19b0a6919be26684c5082e389a1dbc0c3070e0eda004c6390cde0022251c0810a4631da0f0c13103c20c4422484a31a1e37e25aac10516a924d60128de2846b003411a4139827205aa057c0af128a040c08589349cd301e40154e67939225340858a16846b002c11a4e658306032c2d5c5ab04cd10f60dd843d0e2d1af635e8c569cc7008c0148224942b2804505850f14293986151878a86db0db46da4e5f853a0ada2bdc57b04a5397611681529cb70fec2164e5986720cdc57d85c70a460ae272ac26d0569393602f805d001a00840b3468b88321a2a724c17f17111aa62b18377059a0b6a1c2c58f0d521a6c6318459070a16a270cc15304d238622f2c3fd0bc92bce0d28af2985b30b43d242578322065c12b4e099c120dea0d1c1a103453916129822d02cd348616a82d70b060dea407c085101d09e614982788c37186c6904e21831a094a6d1c0cf1a0906160c28da29c3f00e40294a219af206941158c5509ca053c51044f183fe13c270ec2a9173d122e24585248b93166c1df85c89c230c34701c07f0675371e19c842c9b7b165c70e4db380fa08926d7c5bf057536ae13682ba9b4b0fdc1464d918c4602726c0c23f193d35ce19787148e8b1d1419787429aab24440db8a5299bb01141914ae38aba2b8c16d45598aba154c2ac854b19b917c62f885868dcf0c4c3734bb7976e048c08889c69a87087470141d580ce0752363c2290d8d17ae14f85ea982710646094acf8ae239322c2c571159d13d62618584865f13d4197409d817a0272043c087101d34ee115825280b301e402c48138b3e204a60fc0eb183d)) (q (ReplayFast.packedGroup 6 0x158a0c3ccf7005505ae2b28a1c829325840df80ef02d6108c4b081bf01b2061c4d78689178e052443388f1065223a20a4c16b12c2061c4d78bc71a1a05242fa847a8293258468681bf01b205ac0c38689135e2f1c211808b015a0f3c187831717f209bc12480eb08a2143c3078bed0562284447f814918a909260c3826f0bee25840df80d9011602b407585d50492158c66583dc84df25840b589af178e28ea0c3c961037e022c0c38bd5082e30a471c4187882e06fc1b9850d02d6108c0c38439086a10cc25f855119e62a642fd899b16120dc4548899a830f061c2fa8a44830f06fc1b5837506e614340b589610baa158c1e2818704de25e20c3c961037e0dac2ea83750ac603c42bf83730a1a061c2288285148a13a42fb8322850b258466185fb04df0a0c11a418792c206fc1ba836b06e6108c68685d50ac60924355850e82d725840df80ef12c206fc0b5808b17aa2e7420b8e3882d70a1421c8435037e258404580d9078e02b42cb81870866157c160826f02d6326c2df8cf305b20dc2160c0eb0af6170a142c961037e022c06c83c7015a09b40df8961078e17542cb84f50846105c0c385f70116036405680eb098e343428685c308d60a14129856104560c8c4948e6d09d23454240860f082e0b022a3c7f510020cbc40842c9927a0ca451242c194a20e8c23082c91422292c366817b05822532164ca1703762422142c0eb011609240c88563138a0b241ee84450509061e0df850d030e073c4248cfd12a1061e4b084f5037e022c06c83c7015a143413681868583042c19489e0830f17542cb83cb082e17dc04580d9015a03ac2e185471a960f7449484e50ac6345416081c7030e11a45d945478b2e03ac2e185b9144232cc69d44f5837e258404580d9078e395405644c781e22b7a230c54714510dc65b18b6710090c8e2b182831a950b061248191190d06fe5368c7b12c229b4079850d058225dc1b889970b3a14145b8899118d2105c4d7896114da00dc2ea8ba508c206fc63b832309ea0054591446185820dc4227cd2705750dc650c850d12c225dc160831714da00dc2ea844f144e1b740df8d6116e214142ce8c770b060f7c26389dd05060dc2227c50d12ee28644b082c114da00dc23080530042317c20b8b710b3a113a230c2c1062e29b402883c90cd200aa160c96114da03cc160444f8baa0aa415d8dd3130203ac64542c18846258453680371a1a0b04513850e8583258453684231a1a143c0df81c50582118418442c194da2584686841708462aec4bb84e70a1e175452285f7058216240e289910bea0aa415582b108e6352c0b382690f06233c47188a4858306fc63b82c1089d2aee4b083c50792108c6868b170a1d2ace4c082ba9557315451f4a99862e2fda538c9cf021a29c24bbc961082e108c20f8a6d153225da47fc8ff06222e224bbc5d50b2e0f2c1e6803701da25dc15d8b171b1d25de2df85bd12ed2a665368c7b12c23434154847a8a1f275462a804d0a1e183a53fcbd508f529b620f810091c70b6c5c486cd05e2238a528c7191ae61c4a526c06500d6240a525c9630216277a1eec3dd17c116e62cb85b90baa322c5ce8283194a0d5e6be8356846b025c01a8234948b258451dcd0d08f525de64589eb1335183e3078a3490c32dc44bb485f90be2182508c0bf0196274a4f7c9ef139e143c4f2444f8382113a505ce1509ce369c056408d8b8602341274961883e03ec688896101f912b61a184ac93f3078c36c49eb80fa2f424d0c9d5142a040c505855b0a1e27ba4c4c98913f6271c08c8a2c922b017c08b4913921a2454287891293132624504810d136926260838bf2928b25144c7496198f6045a4a2c9a70a1e26823f5c10512c11f9e3f487e7065e1faa08bc117128a24e408589b4928b0414081892a924b01e45e840af931202bc492894493ab2c1450f48c5964223124e2c08d0492054c2b1801506ad26ce12a8e5d04a1026e2af855d0135260e4e28a3b023627e24b2c98317122c844b242c1861e0b024c8c029132126be011801f079d265e18b849f132300941e74989815e26ba42cc30f181120fe41f8859148a05f4536498181b609d24b7c1951cd108260658b24830f061c32782091c89073e25b84c9039d25660df81c5099d212625b84c90399211625d8c308d9f12d46ec46c5875621122efc56d0d8a1b3a2d8c47508e22012230cbf908c109a62ef826886130c2417645af8342303a230c5d50d2a36dc0d884608a5f16bc29785b08a83160c2a048458b06150400b403f80b6003401f8cec8e43275454c812512b11c3639082930e190906422896f132e0904528484592de08fc11e89888077303401d4841908a2124420496f949626441218a7e84d309a44ba80c1130120fe42c883e9253003c6c948c592de043c49448c39186040c08489ea918726cc0878a1091570b6c0e388571186231421e88aa948f00a413a4a3385e62aaa4b2c2f312c928662a48ae293bb289c52e8c18937b0d2c1a38dd28137026c5a049b7886e2e524c1c07306022e22366c0730d9925de2848bd89283040c086810f140d177e06285de920f26f44bb894090b306040bc817f02de2932002c60d0c2e01240028be4907f20fc0b7c16f19c2296a41fc17b0306291a366c2f9171108d611a80ec8d571e1c0c68dc919bd193e0c3802a8ab7) (q (ReplayFast.packedGroup 6 0xb6c41688f481871e1406146b191321ac4450487585b60be417d88ec90db21d4436432b85b623d417d85a505b623d4478887706562172411c823105e0cbc40f489b9126226c42a843d1145226606780cd1131030e45080c310f921be45d81711161210e0bc8173115121061818d588e2f2d8c4648716907f12fc25b8527168a14a23a0cce31bc11b8628085f28daf030406589c688b3140422c46b38446131425e8b73118614941868dd68d03032c34041118bae2c2a083c83f0222041c49c415189ba0542340c0c1019e26fa329c027148d18ee4d5810b125d17ce2958c990a51173e17882fb11c916b60bb8c5089f71ad4437877c87bb29341ee890883b313ec0ec45a9897a2e4a2c0c2f505f62ab2274c3731a550e5e06b8580819313a4064438f872e0e3a064c0c911d2030c4ba4593818e032c4c2458798fa2d3229ccb070751142e22e850a88bf0bfc22f44f1875e1d0434085ac8917137424544b38d4213c2192c593064912260cc831d0b9e122429c853d0d6617ca244c31d0b9e2d4457a86910a6e1b5a22cc4dd0a51069e6a485c682cb069c0b243339082210a192c58b0f690b8638785c0845f00ac5b98488833f10c42e584d50ace11c42c68587045e1b8c37086530d421a6c6d084590a22367c2d4817305c20ccc19280cf0c2212cc31d819d033e05722efc2290bbd0b161628cdc8d5315542e245438aa21aa219fc33f0a85241e57d82ba8417140c1058d848b7706b4118813a823304642dd8a2a91ff046c4f98127135106260c48df291d313a40648984810f307404343dd949a018c4a5437d8a9215741be82da813302641ee46a98a92157c2ae86a884b7343c0d0825a918b06440ac48c3891e1234015413382662662290c30d1811146e5d185210a36350208cc5bb0231219e1bc830d184921660f182ae902307440078d288c03204408386009023281c08889368b7720442dd48498426354a2ddc941136204544d645b58b7616d42b1411b823604844dd483f93f6252c08e8a2c8b67146c2d94811820e040c4ed4809820a040c48f480580fa256470f47f5834a38f23e7c21317fd1e064af89db021628aa349cbdd0509124e053849316e50d961b286928ef309b46f68daa8aff15fc3c7436586ca0d7c1b0899485b3070416c47778306324a3b2cd1101f504664fb8119138516ce290821d0b651cb61a38b348e43008c7154477819e11da355c07f174919b62b8856f0ae61dda334c295052e1d920fac4db169d05960b281f48c3f0144041461b83ea0aba303c293052a1bda0b1c1a702c517c63b582930f9d16e62bc8c008b6701fc70f4123928e048c4e145b18976130c294414185b60b3445a88bf10de2d8c0a045898a0236122b5c317062614aa0b1c16303e9087e16d82fd05e2239a10ac56d0ad61de2107c20f042a00aa10cc219043e00aa2bfc2290ebd15ee14f86c683bb27d40ee41e783ce1b622b2c1e503be11a22a3c4d50c0d047e08f893e86132f1c142c309050a38ca2a0c4ed0be10b0e56682c28a1f24ec4aa436986d221621dbc2f5076d13c626b84f083ab05cc0ea44f5817a35521a4c3490a8113a6062897a86bb19b41ae446f82ee11ba26cc56d09b1131e4b68a39020a283a25aca1b1396042c4a7449b854a0a8c39644818ace161a0b7c16f107d114618b85b3079d053e2d8814e87ef2cec59e8c5686e312d425e81f286df1c540ff8742830f020c0c342d9831a0562164cb491a310b0626984d70e2d05664d98158846b08d44fd89c7023628f211ac235020604244f6414f8f0220220a4c149029e0b2416080d91bf603c4688837105b10b060a7836f0a1a052416082d98592053c06c82d91abe14340a48ad3132e37ec0788d1113410b660a782c90a1a0b64189833b004202ac55942d98292053c1b78428859305241fb814f1a220b6416480f104910b661fb814905b10fde0a48bc30baa053c25f80d9057636ac69983c701590ee60778116829f30bc0a74371859209221b3c3170db90b6628682d908510a16089810f1255053e0a7828518f603cc08b428586ce0c4c0a4814f050a35421b3c14908510a1603f8428829f30bc0a7426987f610a20a7c149029e2b4c286836702020fec4cb850d05b20b24037826908f60c8c18482b1050a04ac48e89f10c5d0d9e0a48ad3177e053c2868327135e265c02e8367084a143a1b3cdfb1b5a10a2193c3fb02010c8e46289488613271c51e812512950b661898e4a859327e45de86d8858310a41e28e4a837f230c4c1414f837e09b40a7426993ca2afc0928968829f05245e184b5037e03ac56d8597097e09a45698bc50612143412885c3183e064423583170936053c15d89351c9625bc72882c114a2151c14a878a858324ec16442698baa0354651424182f605d452141bf837e05245e184b515a60c2462585970b4a175428680f71a160b040af8101084a01bc15482b115fe09a416c891d064624ec1e583cd07ea04ac2398b170c5a35946d4861f17660c9c48b8241101e39944f14327825618bc519896513e22a4c0ba8a4086470c9c48342d9861e30241b68d990aee26da164c2c90e410b060a48101084a03dc5e28bd51a160aec2df850e850b031405f897c84df0314065899284930ee430d8235936a043c50941bf8292312c07b8579178612fc2cb85d5055204041b383f7046a) (ReplayFast.packedGroup 6 0x31da08fc11511fd047608f811d02420454094892c823b047c30089f7023a251a08fc16f02e2047c4f941718212044c498416f8c0228aa0b4c84d13ae20da0b2c54d0d51041e14e81068127024c654411b8212046a037c0c100dd033e0678592829f141c0b241418ace0852099c1bd026503fe1fe8a0a818f38640ab40c388062f5a04dc4db0a6901be0ba8262803b23bc04d801d00de030c25b84bf0a4e021c1898b7301b221945bc80c6818705c406186b48137026c00ec06f086a10dc1748141097e12dc00e88a30a4a030e0b884350866053c4038863101900763518141003a0d6425f84b70a4a0b6c16688dd02e210cc21a88fd11e2053c0b4401d828212fc25b852501fe05c400e80c30d6905a60b882db086610d419a8807101a19e4431866b057a239a0a0c06f02e212fc21984b7086a2d4c38b40c382e210cc21a83330c361dfc721401d803a2732037c01d0aa212fc25b84350872109c2168ba1065605046e3833702d210642fd816f1a221e0c061806f0a4e37945848cf9043e2d9434381c9076d05be00e842d0282371c25f8ba700de1fea0b4c01d085a27342138ba10aa215740b48b75083905a600e842d139a109c5d085510aba10741d480fb087e04020a0c557003a150c16d80ff05d605c441240ff803a23e2037c17100dd031e16d88a511fa22fc0a086a310e20bf431a8b36813705c4219843500de125a043c0810626359a037cb45162100be0638086803b0074017806f1106109421a843901ea026c35882b51612087c4528ba10656072204dc883039d00be00e806f084a10cc21c802f17420cac110821d02d2054c436831880df05c404d806f02e210cc21a849701ea223415d409b803a05c4017806f907e0aea017c42506fa209a00ec4bf003a05c421984b7086a00bc5a9852511fa1dfc33e402f805e12fc00e8171099210cc25b84350cca125c0e681cb057500be07a801d096e12fc0b8855f086610e40178c7316a6096429284fb003a12fc25b802f086610e4639855f04b205c45a9852511ae0b6c166882b056201bc6238b6903f501be45a84bf096e14940b880ff10ee090c440877d114500be00e84b7097e05c416d82cd086610d421c8665092e237415d8cdb119e215a00ec87502e210cc21a809b00de03c40b7801d039e152444f885510fa22244518767005e053c0d986768a9300743518548839f33f40e7401d82e210d421984bf092e361c3b381690a1a21d434f87830186222c42186a300391526358887516f2087c445416f80de03c404d83fb0fee20b435884c9096e073433a887502de372c52d888a82df19d416d82cd0a922ca40b785c2905b1fdc2198cfd115622cc33a869f0b8721d4061888a80df026c1fd80f70b8601bc25f84b7105901be436887502e212fc2198435092e14344248d8702d201bc3b3801c905b1494413c17105b60b3443d88258c361ad22e1c5c3099212dc0e681cb0fef05c425f8433096e10d438bc529092d186e0b88433086a20943fb409b81ea03cc2198439013631cc38b8433087231cc436887516d20c66452882d03931a8c5c4409b88562a740b884bf099210cc25b84350a52170c15b8497013631d442f8cc916d2106430d409b85b60b3426484b7009e01440e4809b031e153c18c839f199119f60a78806803b0074421812b0c6219ec19a886e803b00745c4867d066a227a3fbc171086610d441345c382e212fc21984b7086a14a424b899b19f2205221ec29510a50bae1af88f4843f087c0c181771171087e4688175117908260bd820882e3087c2a8854905d6170c0b8831712a20f345b942eb82e216fc1758cfd0a92036c10f8551077e0f2c4928d11039e03bc42f41cf839e10f2175c26d05d51e1e158847a85d70bac10f8d8f043e1e1c0b8819301b6073c03e885d06261fdc2a78423050921760b8821f03261e1c0e7807d0b7e2da45c688a50d46036c69a83cb11c6153c447443d85b610cc46b88fd10ba10f445a42eb82e2109443f821f0f0e12dc0b885bf097e14945b482b1171a07ec43e86a302e216fc16d82cd11ba10d421b83bf05d6238c44080bf185e21aa0fdc4bf099231d40fd8de290ff087c3c381cf00fa03cc0b8821f0326036c2a885490796107c492854f0491215e452888110ed087e42b85510a92224c2e18171086a10dc1df82eb043e2da445b88a50d462e2405f8d111109215e42b8171112612dc25f852710fe0c4c701810090af05c4212887e8397215c0e5487f912615442a485c310fe09b4675487f933612fc25b8529086621fc40348939b5e05c2447c0c5017e21aa446ccfd0395220635180c5171121c606280cb10e11c5e16d88a511e222d443b888f11a605ec6668d068397132425b81cb05b60b34219871690ff0b6c5c788b490fb073c16d84331135215e16d82cd096e10e40c78c4e8ceb1a8c44f8075112d05c659781710aa210cc21a85490b822dfc33a85cf86722bea195c5cf05b505c62a885490b8a0cac0b8878581e210b20b8c85701fa0fec195826d02e10ede450887d076e22720b8ccfd10ea10d421c8b290f06030c66d888b10861e141588171021a040c446417190fe05c4440488b8c162e245be889f111234c442a4857865603d42164843912605c444a482d916a05c445f478582562e24316884316fa215c593888a86570cac21680f30b4a))))) (q (q (q (ReplayFast.packedGroup 6 0xad415b826b01a6088c10986d9088603c412c82630266031c143847284c713744618524842b02cc10a81dd82ca02cc09c826307f607743ca42a187f60fd43d441dd8a0232ec1f583510542108419c8b5d15a62efc02e8409054608743fd82bb08d63324170850f05260772151c6ff09fa1cba150ccbb1c360c4c0fa82a305410c4e28084dd197a14942358797065e1e72170c75d065e1d82151c50105520a1c5b882b7056a12f41108653093a1492131c0b302720fd41fd83eb1ad210845b7866d173e0a746b484011c3a196c70d81f504c6128c1be426383ea098c150c32b0f15098e2bf87cd087a1c5209cc13902c908561898493085504e609c87a483e70cdc3608c1f057605360538b72827304e405981f304c608743fa8d77042a0aec0798c7b00a2053451086530a9e045a131c3fb01661f3c1fa83eb04c60f94150873f0e22102c27e42a188260c62131c0b30f9e0fac13189b90f9e12ac27c84070e8e0edc384426387ea098c13fc2a50e69098e1fa857107d60b843ff858b0bba1b6c56584f9167107ce059813907f607cc3ca8ddd053a0fac1a883410f42162c57a41f387f61e5409c83f507d607cc0b384ab1051059e1a0857102ce12ac3c841f38ae20b843de858b0826314c151878e82cf101c57a83d30a7610f4384413981660fd41fd83eb04c604e43bc81671bba0abc225820a82cf15fc3e081670a06084c68b866d0f9a1c54151843c82cf1f04170857f06fa15c43e6874305421b1c21e86f8827302cc09c844b085504e6059816704c60fec1f584210802084c32b852b09a212141ea81390ef2397c1a083d90fa209fc3b64139842614ac24284950cae13442d485030916082c26084a3053a1c0472a82b903e619a433681390bc2150c36d833d16c22d421eac65709a2082c3d883d5053a395437d858487ab1ec43eb871d01c20fa20b3c26301660abc0b386c90855059e1fa83fb07d6108415784c11bba126c5f18d3d090a2e642cc854b04e214ac0b3800d002211cc51383d4893710043d2849b068226e41ec87d10bc61c6224dc49b09471c442f187c885c3136c38a426381660fd4225842b05c21f3c1318798892709b430c8dab0926333a170cd3d090a166429582b105c1112e3648339066e0bac483426381660fd41f58401084214e41a0841d0b92166c10a82e1053a1cbc3d283d90e32136c13143d98b222bd2170c2b7056a088411182730dd20b842a682e915ad08563fa80f304290f5612780f686fb1f6c3a4857b0ee902ce059835187ea1e621a7c2a906fa2d5a059c0b302cb0ff43d140b38f3e0594059820d8832167c569842b1c2e0d441838d3f15e20d3a059c0b302ca14e41068ad308020f52106c7a10f2e367436540b382ca02cc106879e8167165c20c8ad30856304c70b80b306a2004c69f420d89aa059462283fb07d608343ca832b07aa10143e543d589aa2b3a195c27f0eb1083632d8c450b2e0fd41fd83eb05522d5c66a8b7116660adc15a8c2b1842037c07180e7098a130c20084210222170400b82270ac211ac64b82cb15ce08343f38c5b0d1e1814372832b0e2630ec3b4432b9af61e72106c57709ca1714225827315f62c5c028861f181e07320eec7d1065e1e320b2c3fd07ea077440081dd07ea1ff410681dd07ea0fec1f581650f5215c46f386db15961e3c1518b5e82cb08340ee83f507f60fac0b2882107d6379c26a832b08560cc42b1858b0f7905963d485711bce1b6c565840d0f66059439a82a516bd08360ee83f5100507761fd83fd07d608343d281dd0faa376c3f841dd83ba1f4c6ed87ec83bb13541ec834107aa07721ecc7c901c2073a13fc0e10ae208a414985e107b21b6c258827e862709b430c8dab0b8e029c57c420d87f60ff41f5820d06261e541a085470946205a2a3c7950816157c14580df0a8e1e8a2b1c4ed0dc61b6c3508acb0a2a2cec0fe8e5e89472bdc40a431387d60ff41fd820d0fe6207440c83131bce1b6c5b08b84841b0fd41fe820d0a72128c0b285628947128c2b1c40b0abf1e7c4dc87a30abb13b432e453987f61e52106c3fd07f61fcc40e881909aa0f5a0b2c59b051612945ff80e30a9a15840b2820d04221a9c2e082730a71128e2528bff0a9a15540b285c104e6128a0d3c1a70575128e57c841d08550bae25182ea8aaf371435c4309861208d2088c2b115ad007600e81108aa3007464e438f803a0e3a2a4c01d1009150e00e85b48a37007428d4535803a2982283c01d0b65023600e808c89f700745d84041803a01020f0c01d03c1034e00e80d2899f00746fc44c9803a352a1d3c01d074d07be00e81ee897f00745d744b7803a3052244c01d1915091600e8244849f0074127443f803a334a21cc01d194110de00e8aa8886b007458c4433803a133a201c01d0ac50f5e2048ace876f136c244437d96b229fa195c40107d61e7c6f386db1596377c3de431990421d2438f82a50cfd0c4e2b3857110690bf66f38cb90ae21dd2175c2b10b8d0ba625e84c50a490b6e05d80b90016007c02d42cd8b3a141458184691b6e15f45f542bd85a2054a131c4f9054a122210fcb5908f508566bb821d034a161c15d41fb8ae615bc3b541dd95d61f5a0e7c40b0a8d072e5f383d683931b6400e807903b905c621884710bbd05be08b89f91311046e08c811b11fe25044d641218a0e) (ReplayFast.packedGroup 6 0x9fc67286ef0d06134c2b48475195611040fe813d168e0dba1c0cdd3091203ea1bdcd11185e02ec05c855906f60de4009802718450df61e2802a81ef1a7c07b436b9b2a03f2117ce170859082e1b584ff045e0084105436b89fe0cdc66843678a5610b411182210e1d0d5e15d809705690d4620c859f06a10d565c185f2833f13bc0cf4351855217f21a6c10f127d030605f80cd13cd0136060804c867f0fec7094329950a0ca4541433d81fa37c408043358b163304672432f8dea0a543b1431b879238da189c0cb00e2392212dca231406042454541a7945a1fac504417d834e0e6c61741518b06005c168815082ef10b421484351a4d01360ba8bca8093117464b403d86d6100a019c1c70d9e211412d4031868a219a00fca1f003e156c02689cf021e29f46ab8a77065e00f418d8a710626232c4638b89067a04ac0bb890d0c5a18c45be867b18ba012419a84d7006600c46cd84ef1b1105de0be8177149233c452f433d803e31ec026432f85fe0bcc17c8a7914ea29cc18cc39117f5053604886a70299007e00f80898d4e0aea00fc091140204144a98089131e002c18c8a7900b6007c03d8a7705fe02e41c18627018e29ea195c3f508590c6659683188637018402d431981aa29f40848ae514010c4e05f80c5139e1a7c4c742338466038c1c542eb883e031a173c52308590b3619b85ce84f32e0c216424199760efc1208139085909061df844a838b166c20e41bf8fa21f6419787da833b0d841da419b9772045a0c4ce631c9505be1e483c516e5056e20284ac812f0cac0ad8313055607f414e8097043a32ec36c831b080205bc39a87330de603841a1831d03360a541c0416f82de0c64382416f833a03842f58295037e1c0a04bc15b0f3e025c1958313055617540fe829d0db205bc0a483c10b3e10641de83bb15a6351c0c480eb050a069e21c8b3083131354175828519f61afc23887370d6e1d820b7c2ab012e0cac0ad831305620aa414e8309018e17dc2fa8419085a069c0fe84010312020436c85d5059a05bc73189351a92193c3528695052a1c1c6ae82e683131ce43de87b5033a03840df416f859a1b6410b816f0746118423984c90d020a4c0c481c3038a34bc725824117a60bbc5268d04834f031c2168331061210043cf815b09aa0cac18981fd053a03ac0d3858309de145435d82790ebe2b3c3ad42eb8e721ef41aa87ac834f0a74155831302b6025c07580c7085a0c2420c85f50bee100436c832b056207f46b18e4b1c2e0c1c05c846315fe069c17580e10f790bae0d387390f7a1ed40ce81be834f0b9c35282930ec1025e0ad82b105560aa40d3879f05c2025c175842c8657105c0ad831b083637d218dc30902ca0524214879f01020cdc10e8b7301b22e9a18cc2951799056e0ad831907f21e8a18cc15b06260aac0fe829d1976382c39d87bf0f6e06740708405037f0d0c619831d0d1a18f20adc31305620aac0fe829d0f3e056c2cb85750e7606740df87bf01c239044e887ae837f0b8420b830882b71e7c18982b1055607f414e83190e761f140ce8c330c7a2d2c570815b0f7e105c56983090f8605241b3847107820d3457281be82b70384204831d02b50c662718d6b0f321e6c397842f06350c4e154878a834f087411182210e1e031c0d389c08613031c21342fd943629a4084811313fe05344a742e787462aac2d386d285c7105c4948cae837f06fc0a6832285c30efc0a442cd887202ea151ce0b0f3d0a86271879a84c71a7c08b421588ea162c630822b053a2f7c67240af81fa03ec457869f015d082e5c18b730a5107d62188595067e1b0a0e7c471065d05c62c6817082cf0ef41e08b7280af059402b83c1077a109406e8b730a5a16a40b38def057632040cb822b187e00ac6c18bf082cf11ac212865709a2082c3e783f507760eb41f581cf0f4a20a43de81670f29073e2b387a50b162f6a0b2c057083e03741fd89af185e0c220a6c2b502be0aea09ac44f0a55047e349823481bb047c08d80dd01660efc0a487a4823f037405983bf185e0fd408d83c7083e0fac3ca85711bce08d436d80df1596073c08f409781ba02cc1df809702921e7a04bc3f501ba02cc1e383bf083e046c3d28c2f07d60a1411a80df01e238e40e7809715d20bf436d8acb023f10343d9411b81ba1e7a08cc119023e046a061c2e30185037606383cd079610945b98daf0a59031e0b2805783ba02cc09c805716e22b4c210859d07f603ac3788cbb0baa0fd470d82a90556024c063835716060b3411681890d2a121c173800f12522452063c011018e10da02bc1dd016604e402b84211686155419b86c10576053412a405783ba03ac059813900ae0aa41158b1d056a0adc09a826b0d65015e05981390856015c1508e1b03ba10041fd83eb01ba0a7425140dd9c3603ac28085d507ea2e0415a82b70aaa09ac069822304261b6413182e080af085409c80b3085610040ee8cbb1c36015c1518b81012603740fa8ace85c3110c0788473018e096209acb57163a03c4099825880af04e40598e1b03ba0854215840119760fd41518b810afa024c3d9873500ae037417082bb0db204d407887bd075e24cc491810312850b862b8825d056214ac23587bd0f76163c17184f081bb140426e84590a4a0ac424680dd1a8d0a8e70d80eb0a0217541fa85550bea)) (q (ReplayFast.packedGroup 6 0x3e66358d1101f1030e12b8ad304da0fac06e82bd18de0eb40a48839108e20f42ca80c284af107c0594255854e07c20adc58f02b509160e08db282b715b4114815a814b0eac16980a9014a160c00b83ab05a20ddc66b837c811f10541fa808f048a0fd4047841505463942127cb17144d091667d8308841711ac23a8c3d0f3508061dd814883f3036458b41f38c96099a000c00118fd07be004860882f3022c12740418a0601020bbc29500dd04ce0a4830882230efc18440f183e60a0c08880ab01e104460f981110b520a1c07883bb045614ac12a80db02f209a41fd8133068e1072099c22b04ae0964075828106fe082c6a1829f191903c6088856b02f208ac0f985a9169a14ac07585d901e2095406d817704ae30d45ea8bf1005503c606c80f1079e10d4214411183de029c08881ef0456094c1118c3503e603ac0998b4d17ba07de05682828223088c0f781f30456379408882b105d230e418b878483df08ac075825504b2044413581338d6604ca0e6c0a70055069e0c98e20820f041c0d341ab830205cc53541a184323612020c1ab008207bc0fb40338342073425c8032833b0fb43ca41459b56051201ecd8d06ea00f20a2c2bb034a375457986cf198e071c2ec81f918fa2d3435684a5061e0b5424b819d01ce04041848981028a09145778ba9135e05945ee8333064506760e38cc70d9e06946ea82c303f231f45a6830f05aa1ab42d1819d04020e941b68100833b0b0c0e38cc70d9e21140d28dd503f231f45a6830f05aa168c2a985450bb208cc073830913020e3c0a2819c85ab31f42528cb705be0b54173430f92b6035c13a42e78b420c2406d8c6908ce1a241fd885a85ab3214100846685871b3c15482c2859b1a7c08042c39a46305a160c0d7095d02b60b38d11015a03c420f8248815b059c688822101b21b9c056847b043a088c5d284290426025c20e8db1055d02b606c8b7302ce344411086e704460c5c174816f0426087407e8053001602b461f82c1056a0d5c15742c18562110a15cc0bd05710af6059842c854b10443cb4271859a0a0a120c24104e609c41528b831a4e0a0a152c27317060d9a151cd5705090a0e063842c8503168c25b426d884a02ca126c4691a4a1192123c589083908262c08aaf05e22ad20eec29300dd0676165801682f302f46d5414d817a0aec1388273170602f415d8597168614ac2df82eb085904f605e82bb07d604f429585bf085904f605e82cd057502f605e8097173d04e60428d80817b088c11080bd0e1e04e417385c6817b0884111826d017a1c3c0ee89c0817b09cc1108b82813f02f42ed809f052e0a4c37e40bd8e161e4c1488762813f0cbc3ab408d996e081c66c4073854a1f1a037c19d00e62a7c037899d011a027c1b080c71541027e0a689d900de267404280bd013e187431484f4811b01cc54f814d13b201bc4ce8085017a0e0c1c38a9702f2027c311813d119a023209ec13d145105e60398a9f029a27641c38a97070601bc141413d829a27642308103021a2814547813d17a901ce5148209029a2764037899d017a1184081810d140a2a3c0af801f02f22e24514814d13b2040c50280731536043c55182f305f22a5c18c8a9482f305cc0bc8a6519e2294a039cd5700e506e600580ac827b27e40f682a3003d01be0378359057a05344ec8a29017e08241fd835d122204f41b98423152a093454d413d945205344ec842d00e6355c160408d97f62a52039c14d08c101be0a689d914520b040378a9f029a276451480bf011603bc488806b021a11845478d5702be2a6c00f82ff06262a0464d8a530a6606e2037ca29029a27641608247152a0c3c15e8423153628a4104841f01b205344ec80bf11b203bc045838d067a08dc16a82c3079e2a0409e85a500e611441408cb1154a2c041808a650c2219440374073861e03641e780eb029a276446c808d0a6a1b445298a9705e601ca16ac2bd011605341c98415096e38e42304247945205344ec82d5057a108c54d841f05f228a4104814d13b202fc46c891101fa0cf404580eb021a1184547815f003e0c4c540824702ee326c552853303022e1a1aec14d13b228a416ac0ef0583040c50242bd829a2764514810f154506761048a28829b28a40ce8aa31b8204240a68a04854705cc532428397f636fa0cec19d16b206746888a29140a04146e6895c827b2a040bd813d14a5067634f8395073e2a5c5148209133a2a7c17a8a29019a0e0c0ce82eb1541082603580651c6a24420f0c0b3084d04f654088d902ea05fc0c18a6514de07845524073861e28a403988d9027a03641e785a50206281404582c3015a2a0411b8208827b26741878a29017e01cc46c813d01b6349c1e78aa506d216dc2de8c6d05aa100c311810d020602745478a05046e0a0c4db413d933a04f45408b9b19223642039c07308462a6a150c2f506250a7e00a82bc850316642d083ce833b1a140ce427f806a1e5211dc9051206042c48442278e1e02cc4e041d7853e0c7420480e103ae14f429885370a7e0a0210ac3ff0f2a08542ba87a0842b0a8c61684e30daa0b04150821506ba32ac11384a51371085661682a309c61b5416082a1042a09fc0fe8bff081611d46ef823b0dde1bdc259872684ff0a8c271839104fe1ee21c8c2a70bc90d762c585cd08ea0d7435e427f985a) (ReplayFast.packedGroup 6 0x8f40dd8b0f008d024602c806f0562040c10981e30176253408580e51392009c06880d51316034c52a823f01222d64089847714ae29641d08ca70aca0f0c36e41038db2253409f808d0d3e034c67d820c81a7034c4a640e58216272457280d3820a27f205dc06501ca31044a6408d80b20ac40d98217043a023413b80d30206090c0658065017601bc096823f13161a7c09fc10b139104b603280cb04ee06cc03782990cbe344a05dc06f047a05ec14c86610c9a18dc30682670176050c09f82ef0b4a11e4096843b094237cc535424380de253411e82990cc218dc05d813f025a37cc4a7410380de285c11e82990cc218dc05d813f025a37cc50d40d3840e034a072ca1700d6242a05dc23d161902361038097055d01661588059121e288c04680bb1882255c0828a031a1a0ac45118059121e01bc0af803712ae03cc03280ef13260394608824314ba293a05dca231516096c089829080b30ac402c808d93a6288c1d1810302be280a02cc2b100de288c035826f025618b45be82a90376293c0c681b30c62025c34f81590596307c0468d6517fa298c006801100b2255c05d8113151502ee05d88d5194e0e741d08a83080616b42238a8c859721646f58957020a044c5018a8b01222b946538e17065109be137869f14210aa64398047140600b4148c15f12ad09160c68244851f133426284bd0a910a2655b8d5d157909c65ea80f682f31a7c4c3410788f6343408340a5944628dc23b8a3e809701b4025404f87f6014402780a4806305e40548030848309041e3827084bf101c72b4239979e123c1aa420f8b7e09c2106c0c71b1d05e65b9817883ff22b4404863a83e319743ca41d1997610641dd81e0802f139411983fb0dbe0b4400b80e71b2d06fe6bc8d3b12b6322201cc3fb01560f2401c41ad82ea391a0bbc17706c1069e1df820c80eb13542e5858d08e213ac2b68ce509e60fdc12c84cb066a069c376817300ea097c11c838508bd069e2e584710ada339442784cb066a1bb41ad823918c5034e36c8c7b038d02d610f881a815f02bc1758089046901ce38d807303fe1ce2039c0b5036601cc00f80d313f214340d980b500e6007c069806f056224d40d3811701461dbc14b8318834f14340d981a7003e24d457282eb0509069e05a80730366069c00f80d3856a143432c80791bfa236c253847b01d6034a0d3c0b5055e01bc00f831903660a342868935035a398c05a8073052e1dbc01a822b034e39a414284010f8e1ef42ae87ac835b1a7c57280fa80e71a74039875482ef0a5c1488332816b02d404b82a9003e07fc18981770e79062e155803e8083025c01fc1ad016a2dc42ea8213007e1d040c5804103a217b41b8800d19b506b605a81bf035a0f141e48bc1056d06fe14481ad016a20c42a98bbd05d615141bb82bd061a0c120d6c0b5106206b45de82eb082e14246b78b7110260a243cf8149042a06fc1b382c3041e0da408e847103e1083e107828f08a60cca147c0e1141a0ebc18c41bf837e1ecc3de87e908a61eea0dfc4d5051e06fc156c3d70fb906fe3e884d508e20f5c0df428f81c2283c1f687ab0f5a073c3d3403f816a14245b88023005200fc430418b816a14246b78b710a521b84295818b06e102d64098289016a2f544c44289902606ba059c0b304d509a6356828f0d4d087e10f866706a20d3a005c40f06860c741ed800b04d1087e15481ac835f087c08341ad85121554156855515ae15541c6859d0b2e167c2a98545097a131426681af035a17fc15a82b705d6038c00b838f01e2398c6f186dd05da0404125844d059602ac16e438f832637f4329834504490a262aa8288871b0aa460b416d82da2bf46ff437f80a238f21bec2130cae1b0415d43798af20f1c2e08cc5057900c61fd842d084e371c20e80311c4905e615d8d4319de0d545c1802b02f2187a18ac0290046270418a8b6a869b08fc6084125824a0d321bac9f5178e346a1b9c7ef0ffd0d166f28e2280630d1407d8c9506f200c415f86ad07510db606c86e681870c5c5bb400b8016030a04fc00b013d05a6005816886d3002c411436780161eda0a0c00b02810d86005870c86bb002c391435780161d4219dc00b0e550cce00587e2865f002c41b432d80161d32191c00b0e750c6600587c48627002c3a9430f80162132174c00b10750b9e00587e485bf002c40e42d580161e22161c00b10010a8e00587a2853f002c3b8428780161f52140c00b101507c6005883283cf002c3d7411d801620ba08cc00b103d00ce0f88077006503de08e8c7b01ee04620bccc7b03ce1b3a031c02d00c61854023409981fa040404c817884d72ee421642698d2219cc1968331085908566ab842c841f002c3e141638a06083c0b141d981ce0e2a07fcb2b03b103965438a8906c2264a01ec0d5072a03e2005c3fd001610b41fe8e150aea0ffc19e803d00fa380201ec3fd0daa09a45d3400b87fa139c07282151c1a174c70583ff10a215142a680ff0d560dac080800b007903fe1ff8e0b07fa03ec07e807f1c2e03fa134c0d901fd096627685570a2103961f984df01c9010628d8bb900820742072c6d501c908be0148021067503962ba83f31c1a174c1ff8851095209642a2854d082a039401e8101174e1aac134403d895e00f41174269935e0af20fac46d03e9096656c8de90bcd))) (q (q (ReplayFast.packedGroup 6 0x760e0820c8037229c46080cb00ca04140898175112223ec68688f7005a21e4688839f16da23aa003c00300320004624805900de0ac4103869f0012033c00388a7118221e447b806502ea00b2004c0d51662028c00d400780320634158820700021a7c0ac843b0426074c0018c4900b2001c4c3898d13460414089817512fe26945728b59073e0e840138383133e159417a83c3093e269c22b85a700121abc23e400780021a7c02c80cf0006084c10381e503b6001c00c818d0562056415381d31892007451b8a67020a044c0ba8a0d158a2b945ac839f0742009c1c18ab50aca0f0c24f8ac705ee07ba00ec06f047e1a7c0678477003a00b40ba8bad05fa29ac5ac83a1088a111c27d402d847e2e241a683b10b5500760678a1b014a05d42248a2f1c620bec67f40078d3e01940348a3504da363a001c019000231240c6805900de0ac44a58003129e032c0ba869f02b2246411f801d12d6001c1ee80d30621007606a80a30eb1006e0088d64800f11dc4b9844912c60bec1b18cfe800701644a580cb000200640c6806f0366081c10d81c107ba240c65b894f02ea000c4b38b5512d61a7c48c823f1a020d3464183b103e5000e02c8019040e32dc4a781750382240c1ee821d0366252c065806f0006246411f8c830c96340413382f705e216944b98c8512c5000e34f80018032063402c806f003606cc103821b0382070c0178007021600740e4800107ba08ec5558cb703061b5c25a813905ae000c4b3802d12d60c0c55c402d81b234d2001c7771a06185c001401d90d2057c5bd4001805e001c085801b0436081c08f80190386070410e81b300b21b5c037809703920f7408b823b196e12d40ba813905ae018400e896b12ce05d417a8387009a183400040078036086c103811f005e00640e181c1043a06cc02c86d7031a01bc04b88a7121207241ee8117129600b402386170ce21884315880f130e015451f8061146e01240588007003a28c417a8bab05ca05d422a81851435007628581bd0386133c00e82c48093229c1c18491061601240d884ce80c30c5c0fc4055830627c44208a3506da28da017c9c70032006c0e0890500d6221c0e181b300b21b5c0e4892b005a01f4023401b805e1b6402a89c70036241403580590dae018403ecb7d1a25018602a892b003634e44824055805e006465b805900aa05d425a805900aa05d4017818314d6230400c818d00f2089428f8519097d015602c801901022ed411b8055005e0634030807d044901860308e468103015401780590dae00640c6807d126a398c1128e6900c20204085860f02561b5c317863113e234dc555844912c501f602a802f0036016403e83dd1c8e0154017806f012e0a740fe86ff052e0c8c16f810b021e31940cc80fe80fb088c02e4055805e006c02c86d70db2006402c805502ea32dc50d405592120f7402a8a35129600b400c805900de04e44c3807d147e2e2c17f82f305f228dc5188a2f057e1124274407d946a24244a583dd00b227c409640558032063402c806f056202046a48225147e060c09c8987015a28dc5e9830304c900be00d80590dae01bc1088213054e077c0f1805500fa00bc4848a1b1296027c0ba823704c20214325402f87ba00ba03ec3dd0dae271c4e58175050a108c09589e70c5e2eac58d89e080ab006c0f183dd03be084402c86d7003206341588055125624144e589e502ea01f4305808596fa34e203ec2ef05fe0c0417c802b13ce2aac4ef80d90892231202ac01b03c60f740ef82a70422016436b8019031a01bc01789091436252c04f813102ea08dc4078d05130e0bbc0e6402f8216253c04f8175046e391a00dc02f115e0064122801b00b201bc02a8117006e03bc6a78311197a061416b84b5047e06b202ac999001a297200dc9c7005e22bc1dc8019048a016403782b1003500be03e81e3174a045a00dc98705b202146c0818302ea28fc50d847f0309006602c806f0122285c11e817b0136261c00c80a7138e021464f401981220ac402c808d005e006400d8055121201f40378a17047a229c51b80a505fe0bd451a8a311a120a3c2a88b1a814f0164048809b005e006400d8055121201f417788a701aa33ec01580e5032a28d41808a3e8137026c0488059005e006400d8055121203bc6208116813702441588059005e006400d8055121201f4177806f142e08f468880d10056065451f80a505ee0e645184055942e05ec037823d0176192c130402f81220ac4017825100b2285c0bd806f047a023437f80a70376242403e8055032a2be40158a3518ea0c5c4a58a3700d2368a02ac09100de0ac404682530456094450b86ff045a37cc50d8cb100b205ec11e8097053a28fc603805504c21a7c36b4055825e192432586390c6a05840ae846f09ee1e4418c809b0f8d00be02c806f0122285c11e808d0dea01640488a1700de08f414f802f00de024450b81bb1212016411e808d1882252c04f82a700aa1c92017c06f011a027c0488a1700de06ec484805902f600bc146806f142e08f40bd81bb121200bc51c875f07da341431281790dad00be07980f513f600bc4c34091812201bc02c823d020605ec723412d8c2e34e2084c09f00dd040e4fc83dd011a0c4403280d281cb03ec283826c81a7353c01b811712721a7c08480fb084225c205dc63516fa) (ReplayFast.packedGroup 6 0x50c084403180ce0bac03e803101ea026c0978ba68063019c03e807512520bac216805901a2021401f85f50136175409f80a500861324076854b01d6022c0188d210f161e540a682ab0eb20204149836481030d9c16183230632056c143407d80fa019c1758081020102463c582290eb1020603e8067007e17d417580750baa0e040758423008201d4068816101222e9203ec07501de022c71c804100ce108c035808300920022033c0d100ea0c24617807d00ce022c71c828480cf0c2403e80d901a230bc56980bd013609240018bbf021e019c0ae407d81a20c2456980bd0136000c087800901b60f3c0ae83fb0042033c5d34075882e000c07280d100ea0c2408783cf01b60022027c59d0499012e027804a80eb01d401f85f50b3a165c2aa8545068e026c00182ab059e0fc4714801b07c2109c337835300fa02040b683c90332030c7078191011604ec6bf4091829a37f40044061897607240304075813617e2033c02100b901865d1812c809f04540308921022626ea025c1230f0100ce02782b480630d2c6124017834a09dc0d98233002e08dc6bc8b1d045630d40008cbf037e32dc037801f0532198433186210c8a00244ad8031115e12d416b81d5013a24aa018c1a5163a00040df814505d6092a00bc21f034a005c0c6823304ee06cc00180d70066017465b80311ada01bc004801f011212d40678067193626040648173040a031c32186410c8e347c306865f0d2e18cc14d812b033a025c51b83b107dd00c600b8da5001200c406789808063006c01840338122027c1538c02802f35b410f8033100601d406f82a3009600cc05a8017039501d60198ad100020a2c05a8233002e02ba019c7a100660a8c02589b919ca1bac3018de707d60a3400b404f84d21e1a00bc0170ace15b414f40178eb2034c02782a30f32102c06284d9002e1e6a027c58b0f2a0a8c6028798802f0a8c069875909aa08c4272858b09da1e64019840b124e26e45ad86ef002e01d4350846b0f3a144c24181fd009e331a069c21f0f49031610f87a507d603140ce8798818b305c14e8d5b0f3602b660b80010716076411984e5198e35d407781470d89025e1b98318807700dc1f8842c806f0fc41a383c5078e0f2401d817d006e058c08f806b01a6025c0c8849d1a5a160c71d4037806e00ee1e483c7078a0fc42eb83d106b206cc05683df1a1a031401d80f98c1e08ec68f869911bd02b61e4841507e202b407c8116815b346c1908ac9108900ee1ba8bd5179216bc01d8021015a048409340c582c60244062811f00d613145ea8186806f05f401b83c9078a00d4004824f190200ea0becc7b082a0fc40aac765022d048e67a812280e303ac0be406d80da01c448441298d9e071c63b8154822b018408a81291235032e06581a1818a0aba086ca3913d20434553407f801209cc04c807f1a9e06e45d34033854e081c12a8ad101ce00cc02d406980d21e7a00dc01b0f3d00c6018879e833308e43cf4197841e1e7a078c0f10f3d000e001879e82db05b43cf400b8a1a002a0c4c50d031102ce28680b2832b14341bc418d86fe1e7a0c2c50d034d060e1be879e805300a43cf417b8a1a38420bcc50d045d05d628681e082e3143412b413d827a1e7a0b7c2410f3d059e15c879e82cb143415e416383421e7a0a6c14d0f3d0586123879e82bf1434136415d86aa1e7a0acc50d044d05460a8879e8297143470b405780ae1e7a023c0470f3d050e360879e827f15443cf404d809a1e7a09cc5f30f3d04d62d4879e826337543cf412f8ff61e7a096c5b10f3d049e2868720824b2c443cf411f84321e7a087c56b0f3d042e2868e02820b14346f141038a1a24d207fc50d1cc503d66e3879e81e738fc3cf40e59b7a1e7a06bcd770f3d0356674879e81a7394c3cf40d199761e7a067ccef0f3d032e6ee879e818b0e9c3cf40c397061e7a05ecd690f3d02ee21f879e81632e5c3cf40ad8a1a127a053c5230f3d029628e879e8147145c3cf409f8a061e7a04dc5010f3d025e27f879e812313843cf408d892a1e7a043c3390f3d021619b879e810314a43cf407d8a4e1e7a035c52b0f3d012e2b385730edd00ee1fd8359085a27541e483bb003e01c40258945018a00ec062806a8097007c4ea8d1113de02fc4d080ef00de244c0258b1f11c100ee4f78c6b00762852035c07118f101a600182b680cb17c4140401b878a006a030c127024900a6014816280b30f7c66e405587f60c6a026c00308b101260cb80c2808f000c09a40398ba205c2017c0ab029603ac1fd8039020226f40288900805b0f1c184401d96b2006634f80fa8013006415d40079b56000472a40038442000c003801c8007000c2f482830012015c1514009843a363c00480ac803b00745c14009843a31d400440038002000c6a2822102ce00745c1842d00ae0b7a013c8af01f9000e00180bd000200fc15a8027083a37dc0b282de804f000415a821d0426088c1fa805d068a363c19b81f6803b000415a821d01ae083200dc3371cb5006600082b48013212407e40078002021c15a40038002088405e8003000e260415a400787f608741108223174e02a413c400380020ad40b786c11cb500064fc80190002312402c806f012e0ac4001800700360074157800902fa33ec0de8c70803b000434f83090002006400e82eb0599)) (q (ReplayFast.packedGroup 6 0x3f407d8c7504c5003e00a80050002003c00d80190802102c15287f90222005c3ff836f1955006600d8005001e0a8c276801903e21e6200cc005001e0a8c72786ef0d42005400c85410036135427685e9006a008400b801d052e1bfa010c0250059006e6b68004803315c413f81fa802b001400782a30032100472786eb0c061bbc35080150f2a00d426a84ed000a008400d801c804b07140ca401d803a1bda010c3fb002e02b42aa8194803b001400087270dde18fc6334019802a1e5401a841300321d6400280170546393c37586030037195437f4019802a00b43ca40158826001415185711c9e1bac3018de707d615741468798800b00543c58759054615cc14980190f320014047801109da135422d8796803309f415140158f160a8c00a8003057601bc0a18295050604d403586ff031a012200ac2a30f16006437f82950029006601a87950546135400387a10ace162c11b820b1cc2132c12c83f707660cd200ac2a3000e1e842b3858b16b6120420086db00222b2c12f87988027046c0b7800880030a9c15b80690026005c10b821b0e1e00040ac4013802a004c6a98069003611ea009c013056d005600a82eb01ed005600c84430516009a007c01d001e05d4010829d001e012c00a827080430a740078cfb01ed007614e806880371ab457281030565003e14e8069001e05c400b8015053a0adc0048103032603fc0828e69059a2eda007c29d056a0bac139829d001e395400a82b700360594000818880370f2c1e385bd0b6e27ac19e4015853a0adc14e8013851606a45e48032801f05bc0b340018002305c004854d0aaa09cc57c85c0800b004420a83f5003a004c19583f501ea003c0028d6d022e11ec00a8117020200240a182c0802b00441ef85d7006206845d24013801e004420a8046801f0fd400280110042003c211803d0036045a007c00f068e0fd40028d6d002210540188e5b10ce3444054811708f6030c6738029055d003e008801307ea0054164801b084632b40078005004210540018025003e008c688832680470f7411d8dbb15560c0c0c0802315ba018c060894a804706cc0db815102ae399a00dc0df00420d641fa80051ada006c008841508020f4421681071a160a7407c878b03d20a8a010c35907ea00146b6801b002210542008023001e004c00a831f059203bc1a4806f005610b419f803b075a041c6858325174a289c14e82d70bde008400f806b0dda054c235869b0012097429781770142285c0da87088057175c01880cb1a9d008e1fa8005002210540aa834707ea004407780230076108c433402399ce03a400883f5000a35b401886ab174a289c216833f0046041c02e814f055d0016002837500f2021c19f806b18f60fd401b400587ea004420a8003000a00ac10a82db1311001600881eb18f6000c00f806d0bae018420a802b065608541358811027e0f9c0e981ed035614842ac82030412370c3218d59000900ae0088c7b082a01344c889af021e2f1c702802a800b271c4f489df120a03341af8004809b04f451c8011082a175c21183cd009a018404a810d13d227e405f80f300d636d40cb80588037006c1fa828d000601ac01882b700de00240a182af01aa0d7200dc3f5009e016c02a801b00ee00de080800901560e5a00dc0310022013c1fa828d003600942118003025a346c02a84150792025401b801f06b2020c077806f05ae0d7411b80eb01420b1c5f7405d8042000c09c809f1bdd01560278003004a012415d402580b6006c1fa8347002210542eb80f51cb60dd405280a300ba00940548055192a0b4c5fd8cb5093a346c2198469034604dc0d7405d9cb60fd407a8d1d0249016e1fa808d078e1cb42dc80f501521262027c011082a013c023c423008d016600f8a39157a2a24558817f0d99013e23583f5085a029c0528059003e0fd42168085066203d40088415009e016c57d80b1027a2a241448a3905422b0a02dc3f5051a004420a803100ba0b9c174830f02d20b542e8822900b501761fa828d0022105401885cb0f16206c3cb877304520ebc02dc8f30c2501661fa8011082e0cbc14687df009e07743bd404f87ea0a340088417030637ba026cd1f18d6131a008c08f07ea00441f1800d00b601ec2144011850a0f8c00880b7181500e60178039009a1e640278ad3080214142ce81e710961a3c1c48366809f00e43cc804d005e013c08c81cf0239013e01c804d0f3203840178409009e0ebc1b3404f82922b145068171042a2d646dd404d8f32062c26a81d707ae1cc201cc02f0baa013c070803f17761a2c20c8175053a141402683ad00e2050401c84d504f61d6201cc0e1007210246264039865a0d5c19d83410071013e161802f0baa2eec34584190a0a05d40268071009e1ca43a78293033d013e26a8dcf0ebd01361428bd5046900be10f831909aa00bc5dd81d1009a1ef426a83d703ae1d2a026c2ad0fc100be3de821f0f2200fc02681490632087c155806f05261dbc141802f012602cc0af819d1a3d013601f82ab00e500c610f806705d600c407d803f01a234440188003055601340cd806a809b00fc155814d0006019c17580d1013601641358bb91c9a017402f810f009a0084007804f093901660688d11022e00c603382eb00ea1754494807d085a016401880ef06d6010c05d81310012) (q (ReplayFast.packedGroup 3 0x9ac18480070122165c3ca85710baa172c004807f01320144085817b1a3a0c1c5768db7001a0a4c03281f50ed900360ff82c106c9002e000803f055600c400280410baa1e2c01a81d107f608043cb837b02660a0c13585f502f2052c007802f18b20c54235810b06d603f40068043008a037c1718be902521d14303816b00160dba007c5a504ea0022000c0010f49001620b80108007034c000c00f000a000400980168003003c001800500020a8c2f4801501c6039c00c8057001202240b786531bfa014c5ee8ba7050a0b040548b15072e2c4c0c7806b0b76108c011801e8033001400780f0802b0a8c00785e900ae) (ReplayFast.packedGroup 1 0x546000c000803f006200143c5800b007206141708283029602e43cb80dd0556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18408 : (runProg 6 (evenMask 217) (s18408,get4 s18408 0) p18408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h38 h64 h78 h91 h94 h96 h102 h103 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4321 u27 27) u38 38) u91 91) u102 102)
  have u66 := (R (R (R (R Z4322 u27 27) u38 38) u91 91) u102 102)
  have u3 := (R (R (R (R Z4323 u27 27) u38 38) u91 91) u102 102)
  have u67 := (R (R (R (R Z4324 u27 27) u38 38) u91 91) u102 102)
  have u39 := (R (R (R (R (R Z5443 u27 27) u38 38) u91 91) u102 102) u103 103)
  have good : Claims4 f s18408 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5685 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1203 u32 32),(R (R Z7342 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2401,Z3263⟩,⟨⟨(R u68 Z379 68),Z6182,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1473,(R (R (R Z7696 u64 64) u94 94) u128 128),Z1473,Z1473⟩,Z2694,Z3722⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z6725,(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,(R u4 Z1837 4),(R u117 Z2834 117),(R (R Z5092 u27 27) u91 91)⟩,⟨⟨(R u4 Z989 4),(R Z7071 u80 80),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2188,(R u121 Z2979 121),Z5405⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5765,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),(R Z7441 u80 80),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u112 Z2482 112),Z3415⟩,⟨⟨(R (R Z466 u2 2) u14 14),(R Z6330 u80 80),(R (R Z466 u2 2) u14 14),(R (R Z466 u2 2) u14 14)⟩,⟨Z1568,(R (R (R Z7765 u64 64) u94 94) u128 128),Z1568,Z1568⟩,Z2718,Z3778⟩,⟨⟨(R u15 Z721 15),Z6908,(R u15 Z721 15),(R u15 Z721 15)⟩,(R u117 Z1917 117),Z2901,Z5190⟩,⟨⟨(R u117 Z1053 117),(R (R Z7162 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2234,(R u121 Z3039 121),(R (R (R (R Z5451 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5855,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,Z7499,Z1302,Z1302⟩,Z2582,Z3546⟩,⟨⟨(R u4 Z554 4),(R (R Z6448 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1692 65),(R (R Z7842 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2743 117),Z3830⟩,⟨⟨(R Z888 u2 2),(R Z6940 u80 80),(R Z888 u2 2),(R Z888 u2 2)⟩,(R u57 Z2089 57),(R u57 Z2928 57),(R (R Z5249 u38 38) u102 102)⟩,⟨⟨Z1114,(R Z7198 u80 80),Z1114,Z1114⟩,(R u112 Z2275 112),(R Z3099 u128 128),(R (R Z5487 u27 27) u91 91)⟩⟩,⟨⟨⟨Z334,Z6038,Z334,Z334⟩,⟨(R (R Z1415 u27 27) u32 32),Z7586,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2658,Z3601⟩,⟨⟨(R u15 Z615 15),(R (R Z6626 u64 64) u128 128),(R u15 Z615 15),(R u15 Z615 15)⟩,(R u39 Z1771 39),(R u117 Z2783 117),Z3876⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z7008 u64 64) u128 128),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,Z2149,(R u121 Z2944 121),(R (R Z5322 u27 27) u91 91)⟩,⟨⟨Z1162,(R (R Z7277 u64 64) u128 128),Z1162,Z1162⟩,Z2342,Z3183,Z5563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5695 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1211,(R (R Z7369 u64 64) u128 128),Z1211,Z1211⟩,(R u39 (R u15 Z2416 15) 39),Z3351⟩,⟨⟨(R u65 Z415 65),(R Z6234 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u94 94),(R (R Z7729 u64 64) u128 128),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2699,Z3732⟩,⟨⟨(R u15 Z709 15),(R (R (R Z6792 u64 64) u80 80) u128 128),(R u15 Z709 15),(R u15 Z709 15)⟩,(R u68 Z1853 68),(R u117 Z2847 117),(R (R Z5099 u27 27) u91 91)⟩,⟨⟨(R u68 Z1004 68),Z7089,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2210,Z2998,Z5417⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5776,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R u112 (R Z2504 u80 80) 112) u128 128),Z3422⟩,⟨⟨(R u78 Z479 78),Z6350,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u96 Z1583 96),(R (R Z7795 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u53 Z2728 53),Z3787⟩,⟨⟨(R u15 Z725 15),Z6915,(R u15 Z725 15),(R u15 Z725 15)⟩,(R u39 Z1984 39),(R Z2909 u128 128),Z5200⟩,⟨⟨(R u117 Z1064 117),(R Z7173 u80 80),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2239,(R Z3073 u64 64),(R (R Z5465 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z250 u2 2) u14 14) u38 38),Z5866,(R (R (R Z250 u2 2) u14 14) u38 38),(R (R (R Z250 u2 2) u14 14) u38 38)⟩,⟨Z1322,(R (R Z7511 u64 64) u128 128),Z1322,Z1322⟩,Z2602,Z3581⟩,⟨⟨(R u4 Z561 4),(R (R Z6490 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u65 Z1703 65),(R u117 Z2748 117),Z3839⟩,⟨⟨Z899,(R Z6944 u80 80),Z899,Z899⟩,(R u121 Z2117 121),(R u121 Z2932 121),Z5269⟩,⟨⟨(R Z1124 u94 94),(R (R Z7214 u64 64) u128 128),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u112 Z2281 112),(R Z3104 u128 128),(R (R Z5522 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z6100 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1431 96),(R (R Z7631 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2665,Z3633⟩,⟨⟨(R u78 Z634 78),(R (R Z6650 u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,(R (R Z1814 u67 67) u103 103),(R Z2805 u102 102),Z3881⟩,⟨⟨(R Z966 u67 67),(R (R Z7026 u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2164,(R u57 Z2948 57),(R (R Z5354 u38 38) u102 102)⟩,⟨⟨Z1166,(R (R Z7289 u64 64) u128 128),Z1166,Z1166⟩,Z2347,Z3211,(R (R Z5664 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5700 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1216 96),Z7395,(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u15 Z2420 15),Z3357⟩,⟨⟨(R u65 Z424 65),(R (R Z6292 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1505,(R Z7743 u94 94),Z1505,Z1505⟩,Z2706,Z3738⟩,⟨⟨(R u15 Z713 15),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,(R u68 Z1860 68),(R Z2880 u64 64),(R (R Z5128 u38 38) u102 102)⟩,⟨⟨(R u68 Z1012 68),Z7122,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2220,(R u57 Z3010 57),(R (R Z5428 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5783,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 (R u53 Z2518 53) 57),Z3472⟩,⟨⟨(R (R Z517 u3 3) u27 27),Z6378,(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨(R u96 Z1637 96),(R (R Z7814 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2735 53),Z3801⟩,⟨⟨(R u65 Z840 65),Z6923,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2030,(R u57 Z2916 57),(R (R Z5212 u27 27) u91 91)⟩,⟨⟨Z1070,Z7185,Z1070,Z1070⟩,Z2256,(R Z3078 u64 64),(R (R Z5472 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z5962,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1335 u94 94),(R Z7525 u94 94),(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2610,Z3586⟩,⟨⟨(R u68 Z574 68),Z6526,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1746,Z2753,Z3860⟩,⟨⟨(R Z911 u66 66),(R Z6972 u94 94),(R Z911 u66 66),(R Z911 u66 66)⟩,(R u121 Z2125 121),(R u121 Z2936 121),Z5305⟩,⟨⟨(R Z1128 u94 94),Z7245,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2295,(R u57 (R u53 Z3123 53) 57),(R (R Z5527 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6126,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1438 96),(R (R Z7659 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2671,Z3645⟩,⟨⟨(R u78 Z685 78),(R (R Z6670 u64 64) u128 128),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u4 Z1822 4),(R u53 Z2810 53),Z3885⟩,⟨⟨(R u4 Z973 4),(R (R Z7035 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2176,(R u57 Z2952 57),(R (R Z5361 u38 38) u102 102)⟩,⟨⟨Z1176,(R (R Z7297 u80 80) u94 94),Z1176,Z1176⟩,(R u112 Z2375 112),(R Z3235 u64 64),(R (R Z5670 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5704 u38 38) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1221,(R Z7421 u80 80),Z1221,Z1221⟩,(R u112 Z2433 112),Z3376⟩,⟨⟨(R u65 Z431 65),(R Z6306 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z7756 u94 94),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,Z2714,Z3746⟩,⟨⟨(R u15 Z717 15),(R (R Z6900 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,Z1865,Z2892,(R (R Z5133 u38 38) u102 102)⟩,⟨⟨(R u53 Z1027 53),(R Z7132 u94 94),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2224,(R u121 Z3027 121),(R (R (R (R Z5446 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5812,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1289,(R (R (R Z7485 u64 64) u80 80) u128 128),Z1289,Z1289⟩,(R u121 (R u117 Z2551 117) 121),Z3498⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z6406,(R (R (R Z544 u67 67) u79 79) u91 91),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z7831 u64 64) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,(R u117 Z2739 117),Z3826⟩,⟨⟨(R u65 Z851 65),(R (R Z6931 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u112 Z2076 112),(R u57 Z2921 57),(R (R Z5219 u27 27) u91 91)⟩,⟨⟨Z1090,(R (R Z7192 u80 80) u94 94),Z1090,Z1090⟩,(R Z2268 u48 48),Z3092,(R (R Z5482 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z5994,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R Z1339 u94 94),(R (R Z7566 u64 64) u128 128),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2634,Z3594⟩,⟨⟨(R u68 Z587 68),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1762 u66 66),(R u53 Z2758 53),Z3868⟩,⟨⟨(R Z916 u66 66),(R Z6995 u94 94),(R Z916 u66 66),(R Z916 u66 66)⟩,Z2136,(R u121 Z2940 121),(R (R (R (R Z5315 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z1153,(R (R (R Z7256 u64 64) u94 94) u128 128),Z1153,Z1153⟩,Z2320,(R u121 (R u117 Z3149 117) 121),Z5542⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z6168 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1469,(R (R Z7681 u64 64) u128 128),Z1469,Z1469⟩,Z2680,Z3691⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z6698 u64 64) u128 128),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,(R u4 Z1831 4),(R u53 (R u39 Z2820 39) 53),Z5080⟩,⟨⟨(R u4 Z982 4),Z7047,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2184,(R u121 Z2975 121),Z5380⟩,⟨⟨Z1180,(R Z7305 u80 80),Z1180,Z1180⟩,(R u78 Z2384 78),(R Z3258 u128 128),(R (R Z5681 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5686 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1207 u32 32),(R (R Z7352 u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u39 Z2412 39),Z3331⟩,⟨⟨(R Z384 u80 80),Z6214,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1485,(R (R Z7717 u64 64) u128 128),Z1485,Z1485⟩,Z2696,Z3726⟩,⟨⟨(R u15 Z706 15),(R (R Z6730 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u4 Z1838 4),(R u117 Z2836 117),(R (R Z5093 u27 27) u91 91)⟩,⟨⟨(R u4 Z990 4),(R Z7076 u80 80),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2189,(R u121 Z2980 121),Z5408⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5766,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u112 Z2485 112),Z3417⟩,⟨⟨(R u78 Z472 78),(R Z6342 u80 80),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u15 Z1569 15),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u53 Z2721 53),Z3780⟩,⟨⟨(R u15 Z722 15),Z6912,(R u15 Z722 15),(R u15 Z722 15)⟩,(R (R Z1919 u102 102) u103 103),Z2904,Z5192⟩,⟨⟨(R u117 Z1056 117),(R (R Z7166 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2236,(R Z3050 u91 91),(R (R (R (R Z5452 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5858,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1305,(R (R Z7500 u64 64) u128 128),Z1305,Z1305⟩,Z2598,Z3547⟩,⟨⟨(R u4 Z555 4),(R Z6454 u94 94),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1694 65),(R (R Z7845 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2744 117),Z3833⟩,⟨⟨(R Z890 u2 2),(R Z6941 u80 80),(R Z890 u2 2),(R Z890 u2 2)⟩,(R u57 Z2095 57),(R u57 Z2929 57),(R (R Z5250 u38 38) u102 102)⟩,⟨⟨Z1115,(R Z7199 u80 80),Z1115,Z1115⟩,Z2278,(R Z3100 u128 128),(R (R Z5501 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z6042 u80 80),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1418 u27 27),(R (R Z7587 u64 64) u128 128),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2660,Z3602⟩,⟨⟨(R u78 Z631 78),Z6630,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u39 Z1782 39),(R u117 Z2784 117),Z3877⟩,⟨⟨Z944,(R (R Z7015 u64 64) u128 128),Z944,Z944⟩,Z2151,(R u121 Z2945 121),(R (R Z5325 u27 27) u91 91)⟩,⟨⟨Z1163,Z7281,Z1163,Z1163⟩,Z2344,(R (R Z3206 u94 94) u128 128),Z5584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5696 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1212,(R (R Z7387 u64 64) u128 128),Z1212,Z1212⟩,(R u15 Z2417 15),Z3352⟩,⟨⟨(R u65 Z418 65),Z6246,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u94 94),(R (R Z7731 u64 64) u128 128),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2703,Z3733⟩,⟨⟨(R u15 Z710 15),(R (R Z6805 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R u68 Z1854 68),(R Z2857 u103 103),(R (R Z5100 u27 27) u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7094 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2215,(R u57 Z3000 57),(R (R (R (R Z5419 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5779,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u121 Z1268 121),(R Z7458 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R u112 (R Z2505 u80 80) 112) u128 128),Z3425⟩,⟨⟨(R u78 Z485 78),Z6354,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u96 Z1588 96),Z7801,(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u53 Z2729 53),Z3789⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z6916 u64 64) u128 128),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,(R u39 Z1986 39),(R Z2910 u128 128),Z5206⟩,⟨⟨(R u117 Z1065 117),(R Z7178 u94 94),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2240,(R Z3074 u64 64),(R (R Z5468 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u38 38),Z5869,(R (R (R Z254 u2 2) u14 14) u38 38),(R (R (R Z254 u2 2) u14 14) u38 38)⟩,⟨Z1328,Z7516,Z1328,Z1328⟩,Z2607,Z3582⟩,⟨⟨(R u4 Z563 4),(R (R Z6491 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1706,(R u117 Z2749 117),Z3854⟩,⟨⟨Z901,(R (R (R Z6945 u64 64) u80 80) u128 128),Z901,Z901⟩,(R u121 Z2119 121),(R u121 Z2933 121),Z5274⟩,⟨⟨Z1125,(R (R Z7226 u64 64) u128 128),Z1125,Z1125⟩,(R u112 Z2285 112),(R u57 (R u53 Z3110 53) 57),(R (R Z5523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6102,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1432 96),(R (R Z7632 u64 64) u128 128),(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2666,Z3635⟩,⟨⟨(R u78 Z635 78),(R (R Z6652 u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,(R Z1815 u67 67),(R u53 Z2807 53),Z3882⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R (R Z7030 u64 64) u128 128),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2166,(R u57 Z2949 57),(R (R Z5357 u38 38) u102 102)⟩,⟨⟨Z1169,Z7290,Z1169,Z1169⟩,Z2348,(R Z3232 u64 64),(R (R Z5667 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5701 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1217 96),(R (R Z7396 u64 64) u128 128),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u39 (R u15 Z2421 15) 39),Z3359⟩,⟨⟨(R u65 Z427 65),(R Z6294 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1507,(R Z7744 u94 94),Z1507,Z1507⟩,Z2709,Z3739⟩,⟨⟨(R u15 Z714 15),(R (R Z6873 u64 64) u128 128),(R u15 Z714 15),(R u15 Z714 15)⟩,(R u68 Z1862 68),(R Z2881 u64 64),(R (R Z5129 u38 38) u102 102)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7127 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2221,(R u57 Z3011 57),(R (R Z5429 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5786,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1280 121),(R Z7476 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 (R u117 Z2538 117) 121),Z3473⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z6394,(R (R (R Z540 u67 67) u79 79) u91 91),(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R Z7822 u64 64) u128 128),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,(R u53 Z2736 53),Z3803⟩,⟨⟨(R u65 Z843 65),Z6927,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u39 Z2040 39),(R u57 Z2917 57),(R (R Z5213 u27 27) u91 91)⟩,⟨⟨Z1076,Z7186,Z1076,Z1076⟩,Z2258,Z3086,(R (R Z5473 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u102 102),Z5966,(R (R Z277 u66 66) u102 102),(R (R Z277 u66 66) u102 102)⟩,⟨(R Z1336 u94 94),(R (R (R Z7530 u64 64) u94 94) u128 128),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2611,Z3589⟩,⟨⟨(R u68 Z580 68),(R (R Z6530 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1752,(R u53 Z2754 53),Z3861⟩,⟨⟨(R Z913 u66 66),(R (R Z6981 u64 64) u128 128),(R Z913 u66 66),(R Z913 u66 66)⟩,(R u121 Z2126 121),(R u121 Z2937 121),Z5310⟩,⟨⟨Z1129,(R (R Z7247 u64 64) u128 128),Z1129,Z1129⟩,Z2316,(R u121 (R u117 Z3136 117) 121),(R (R Z5528 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z6130 u94 94),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1439 96),(R (R Z7666 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2673,Z3684⟩,⟨⟨(R u78 Z687 78),(R (R Z6685 u64 64) u128 128),(R u78 Z687 78),(R u78 Z687 78)⟩,(R u4 Z1825 4),(R u53 Z2817 53),(R (R Z5058 u27 27) u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R Z7036 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2177,(R u57 Z2953 57),(R (R Z5362 u38 38) u102 102)⟩,⟨⟨Z1177,(R Z7298 u80 80),Z1177,Z1177⟩,(R u112 Z2377 112),Z3237,(R (R Z5671 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5706 u38 38) u102 102),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u96 Z1222 96),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2439,Z3380⟩,⟨⟨Z436,(R (R Z6310 u80 80) u94 94),Z436,Z436⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z7758 u64 64) u94 94) u128 128),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,Z2715,Z3756⟩,⟨⟨(R u15 Z718 15),(R Z6902 u80 80),(R u15 Z718 15),(R u15 Z718 15)⟩,Z1871,Z2895,(R (R Z5135 u38 38) u102 102)⟩,⟨⟨(R u53 Z1032 53),(R Z7133 u94 94),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2225,(R u121 Z3028 121),(R (R (R (R Z5448 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5816,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1290,(R Z7486 u80 80),Z1290,Z1290⟩,Z2560,Z3505⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z6426,(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z7832 u64 64) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,(R u117 Z2740 117),Z3827⟩,⟨⟨Z859,(R Z6935 u80 80),Z859,Z859⟩,(R (R Z2079 u102 102) u103 103),(R u57 Z2922 57),(R (R Z5220 u27 27) u91 91)⟩,⟨⟨Z1093,(R Z7193 u80 80),Z1093,Z1093⟩,(R u112 Z2269 112),Z3093,(R (R Z5483 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z6006,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨(R Z1340 u94 94),Z7567,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2635,Z3595⟩,⟨⟨(R u68 Z592 68),(R (R Z6600 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z1763 u66 66) u102 102),(R u53 Z2762 53),Z3873⟩,⟨⟨Z917,(R Z6998 u94 94),Z917,Z917⟩,Z2137,(R u121 Z2941 121),(R (R Z5317 u27 27) u91 91)⟩,⟨⟨Z1157,Z7262,Z1157,Z1157⟩,Z2321,Z3158,Z5543⟩⟩,⟨⟨⟨(R u68 Z367 68),Z6170,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1470,(R (R Z7684 u64 64) u128 128),Z1470,Z1470⟩,Z2684,Z3692⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R Z6708 u64 64) u128 128),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,(R u4 Z1833 4),(R u53 Z2821 53),Z5087⟩,⟨⟨(R u4 Z984 4),Z7048,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2185,(R u121 Z2976 121),Z5381⟩,⟨⟨Z1181,(R (R (R Z7306 u64 64) u80 80) u128 128),Z1181,Z1181⟩,(R u112 (R u78 Z2387 78) 112),(R Z3259 u128 128),(R (R Z5682 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5693 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1208 u32 32),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u15 Z2414 15),Z3337⟩,⟨⟨(R u1 Z389 1),(R (R Z6230 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R (R Z7722 u64 64) u128 128),Z1487,Z1487⟩,Z2697,Z3727⟩,⟨⟨(R u15 Z707 15),(R (R Z6763 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u68 Z1848 68),(R u117 Z2843 117),(R (R Z5094 u27 27) u91 91)⟩,⟨⟨(R u68 Z999 68),(R Z7077 u80 80),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2191,(R u121 Z2981 121),Z5409⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5774,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1231,(R (R Z7446 u80 80) u94 94),Z1231,Z1231⟩,(R u112 Z2491 112),Z3418⟩,⟨⟨(R u78 Z473 78),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u15 Z1573 15),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2724 53),Z3784⟩,⟨⟨(R u15 Z723 15),Z6913,(R u15 Z723 15),(R u15 Z723 15)⟩,(R u39 Z1978 39),(R Z2906 u128 128),(R (R Z5193 u27 27) u91 91)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7171 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2237,Z3052,(R (R (R (R Z5453 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,Z7501,Z1316,Z1316⟩,Z2599,Z3548⟩,⟨⟨(R u4 Z557 4),Z6486,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1698 65),(R (R Z7847 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2745 117),Z3835⟩,⟨⟨Z895,(R Z6942 u80 80),Z895,Z895⟩,(R u121 Z2112 121),(R u121 Z2930 121),(R (R Z5253 u38 38) u102 102)⟩,⟨⟨Z1118,(R Z7200 u80 80),Z1118,Z1118⟩,(R u112 Z2279 112),(R Z3101 u128 128),(R (R Z5506 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z339 4),Z6054,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R (R Z7596 u64 64) u94 94) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,Z2661,Z3613⟩,⟨⟨(R u78 Z632 78),Z6634,(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z1789 u3 3),(R u117 Z2786 117),Z3878⟩,⟨⟨Z956,Z7020,Z956,Z956⟩,Z2154,Z2946,Z5330⟩,⟨⟨Z1164,(R (R Z7282 u64 64) u128 128),Z1164,Z1164⟩,Z2345,(R (R Z3207 u94 94) u128 128),Z5586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5698 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1213 96),(R (R Z7391 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u39 Z2418 39),Z3353⟩,⟨⟨(R u65 Z421 65),Z6258,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u94 94),(R (R Z7732 u64 64) u128 128),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2704,Z3735⟩,⟨⟨(R u15 Z711 15),(R (R Z6828 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,(R u68 Z1857 68),Z2859,Z5112⟩,⟨⟨(R u68 Z1008 68),(R (R Z7106 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2216,(R u57 Z3001 57),(R (R Z5422 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u112 (R Z2506 u80 80) 112) u128 128),Z3470⟩,⟨⟨(R Z490 u66 66),Z6358,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1594,(R (R Z7802 u64 64) u128 128),Z1594,Z1594⟩,(R u53 Z2731 53),Z3791⟩,⟨⟨Z811,(R Z6917 u80 80),Z811,Z811⟩,(R u39 Z2001 39),(R Z2911 u128 128),(R (R Z5208 u27 27) u91 91)⟩,⟨⟨(R u117 Z1067 117),Z7179,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2242,Z3076,(R (R Z5470 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u78 Z256 78),Z5872,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1329,Z7520,Z1329,Z1329⟩,Z2608,Z3583⟩,⟨⟨(R u4 Z564 4),(R Z6494 u94 94),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1712,(R u117 Z2751 117),Z3858⟩,⟨⟨Z903,(R (R Z6958 u64 64) u128 128),Z903,Z903⟩,(R u121 Z2121 121),(R u121 Z2934 121),Z5275⟩,⟨⟨(R Z1126 u94 94),(R Z7228 u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u112 Z2287 112),(R u57 (R u53 Z3116 53) 57),(R (R Z5524 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z6110 u80 80),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1433 96),Z7641,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2667,Z3641⟩,⟨⟨(R Z651 u79 79),Z6654,(R Z651 u79 79),(R Z651 u79 79)⟩,(R (R Z1816 u67 67) u103 103),(R u53 Z2808 53),Z3883⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R (R Z7033 u64 64) u128 128),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2173,(R u57 Z2950 57),(R (R Z5358 u38 38) u102 102)⟩,⟨⟨Z1172,(R (R Z7291 u64 64) u128 128),Z1172,Z1172⟩,Z2354,(R Z3233 u64 64),(R (R Z5668 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5702 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1218,(R (R Z7397 u64 64) u128 128),Z1218,Z1218⟩,(R u112 Z2428 112),Z3373⟩,⟨⟨(R u65 Z428 65),(R Z6298 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1509,(R (R (R Z7747 u64 64) u94 94) u128 128),Z1509,Z1509⟩,Z2710,Z3741⟩,⟨⟨(R u15 Z715 15),(R (R Z6883 u64 64) u128 128),(R u15 Z715 15),(R u15 Z715 15)⟩,(R u68 Z1863 68),(R Z2883 u64 64),(R (R Z5130 u38 38) u102 102)⟩,⟨⟨(R u68 Z1015 68),(R Z7129 u94 94),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2222,(R u57 Z3013 57),(R (R (R (R Z5444 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5787,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z7478 u64 64) u80 80) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3489⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z6398 u64 64) u128 128),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z7826 u64 64) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,(R u117 Z2737 117),Z3806⟩,⟨⟨(R u65 Z845 65),Z6928,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2056 u38 38) u48 48),(R u57 Z2918 57),(R (R Z5214 u27 27) u91 91)⟩,⟨⟨Z1087,(R (R Z7187 u64 64) u128 128),Z1087,Z1087⟩,(R Z2264 u48 48),Z3087,(R (R Z5478 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R Z5970 u80 80),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1337 u94 94),(R (R Z7560 u64 64) u128 128),(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2613,Z3591⟩,⟨⟨(R u68 Z581 68),(R (R Z6532 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1760 u66 66) u102 102),(R u53 Z2755 53),Z3863⟩,⟨⟨(R Z914 u66 66),Z6989,(R Z914 u66 66),(R Z914 u66 66)⟩,(R u121 Z2128 121),(R u121 Z2938 121),Z5311⟩,⟨⟨Z1135,(R Z7251 u94 94),Z1135,Z1135⟩,Z2318,(R u121 (R u117 Z3142 117) 121),(R (R Z5530 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z353 4),Z6150,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1444 u91 91),(R (R Z7672 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2677,Z3686⟩,⟨⟨(R u78 Z696 78),(R (R Z6686 u64 64) u128 128),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u4 Z1827 4),(R u53 (R u39 Z2818 39) 53),(R (R Z5073 u27 27) u91 91)⟩,⟨⟨(R u4 Z978 4),(R Z7038 u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2178,(R u121 Z2973 121),Z5374⟩,⟨⟨Z1178,(R Z7303 u80 80),Z1178,Z1178⟩,(R u112 (R u78 Z2378 78) 112),Z3256,(R (R Z5678 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5707 u38 38) u102 102),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u96 Z1223 96),(R (R Z7424 u80 80) u94 94),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R (R Z2453 u79 79) u103 103),Z3412⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R Z6322 u80 80),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1553,(R Z7759 u94 94),Z1553,Z1553⟩,Z2716,Z3763⟩,⟨⟨(R u15 Z719 15),Z6906,(R u15 Z719 15),(R u15 Z719 15)⟩,(R u53 (R u39 Z1885 39) 53),Z2897,(R (R Z5137 u38 38) u102 102)⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2228,(R u121 Z3036 121),(R (R (R (R Z5449 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5833,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,(R (R (R Z7487 u64 64) u80 80) u128 128),Z1299,Z1299⟩,Z2576,Z3538⟩,⟨⟨(R u4 Z548 4),Z6442,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u1 Z1663 1),(R (R Z7839 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2741 117),Z3828⟩,⟨⟨Z864,(R (R Z6936 u80 80) u94 94),Z864,Z864⟩,Z2083,(R u57 Z2926 57),(R (R Z5223 u38 38) u102 102)⟩,⟨⟨Z1103,(R Z7196 u80 80),Z1103,Z1103⟩,(R u112 Z2273 112),Z3094,(R (R Z5485 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R (R Z6026 u64 64) u128 128),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1394,Z7576,Z1394,Z1394⟩,Z2645,Z3596⟩,⟨⟨(R Z595 u80 80),Z6606,(R Z595 u80 80),(R Z595 u80 80)⟩,(R (R Z1764 u66 66) u102 102),(R u117 Z2780 117),Z3874⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,Z2138,(R u121 Z2942 121),(R (R Z5318 u27 27) u91 91)⟩,⟨⟨Z1158,(R (R Z7264 u64 64) u128 128),Z1158,Z1158⟩,Z2334,(R Z3179 u64 64),Z5548⟩⟩,⟨⟨⟨(R u68 Z372 68),(R Z6174 u80 80),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1471,(R (R Z7686 u64 64) u128 128),Z1471,Z1471⟩,Z2690,Z3696⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z6710 u64 64) u128 128),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,(R u4 Z1834 4),(R u53 (R u39 Z2822 39) 53),(R (R Z5088 u27 27) u91 91)⟩,⟨⟨(R u4 Z986 4),(R (R Z7052 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2186,(R u121 Z2977 121),Z5403⟩,⟨⟨Z1182,(R (R Z7319 u64 64) u128 128),Z1182,Z1182⟩,(R u112 (R u78 Z2390 78) 112),(R Z3260 u128 128),(R (R Z5683 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5694 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z1210 96),Z7367,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u39 Z2415 39),Z3341⟩,⟨⟨(R u1 Z392 1),(R (R Z6232 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u94 94),(R (R Z7726 u64 64) u128 128),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2698,Z3729⟩,⟨⟨(R u15 Z708 15),(R Z6787 u80 80),(R u15 Z708 15),(R u15 Z708 15)⟩,(R u68 Z1851 68),(R u117 Z2845 117),(R (R Z5097 u27 27) u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2198,(R u121 Z2982 121),Z5412⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5775,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,(R (R Z7450 u80 80) u94 94),Z1235,Z1235⟩,(R (R u112 (R Z2503 u80 80) 112) u128 128),Z3420⟩,⟨⟨(R u78 Z478 78),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1581 96),(R (R Z7793 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2725 53),Z3786⟩,⟨⟨(R u15 Z724 15),Z6914,(R u15 Z724 15),(R u15 Z724 15)⟩,(R u39 Z1982 39),(R Z2907 u128 128),(R (R Z5196 u38 38) u102 102)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7172 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2238,Z3072,(R (R Z5464 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z5864,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1317,Z7510,Z1317,Z1317⟩,Z2601,Z3550⟩,⟨⟨(R u4 Z560 4),(R (R Z6489 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1700 65),(R (R Z7848 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2747 117),Z3837⟩,⟨⟨Z897,(R Z6943 u80 80),Z897,Z897⟩,(R u121 Z2115 121),(R u121 Z2931 121),(R (R Z5255 u38 38) u102 102)⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z7201 u64 64) u80 80) u128 128),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u112 Z2280 112),(R Z3103 u128 128),(R (R Z5507 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z6098 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1420 u32 32),(R (R Z7626 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2662,Z3620⟩,⟨⟨(R u78 Z633 78),Z6646,(R u78 Z633 78),(R u78 Z633 78)⟩,(R (R Z1813 u67 67) u103 103),(R u117 Z2788 117),Z3880⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R Z7021 u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2163,(R u57 Z2947 57),Z5339⟩,⟨⟨Z1165,(R (R Z7286 u64 64) u128 128),Z1165,Z1165⟩,Z2346,(R (R Z3208 u94 94) u128 128),(R (R Z5663 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5699 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1215,(R (R Z7394 u64 64) u128 128),Z1215,Z1215⟩,(R u39 (R u15 Z2419 15) 39),Z3355⟩,⟨⟨(R u65 Z422 65),(R (R Z6290 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1499,(R (R (R Z7740 u64 64) u94 94) u128 128),Z1499,Z1499⟩,Z2705,Z3737⟩,⟨⟨(R u15 Z712 15),(R (R Z6838 u64 64) u128 128),(R u15 Z712 15),(R u15 Z712 15)⟩,(R u68 Z1859 68),Z2878,Z5114⟩,⟨⟨(R u68 Z1010 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2217,(R u57 Z3002 57),(R (R Z5423 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5781,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 (R u53 Z2512 53) 57),Z3471⟩,⟨⟨Z493,(R Z6362 u94 94),Z493,Z493⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z7811 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,(R u53 Z2732 53),Z3793⟩,⟨⟨(R u1 Z814 1),(R Z6922 u94 94),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u39 Z2003 39),(R u57 Z2914 57),(R (R (R (R Z5210 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨(R u117 Z1069 117),Z7184,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2245,(R Z3077 u64 64),(R (R Z5471 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u78 Z262 78),Z5954,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1330,(R (R Z7521 u64 64) u128 128),Z1330,Z1330⟩,Z2609,Z3585⟩,⟨⟨(R u4 Z566 4),Z6514,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1734 u2 2) u38 38),(R u117 Z2752 117),Z3859⟩,⟨⟨Z908,(R (R Z6970 u64 64) u128 128),Z908,Z908⟩,(R u121 Z2123 121),(R u121 Z2935 121),Z5287⟩,⟨⟨(R Z1127 u94 94),(R (R Z7237 u64 64) u128 128),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2292,(R u57 (R u53 Z3122 53) 57),(R (R Z5526 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6114,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1435,(R (R (R Z7651 u64 64) u94 94) u128 128),Z1435,Z1435⟩,Z2668,Z3642⟩,⟨⟨(R u78 Z683 78),Z6666,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1818,(R u53 (R u39 Z2809 39) 53),Z3884⟩,⟨⟨Z970,Z7034,Z970,Z970⟩,Z2175,(R u57 Z2951 57),(R (R Z5360 u38 38) u102 102)⟩,⟨⟨Z1174,(R (R Z7292 u64 64) u128 128),Z1174,Z1174⟩,(R (R (R Z2370 u14 14) u38 38) u48 48),(R Z3234 u64 64),(R (R Z5669 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5703 u38 38) u102 102),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1219 96),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u112 Z2430 112),Z3375⟩,⟨⟨(R u65 Z430 65),(R Z6302 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1518,(R (R (R Z7753 u64 64) u94 94) u128 128),Z1518,Z1518⟩,Z2713,Z3743⟩,⟨⟨(R u15 Z716 15),Z6895,(R u15 Z716 15),(R u15 Z716 15)⟩,(R u68 Z1864 68),Z2891,(R (R Z5132 u38 38) u102 102)⟩,⟨⟨(R u68 Z1016 68),(R Z7131 u94 94),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2223,(R u121 Z3026 121),(R (R (R (R Z5445 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5788,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1288,(R (R (R Z7482 u64 64) u80 80) u128 128),Z1288,Z1288⟩,(R u121 (R u117 Z2550 117) 121),Z3491⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z6402,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z7829 u64 64) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,(R u117 Z2738 117),Z3823⟩,⟨⟨(R u65 Z849 65),Z6929,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u112 Z2073 112),(R u57 Z2920 57),(R (R Z5217 u27 27) u91 91)⟩,⟨⟨Z1088,(R Z7191 u80 80),Z1088,Z1088⟩,(R Z2267 u48 48),Z3088,(R (R Z5479 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u39 (R u15 Z301 15) 39),Z5982,(R u39 (R u15 Z301 15) 39),(R u39 (R u15 Z301 15) 39)⟩,⟨Z1338,(R (R Z7565 u64 64) u128 128),Z1338,Z1338⟩,Z2623,Z3593⟩,⟨⟨(R u68 Z586 68),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R Z1761 u66 66) u102 102),(R u53 Z2757 53),Z3866⟩,⟨⟨(R Z915 u66 66),(R (R Z6991 u64 64) u128 128),(R Z915 u66 66),(R Z915 u66 66)⟩,Z2131,(R u121 Z2939 121),(R (R Z5313 u27 27) u91 91)⟩,⟨⟨Z1151,(R Z7254 u94 94),Z1151,Z1151⟩,Z2319,(R u121 (R u117 Z3148 117) 121),(R (R Z5531 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z361 68),(R (R Z6166 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,(R (R Z7677 u64 64) u128 128),Z1447,Z1447⟩,Z2679,Z3690⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R Z6688 u64 64) u128 128),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,(R u4 Z1828 4),(R u53 Z2819 53),(R (R Z5076 u38 38) u102 102)⟩,⟨⟨(R u4 Z980 4),Z7042,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2183,(R u121 Z2974 121),Z5376⟩,⟨⟨Z1179,(R Z7304 u80 80),Z1179,Z1179⟩,(R u78 Z2381 78),Z3257,(R (R Z5679 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z5759,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1224,(R (R (R Z7433 u64 64) u80 80) u128 128),Z1224,Z1224⟩,(R u112 Z2481 112),Z3413⟩,⟨⟨(R (R Z462 u2 2) u14 14),(R Z6326 u80 80),(R (R Z462 u2 2) u14 14),(R (R Z462 u2 2) u14 14)⟩,⟨(R u15 Z1567 15),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2717,Z3775⟩,⟨⟨(R u15 Z720 15),(R Z6907 u94 94),(R u15 Z720 15),(R u15 Z720 15)⟩,(R u117 Z1914 117),Z2898,Z5149⟩,⟨⟨(R u53 Z1041 53),(R (R Z7157 u64 64) u128 128),(R u53 Z1041 53),(R u53 Z1041 53)⟩,Z2233,(R u121 Z3037 121),(R (R (R (R Z5450 u27 27) u38 38) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5854,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R (R (R Z7488 u64 64) u80 80) u128 128),Z1300,Z1300⟩,Z2581,Z3540⟩,⟨⟨(R u4 Z551 4),(R (R Z6446 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1689 65),(R (R Z7841 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2742 117),Z3829⟩,⟨⟨(R Z885 u2 2),(R Z6937 u80 80),(R Z885 u2 2),(R Z885 u2 2)⟩,(R u57 Z2086 57),(R u57 Z2927 57),(R (R Z5248 u38 38) u102 102)⟩,⟨⟨Z1105,(R Z7197 u80 80),Z1105,Z1105⟩,(R u112 Z2274 112),Z3098,(R (R Z5486 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z6034,(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1410,(R (R Z7577 u64 64) u128 128),Z1410,Z1410⟩,Z2646,Z3599⟩,⟨⟨Z599,Z6622,Z599,Z599⟩,Z1765,(R u117 Z2781 117),Z3875⟩,⟨⟨(R Z940 u3 3),Z7006,(R Z940 u3 3),(R Z940 u3 3)⟩,Z2147,(R u121 Z2943 121),(R (R Z5319 u27 27) u91 91)⟩,⟨⟨Z1160,(R (R Z7271 u64 64) u128 128),Z1160,Z1160⟩,Z2336,(R Z3180 u64 64),Z5550⟩⟩,⟨⟨⟨(R u68 Z373 68),Z6178,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1472,(R Z7691 u94 94),Z1472,Z1472⟩,Z2693,Z3719⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z6716 u80 80),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R u4 Z1836 4),(R u117 Z2833 117),(R (R (R (R Z5090 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨(R u4 Z987 4),(R (R Z7067 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2187,(R u121 Z2978 121),Z5404⟩,⟨⟨Z1186,(R (R Z7331 u64 64) u128 128),Z1186,Z1186⟩,(R u78 Z2393 78),(R Z3261 u128 128),(R (R Z5684 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18408 ok18408)
