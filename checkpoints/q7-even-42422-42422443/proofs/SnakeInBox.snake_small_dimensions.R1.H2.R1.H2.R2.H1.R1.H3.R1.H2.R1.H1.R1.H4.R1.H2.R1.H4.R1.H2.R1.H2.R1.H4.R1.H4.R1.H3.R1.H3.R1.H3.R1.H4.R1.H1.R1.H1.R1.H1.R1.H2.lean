import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s27019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 12416524455) (lf 12483231802) (lf 12416524455) (lf 12416524455)) (node (lf 13758980237) (lf 1022405085873045518) (lf 13758980237) (lf 13758980237)) (node (lf 8523735143) (lf 6493947550754970746902) (lf 8523735143) (lf 8523735143))) (node (node (lf 1006739467) (lf 98964972798004) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082833550) (lf 918828889500385324) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1728661) (lf 124805576114212) (lf 1728661) (lf 1728661)) (node (lf 8121032793) (lf 8560118000500578123808) (lf 8121032793) (lf 8121032793))) (node (node (lf 1812127763) (lf 917532) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277862) (lf 9371864823832450269238) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2072795) (lf 6124985642184786214924) (lf 2072795) (lf 2072795)) (node (lf 3326229) (lf 8560226102284798001212) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 119854821228572) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 981902374027870294) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 693632412101591054) (lf 135805324288199) (lf 135805324288199)) (lf 3260743))) (node (node (node (lf 1335431) (lf 123154362794012) (lf 1335431) (lf 1335431)) (node (lf 12550774955) (lf 13825409102) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300559) (lf 1022418280415428628) (lf 114912858300559) (lf 114912858300559)) (node (lf 7583965233) (lf 828744798969462806) (lf 7583965233) (lf 7583965233))) (node (node (lf 80999653353768227677749252) (lf 112159112429644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 7527091332868290822190) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 846773493613166640) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980484285) (lf 7674692301558441803812) (lf 16980484285) (lf 16980484285))) (node (node (lf 12147925139) (lf 927837185984806940) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 7600977394952135344186) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364418639) (lf 6125012663782550487052) (lf 69825364418639) (lf 69825364418639)) (lf 3195173)) (node (node (lf 15100813457) (lf 139646433361948) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 9372081016405773746266) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 6936651393026784149524) (lf 62129454227529) (lf 62129454227529)) (lf 3424599))) (node (node (node (lf 1613957) (lf 14630838362) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 15033303136) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1022424877619511318) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056419) (lf 7674566195271317061658) (lf 2056419) (lf 2056419))) (node (node (lf 113811198713999) (lf 1144037459580928096) (lf 113811198713999) (lf 113811198713999)) (node (lf 93091568025198314593337380) (lf 1135002771931398190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1044959920468590648) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523751521) (lf 8560262118987189125158) (lf 8523751521) (lf 8523751521))) (node (node (lf 1253401) (lf 963870381587218460) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 981896876469731404) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338129) (lf 6493992581253686394892) (lf 6510338129) (lf 6510338129)) (lf 3309873)) (node (node (lf 774711505958748292) (lf 98967723868206) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028807) (lf 138546787582052) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 6936696429023057936404) (lf 1958125) (lf 1958125)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 918828890909671468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 16912449656) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573265) (lf 1022407286104293408) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523817079) (lf 8191201130125690634266) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 138547391594616) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 1008905280094470196) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 1022435875957178438) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 8560289146082511536176) (lf 3293449) (lf 3293449))) (node (node (lf 12416393365) (lf 963883575726948380) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971885) (lf 8486466157483194499150) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622460577) (lf 8191201122429109239820) (lf 123709622460577) (lf 123709622460577)) (lf 3440955)) (node (node (lf 8486322021408760414342) (lf 12080578612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638143177) (lf 1022401787203895308) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7674674278363839266836) (lf 8389533805) (lf 8389533805)) (lf 3457387)))) (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 117661435084876) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 1022418280012775438) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 6493974572352735019030) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 100064484425782) (lf 10403029131) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 94565517000748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443449541) (lf 1022435873675477028) (lf 16443449541) (lf 16443449541)) (node (lf 113643491687329514818043960) (lf 8560181050895361425440) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161191059) (lf 783720896249823260) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 1008906379606097974) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2072781) (lf 666609714825691148) (lf 2072781) (lf 2072781)) (node (lf 3277079) (lf 1044953867785797694) (lf 3277079) (lf 3277079))) (node (node (lf 33537319477269) (lf 123152819290140) (lf 33537319477269) (lf 33537319477269)) (node (lf 8338874188302428700867) (lf 1035945570093285462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 8560009904213916385294) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440973))) (node (node (node (lf 1597579) (lf 7516422151) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 123159664394326) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 1022425976996937748) (lf 122609573945487) (lf 122609573945487)) (node (lf 811091) (lf 936831191234363414) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 117656804687958) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 9371765740242601426990) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1022424879364341808) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523604031) (lf 8560226089090658467876) (lf 8523604031) (lf 8523604031))) (node (node (lf 10256777027746147745798) (lf 837768490630152220) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 8265069188806141919290) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140202833862863) (lf 693631312589963276) (lf 140202833862863) (lf 140202833862863)) (lf 3211559)) (node (node (lf 11476967587) (lf 95669054717996) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1144037459110953056) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751488355205353373736) (lf 5903651739295679725588) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3211609))) (node (node (node (lf 581639) (lf 1106032) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 15435874404) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434513) (lf 1022439171270885398) (lf 62127843434513) (lf 62127843434513)) (node (lf 1728691) (lf 6936714446720102334490) (lf 1728691) (lf 1728691))) (node (node (lf 7600842263877932630150) (lf 9060614244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 9372080992216517935150) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061472918) (lf 1022435875286089788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121098337) (lf 846773491130138672) (lf 8121098337) (lf 8121098337))) (node (node (lf 5972893719) (lf 100063611633692) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810925) (lf 9371954907919625748556) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 747674508118507532) (lf 53332287299617) (lf 53332287299617)) (lf 3522869)) (node (node (lf 1368103) (lf 11677859886) (lf 1368103) (lf 1368103)) (node (lf 5973352521) (lf 1135033558256975974) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 8560009907512451268628) (lf 1941675) (lf 1941675)) (lf 3506533))) (node (node (node (lf 1646727) (lf 94566926450732) (lf 1646727) (lf 1646727)) (node (lf 61026049777679) (lf 9371729710346070769708) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229322190992) (lf 1022420480244023328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 8560181047596826542106) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456911) (lf 139646433427463) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1035926878395613236) (lf 34638441930791) (lf 34638441930791)) (node (lf 1794139) (lf 1022439175163199568) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 8560136028093227171896) (lf 3260685) (lf 3260685))) (node (node (lf 14564139161) (lf 1035941170838618140) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705583) (lf 9371909873022863589454) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 8560172032700990390284) (lf 1892579) (lf 1892579)) (lf 3309885)) (node (node (lf 2751782949) (lf 123157516910646) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 846758097967349780) (lf 7315693645) (lf 7315693645)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 229383) (lf 548875) (lf 548875)) (node (lf 8560118009301034123428) (lf 13691191372) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 1022435872199081998) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 738672806421889046) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 1144014369970962486) (lf 11476787339) (lf 11476787339)) (node (lf 11879702701) (lf 1144008871808729132) (lf 11879702701) (lf 11879702701)) (node (lf 1613973) (lf 1022418281623388198) (lf 1613973) (lf 1613973)) (node (lf 1007675) (lf 6936768495413189017636) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 918828887084204060) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289750364184) (lf 1144014369366769718) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 53332690034767) (lf 5903633720499123699724) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 8191291226307494019142) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 126450683117596) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1008926170815397978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 846754799432466446) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 138547525812252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 138552827412566) (lf 26941055082509) (lf 26941055082509)) (node (lf 131406606491791) (lf 1044959918052671508) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023669) (lf 8191291199919214952470) (lf 2023669) (lf 2023669))) (node (node (lf 918828891648401540) (lf 1135024762902249558) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 918829989012013102) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1022439173015715888) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204511772894) (lf 6936804525309719674918) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 100615582834835) (lf 1035926877187244060) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126003273486450842) (lf 9298167921729048674362) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194702) (lf 6125039685380314759180) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3440941)) (node (node (lf 55528357437477) (lf 119858310889516) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486430125394151096454) (lf 123153356292192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108541313192) (lf 6936669407425293664276) (lf 128108541313192) (lf 128108541313192)) (lf 3342681))) (node (node (node (lf 1630343) (lf 16912449541) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 17046683748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298487368) (lf 1022420479841370138) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121131109) (lf 6936768489915630878746) (lf 8121131109) (lf 8121131109))) (node (node (lf 1140973581) (lf 126452897808486) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 8264979113515059462196) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 124808529051710) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326211) (lf 7969840213335401267248) (lf 3326211) (lf 3326211))) (node (node (lf 3825475609) (lf 102262098051100) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 1035940071998275660) (lf 12685107381) (lf 12685107381)) (node (lf 15101321425) (lf 7674638245168773726220) (lf 15101321425) (lf 15101321425)) (lf 3178809)) (node (node (lf 88858040197222780681601030) (lf 100067638165556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399367) (lf 9372081023002843512934) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 6789149498030877360148) (lf 1958059) (lf 1958059)) (lf 3457383))) (node (node (node (lf 1646725) (lf 95666438012974) (lf 1646725) (lf 1646725)) (node (lf 97318524477583) (lf 9371756731943835041836) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151171) (lf 1022431475360464928) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 6493992592248802672672) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 11677319196) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1144013269855305780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 1044959923018727518) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 7674728341350577111096) (lf 3244303) (lf 3244303))) (node (node (lf 102264984453258) (lf 1144027563506122780) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685025441) (lf 9298140911126400680014) (lf 12685025441) (lf 12685025441)) (node (lf 59930162274341) (lf 8560262104693537964044) (lf 59930162274341) (lf 59930162274341)) (lf 3178821)) (node (node (lf 3288670245) (lf 12214796342) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022424876948422668) (lf 13893198019) (lf 13893198019)) (node (lf 16980484301) (lf 8560136008302017871892) (lf 16980484301) (lf 16980484301)) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 98965106622492) (lf 1138821) (lf 1138821)) (node (lf 3959808043) (lf 119860592590926) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 1022405086275698708) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722695761) (lf 6936768487716607623190) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155085) (lf 102263507779642) (lf 1155085) (lf 1155085)) (node (lf 11879686289) (lf 6862999539014284247086) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721043) (lf 1022431475763118118) (lf 52232775721043) (lf 52232775721043)) (node (lf 2056379) (lf 828752495550857252) (lf 2056379) (lf 2056379))) (node (node (lf 83417800140907063963435012) (lf 94565516541980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416639157) (lf 1144014369366868022) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 675616914080448524) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 8560289163674697580624) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455658008) (lf 126451354222620) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1630279) (lf 9298194960918998990938) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 6051207677487115059220) (lf 66528037642343) (lf 66528037642343)) (lf 3244369))) (node (node (node (lf 565253) (lf 12483338298) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 14630715482) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297806) (lf 1022408384944848918) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056439) (lf 6493974574551758274586) (lf 2056439) (lf 2056439))) (node (node (lf 9961593089371192508422) (lf 123154362826848) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 1008901981559586862) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 1022424879901212728) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523849841) (lf 846767993571999782) (lf 8523849841) (lf 8523849841))) (node (node (lf 963853893275631750) (lf 1144013269854748700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 1135009369001230394) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 720652910354235404) (lf 1843297) (lf 1843297)) (lf 3522863)) (node (node (lf 88255274414891845003001860) (lf 11543642156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 126451891093604) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 8559982885914686996500) (lf 909355) (lf 909355)) (lf 3473755))) (node (node (node (lf 598033) (lf 17046757502) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 139653412798566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901350691461298454544) (lf 1022431474957811738) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852564533) (lf 828746997992718362) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214731789) (lf 138547391594608) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 927840487338524724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987383320) (lf 1022435875822960708) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 7969876242132420296752) (lf 3178761) (lf 3178761))) (node (node (lf 10805780631) (lf 927853678659469340) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021037) (lf 1135019264605880396) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 828739301411323916) (lf 123710025113761) (lf 123710025113761)) (lf 3309881)) (node (node (lf 127005875314855) (lf 117659824472116) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 1022395190134030348) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7674638249566820237332) (lf 1663147) (lf 1663147)) (lf 3309929))) (node (node (node (lf 1384601) (lf 837768495663366196) (lf 1384601) (lf 1384601)) (node (lf 792729753094504590) (lf 837764096207568940) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 7231916398394055458848) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252850316) (lf 14630469660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 9297996782744185028662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843419) (lf 639588117061419020) (lf 1843419) (lf 1843419)) (node (lf 3195157) (lf 936852081955291196) (lf 3195157) (lf 3195157))) (node (node (lf 981886983751221386) (lf 117655797940252) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12617908384) (lf 1035941171509903438) (lf 12617908384) (lf 12617908384)) (node (lf 57731273252903) (lf 675618013592076302) (lf 57731273252903) (lf 57731273252903)) (lf 3342661)) (node (node (lf 7046832169) (lf 123157785346106) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 1022439170599796748) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 8191291198819703324692) (lf 7584211047) (lf 7584211047)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 138550948364346) (lf 15637749927) (lf 15637749927)) (node (lf 14027432133) (lf 1022407284896333838) (lf 14027432133) (lf 14027432133)) (node (lf 7449927759) (lf 6789095455934860443670) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812045835) (lf 1035926879268028468) (lf 1812045835) (lf 1812045835)) (node (lf 1071952929991475342) (lf 981879284820557868) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777861) (lf 1022424878559035428) (lf 1777861) (lf 1777861)) (node (lf 8121032761) (lf 8560136014899087638560) (lf 8121032761) (lf 8121032761))) (node (node (lf 10134659219) (lf 983068) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 963870383869182006) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1843405) (lf 6493920523659648335884) (lf 1843405) (lf 1843405)) (node (lf 3162391) (lf 8560262131081817030716) (lf 3162391) (lf 3162391))) (node (node (lf 33537051025429) (lf 1144034160575987740) (lf 33537051025429) (lf 33537051025429)) (node (lf 97322144410151951708749891) (lf 9298140915524447191126) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 135805324288167) (lf 8559982882616152113166) (lf 135805324288167) (lf 135805324288167)) (lf 3293511))) (node (node (node (lf 1597575) (lf 9060515868) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 138552290541646) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 1022420479438716948) (lf 122609573945543) (lf 122609573945543)) (node (lf 111225344864161882050265136) (lf 7674674279463350894614) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 81000833945388945089052676) (lf 112159112495180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 8264961095818015064110) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1022420481317765168) (lf 52232641372183) (lf 52232641372183)) (node (lf 1139548161054703804) (lf 7969840206738331500580) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 810731505810817156) (lf 95665028186140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 6493947545257412608012) (lf 140202833862875) (lf 140202833862875)) (lf 3260709)) (node (node (lf 123156108083344) (lf 138546787581980) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768226848774) (lf 1035951066443448416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642313) (lf 675621312126959636) (lf 66528037642313) (lf 66528037642313)) (lf 3473751))) (node (node (node (lf 122887) (lf 15033491552) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 15033368672) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 1022425977131155478) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 7969714100451206758426) (lf 2056403) (lf 2056403))) (node (node (lf 113811198697611) (lf 126452763508836) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025196665124454420) (lf 1144009971320356910) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 124807186726972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599345) (lf 6936804530807277813808) (lf 8389599345) (lf 8389599345))) (node (node (lf 1677910037) (lf 1008906378532012060) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860077) (lf 981896877006602316) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332689952801) (lf 6936714439023520940044) (lf 53332689952801) (lf 53332689952801)) (lf 3375413)) (node (node (lf 810740302977712260) (lf 102266258800686) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436416069) (lf 139646433427556) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 720657308400746516) (lf 1941731) (lf 1941731)) (lf 3391845))) (node (node (node (lf 1187975) (lf 981879285692973100) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 17046683768) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229322191048) (lf 1022408385615937568) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 8560136011600552755226) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 138546787581959) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 9298167918430513791028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272265) (lf 1022439174492110918) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 846777889176649784) (lf 3326217) (lf 3326217))) (node (node (lf 14563877013) (lf 981897974504865820) (lf 14563877013) (lf 14563877013)) (node (lf 1135011022429913260) (lf 963883577471844430) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1013431976446263456) (lf 8560136003903971360780) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473723)) (node (node (lf 8486322024707362447494) (lf 138550545711156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8560262142083443769540) (lf 1022405085738827788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194637) (lf 7969822183543728963604) (lf 7584194637) (lf 7584194637)) (lf 3539307)))) (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 123158993305676) (lf 12416589993) (lf 12416589993)) (node (lf 13758931085) (lf 1022424877082640398) (lf 13758931085) (lf 13758931085)) (node (lf 17114718439) (lf 8560009908611962896406) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476770955) (lf 1035927978779656246) (lf 11476770955) (lf 11476770955)) (node (lf 91882494582086001678942224) (lf 1035922479812231212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564237461) (lf 1022439172210409508) (lf 14564237461) (lf 14564237461)) (node (lf 1024123) (lf 8560226086891635212320) (lf 1024123) (lf 1024123))) (node (node (lf 10403111059) (lf 810742494416699420) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 9371954895824997842998) (lf 1515577) (lf 1515577)) (node (lf 138553499271372) (lf 7674512144379207122956) (lf 138553499271372) (lf 138553499271372)) (node (lf 3293463) (lf 8560181070686570725444) (lf 3293463) (lf 3293463))) (node (node (lf 33537319477261) (lf 123153356161052) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 1144031961552912470) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7305658328797149446158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457357))) (node (node (node (lf 1335443) (lf 9060614172) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 14362116182) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1022431474555158548) (lf 131405666967695) (lf 131405666967695)) (node (lf 811059) (lf 972859988790198294) (lf 811059) (lf 811059))) (node (node (lf 918813498284261508) (lf 1035945571099918422) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 837765195719196718) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1022425978875985968) (lf 122610110881991) (lf 122610110881991)) (node (lf 115457101795695841518534718) (lf 6789194543922755797030) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 84023517546404981246148614) (lf 927840484519739420) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 927843785336537146) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612375) (lf 7674539165976971395084) (lf 140202699612375) (lf 140202699612375)) (lf 3309863)) (node (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 1035951067114553440) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638249672) (lf 6125012668180596998164) (lf 15638249672) (lf 15638249672)) (lf 3227993))) (node (node (node (lf 1171591) (lf 983045) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 917604) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 1044959918186889238) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224480056518695862450) (lf 747682204699901978) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 927837190414786694) (lf 8053882885) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103915996995733) (lf 6863008549512073887796) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 1022439173821022268) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7231970450385677025328) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 1144014369366392860) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810909) (lf 1035940071327170636) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288929) (lf 6789194529629104635916) (lf 6510288929) (lf 6510288929)) (lf 3424567)) (node (node (lf 30239724216359) (lf 11677925422) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094345) (lf 1144040757645934694) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 6936714443421567451156) (lf 1958115) (lf 1958115)) (lf 3539301))) (node (node (node (lf 1187973) (lf 1135001672419213319) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 6862999537914772619308) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229322158224) (lf 124805307678752) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 8191291202118238208026) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 139647037456504) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1135006070466281524) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844703002698) (lf 1044959922079203408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 936849882932035640) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 113257214492700) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 8265123242996786741326) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859779) (lf 7674737324360576057356) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 3288670247) (lf 12214632502) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 7674692292762348781588) (lf 7315693613) (lf 7315693613)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 1105948) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 138552156323916) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 1022439170734014478) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718383) (lf 6936723451720333836310) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624270987) (lf 918836587491065914) (lf 13624270987) (lf 13624270987)) (node (lf 11879702697) (lf 1135001672419835948) (lf 11879702697) (lf 11879702697)) (node (lf 2007189) (lf 124805710331942) (lf 2007189) (lf 2007189)) (node (lf 2072827) (lf 7674638258362913259556) (lf 2072827) (lf 2072827))) (node (node (lf 14161240211) (lf 927836086473162780) (lf 14161240211) (lf 14161240211)) (node (lf 94300641405253634983526424) (lf 1035927977907241014) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701915) (lf 6493929530858903093260) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 8560226107782356140102) (lf 3375389) (lf 3375389))) (node (node (lf 53328528777233) (lf 7517011996) (lf 53328528777233) (lf 53328528777233)) (node (lf 11953940559313576148996) (lf 9371954915616207143002) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243941) (lf 8560226076996030562318) (lf 62129454243941) (lf 62129454243941)) (lf 3440975))) (node (node (node (lf 106501) (lf 139647037456412) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 139652339056726) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125297862) (lf 1022401787874983958) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056437) (lf 8560226081394077073430) (lf 2056437) (lf 2056437))) (node (node (lf 1171471) (lf 119855693725786) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 927837188266770478) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1044959919931719728) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204511707358) (lf 828753595062485030) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 118207768879251) (lf 98963563118620) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126003273486385306) (lf 9371954898024021098554) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1008928926708973774) (lf 6493974566855176880140) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3457325)) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 1135030259722092640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 693635710636474388) (lf 128108541313192) (lf 128108541313192)) (lf 3359067))) (node (node (node (lf 139271) (lf 16912523388) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 15435956326) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553310987325458780586000) (lf 124804905025562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 7674638252865355120666) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214731791) (lf 126451891093509) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 837768494254080052) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691900407449987498008) (lf 127558583386174) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3514795) (lf 8191201142220318539824) (lf 3514795) (lf 3514795))) (node (node (lf 5972959257) (lf 102262634922012) (lf 5972959257) (lf 5972959257)) (node (lf 12685107373) (lf 1035940072535146572) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 8191147079233580695564) (lf 15101321377) (lf 15101321377)) (lf 3211577)) (node (node (lf 88859811084653856798556166) (lf 102266661453876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 139646433427568) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 747678906165018644) (lf 1859787) (lf 1859787)) (lf 3506535))) (node (node (node (lf 1253521) (lf 95666438078510) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 7527091331768779194412) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 1022435873407041568) (lf 1761491) (lf 1761491)) (node (lf 17114783975) (lf 6494001599448057430048) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 13690830876) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 9372080995515052818484) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 5903597691702104670220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 8191291218610912624696) (lf 3260687) (lf 3260687))) (node (node (lf 119857170497674) (lf 981902372551442460) (lf 119857170497674) (lf 119857170497674)) (node (lf 12416589985) (lf 1008919572940324942) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 5903624714399380570126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205)) (node (node (lf 3825541157) (lf 138550679928886) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 1022425976460066828) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 972858889278570516) (lf 16980484269) (lf 16980484269)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 113258757996572) (lf 1204357) (lf 1204357)) (node (lf 3959775243) (lf 123159127523406) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465414) (lf 1022407285298987028) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584161873) (lf 7674638250666331865110) (lf 7584161873) (lf 7584161873))) (node (node (lf 24740957921293) (lf 102263507845178) (lf 24740957921293) (lf 24740957921293)) (node (lf 797232803100295312) (lf 810743597954924590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232775721031) (lf 1022435873809694758) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 7674674287159932289060) (lf 2072701) (lf 2072701))) (node (node (lf 10182728842672787832836) (lf 94566053412892) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639145) (lf 1135007169977974838) (lf 12416639145) (lf 12416639145)) (node (lf 52232909938767) (lf 8559964867118130970636) (lf 52232909938767) (lf 52232909938767)) (lf 3244321)) (node (node (lf 1297089471455625232) (lf 126451891093532) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687948871) (lf 1144034160576168026) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 6124994653782087483412) (lf 62129454243913) (lf 62129454243913)) (lf 3260753))) (node (node (node (lf 1155205) (lf 12483354682) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 138553095848026) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125265038) (lf 1022413882503069718) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023651) (lf 6789122479731647971354) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723237347941498886) (lf 1035951068658057312) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286613) (lf 9371954891426951331886) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 1022425979412856888) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523849825) (lf 936839987327385638) (lf 8523849825) (lf 8523849825))) (node (node (lf 7896026202252887867526) (lf 837769590141796380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504365) (lf 1144016568390189114) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018385) (lf 7674566187574735667212) (lf 53332690018385) (lf 53332690018385)) (lf 3211569)) (node (node (lf 88255274414894044227608580) (lf 11543707692) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 1144040757645852772) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 6125039689778361270292) (lf 811051) (lf 811051)) (lf 3490139))) (node (node (node (lf 335897) (lf 783720902088310828) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 983152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461164236816) (lf 1022435873004388378) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2072821) (lf 846761396502233114) (lf 2072821) (lf 2072821))) (node (node (lf 3288473613) (lf 138547525812336) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 9298086853637220974644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 1022439174357893188) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 8560172052492199690288) (lf 3211529) (lf 3211529))) (node (node (lf 12416393367) (lf 1008918473160097820) (lf 12416393367) (lf 12416393367)) (node (lf 12685058221) (lf 1144026463994839116) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 7674674273965792755724) (lf 15101272273) (lf 15101272273)) (lf 3326265)) (node (node (lf 127005875364007) (lf 119858847760436) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012101) (lf 1022398488668962828) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 8560081965106489327636) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359083))) (node (node (node (lf 1646745) (lf 918833288956182580) (lf 1646745) (lf 1646745)) (node (lf 1071953480082866342) (lf 9297996777246626889772) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14430134419) (lf 1022413883442593828) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 7305703374689027883040) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 15033171996) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 9371783759039157452854) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101288653) (lf 7674485122781442850828) (lf 15101288653) (lf 15101288653)) (node (lf 3227925) (lf 999902477678002236) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 1144031961552699420) (lf 18143888236565) (lf 18143888236565)) (node (lf 12349472928) (lf 1144027563506401358) (lf 12349472928) (lf 12349472928)) (node (lf 108203214782563847118798918) (lf 8191029986742780477454) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162439)) (node (node (lf 7046897705) (lf 12483067962) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531386436) (lf 1044959917515800588) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523751535) (lf 8560226080294565445652) (lf 8523751535) (lf 8523751535)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 11879653541) (lf 139650460008506) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 1022408384407977998) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 693636810148102166) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812062219) (lf 98964972896308) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 1008900882047959084) (lf 1450033) (lf 1450033)) (node (lf 2007257) (lf 1022425978070679588) (lf 2007257) (lf 2007257)) (node (lf 8120901689) (lf 8560172043696106668064) (lf 8120901689) (lf 8120901689))) (node (node (lf 10403094675) (lf 16912449564) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 9371927874227233570870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2072801) (lf 6789068428839538032652) (lf 2072801) (lf 2072801)) (node (lf 3211543) (lf 8560289152679581302844) (lf 3211543) (lf 3211543))) (node (node (lf 33537051025421) (lf 123152013983772) (lf 33537051025421) (lf 33537051025421)) (node (lf 13356277955) (lf 9371954913417183887446) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 6493974567954688507918) (lf 128108608413863) (lf 128108608413863)) (lf 3342663))) (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 139651802185806) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 124804502372372) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 8560117995003019984918) (lf 958563) (lf 958563))) (node (node (lf 81000834017446539126980612) (lf 963883579015348302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 819750797746552878) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 846773495223779376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 8191201135623248773156) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 1135002771930857500) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 918836586081779770) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025162959) (lf 6789095450437302304780) (lf 123710025162959) (lf 123710025162959)) (lf 3309861)) (node (node (lf 2617548835) (lf 139646433427484) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 123152819322976) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751456828358694338600) (lf 7969669061156398088212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 138553498501216) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434569) (lf 1022431474689376278) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 8191075029336124031002) (lf 1859795) (lf 1859795))) (node (node (lf 783705509597364358) (lf 126452897726564) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101716973740197) (lf 1135002771931463726) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1022424880169648188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599329) (lf 8191183127821809025072) (lf 8389599329) (lf 8389599329))) (node (node (lf 2214797335) (lf 1035927976698888220) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860061) (lf 9298140910026889052236) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510338081) (lf 8191093036038052151308) (lf 6510338081) (lf 6510338081)) (lf 3424565)) (node (node (lf 810742502000967812) (lf 112161863598126) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973286981) (lf 1144052852273938532) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 7674566191972782178324) (lf 2056429) (lf 2056429)) (lf 3424613))) (node (node (node (lf 1253511) (lf 94566926286892) (lf 1253511) (lf 1253511)) (node (lf 25841409253391) (lf 139654889193596) (lf 25841409253391) (lf 25841409253391)) (node (lf 8265082710607389065360) (lf 1022413883174158368) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 1044919782925123610) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 138547525812344) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9371954894725486215220) (lf 1499191) (lf 1499191)) (node (lf 15101272217) (lf 1044959921408114758) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 7674692312553558081592) (lf 3195149) (lf 3195149))) (node (node (lf 12416458905) (lf 1008919572671741980) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148527) (lf 963883578008715342) (lf 34638576148527) (lf 34638576148527)) (node (lf 827491) (lf 1044912086343729164) (lf 827491) (lf 827491)) (lf 3506491)) (node (node (lf 8486322024707295297670) (lf 139650057355316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 1022407284762116108) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 8191183112428646236180) (lf 7584194605) (lf 7584194605)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 1105925) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 13691027532) (lf 15637815465) (lf 15637815465)) (node (lf 15906480269) (lf 1022425976594284558) (lf 15906480269) (lf 15906480269)) (node (lf 16040911055) (lf 6789140491931134230550) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 1035927978913873974) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 9371981911925203976236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16443449493) (lf 1044959919126413348) (lf 16443449493) (lf 16443449493)) (node (lf 1040507) (lf 6936723459416915230756) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 819749693805658140) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 1035927976699265078) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 7969660049559096819724) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 8560226106682844512324) (lf 3326231) (lf 3326231))) (node (node (lf 33537050976269) (lf 1135030259721961500) (lf 33537050976269) (lf 33537050976269)) (node (lf 55530505183301) (lf 1135024762164019286) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076843046387410583718) (lf 6936768483318561112078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490125))) (node (node (node (lf 1597587) (lf 8926461980) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 14362214486) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 1022435872601735188) (lf 122609439694991) (lf 122609439694991)) (node (lf 679987) (lf 1044917583901868054) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 117656804786262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856883) (lf 837765196256067630) (lf 12550856883) (lf 12550856883)) (node (lf 135804653084887) (lf 1022431476434206768) (lf 135804653084887) (lf 135804653084887)) (node (lf 1148555360443678942) (lf 6936768496512700645414) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10256777044238889312262) (lf 1008905279020367900) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916399648923) (lf 9298086856935755857978) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202699612367) (lf 7969687071156861091852) (lf 140202699612367) (lf 140202699612367)) (lf 3326247)) (node (node (lf 12013854883) (lf 100067101294636) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 9298194964217533874272) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638249640) (lf 6493947549655459119124) (lf 15638249640) (lf 15638249640)) (lf 3277145))) (node (node (node (lf 1237127) (lf 1089656) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 983140) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 1022405086678351898) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 8560036932408750424090) (lf 2007157) (lf 2007157))) (node (node (lf 927837190347636870) (lf 8926462052) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916265447589) (lf 9371765743541136310324) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 1044959920737026108) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 7305757426680649449520) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 963872580610506780) (lf 3825410069) (lf 3825410069)) (node (lf 68723570745373) (lf 112157703045196) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510223393) (lf 6936768482219049484300) (lf 6510223393) (lf 6510223393)) (lf 3473719)) (node (node (lf 56628003282983) (lf 138550143057966) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159881) (lf 1135033558257041510) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 738671706910261268) (lf 2056431) (lf 2056431)) (lf 3408231))) (node (node (node (lf 1253509) (lf 810743599364210734) (lf 1253509) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 810742498443296812) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1008921229187940496) (lf 1022424878290599968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 8560226083593100328986) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1144052852743716988) (lf 10805715085) (lf 10805715085)) (node (lf 31339772698647) (lf 1144013269855240244) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002650) (lf 1022439175700070488) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 972878680487870520) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 113257751363612) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685090993) (lf 981897975981359182) (lf 12685090993) (lf 12685090993)) (node (lf 1859747) (lf 8191291194421656813580) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 3825541159) (lf 126456051843126) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 1022420478901846028) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 7969840197942238478356) (lf 8389501005) (lf 8389501005)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 98964972404764) (lf 548899) (lf 548899)) (node (lf 3154485291) (lf 139651667968076) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 1044959917650018318) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040714415) (lf 747680005676646422) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 981886982274367546) (lf 11476885643) (lf 11476885643)) (node (lf 11879702673) (lf 1144008871808794668) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070428668052) (lf 1022424878693253158) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2089211) (lf 8191147092427720228900) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 963864884028997660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 9371981917422762115126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690001999) (lf 6789077436038792790028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 8191327255104513048646) (lf 3522845) (lf 3522845))) (node (node (lf 1297054836503805968) (lf 8053882908) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 11953940561512800755716) (lf 119854821310554) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 8191327224318187470862) (lf 66527500755045) (lf 66527500755045)) (lf 3457359))) (node (node (node (lf 172037) (lf 11678048302) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 123159932829786) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 1022405086409916438) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007267) (lf 8560262110191096102934) (lf 2007267) (lf 2007267))) (node (node (lf 43433863553039) (lf 119855693824090) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824083) (lf 981880383795314734) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1022420481854636088) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148555360443678942) (lf 7674674288259443916838) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 118209782145171) (lf 98964099989532) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224218816401005428890) (lf 1135009369001164858) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621479638) (lf 6789122472035066576908) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3440943)) (node (node (lf 88253503491431971867082756) (lf 11543543852) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 1144037459111051360) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638003880) (lf 7674539170375017906196) (lf 15638003880) (lf 15638003880)) (lf 3391835))) (node (node (node (lf 204817) (lf 16912539772) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 15436021862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553901283135817486237712) (lf 1022424877887946778) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 8560081968405024210970) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 126451891093511) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 9297996781644673400884) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 1022425980218163268) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3547567) (lf 8560136023695180660784) (lf 3547567) (lf 3547567))) (node (node (lf 5973155865) (lf 1135009369000722460) (lf 5973155865) (lf 5973155865)) (node (lf 16980091067) (lf 1135019264605814860) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179345) (lf 8560081960708442816524) (lf 123710025179345) (lf 123710025179345)) (lf 3227961)) (node (node (lf 88859811120682653817520134) (lf 112162266251316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638012103) (lf 1144052852273938544) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 6789194534027151147028) (lf 1859755) (lf 1859755)) (lf 3539303))) (node (node (node (lf 1384593) (lf 1144009971924451374) (lf 1384593) (lf 1384593)) (node (lf 96218744414351) (lf 9371765739143089799212) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 1022439171941974048) (lf 1728707) (lf 1728707)) (node (lf 17114783959) (lf 6789194540624220913696) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027071633) (lf 13825064988) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 7896044233139708969014) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070875) (lf 6124958620587021942796) (lf 14967070875) (lf 14967070875)) (node (lf 3326223) (lf 8560226100085774745656) (lf 3326223) (lf 3326223))) (node (node (lf 119859250946194) (lf 1008923970718318620) (lf 119859250946194) (lf 119859250946194)) (node (lf 12617973936) (lf 9298167932724164952142) (lf 12617973936) (lf 12617973936)) (node (lf 107598678076773038304280612) (lf 6124985643284297842702) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 7046766629) (lf 139650191573046) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 999880487445446676) (lf 15906480301) (lf 15906480301)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 117656804573212) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 126457662455886) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644899552838074382) (lf 1022408384810631188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161841) (lf 8560081966206000955414) (lf 7584161841) (lf 7584161841))) (node (node (lf 42333143965709) (lf 981896877879017548) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 9297969756748374245422) (lf 1466419) (lf 1466419)) (node (lf 65427317923927) (lf 1044959919260631078) (lf 65427317923927) (lf 65427317923927)) (node (lf 14020088513050675347516) (lf 8560118002699601379364) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10182836929063844724740) (lf 1135001672419213340) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 1144014369366933558) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451415) (lf 5903651734897633214476) (lf 69825364451415) (lf 69825364451415)) (lf 3277089)) (node (node (lf 10625756950164750401552) (lf 8053981212) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98530627489893313900199942) (lf 1135026961187274842) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243881) (lf 6493929535256949604372) (lf 62129454243881) (lf 62129454243881)) (lf 3293521))) (node (node (node (lf 1220741) (lf 13825531982) (lf 1220741) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 139652607492186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092016033906830) (lf 1022418280549646358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023635) (lf 6936696432321592819738) (lf 2023635) (lf 2023635))) (node (node (lf 9961593105863934074886) (lf 123154228707424) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 31339638464533) (lf 95665028628526) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 1022431476971077688) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817073) (lf 972868784883220518) (lf 8523817073) (lf 8523817073))) (node (node (lf 963870386017198214) (lf 918834384642424860) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 33539064504349) (lf 9372080998813587701818) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338137) (lf 7969714092754625363980) (lf 6510338137) (lf 6510338137)) (lf 3244337)) (node (node (lf 99517413531813) (lf 138550008840236) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 138546787516516) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 6493974571253223391252) (lf 614443) (lf 614443)) (lf 3539291))) (node (node (node (lf 598041) (lf 810742499852582956) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 16912449648) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 1022439171539320858) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980549813) (lf 7674692296060883664922) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957261) (lf 139646903238768) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 963869284357554228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 1044959921273897028) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 8191291214212866113584) (lf 3227913) (lf 3227913))) (node (node (lf 14563877015) (lf 112157702848540) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 8265105228598277226574) (lf 16980091061) (lf 16980091061)) (node (lf 15101272225) (lf 846753699920838668) (lf 15101272225) (lf 15101272225)) (lf 3359035)) (node (node (lf 6715398561535624495238) (lf 123157382692916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564335817) (lf 1022399588180606988) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 6936804515414115024916) (lf 1941613) (lf 1941613)) (lf 3391851))) (node (node (node (lf 1646761) (lf 981883683739484212) (lf 1646761) (lf 1646761)) (node (lf 8781442908838841073806) (lf 9371783753541599313964) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352197) (lf 1022418281489170468) (lf 14564352197) (lf 14564352197)) (node (lf 16577650871) (lf 7674638256163890004000) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 819228) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8486421108292781178934) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386011) (lf 5682263784414951669772) (lf 16980386011) (lf 16980386011)) (node (lf 3277077) (lf 1044938474622795836) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 1008926169741606940) (lf 18143888236557) (lf 18143888236557)) (node (lf 103366442483872) (lf 1144027563506466894) (lf 103366442483872) (lf 103366442483872)) (node (lf 108203214782563847118798886) (lf 5903651735997144842254) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591)) (node (node (lf 11342766245) (lf 126456320278586) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 1022398488803180558) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211023) (lf 8560262109091584475156) (lf 7584211023) (lf 7584211023)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 12416524453) (lf 113263388508236) (lf 12416524453) (lf 12416524453)) (node (lf 14027432077) (lf 1022413881966198798) (lf 14027432077) (lf 14027432077)) (node (lf 8523735087) (lf 8559982887014198624278) (lf 8523735087) (lf 8523735087))) (node (node (lf 9597722763) (lf 98964972961844) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 9371954890327439704108) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777813) (lf 1022431475628900388) (lf 1777813) (lf 1777813)) (node (lf 66527500640313) (lf 7674737335355692335136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 17046683676) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685179542) (lf 1008906378800791606) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16980385997) (lf 6936642381429482881036) (lf 16980385997) (lf 16980385997)) (node (lf 3227927) (lf 1044949469739221054) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 1035951066443415580) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 117655798054998) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 7674566188674247294990) (lf 135805189808295) (lf 135805189808295)) (lf 3375437))) (node (node (node (lf 1335435) (lf 8926396444) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 119861129461846) (lf 11745452171) (lf 11745452171)) (node (lf 131406606508239) (lf 1022424877485293588) (lf 131406606508239) (lf 131406606508239)) (node (lf 974947) (lf 846759197478977558) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1008923973335646294) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 9297978763947629002798) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1130506872374657072) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523735135) (lf 8191291207615796346916) (lf 8523735135) (lf 8523735135))) (node (node (lf 10256632912558071889926) (lf 819754091852234780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665770) (lf 7896134307331279798330) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862871) (lf 6936669403027247153164) (lf 140202833862871) (lf 140202833862871)) (lf 3162407)) (node (node (lf 11208532131) (lf 1144052852273938460) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 123153356193888) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487591464) (lf 8559964871516177481748) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178841))) (node (node (node (lf 319495) (lf 1089648) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 139653010145376) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1022435872735952918) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 8560009910810986151962) (lf 1859763) (lf 1859763))) (node (node (lf 927820697673220230) (lf 8926396516) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716973740181) (lf 1144009971320422446) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076770979996205891734) (lf 1022431477239513148) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389533793) (lf 8560118009296671146032) (lf 8389533793) (lf 8389533793))) (node (node (lf 3825410071) (lf 100063074762780) (lf 3825410071) (lf 3825410071)) (node (lf 33538661785629) (lf 1008918474234003532) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288977) (lf 6936723446222775697420) (lf 6510288977) (lf 6510288977)) (lf 3473717)) (node (node (lf 810742502202318980) (lf 123156980039726) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 7047028805) (lf 126451891175526) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 7969714097152671875092) (lf 1941707) (lf 1941707)) (lf 3457381))) (node (node (node (lf 1384583) (lf 94566926385196) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 7527055302971760164908) (lf 34637770711055) (lf 34637770711055)) (node (lf 941365585509941392) (lf 1022418281220735008) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 8560172040397571784730) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715087) (lf 139646903238776) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796967) (lf 98964100382772) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008925627905540248) (lf 1022435876628267088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 7969840217733447778360) (lf 3244301) (lf 3244301))) (node (node (lf 14563942553) (lf 113256409186332) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 9298122896727891165262) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 7674728317161321299980) (lf 843875) (lf 843875)) (lf 3522875)) (node (node (lf 1384489) (lf 102266795671606) (lf 1384489) (lf 1384489)) (node (lf 5167996995) (lf 1022408384273760268) (lf 5167996995) (lf 5167996995)) (node (lf 8389501029) (lf 8560117993903508357140) (lf 8389501029) (lf 8389501029)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 1089564) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 13691125836) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 1022431474152505358) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 6936714444521079078934) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403045515) (lf 100064484589622) (lf 10403045515) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 1135001672419770412) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2007237) (lf 1022413883576811558) (lf 2007237) (lf 2007237)) (node (lf 1007707) (lf 6789194542823244169252) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 837764092583575580) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 100063612010550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 8559955859918876213260) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7969930297422576746566) (lf 3162395) (lf 3162395))) (node (node (lf 10478020867438799962124) (lf 1144037459110920220) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953832472922519257092) (lf 1144031961552978006) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 7674638246268285353998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539277))) (node (node (node (lf 1597603) (lf 9060679708) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 14362280022) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609439662223) (lf 1022439171136667668) (lf 122609439662223) (lf 122609439662223)) (node (lf 111830139851395718072385586) (lf 8191246163922941165590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918828891447050372) (lf 117656804851798) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282388643) (lf 9297996778346138517550) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1022435874480783408) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204511772910) (lf 8560081975002093977638) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10256777044238822162438) (lf 98962757812252) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1126003273486450858) (lf 1008908578629353530) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202699579599) (lf 8559982881516640485388) (lf 140202699579599) (lf 140202699579599)) (lf 3375405)) (node (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9371981940512506298464) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541313192) (lf 6789095454835348815892) (lf 128108541313192) (lf 128108541313192)) (lf 3293529))) (node (node (node (lf 1368199) (lf 1106040) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 16912449636) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1022418280818081818) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389599349) (lf 6789194537325686030362) (lf 8389599349) (lf 8389599349))) (node (node (lf 1187857) (lf 8053882887) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 7600896326860307644468) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900407449987498056) (lf 124807723647038) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 7674692308155511570480) (lf 3260675) (lf 3260675))) (node (node (lf 5972893717) (lf 1008908577555300380) (lf 5972893717) (lf 5972893717)) (node (lf 11658900734477227950124) (lf 112158239916108) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15101321433) (lf 7231916387398939181068) (lf 15101321433) (lf 15101321433)) (lf 3522871)) (node (node (lf 56628540203047) (lf 139649654702126) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512069) (lf 1144040757646000230) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 7674584206371291693076) (lf 1958091) (lf 1958091)) (lf 3424615))) (node (node (node (lf 1384581) (lf 981880385204600878) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 9297969755648862617644) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 8560262112390119358490) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1144052852877934716) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1135006070466347060) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 1044959922616074328) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 1044936275599540280) (lf 3211535) (lf 3211535))) (node (node (lf 10404368996933625331722) (lf 1135020364117164060) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685090977) (lf 981897976518230094) (lf 12685090977) (lf 12685090977)) (node (lf 57731139018789) (lf 8560226075896518934540) (lf 57731139018789) (lf 57731139018789)) (lf 3424579)) (node (node (lf 7046766631) (lf 12214730806) (lf 7046766631) (lf 7046766631)) (node (lf 14698520779) (lf 124803965501452) (lf 14698520779) (lf 14698520779)) (node (lf 7315497005) (lf 8191201126827155750932) (lf 7315497005) (lf 7315497005)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98959536390151) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 117661569302606) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 1022401787740766228) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210993) (lf 7674593214670058078230) (lf 7584210993) (lf 7584210993))) (node (node (lf 7453250302387237781643) (lf 102263507681338) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 1022425978204897318) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 8560081973902582349860) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 1008900880973791260) (lf 1220629) (lf 1220629)) (node (lf 11511308765289616048152) (lf 100063612108854) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 6936651388628737638412) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 8191327260602071187536) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164750401552) (lf 139646433263644) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 918844288368394372) (lf 1144034160576069722) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498697) (lf 5903633724897170210836) (lf 57731273498697) (lf 57731273498697)) (lf 3178833))) (node (node (node (lf 303109) (lf 12214919222) (lf 303109) (lf 303109)) (node (lf 59926403915789) (lf 14630649946) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781587041621250719886) (lf 1022407285433204758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 6125039693076896153626) (lf 2007219) (lf 2007219))) (node (node (lf 9961448974183116652550) (lf 119855693889626) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 9371927869829187059758) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 124806918291512) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523849849) (lf 8560118003799113007142) (lf 8523849849) (lf 8523849849))) (node (node (lf 819738705199775878) (lf 1135006070465789980) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1126002723126591642) (lf 1144016568390123578) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621479630) (lf 6936696424625011425292) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9372081019704308629600) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 7969687075554907602964) (lf 892971) (lf 892971)) (lf 3440987))) (node (node (node (lf 335889) (lf 17046741118) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 138553901154406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553901350691461298487312) (lf 1022425977399590938) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8389566517) (lf 6936804518712649908250) (lf 8389566517) (lf 8389566517))) (node (node (lf 5435957263) (lf 1144040758250029158) (lf 5435957263) (lf 5435957263)) (node (lf 134702322458773) (lf 9371783757939645825076) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048137830297584074776) (lf 1022431477776384068) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3383707) (lf 7674728336952530599984) (lf 3383707) (lf 3383707))) (node (node (lf 10268893333) (lf 1144016568389681180) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 1144026463994773580) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 6936804511016068513804) (lf 123710025179297) (lf 123710025179297)) (lf 3277113)) (node (node (lf 88859811120685952419553286) (lf 113261777895476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399365) (lf 1144052852273938552) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 6936768486617095995412) (lf 2056395) (lf 2056395)) (lf 3260777))) (node (node (node (lf 1646737) (lf 819754097153851444) (lf 1646737) (lf 1646737)) (node (lf 131403384938639) (lf 7527109346167288709164) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728659) (lf 1044959918857977888) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 6936768493214165762080) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027202705) (lf 14362001436) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 837769594302578742) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 6493893502061884063756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 8560262128882793775160) (lf 3178773) (lf 3178773))) (node (node (lf 119859250946186) (lf 117655261069340) (lf 119859250946186) (lf 119859250946186)) (node (lf 12617973920) (lf 9371954909019137376334) (lf 12617973920) (lf 12617973920)) (node (lf 1892455) (lf 666610814337318926) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 3825606697) (lf 112162668904506) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 1022435872064864268) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1044916484390240276) (lf 1957999) (lf 1957999)) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 123151744991239) (lf 1204359) (lf 1204359)) (node (lf 11611234467) (lf 13825343566) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300615) (lf 1022413882368851988) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 6936804516513626652694) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 112159112331340) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 9371756733043346669614) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1022418282294476848) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980549821) (lf 846766894060372004) (lf 16980549821) (lf 16980549821))) (node (node (lf 10182836931263069331460) (lf 1144008871808172060) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416622761) (lf 9372080996614564446262) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451407) (lf 6051225687487578062860) (lf 69825364451407) (lf 69825364451407)) (lf 3178789)) (node (node (lf 15100813465) (lf 138546787516444) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 1144034160576233562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 6789077440436839301140) (lf 66528037642341) (lf 66528037642341)) (lf 3342673))) (node (node (node (lf 1351813) (lf 14362402902) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 15033204832) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 124804636590102) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 720660606935629850) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105863866925062) (lf 123154362925152) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 33538661720085) (lf 1035923579323858990) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1022435875017654328) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817057) (lf 1044926379994890278) (lf 8523817057) (lf 8523817057))) (node (node (lf 963870385950048390) (lf 927841584031383580) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860085) (lf 927853681478058060) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690018337) (lf 8560009903114404757516) (lf 53332690018337) (lf 53332690018337)) (lf 3260721)) (node (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 139646433362020) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133264657432618) (lf 6789122476433113088020) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163))) (node (node (node (lf 598057) (lf 837764097616855084) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 17046683760) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573321) (lf 1044959918455324698) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007221) (lf 7969840201240773361690) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 139647037456496) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 981883682867068980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1022431477910601798) (lf 14564384921) (lf 14564384921)) (node (lf 3260681) (lf 8560226095687728234544) (lf 3260681) (lf 3260681))) (node (node (lf 10805780629) (lf 112158239719452) (lf 10805780629) (lf 10805780629)) (node (lf 16980091053) (lf 963883576666538062) (lf 16980091053) (lf 16980091053)) (node (lf 15101206689) (lf 7969840193544191967244) (lf 15101206689) (lf 15101206689)) (lf 3391803)) (node (node (lf 8486285992611741450374) (lf 12080513076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 693631315072991244) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 828743699457835028) (lf 7584194661) (lf 7584194661)) (lf 3441003))) (node (node (node (lf 7379454317793767374980) (lf 1008905281503756340) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071953480082866318) (lf 8486421102795223040044) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14564352149) (lf 1022420480512458788) (lf 14564352149) (lf 14564352149)) (node (lf 8121131097) (lf 8560081971703559094304) (lf 8121131097) (lf 8121131097))) (node (node (lf 1812111379) (lf 15435874332) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 918834387058524214) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794253) (lf 5903624713299868942348) (lf 1794253) (lf 1794253)) (node (lf 3293461) (lf 8191237177614407335996) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477275) (lf 119854284357660) (lf 33537319477275) (lf 33537319477275)) (node (lf 4765294659) (lf 8265123247394833252438) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 6125012664882062114830) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227975)) (node (node (lf 11879653543) (lf 12483166266) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 5903651740395191353366) (lf 7584210991) (lf 7584210991)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p27019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13be34784ee89e71a3c27944eb8d1e13aa276c68f09d913c634784f08aeb15942ba4f71809a3dc27d1c04b1f451ab634a86ac9eb701347ad4f6b809e3daa054c0ef01513d9e0288f66827f013409f4f5d8d323d727a9c1fd1ea53d1601e8f44805f080c0174f47807a3d1a127c0f1049d077602781dc83bf013c0ef41e1809e07820f2c04f03c90ece02883b2876f01441db43b180a20ec21d7c051075d0ed602883b48d631a5435846af8d2a1aba35ac6950d69078e02781e2838300fc0e044f78d2e13da057c03b015d02ae01d80aa871315ac1c44123807a048a064c04b0191033602580cc8b1f15a42c74139809a04e209dc04d027504f6026813c8197012c06540c580960312063c04b018d02b601d80ac816300ec0584137809a04da2c6c5690b19162e2b4858a8b1315a42c441bf807e06fa0e3c03f038d070e01f81c2838b00fc0e2439780820e5a197c699065d0cc634c8330866b1a6419a46a38d261a8a010c03f00413e260278f889e9b01047a646cb8d96005a22cc0e3077a11627f6c0c5012237fe04985da9b2f13d40ba4387876615ac1c3864a9a2334446cb81811bfd3fae32581151fcd3fa623c847b00613f9e2ea85d3012e3dfa7f2cead1d860bb470c42398bd606cc11c4fe380a2130a7f0c47309293c7e6be802b0216077c184402180ce00840e14d7d809a013c1844d739afa33cc0c08d728ebb159c302866f039e15f236bc6d70eb938f639a826a8e671d1c3f487329c7306046264e379c7236f40c08d329b77086478f4d319c6e34c40c08dba8f2b1fa43ca4d379a4e34dc0c08e3c9a4f05ec0c38d269fbf30945f7818718d53f76348821906ca0c9a3e3c2c10f8e1fa43a34fdb84721cc63e287f90e613f6639b87629faf07a464e4f639ec601823e7c7cf0ff21e4a7dac7e90f8d02e602180b88dbb1fd436e806088b311647da80609fab1f143fc88029fa71e9c381c7fb0e053f463e887b88fdb20043f6862e914b105425088a49f9f065c7e1cfc30e0d3f363d486f98ffa1be27e5cfc5033929f6538833f14f93f261e284d89ec73efc36d4b858e3606725bbc0fd02512da65bb850f0a22144c5b44b779ec62ddc28d8b849ec7147428f8b5c96ff2dac2908b7e8dcb06547b186e48e971fe43a547ef8ff21fbc31747ab8fea1eaa7e3c7170ddb1fec3764fc58f563f0e3fa871a9f633f0c7d88b829f8714742908b709f831f443b147a38cda12943d1857a9f7f1ff43724fbd82ce03cc03f4fbb81ea01fa7dcc4d90dbf018436f87ac9f6b3ed436e4fb78f563ed63fa87989f6703ac03f417782d201fa0bac177004a05d27d8c51f16cd3ebe18483010216056c09c4f338d2a3cca3b3c7670eda1ef27d6c6950ce6182c3574f939f261aba3d0c7f90f411f762fe84430b7e1f7420d4f318d2205b47984fab8eda1d9a7d4c3df0b691d363a687d18fd21f427d3c36306f13e96237850f09d515fe2b3857e9f4703a40634fa1873615ea796c5ef013e3cb27c0c6991f013e7e15685cc9f3b0f6c03f470f8ff61c3a7cdc71d1f331b7c03047558fea1d523eec7dd10021e427cbc7af0eb31efc3ac4f958b0a16c236bc6d70e5d3e4e31f832e8fc31f842df43338d3208941994f91844a176a3d9c8090f653e3e03b807b034504fe085813e9f1b1a64156832e89931a64156833088eb11d423b8030866f1a6419b44c3899218f42614f8b87ea0fc401846ad8cea1ab27c4c5690ada077a7c3c3fd1ede1e1c31487db8dae1f6c2df4f858d320cca3ddc6990d4618dc19746d38da61eea3dac8010f693e0e01681729f030ab419b4f7f8ad615b40184f7d900a1e2e3f4878a8e731a6432d83550d451b5636a87388e6b1cd47bdc7f90f9d3de610c826a9eef0854143826a9e373c6c2df457f873615fa3d1c7d10fd21e8a7bac5bf0f721fa43f045cd8ba217341974f7384320a8c1954f7182ba04da7b7c4eb07fa1ecc40487869dc3188430d8ee09edb1ecc40487fe8e6f1fa439b4f6b83ba183c0f04f69862a01843ab86df8fca1b7a7b3c38507610b8e01f81fd034e070a16cc2d90c6e0b8a054c03b049202a27b2c6f91ec71ff438c4f6181b206527afc109020e192a7aec2a7065d3d6e09b867d02713d6615283029eaf00f415282b102453a0625484ad0c9539d67408e7503f639fa740c1f703f23a027aac03d02c201fa017c58507aa00ba7a9c1a703813d4610485b09e9f197c16e421f809e087410f81de9e9b15ac1cb4f4b83fe07f4129424f8076093c20480ac805f013c0174f49809e080403f4f47820a048a7a2c10502c2048a017c1e1005e0eca7a1c05107aa01fa7a0c61d0c423a2a79fc5690d2a19cc3254f3d849a3ce279dcf39015617d41294f39807602a2390c7fd0e413cd60fe8f349e6f0dcc1b78ec89e6b013c0d381e08023013c0ff81e280030044004800100c20e7436c877b8ff61dea799c6130d5d3c9e34883e902da3c9c36b875d0f663cc6194862d09e13c9e38987871e4e063a797c3df00fd11a6404875c88c7118c03b84689e5b11041f283fc9e571a641108353066508f62f7823c9e531a641aa86a30b920cba793c54d07f93c9634985f30cb60d7c3514f23854e0b82790c67d0c953c7678e8bc68ebf20043af423d813e08f278fc2a1064d3c7635f8bca9e3720043ee46b38d2a1aca2d6c2a3065116ae2d5807d0b59) (q (ReplayFast.packedGroup 6 0x1d0414546eb871e1dac37550e38b66438603c84e6a1bf03dc23650dd80e6139a86dc40708d943668088fed076941462fa9050a1af1dac38050d582ce139a869c07d00ea11aa868c3c10db9102633b86b087ff171c2ec8252860f0ffc20485da85ff0c1c31f82fea19f083c83350cd829e03f4250812a88fb11f4244864aa18f050c07e811b218e02e2865c7d10edd432615882ab0641431e37d86f0a18b04443254f5f81fa046a16bc20900563d7c16b81c2a187046400780a0a18301d42d750bf8b0216c217ac2fb05ea192a17ec2fd0c9542f607f8181023542ee21184bb075d42e604480aa812b02540b946ef810202e40518fbf0ddd42de08c9089025102ee04080ba8e2304040b781290e0e1c4285ac08701ca031a859c6470c760c12858c08b215f03c40555087840a070a7c5cf8b210d42b610381c0a1570514851810121531bc438381289f3b01047ce50a78cbe11d424a4fd59faa15ca852c0d501a639f2851c08501713b6607080d71b09115e1e483c31db11146228805908ad42861e48ceaa13f338464d857919dd427636d87bf0b51426e7f484c490030f3c4005099834a06d284bc2470381425661882bf19193e0603b81a2844b08947c050938d76267a6ddcdbb04fd424607680b0a11f056409e508d81ce032a845c11921131be438250878c1a176a842c6a30b920cd2841c1f51f3142063089076a0ff0ab483a9076a0f73e6483d507d95c22e940d98a84a0f71eb426a5079821604e2595c7f503be009c0b94b259656110459250778cee1aba83ac5d1066d41ce2f986a2a0e30ab4325506f8cbe192a836c5f320d70d7c35150698c1a19e41d68588a0cf0f842da50658d7e2ae2831c1b30cb215d2830c2a51e9d417e1a9901aa0bb1974351505b8be640c632d86a28fcb0d5481887e50d45416633b8f32a0af19741ae86a2a0ab0abc0ef5053843a09fa828c21d0bb5413e0d982c0a09b0cb4325479d8e821e722e6c6b10d6618fc2e6504b868a2682824c08700612f1e3378667178d411e1a886b30ba23d72805c657201540e615190389edb17b47b6504582ae04da821c6790b15410633781cf0eba1d363a682f097a71aec3628bd297632ec436286b717692ec65e986bb17611ffe11290128dc71b8c3ff503f94ba290481ec6c514b53e6e7cd8194a0771b743785039853e2b4a81bc15d027940d6076840e966b40d4575833d166940d61a5834515a540ce03a807903451f962e085c90fc940c631886370b9a1aba814d029131140be30982250fc940b6816834b068e2a3a816caeb069a29b2815c1cf1d7140a64cf86c51339409e1f085b2a04b01dc1cb502380e611b2810c2a705b9407e0ac8136a03b1be436c501b84420cba80cc2a70c95024604880cca02f0884809422b845208ac23a501581163ce2809c3511eb94046339860b0d69183e3078588835706ac0df500f8c1619cc2c78589040616d2806c20303b9402e1a5869c9eeb3dd43ec5009871e1dac030462f8da618ba803c08f0189401633a86b0a007083c2d9500184fe0a0411181e09fff12943d087b69ffb05840914ffb844a0cba7fccf5f02453fde36d874105193db67b6869c9f47023c7d14ff5811e031a7f9c295052601fa3ecc3e90fb13fc630986b2962f2c6435f8b169fdf19d47994fed8c221aca7d7c5f10d453e9630886ac9f4312ac2734f938ebe1f827c3c50908c53dde23784eb87d213aa7b9c6110a521ad27b7c205038d3cee2e086ae9e630fac2754f1f85320a5c03f428f8db61d041474dbb81ce01fa693c20d0b652dde30886b48f271e4c3d084a4901303a406544358b9e10d2400c38507651ff63478f8688b3012422c47dd87ca1f723fdc68f1edd1fe60258fec8feb0ac478f47a38ace1e8a3f9c3e91e611fc66be8fae8fd700ec79d47e98cda3e823f2c6951f251f8e0c48d268fc31a446dd47df808a2dda3ecc68f1f491f5e2ff8f768f870d947b945738aca15ca08cc035023115ee2b3857a836f00dc0db41b9806e06e20dac03703690e4601c8390871f00e41c7439380720e4a052c0330149028601980a0814700cc051412b808a04aa094c045025104be022812e825b01140964127808a049a08ec035023902de02180b68177010c05d40bf808602fa05ec0430179074e02381d283ab011c0ea41d1808e074208fc035023d0e5601c8394837700dc0dd41d7808e075a08dc035023516b634885ac873f01241cf43a180920e821cec04907390e8e02483a28afb159c2be47c190021f0a371c8090dc51b3e3f286ce8eeb1f943ba47238fca1c8a374c7e50dd11e6e3f287d68e7f1f9439f46f38fca1bca3c0c7e50f351dfe3f287808e0f1fd438346fb8fea1bea3b6c7f50efd1d3e3b6874e8e931db43a447158eda1c523d2c7c10f491e363e0878c8f8b1fa43f043838ff20e0a3a2c7f90e891de63fc87c48ed71dac3bc47b18ed61ec23cfc76b0f3d1e163b587848f7f1efc3ec47698f7e1da23a0c7bf0e811cae3df872a8e4b1efc39246cd8ffa1b323b9c7fd0ee51b2e3fd86ca8e4f1fec393462f8fe618ba3b7c7f10c5d1b8e3f5862e8b7f1f8c2df46e18fbe16fa1c1c76f0705018637180608db71b8403046d98db60182368c6d900c1005e36880168d9f1b3c00b46cd8d9a005a193c691064d0cae348832a86531a44194469d8d161a72355c68d0d55) (ReplayFast.packedGroup 6 0xef41ce4fcf828a3f3c094520387f248062418ecaa3ff3b3c2128d8ca10314cc8408534a3fb034405c51fba0a236328fcc08701ca02aa8fbc4050155216642c8378a1b310442128ecd06fe128c1ce485986ea138c26d84e510b238640d08139027a0c6c8fa48598ac2155c76984e309b6139486c820f2006404479b81a10d52215e42c885700fd43667678ed31daa186c79b86a9145a297c25190d91d99434602490d0a3eb006c00f807e85a7006400e807e858b0b4c162864aa1873efc86151f3808a3e6a8f8c00f01454026024837f201147be306858aa3db0b3c7fe50e78296439a8f5c2cf1e8947a6045808d0bb5479e01a819d0e321c6c37c86dd0016046a8f2c417017144a60fe9128a3c7105405c51a3806a468a8f0c035029e0f248d151df86fe15e41cf51dd81ca3ce28edc473099510ae01d80ed00fd1086210842b0bb53e961dd837f073a0e3c3b9877c84e714bc7d2426f84de09cc2ed51d9877201dc3b8843b07ee02aa8ebc4a102513e5e02a80570d0a0c547cb8fc8a3ab03fc15e8118a35707b48d54fc59f8a13428e9c553034547460ae84af0271473e39581d4896f12dc08781389ee3042c7b851cd83e60bac18751cb885e0eba8e4c1e9034a06e28e3d089023547163bf8f99000e0e7289bc0df226d3d960cb8f6502353cbe07b8f2ea38700e41e28f9899fb021405b47e38fc633f40bf8d06a0d717cc31a906a98a331440c5817f17c147062508c4aa37f15d43e087cc9e973d2c18181e0a37b33bc29f8cf0a377023c7bf51b998b6152462c51b38baa46ca8dbc04d009e42ca65ad18d18fa32d415f8c20a36b034c60751b384b2465c12b51b18c8a18d41c58494a35f0aec0a68118a35b050c07e8126a3570ba418751898b262d4a8c2d18519ba0f0c6754fd7a3123f5c64651a9857e42628d3c153029630b28d2c2f703c1468e7cc86fd0235468607280870189467e5bf8c3098a331440be8beca33b00fc01d8258a3231754323856d0c6a095c12991332321466e06c9199810602828cbc56d210d465607180d5181d464e2848396a3230b740e1518f85d60bb4649518da31a308c15c8c1aa31b0aec15e8c7ea317101c055518983ea07bc63c5187807200dc641518587960f1c66b5183a30606240bf8c16a307308c0bd8c50931703640708bf4930b26144c550c38df2430a8bbd17717da061c6115177831245da8c0c01d00c602aa5bcc5cb0ba610cc5bc8c2ea2ff094c8bec2d1130d45ee675854919dd45e602380431809032604380c8a2ef062c5ed428b8c3e0a2a647cc8f196607ac64e4c8f83f207bc647514787a6451a8bad17318e631d429d8c70a2e745cc673853f19d145ce2a4854319d93076616854918552de62b48c311856307c60e861f1852104c2bc8b78a2e331b40bd8c54a2df31c40bd8c58a2db1f143b18328932715a44c94fd3828a052c6238b7f185926760948fd309a1264e4ce8993132316642cf8990a2d703447cc4b7f82ae040c09149878ada2dfa4c2c569130e16544c25169a2ce2e8c2cf8baaa2cf16542cc8ba48e8711a43a15165804a02aa8b1c425076145862b78c6ca2bf0514094515d81be0a3a8adc049008a310a8acc0ab004a048a8abc54b18ed455631d86450ad215ac26384c508460ec28a9d1530d021a0c65f515399821a1467749938ad226642ca8992a29320648a451518ada08240e1514da29a31b28a7c429216913b6287846f09d93d362848f4ca29b153466b514b8a9a33aa8a4cc710a8e31ca8a3c5690ad612ac1d9428b84c20a2a40cc54b0a9a339a40ac815103201fa8a2c40322870f5c1cb514185da30d2899c03d226544fe31d8647060544f66468c31057a33024cec569133726544ce8593133544ee2b4806900ce16ba89ccc7d0ade32e286dc0f121b544de36e912aa26b33ac3108cb296ff081c0e14b698d4a2da45bf4c4999c633b42508c4888b3105422c5133820a02247bf513181ee11aa25fc3d5097d1b7e36f84d0a25f0c547cb84d4a25b1dfc3d64f958df2047225fc2031f2912e625c84bf0c9544ae38d819a9eb708040f042fd9eb60bf409b5129834e06fa893c0ef1e71351e156867b0605345e6a382ef1a2d44961598229065d40362c7900d0b11372e7248d430302372a746ce9f1d1a0bbc70751239ac23a941188ed2a06b03d481a512181ce401a88fc46f09e544762b4867920dd446e2058494a0bb0d5c82e506f88e641ba7b6cf6d1eed1fa62b387e8a233056409c51178c36106a5c2c6dd170944560448f84a2270d547c650718d3241c23e4c1df06011dbe3e2876e8f1b1e343e45111842e0c9a887c5f120ad242610b8908a21b19ec325510b834e0772884c63f05b53c7678e8baaa20f00ac01281332135441613381d0a207043c086864aa0a3021c0728f39015642d406283ed0c2a414237ac7850de91db606b80a30dce1db420a839ca20303f408e50ff8b82173c20750fd881a10042ed50fb82320c3c3ac86fea1af0eec1bf811b21ae0e3a87cc7250eed43de2bc81d2a1eb0bbc2bc81d48e5b15e40e983a30f0a1cb2879c72703a243c612e80c4a1df00cc06e86d0a1db160425883b2a1d70364019804501fa1b6437c90e9830e046a873c0ff02f6046a7e5c05f00b6015c7e584d0a1cb017c02d8415073a04b43a0c7850e1910ee1bf838e886b10d421d428b8db6))) (q (q (ReplayFast.packedGroup 6 0xaac0c08d4d085603b482880ab080e3e541ea8d8d07ee3b3c7658ecd21af035c80442ab9bae160c70c9211249204c473b815905f6017c07d8025003e006c15591a31d96033c03f8f4307be3b3476790d701ba0fdc90952119946329c0a7814d1da23b0c908924d896a48ba924c02b005a0124023924d1d9a3ab409a83d50b0a0eca155c5831c3204c473b815905f6375c02f80fb003e328c65382ab1f3a3b3406792458092468a098cdd70b0638640858e5102f6052c17d805f01f6007c00d802b1946329c92292491d9e0f7c03f8131249a468c06c80d3249f47ec6a6524d8092011c7668fe91d5949262c18e19021639446eb80e124963b440ae83e12491492e070817b029603ec92552459bae160c70c810b1ca205ec0a582fb01f601dc03980cf248a3b3c9248ed1249715247b252499bae160c70c810b1ca205ec0a582fb00be03ec42c91a309ce01242598ecca48b033c0858e5102f6052c02f80fb01d6363402191a285f7328c65382fb2489491e1d7846109cd160e6518ca70b0649161558ecca487059c07a91f4a483059c73b8169005f03ec092915f024e125c172802f1fc942fe039842b01ea35341fc8ece860f0c1c23350a7804a007c00d802b214d0aae1ea8025003e006c015847503860aac32f90bf0c95160e6eb858305ae3b4291fc0dd1d9d0b5e0a1802b05ae48f607d86f724771c0c8eb45838056160c0e15233803e006c067807f02d23b0c872c2eb1d910bee1df83bb1da20bec76550c982563f163a083a08b070aac1f08ca70cbe0b7491e922e85f70f840158ca3194e070c155847d1e9e432433d85b085af0b5c88042c58286011402f802507be0f6c7678ecb21de47646a6405f8056079c17d8e19058a3b0c0f981fb1d223b547e283d507c20f6c7668ed11d96017c6eb923305af0adc0e1405f85f638641628ec303f63b547e283d51d9a0f8476884a107b63b2c1bf83df1d9e01dc0f98e9103da3ab402f805b03ce03ec012802b1946329c16b858303c20b94095870921ca1dfc6c6839d0822031a7e2c2c51d8607ec76a81f31d2207b475681e71946329c7e282d70b0616c291bc16708553f161628fc5221b0aac7a74fc580560b1476181f31d22079c0e14587805607740ef82b122190b4612090fd01550b167e28ed503ea3a4401581e70386079c168802b1f8a3b540f78ead03c207d4748801f0036009423a805f00b603ec6518ca7056e0aac09082c5223a375c2c3811d1d9a1bdc37e8775246e3b440b4885909ce01dc1ec83dd1d963b3c1bf838f07ee480c90952378e060bec70c805b01f6475a7e2c01f003600ac012847505a2079c6518ca7246e375c7e28ecd07aa3fa475681e91d22070c85f82c4a46f048491b4fc585a20bec70c81e724760adc91a8ed10942079c168805f00b6015c91a8ed1064205947e28e76a4770b4417d8e1900b6079c07d811d0dee1c0c91d8ecb2192475c76850c987b6329c0b490c9245d48f688e85b0a4770b4417d8e1903ce329c9198ed102d248bc1f090c9a46a16c4864911ca467128402f805b22021bdc37e87010ef61dd43d8923309a148e60ce90c30e3148de0b08320a46b05a41904fe98b0a07827e2c54b1f8a066a247c5490a7e3b3c76983d108460eba17cc1dd1d590b461688e9103d23ab40fa8ed5097e3b341688e9103d23ab417c81f51daa0ac417282fb1c32017c02d81e701f6009400f801b0056328c653848f07c248bc24b8fe90256192c38484890efe3b2c1bf83a10aee16c2247cecd05a23a440f48ead05f207d476a82b105ca0bec70c805f00b603ec012801f003600ac6518ca71da2128409587050e121c343b9877f0f6211d4268864b2466123c765523380be079c1bf839d07420e3c2bb84410b620f7c767520f8302481a168c2e505f6386402d80fb005a483c33d82f90cfa3ab40f78ed5245e3b449188ecd094204ac38286f924660adc168811d1bad48ce0f3802b038548c61ea83b2a45f05a41f0922d90b2139a907c1e70056328c6538477241d487e34084d4a42f186c22d4f95830235340768f6b881602aa17dc1e71946329c7b592171d860bdc17d8f94a42f485c0f681f31d5a0b8c7484f6b83ce487c761815b1ed60c82915c01f00360f5c7dd5229871e3534913c3f7244b03b40555223892e04f290fc1e70056328c65381ed03e607ec7568e911daa07842c191030cbe0b8a90ec71924331be4873521782063dac0868f4e9ed7485c0f38ca3194e3dac17b867b1f2b3ab490881e91d213dae0ad9217021e328c6538f6b1d5a07a490e8e909ed70adc0818dd70216394402d805701f63dac90c8e769ed7079c0ad8103243e3b5490b85851d9a00ac7b581dd0aee0adc6eb805f00b603ec012922301ce031c09e8411092e0e8c7ca877ca44709740818dd70216394402d805701f600946c6905319fa1bc437d811903023534910c0ed1e71487e90b810f1946329c0fa81ef03f63a447568ec305ee056c90ec2c50cf204f290bc1e70056485c76a81ef03f63ab48d28ec2a437031c6c65217856e040c6eb81e7242e16ca90cc17b02321be438c8194a42f017c02d80fb004a01dc1ea83df07b63b347678ecb023a1bf43ba843b242b0fdc1fc921381563532908c10f0056483e16281c2a41b0784756520ba0b2184c7d68f5b04f5482606e83f90145481e04180a2a40b) (ReplayFast.packedGroup 6 0x38401a805f21a21c6c0008e7701c2026c2a6819a8003026c0178ed500be007c00d8167073e3b3c1e5821d1c32011422a8ecd00023b4c2ab83d9085601fc6a680cf01ce43bc6c686ed082a020405c43d982ce3e02000c4551d9a087470c8045005e3b541cf8ecf0796059c04d8dd7006a017c6518ca70946104c00083d91d960dfc1ce877b08e31b44877845781ae493a000c4130946011402f801f003610ac03f8d4d019e039c87780011b1a1bb48f14455843a3864022802f1daa0e7c76783cb02ce026c02f801f00360f4c215807f1a9a033c07390ef1b1a1bb4040843b23ca3b4a21dc3d302ce12ac2ab84e6843b059c10e8ecd07a612cc2ae84e6843b00bc76a839f1d9e0f2c0b3809b1bae017c07d801f0036012410e8ecb07b2160c03f83e7819e468a10ec049021639441e5803500be08746a68181010603747b19208843b059c07681318aba068a04dcdd7028201740a58143029e39dc70c8ed10216394404d8d4d0302020c10e8ecb046e3b341bf81311d9e0e7e1ee9242846f0f4c1c1421d821a328c65383d908fa12d4916413187f21bac904409b9bae050c70c814d1d86053c768814b1cee015402e8141005e3b54012801f005603b421583d307b20f747668ecb1d9e0bec913809b0ef61e5c30d845481370dfc8ef839f1d5a15dc8d2402f9bae007c017809b0296053c73b821d1da1026e0178457013604c47488dd7006a017c07d801f003608dc76883e107ce01fc91680cf01ca03c424b8d8d1d9e471c3ef8e19021612cc7288ecd010a0ef481d91e287cf03ec0ae81691c323b0c15e81190dfe1d6442c4237805e115c04d8dd700be03ec00d811b0dee1bf43938775046e0f9c1fb840b1d960f148e1843b071e3b3400a83d51e8612fc2d88ead0aee074c0ea825d08e239dc06980e11b1a3b3c21280c888e305640b28fe487cf375c04d8457005e459411bc05f01f6033c07891e11d9d00be6eb809b08ae353401782371da2053c2da805f01f60ee41ef923f234508de22b805f01f6007c00d83e109123b2c11b8e190286046c37b870307ce01fc91680cf092e468c1e18ecf2486457c73b43e78286017c0b392411cee3b341dd90ea846f0f8422b805f01f6007c00d815d00fe033c11b91a307763b341c1c4b3245908de0858e510106006c1f0801f02ba01fc02e814b029a39dc7619243217e039c9178ecf1b1a125c2598ecd06fe1db2017cdd71946329c0178143029e053470c8ed11d864934881402f9a9a026c6eb80fb003e006c08d802f019e036406e80d11cee3b3c6c683df248601fc7688159070608dc7664383a47a386211bc025084a031a017cd4d013603ec6eb811b0dfa1ba437b870308ae04c4748803500be009400f801b005600b46508ca3194e468c1dc8585005e47841e283bf1d9e3b3423a84b92206192c70c8111056239447f480831d5a02840d282370d9e0f9c1fd8789070611c409444b99946329c31f858107660ec425c8411084a38646c68081218d00be6eb809b08ae03ec02f91a302361bdc3818ed124020ee407d802d1946329c1dd83c31d9a3b3c8769243220639dc70c802f22be125c91750af87ee0ee41c683971d95161622b80fb00be468c1dc811b0dfe1d6437e86e9003e006c0168ca3194e028c04180811ca2363408581130222386432585851da243b476683bd1d9e03ac03f81691d860af442cd1cd1d91161607d805f23460ee408d802d23c248f47678ecd084a16041d84457808a492470c42c58dfe1d6418b421d87c248da0c9c0f1080e42c43f5409b9bae00d402f80fb004a0b142c18e190286026c73b817b030e39446a681130222087476881931d9a096c22b83c9078a3b3c7658403215d115e0a18045006a017c07d802d1f321c74384915f092e123c0cd425b819e038485c84071d9d064e02283bf0942475c384870d1f321ec40c984d0843b39dc0a18045006a017c07d802509063b2c10e8ecd0776096c0558073019e3e6442c870909ce125c8af425b87760fdc203900901c23b3a10ecca3194e00b487684850c95026e6eb82c50b0638640a181311d2200d402f8ca3194e115c7288113022208746a6809b23ea033c07a8ecf04b63b442ae84e7090a480c241864b1d9612c41e190091d99096e07a8ecf019e050c022803500be00b41e485470dbe125c24f84a11da63b342a984f507663eb429a409b9bae04c416285831c3208746a68143008a3a4401a805f01f601cc0b381651da23b0c15e811d0dfa1c8c04d90991d5a48f425f8ecc8137017c04d8f9923860f247658ecf04a3100c2af846c843f09442e4825a843b050c748805f01f6009400f802b085603b479c816702ca1fac1168ed11d86087415e811d0dee1bf4381872321323ab40ee821f05ca16148668ecc88af160c70c814300be009400f81811a9a10ac0768f390156101c7ca816702ca08b41fb8ecf1d963b0c22b82bd22021bf43918775036a00541c74583803e042c728817b030239dc6a6815908550b1603b83b907aa0f7c1f083db1d9a3b3c7688ecb029e0b141558e18858b0f8476883db1d960f54766837f07be3b3c1dc8077004a1284162877b240a0bee208841524350aae01a805f004a328c653810b1ca206046a69051015636341fb90d68263375c01a805f004a007c6518ca70b0638640858e5105f604c473b81592422)) (q (ReplayFast.packedGroup 6 0x602f80fb004a007c00d8dd7006a00bc76a809b00023b441e6819b02163944183813302b2002476780f5245601fc76583d11d9a012480491a307ee0604909400982660c1c0cd810b1ca200bc76a80011da20f3404d8dd7006a017c07d80250056328c65380090b06060403b8d4d244a41447b583f71b1a3b2c0218f990db21bf43b986cf023900260cd813302b20c1c0178ed500023b441e6809b1bae017c07d8025003e006c8d1811b0092010c004800d0dfa3b346c686e90eea039c03f83cf1d9648249144133860e066c0858e51005e3b540008ed1079a026c6eb805f1cee05ec0998ecf0a92479a099cdd70336042c7288e7702f60c1c0178ed500023b441e6809b00be03ec22b83d72346007c00d802d0092010c7668d8d084a03ac1d7813300fd115e183819b021e00bc76a80011da20f3404d8dd700be03ec00f801b005a468c02480431d9a363424a83d1084a03ac318807f2176441c1d743a581c2034c06c8ecf1b1a453c6a64307860e3b34067819b005e3b540008ed1079a026c6eb80fb003e006c1d2807f0b06056c0ac8ec31cee1a1c07080d301b2096c7678d8d1a9a126c8a78ed2874b328c65383a508ae3b3a1f3c68109b10e9603d83071d9a066c0858e51005e3b540008ed1079a026c6eb805f004a00ac1eb8ecb06fe0e946a691d90ef60f9c1d0857904a23ab417282f71d861a1c89743e7804a375c04d80011da200bc76a83cd0336042c72883071d9a0dfc1d28d4d019e126c769914f1b1a034c73b83d98ab2068a1d2c0cf01a242f46c686f7018e1dec2088429073a126c7694307819e066c01283d9026647d41e883a51d9e031c18343d98336042c728809b1bae03ec6518ca707ce046c85e85831a9a41441e883d888a3035c76743e7819e066c0178ed500023b441e6809b003e006c01687010f620f9c76583cf00fe056c0ac8ec31cee1a1c24784d887cf066c0858e5100023b446eb802d07ce39dc92580d31d9e36341e88425075d0f9e38087b10dfa1dd43c0802d03360b5c76980cf005e3b540008ed1079a026c012815923ea0f4476780dd01ae14ec6a68d8d1f92489c85a83950822167c22842d789760be20cdc02f1daa000476883cd0136375c02f80fb005a3864022819b23460b5c24b849f09423b4c76682f987ce0f4476780dd01ae35346c6842f21690b5e1e6868104b7046c7e684d484a315dc2bc920c83373864022802f1daa000476883cd0136375c01a805f01f600ac0cd8ecd0942096c73b82d71d96094406780ed01ce03d486886d11a9a363476786f10ef61c0c20a80bb074604ac12e857905ca0be216bc0011da212840178ed5079a026c6eb837f05ae3a442b783930ee61ea490f42518a863b3c1eb82508dd7100c2364543805e3b540008ed10136375c01285430dd61c367b58d4c8dd700bc76a80011da205947618687008a0f3404d8dd7006a017c06e907a8a870f3402f854284b73b5476883cd04b5066e70c8025033601dc1e883cf1d9e3b2c90a847500023b446eb8045005e3b541e6809b006a017c0158f990db21bf43b991010d9f0e5415b856f03863a422a1c045006a150c3678e768a8703842a146cf808a00d423a86df0b0b14e40d144759946329c22bc0dd08ad066e70c8045005e3b540008ed1079a026c6eb803500be007c00d819b092e096c73b847501361f7c6eb425b806a017c012817b030e12fc7288d4d1d9e096c2a1c5490dbd11d6384870d1f321ec4067854300fd066e70c819b005a01140178ed500023b441e6809b1bae00d402f8025003e006c384870d1f321ec4067807f07ce3b4c24f84751d9e12fc73b854382ca3b0c34384d488eb0f34070853b1cee135c0b286871d850f9e1d7842323960f66767830781ae36320cdc02d075e104470c8045005e3b540008ed1079a026c6eb803500be03ec0158129024e127c1728ed30846472c7678d8d01ae1b4437680bd04ba0774064cead05de3b22000c09b005e3b546eb803500be03ec015802d1946329c0008e7701923b341e9819b1d9e03841e583070b06061c70c8d4d008a1b4437687030252049c24b82e5075e10441ec81dd04ba02f48fd43d99fca05a49164307805e3b540cd8ecf0796000473b80e101923b341e9809b1bae00d402f802d060e0ebc20883e71c32042c72883d908433634021903b21450f9e070805f01f601148d1430781c212cc2558e191da6150c18343d99cee03846eb803500be10bc769854310222e12183c0451709066e0648ecd07a6000400f801b033603ac03f816906ed066e6eb80011cee032476683d30136007c00d8d8d033601fc0b4837c8337066c70c80f11a9a0204069802d004a12fc1e980fb218e10441d7849704ef471c8af419b80e60f4c01684b3248d03260008e77013600bc76a8dd700be03ec01280490782066c76783dd097e032470c815d07ce47d2064c0251bae000473b819b1d9e12fc1ee809b005e3b5402f80fb003e006c0158ca3194e0f6406780d92466034c03f8d4d024e36340b4870b0e0a3b0c39586f902320adc15e8e91049e06fc120842101920974183827708e90c1e1ee830687b3000473b819b1d9e00946eb83d9097f061c6a684b981e2462a23acead08ab15e40eb43d98092017c0178ed50782026c6eb803500023e6c73b421d82f6065a0cdcdd70136000473b802f1daa) (ReplayFast.packedGroup 6 0x3b541d1839d002a06e413bc595062d08460648e190206375c0858e511946329c0c090511a99066e13b8ec3025e032470c81031bae000407d821104123a4415e811d000208441048e91034a09dc761819b1b1a01d401280c504ba017c37b872703a20ba4764421184ee066c6c6800100ea009406380c50c2a10440e48ed5042215e41d1877d0df20b441cf4403845a0712168c0c91c32040c6eb810b1ca206041688d4c873f04bc0648e190206375c07d811a84ef066c6c68025000201d4062825d018e104402f8207041e3a4476a81a50e59066e0648e190206375c0858e51000201d4012827708220bec20c8ecf1da6066c0bd83071ced066e0648e1902163944024812f0206375c01a800100be0e3c73b80d31f321b74030871d0dce1bc43b5819b032d0e3e0008559206509de0648e19009204bc0818dd7006a017c13b8015073a1dec36880d301ae39dc7678307800201e403a82f98abe068a13bc049025e032470c81031bae00d40858e51000201d402f802505f20e8c1ce857906fe3b547658209041e3a4476182371f321b6c37e872523aa09dc0c08d4c846f000403a802501ae034411b42f9819238640858e51010a012409781031bae00d4000807500be03ec012877d0ef61b34368837f01ae034476582379d9e47dc6a6412f819238640818dd702163944000807900ea01f402f802500ba01540a7814d1da23b0c1008237040e083c7568ecd1d223b542bc81a5245a125c2578ed3025e3634042841901721bd41d1412f818e0314208825d0e590326000807900fa04bc24b80c902920662064c12f092e000403e8079019206669168ed0824b0ebc8f783b28227044c86240c9825e125c022800100fa017c07d802d0942127c7668ed3075e0be42118ecf0792049472881051bae00d47cc8709024e066410080c88147020405141999d8604bc24f8ed309423b34016800100fa125c1d784231d9e0f2402f804505f2049472881051bae00d47cc870901f643940934125825e127c76984a11d9a00b4000807d092e0ebc2118ecf0792472c6c6841105f20114092805f01f6428c37887070dba049c01b8e91040e07f47f2412f825e0dd2099c26708a9028e06880a2825f04cc73b8f370002080475682071d2206941078ed5033201f402f802d05de04bc385872b03aa43d488285771d9a458c6c6412f81f604ba0ccc1331cee000407d8ecf033201740a181470292375c7618ed104023ab41838f3705de04ba183c001041e3b541038e9100ea0094382877309163b2c2b7921507290666022800100ea017c07d8025005a06646eb81070212001c23a81290e121c0c18390ef0e1a3b2a128c015036d066601a80450002017c07d825108ea1f7c7cc870507961be476a8209041e0662168c00100ea00946518ca705a23ce213bc2bd213208b479c41999d863a4415e811c8267011402f802d028a04cc7288113022204146eb803503323b3c07080071f32094638487de833304cc72881051bae051407d8025097e09da099c145008a03ec8af87050e121c0c37c877f0e2e04cc6c68251071e3b3c2018059033211941cf8eca833303646a6814508ae0662232c42921b23b4a22bc539000201d403e840708c9100e1c78ecf008a051407d915f0e1209440998d8d0e0a1be4000805f1f9e14e41cf8ecb00723e641dd8ecd084a434a1cfc49121ce375a1c7c045028a03ec8af870904a2017c0708fcf0a923b44900830780720f0c7cc4251800201d402f8025005a05ec0be8dd71a9a041c0848f6b01563b2c20380391d9e0384128413381f6457c3848145008a000403a805f004a00b4069813302f605f46eb8d4d020e04247b580ab1d96101c01c8ecf04a3001c7cc413381a642ac20880fb22be1c2437987050ee63efc0a28045000201d403e805f005a3f3c09985391da6066c76683af09563b442a491c31d9e3b2c2018464833714e4042807500fa00bc767846507ee028c6a684051d960dfc1dd838e82670214069814521561c442888fce81370f4c03f400180020de2017c08523c5001e1dc83cb077a3b540038ecc801305f401980e1028a47ca003cca3194e0f0c1e48ecb01363b42000c0010212041c00f802d1946329c0af80091d9e001c8fa842b1a9a00bc1e583c307920ef476a8ecb1da23b3404dc48921da192a017c1051ca2040c70c80e71b1a020c01980cf008a017c0178ecd23c61bc436e8149090e3b42017c1051ca2040c70c8033008a017c07d802d090e3b440a486d10dda1c0c85181290822125c1d74007800e3b442438000801b459c78e4007877201dc0048ecf0002057c0818e19008a017c0168149000e3b341ea83cf1daa3b2c01c800d092e127c76982f91f321eb434081a30a721362006c039020638640a4804500be03ec094870908ea3e62003c001020638640a480091d9e03ec00680072476040c70c8149077200ba006c00100123b3c04d8ecb07b63b540818e19094205241dc8077008a017c012800d21de1c3204dc1031c3212841dc8077004a0dfc04d877b05f60e7204dc039020638640a4802f808a017c6518ca708e10026000815f0206386400f801b073e03d49158ed100fe3b2c0a483b907be0f4476a8ecd09420dfc00687710011003600081031c3203ec015877b0e060e8409582e504a10026000802b072615bc74881210385)))) (q (q (ReplayFast.packedGroup 6 0x13c23fec09f068e350a3fdc0af011644523ddc5f304421eea3f4c5df0b2646fc3ef474d8cde073c3a687df8b261d723eec2a1067644423e1c6590ec61d847da87450aea1a0c16047a986160dd23cbcb2b03c5119634084648f13052c8f347818ad23e2a3bac3e90ff91dc60a58f648edf170c8c8476d809247123b5c14d21f50e1e02883868e5b178c3ee471187d21fea099c1ef0265161e7c48586843b051410e470d828a43aa383c20f204d1c061f090e289130a8c24444578292115a1d2c3cd07490e0e0a6838280470f5c0114279809a09e237ac14d23a900be06b802e8ddf035c8f246eb878e477a371c1e923511b6e0a98fd28d9f052c87446cb81a21bba306c1ef21ed16f63638bd28b73048485345a983d242622c1c5c3236516060be919a8aef180c3f4457187a242ea05dc0d10175150e102909689af035c85244d381c63b62267c1430fbd12fe34887c288ab039422a449d810e477224cc1fd2215123e1e78f66891700fc7a94489842e0d9c193447d8ece0ca20bbc20b02ed11d610281be88e30f7c155405d899e0174269439581e202c20dbc3c70ade02ac79c83f7045a0e5487c81b688cb0f1430d85470b523f243cd87ac88af1284080812a88ab021c85a86150189114689684d0884301140a486dc836f07bc2b781a5036d107e27f85030a6d0fee07584291fe90efe2e38438875f185421b43a582aa1a1c26c439f81de02fa1c7c0e9200d0e0e15e811e870303c420390b8860f059c0d142fba01e16aa173c5c10ba2094a162c2c5023d008e02080f1080a01fc011839685af083479742d181ea11b2155c20d0b690a0607b846684f305647dd42698d324062132c5bd0b721e543e8841b0c3615ea12dc3e507f5093e805829f0dc508de2b585690c8a18ec260821187a20ec20ecc07721b9066e14085d104f106662938529142d064e35e8bb2825f0ab482f4125855a3fea08dc3191eb1032607680bf81123ce2056cd951e2e105478a405f82863d7a003cf990f5a135a000c0ad092e000403e80790332017c1df80071d99017e056812f019238640818dd7000201e402f80fb017e3b3424d8ed3024a046c37f875924460b9418d8ec3062a43ec34082bd1daa08247484125819238640818dd702163944000817b1cee154c81940bf815a125c09780c91c32040c6eb803502163944000807d00be00b41d78411017e108405f802d000201f40568497075e04bc0648e190206375c02f80fb084a472c7678ed30a76084408d91a30e02011c3d88ead09b208041018ec30d0e3b5205fc00100fa00b40568497076615dc09780c91c32040c6eb807900ea017c07d8025017e3b3c06b8d8d027a084406282e503b2046c12e8ead0dee1c9c0eb40bf805a000403e80ad092e0ebc0c98d4d0192386416b8ed3093212741d9860d02060434012802b1946329c20f84251b1a02fc0cd820703fa093c09285db0c62090416e81c4833702b401680c91c320b5c769849d093202fc76a8001025e040c6eb805f01f63a440cd82011d861a1c15e82c50239066e000807d005a02b424b83b30192386403c81250cf604f205fc02d019238640858e51010a014c000807d015a125c1d98577075e104409781031bae00d402f80fb194a32846518ca70406082410785811d5a3a447619103034a0af4326811d046e1bdc37e8ecb0dda1c9c3658723017e07541c091c904d2099417385710edd064e06e80d123fd02b609780c91c32040c6eb800101f6064c7668007015a3b54104820f03363a447618ed1057a047438087b10d0a1352056c2ab1d960b440568ed103263b34003812f019238640818dd7006a000403a807d00be03ec016811b04b61bf438086870f623b0c26882010a723ab40238f9905ae3b4c29d86eb1d9d0b460648e190206375c0858e51000201d401281810e190aae15580c91c3202b476881031bae064c7668007025e00d40858e510002017c07d820703fa3b0c7568687008e0b42155c0c91c3202b476881031bae0004748856f0556080476182d90d0e0af457342ab819238640568ed10206375c0c98ecd000e04bc01a810b1ca2017c07d8ead008e0aac168c25b09aa05ec10887ad1cee36347cc830708a10aae05686811da102b60c9819b1d99001e0648e19000201e403e80071daa0f341c18ed0800f00b40648e19021e04340038ecf00b204bc0818dd702163944000807500be03ec01282030412083c7568e911d860af40cd8ed1023a1bf437487232132472411690af241e0f146a68ecb080a02b20cdc0c91c32000403c807d0705064e0648e19000201e403e8ca3194e064c1df83bb1da23b2c244922d096a440a0c9c12f019238640818dd7021639440008075004a066c75681fd05a205ec0c08e771a9a3e540c98ecb05563b3a168c0c91c32040c6eb800103363ab41008ec303fa3a4415e82031daa04bc0858e51021a01e402f8ca3194e475437b86fd0dfe1c043bd87230eb21ec41688ed305f60e8c1ce801506fe06e4765859506260b9426a813d1da212d423e42fb800201d401284110832486a168c0c91c32040c6eb803500be0124097800103363ab40fe8e9104023b0c0858e5123aa1bf47cc8075004a0e9473b82d105f60e3c76742d1819238640818dd700be04bc37e86ff0eb21c8c37b877b0002066c75682011d8607f474882bd0406) (q (ReplayFast.packedGroup 6 0x23a40c94305899a18ec32286470c6a261c171830516fe12527b4cbbb14bd23a68c38539099a0b942b491170b563304646915303e623a466e8155078a3e5c7b451178d36297c32285690c6a16ac64686c321de43d40d9834b092a2a5466684f923d604bc5cf8c5f02da2cea860c077218142d62b4856b21692eee2b48bbb0b3e164c5e74bbb8ad22eec5e151158c76191c1388300848b15b41228733840a0702160c1b3152108e61508659042e06cc11c8733058144468a98a5aa217042c8dd510983fe0dea6ddc5cb0baa36ec7c4510781ce09fa87dc5690b55412e66686a320962f5287cc3dd08d53f4e10a8fd2a14b0f7c8634ecb9d96296c36390a517993b2e36286c91d9543d64d286c3134d43be57986c315e13f9635b86b914b516f687a81938b7a3f9487781928b7b16f452150f5a1ea43de52186c114b543d635f8192a1df1b245ea45bd8b7a2f5a7d9c3dd1f6543361e8807e877f17041df4f219db23c821f9c3f321990fb630883ed087919ce30586731e2d43b61e983dd086543ae2948ff0a1d308040ee50e5809a014426542af8cfa0abc32550ab8d7e296a137c26f0ff1411608190448137014404d4fd1854e42aa2bfcfd10afd438e0ad907884d718141354e91842e0d043478e910bde18a465250dd84160a6a86cc5270d61435e804837aa19b184421e47a98d76290a178c36505463de43b082f1050a0ce43d444f388de13ca79bc3d1076515fe336857e89ef1a5c79b84f68e9719bc3a550c78ad216c2862cfad03bd3e0e1b086770cbe0d7418c8f830fb53f6607a81a284d70d943b081cf1fb209aa85fc20f0641082610481c0a17b03cc14d457f8c0615fa805c5ed20151e4604480308dc3180c1cd85670dc23c6c7bd8791222e15da85dc65f007e00f416f50b78a461ac285ac3d507612ab62a984f6954b2a941b38aac9e5f086479750b18b262952857c6311e6542ae1a88330977b1af45de50a7939a0a1c4de50a58b32164c5e050998866425e1e983b2a0bb19f42634775842a1dd27e3c52516551c462f7809f0e2133f61ef90028f8f020405b47bd84920e7a10ec0d3043a3f1c67e478f82be3d1a38ac02500e6048a389c68f0fb211bc31745b7868e1f1a2d6c46f0a363cc20c7c3e902da16b43c3878f0f661c542778545031d16b61f4816d0e2613bc3de87151f56063c2d6854d0b6e4172389c16d0a8a15040c7905d0e2616dc23485aca01f403c12b50638a363db27c5c3e90f8920463238f8a87230f1c1c84229845220423ddc5eb20c50d661ac87ba849f195c127508b80ea16d282ec3e907f91f1e2f5906303661f1a81dc33d068229c23a5c2a30e961d827eec6b10d6618c47a9c5c10d45242610c890894db19cc7a947ef86ca273a2ddc7b70f7a1fbc7d585bb06511f7603d87dc933b0d944e447dd80e6119a3b3ca570b3229723b0c2a31fb91d1607e90b6864f08641934385870a0e5a37dc6fb00bd1a9e0a4899c8893112420d465d8ca20a8c18681b30fba0cec3a2876089134174353865d20da122435e86bf0a0a26241a08a848d4f122435e86bf0a0a2b8419e89888be317c4536833d123117c619d83411265122635e86bf0a0240ec32e905720da17c42828a85172226245a384890ece1a9a81dc6bd0d7e40ec2828f25150940ee35e86bf05461224282903b15c141ee24784c6a0bb1adc35e8a5ca0a716642bb46a782da0fa4353862909e11a9e0b682170d220fa42f78ca50d4e13ba748c16d1d2140ee5d287c3836617ac3e15019a0120df2575c6bd15d52a7619e8a9ca01f47e413e500980ea01cc1904ca784320d0404f8287064e1b5c653500782da28d23a2c74505813fa62e486a2976f01cc14d438987520e220c9cfe503262eda7e0c16503451d2e0e787610e960bc225fc599097e3f043ae4fe58d862ec21abc3571eba172482e4fd38bbe0a1c83187318e6208e23a1c08924490b0e150821703660ca43a182c29f9f176413f47db854a0c6418046098c120f943ed4f2f87d63cba7e6c6771f931abc35886110a653eee2e882569f2b14745144ba38b3e2e8a573c56715cd3e460ff829a9f1718d47c1c48b05b53b661578ed886c319742f983610d453e0633a864a9ecf00fc01e82e09657055c5954f6583fa077a7b1ca47146a147c50d40a5810203440524f5f8d2a184c7c84d1d8c6a1a8a093c0fd0286049a545c18d1a392a26544859515153d4e305858888f7159c30183eb0f8904d609a847b02293cde2e9864a872315bc1c84007878a001a797c6090f893c5e02780510b1d1f5e0e787d69e2b069c0ef457d8bf21664331857c824f422c093425b8886096a76cc2b100613b4e03d80790b693b460b68a3c9d9b00fc01d821e9d8b105c762423b813e17bc11d44f387d613ca765cbbd0b2a2f22761c1890316343a748c3e909e139de8f480aa960b03bc0584ab7960a049455b4e3d87b616d26cac0291f05363610081de977716645dd4d4384ae47e482948118566204419b4ca78bca08ea652c3e90b7e1f147d587b90fe5328604480ae97a718c48844bb382b604e2595c103027115d62f386550ae91f7e0e78e3d0fbd2b9e10c86050d2245b250bc5e90aca06cc10a83470fb61cbc11e48598b2a1d72408c027005605ca316c69107d205b43e284ef0bee143435a432b8d1a181c10c83690f8a1d8c3dc832b0c5a) (ReplayFast.packedGroup 6 0x18d43ad827b1e6a0b7c01185cb10ea175413d87c114ea06bc7b48cc105d62a323adcac3035e008c2e585d50c8e18d453e829105062044399804b06e20b7c24e8f6921f631dc047875b18be05f45fd4ac38b86415c561856d20d6071453a8875035e3da487d8afb998244f41758b7f18952b0e2b6906b038a21d453a81af00463da45618af105821b242828ae4959b0bbc61e48118b961754323863510220b6c399827a959333041748c9c958731f464682e90f8231e253ac02316222b0c8358a750bd62c5458f82850b8618d4351905706720d545648acd15f61eec10b8fda9587008c5614b15804615a458a8b110b2a2c7258fc0230ad22c545888b1d0b2a06bc1bd8b190b561b2489a91530ac22c2a564c023162241ac1ae8a7503662b32561cb1f00462c743618b1890eb15a47b48874951b41146254a7d8ad215b40ff81e085330a646334a69823e01241e0901c92af1b0c52f408f807a15b42b5808f020a00c248fced1120d21d62d58cd28fef061c5f247c18ad215b410181e08d131a241a5833d16791a264d3833f12ad15d661c8c4b0af2310a188ccb719260bb461f4299a282318a0d7c023179e05a40d7820b06422b0c87d8f69199a2f3c0d7837318ee0c4432385d5065e082c01188d7193a18d42e186a302d23d9c14c912f123d0a66011856905220a640c9887509c601fa0d7cac321f63da466686350b861a8c5e784cd0616008c2ea8569196629a418f819314fa094c0d78a8d177e2f5452d86550aea1f043fb8b19178e1a22546c55b226929f62b681c1191a08bc8cf8a9094d343ec7b48cb31586333401188d7193a18d42e186a30baa191c2b48987191a094c1178a7d151a29d47fd81cf14d12b0e01188d723220db487d8bd11ed232746598cd304be2b0c56486c3158d2f462e190570a0a14244c3802311ae464489b836f21f62f3c0b48f6920120c8463b807d08da452a5e7c02311ae43ec2b48f69193a412c5e8836d06de4644659915719a62f3c12f86c3157614145644bd1a09643ec31a8f690046235c64e85c30ad21a8c0c9900f179e1b0c5e88b1f039e2b225e7cbcf163a073c563500fa1f6333401188d7233644bc281900f233f2a543618a96a01f172c2ea85c30522403a825d0fb0c6a3da401188d7193a170c2b48bcb1632073c561919b166e412c8c8c5cb0baa46428cdc5cb0baa191c7fd919186da09ea8abd15719dd462e8b68cdea2cf459c63750a1a1420f341e58ce6a143428467751458ad645128b6cceb0af232628b3cc630af231da8b2c3c7079a336246bc5690ada3d6a448ccd50ade321243ac89111ae073c43a41bd837a31da8b0cffd0a064592160cbbf05822bb28a7c56919f944de01186470ad22ebc5d48abb16162b940e78c9318f20d940d98b3320be2a1a897d12f167a0d344ab512f86860d044d3512d87c238e254fca9f1f2f061c0be8c169c73083486347338ada1cca5e2c09f1e4d29f653e8bc515e529f653e834906862b5a68ed11b072d2f5e5f68cc507f2331a5ddcbe318ca08c46304b8f83820b3412b4b7d98c2319c15c8c68953f38e460c499783fe3e223b7c1f303ee31ea36dcc910af232ea202c405072d1a6e2b4856b09660eca182cc790ade32520ded16118c1008e52f8bbb004643ec0de82b70c76191c181830105c62dfc89e41bda1f6008c8db863b0c8e06f4182835d12721b6c1b88c7706061a6c8cf46db8ada0c1483581bd06ba07146468a7114be172c2ea8cb3050e08c454f8bfb093a09fa182c1bd060a297c2e585d515e60d6c54b86db19660a1c564827b04fe122c24e8c8d04622fea36dc3050046191c31a824505be2f5c2439152837b008c182863b0c8e15a42b686350db62bcc16d8997037a1dbc14887c88edf0c142ea8f8d167a333401191b70ede2df24cbc0230c8e18ec40883008db7170c68e4023860a297c2e185690c6a0c642d58bbb00462bcc57886a320d629c44c38c8d06da44d465986c904622b945fd85070729008e52f8bbb0ad216ac18c8987063a0c6c32285d50b8618d45c7836f06da31dc89a8cb3132e41ac12a81930046156c36d8494932f0db4659836f18ee261c64686db1862265c0bd818718be0e045fd4997923e06cc4cb46db930e32340f88037090e2dfc2488cef0db6312c66e83c50a96011489b4b8f8ad216ac52f8bbb0632261c64683050baa170c31a8f8d199a42545c786a3178b2f140d98a96971f33342ea85c320d609644778b3d22662df6669832518bd1a6e2b6856b02f6061c62f8bfb0112042c01d8030862306242438c30860b0c1434d8a5f0ad216ac5dd819319de1b0c5dd83108eb743d452f43118ad215ac27184db076633942e585d3179e2e3c1cd854f0ab610cc5be43058d36297c2b48f69060a0c442d581931f2e15ac3ad8077222f140c1cb475b8eb643be2488c308eb7140c3ad4f978d3643d23adcf9718be42e45fd818d030e1d6a7cbc18302f61d6e666836f18ed0c4618883051ed21a6c52f85690ada15ac2d581931f2e43bc281875b038543be34d913d21dd23a61ad81c086230c1434d86470ada15ac31a819306220b7c16e835b0a0607043adc07d072d0c46248830594be1b0c1828319056e3da434d82e521f633746608193078a055418885390eb61ec426c430594be0c144744f9796fe44fa474c6c317850c167b4869b060a))) (q (q (ReplayFast.packedGroup 6 0x1be463691710296046415b898719060afc66281330e770db46544133806a31b40a580df22e23e6a05ec0150e4200d466b8133017a32542b8873b19522aac636814b199e07ac02386dd0e7a097c1464aab8e7632a405e8c95199e097c2e585d504f6335c32385c30c6a0dbc662832f0d4618845608aab068a248a564c36f19891d462b6822d046242b4641473b8e761d42528c55303a11cee39d8c0b14a22fc404080150e4202f464a8571008e04cc66b8fbf006a052c56481871906028c0f486dd0e361bc405c8441032d29461b6856d0a86320c05e8c95002a1c8437c8cc5057e1b8c11691270112315407f81830232052c3a8473b802a1c8405e8c950ae21be40258a5119060dcc636814b0e7600ec0438f7f01f602a466282bf0312046239dc0bd192a0054390857114a2320c5f8873b06da3312528c04b041600547df856d007e261c0e08543059a0adc1168bf1198a06348619199028631548858c408e7708d4371457199ae15b407180d701ba32a46058bf10152150c58a8cc5190608b437140bd8266335c1008f89017a038c06b8ca904e2302a099c3b9026502f605e88d705ee31040a182011f12097458f80350dba3e6439e87091da20a3465440bd84023e2412e856d0ae21c24379873b195209c460587c7017a2fc420884150a86335464190b503ea337239dc56903f218362d58cdc802b1c1400a8571979e235a22bcc410ad215ac1dc8133229e33741e08cd50766125c26741338ad204ca21dc0d10f8d00566678c95002a310438282ef2359005600a8cce8267400c8c24015826632542ea8647002a097c65482d700460dac1b4836d065e279a16bc63b03af172c3574015992a1cec0eb8ca903d6005466b828d81c618841464015992a172c0ad81330c7615a435780230d52336c00a8cfd19b900565ea87290efa15ac2b88cd50af2183400a92230741075e31d85cb03ae1abc01141d7992a1ca438c85d50c8e15a42b586a919b60dcc1b68c6d198a0cbc0a5818915f60b5c8a7857103ae337216bccd701c2115a0ebccd50af2075c1b389fc8267325431d85cb1ed2333c0998a7483a3336c667863b0b962942099cccf05ca1ca42b481d100b6052c0a78c6d19b210ec8e88cd5004a04cc3838cdc826704cc2bc8c0b03ae039c87841d1999e0b9439480350ada3ecc57d82d719ba2f545d381d1034a320c01f8987040e07041669017198a403c60580d501a23f6a807c04d0ad215ac8858c55064a27f42bc8cd5085e12ec1db41d1a20a07540e88c0b0af20974065842f19a90b5e7d98ccf02b6013417280470e52083c8078c83034a44140e88c0b04ba097c0628ca90032021c1698bf107720b5c36c500f841e15b401f807f214a0ee466b86d901ba038c7edcbf10a8632a257dc56d00ae07a40f581ef190632a466e82450a86453c57d8bf09f6715a403b8fb303de1c9a7d9c0cf00ee011c2b486d917aa1c9a7b4c63b0c8e0c227a1c4970ad215ac24f84a319b2425c66a4ed1841615a42b681e1179f0bdc17291ad18812e9e02381ef0db12c7e0238045192a0bdc6204afb998a063438c84570ea30dcc6364727a006337222bc191229a0672002cc2705ca29f464a86470ad218d41858005178e073c64182df057a24c218acbcf15f60c2c0e4863b0c8e43ec1808cdd0ad22c4c187c1af161d0b5e06e80d119ae302c02582d6800b07b4023856d061e00f47688bcf15f63d0c18a8c6d01e6057c5d38f69163e0c4c62087510eae1c0c39381d1000a06947cc8c83040a150c5f880d11816012c0478fb300fe315466c83d108ae335218ac30f179e3d0c57d8ed103da011c2b683150ea21d5c39381d1000a06947cc8c8301b2150c5f84f69861e055c0268bcf1e862bec01e81ed01e62e9c58f831305ae1d4466e872703a2075c0d285791906335410290cc9e8705545dec48719b12c7e66b830b0c8e15b431a8bbd056e2c7c06e80d717e2302c2a180a905b53b4618581c90ad22bec6498c4121660bb47688cdd161e165c5894ed1877238e2649c3b917aa38e466e430f86162f1c5e7830e98f32bec18b4c3f8b2a33725eac3b922ca0f045e8c69b19a92f3e1748cce978f191c31a824505ba465a187cc27029a07b464181a5057a07443938751061d2ef60f69197190606940e887270ea22ef46368ba7178e309c0a6830e978f465c6418bbd18da2e9c0f681a503a21c9c3a88b7f1882051c5e0cafb06252ef666b80e102a2320c0d2918703da011c0e887270ea21b448c28b3d06292e9e15b919719060ae45d2c37119892bee57d8b3d9c720f843428cd8963f335c0f6804706261d443ab872703a200140d28f99190646141de803f040a3d0c66a4b15810e449a57dc68319b902a604380a8959309143998cc5045a062c05046ef810215a42b586ef23fa335c208841904223352561c2350b5129d666d8a518d6a1aa401149bf81a6037c6034811902221d652d86bf1749204635e86c1174d1fbe7f28bbd17811d6e10190a4835f16542c98a5a804743ec01188750eb629d44df8a050fde20442b48a5913ca29440d78afb0b26297a4dfc56d0eb6191c2ea832f06a6071453a81af13ca29444df81b318fa0c345314a8d8096013c14148118b9617542b48f35232e09ea3add0fb035e21d42b4856d00461d6c0f28a751ed22b223adc1af0046172c2ea86470ad2) (ReplayFast.packedGroup 6 0x6d42d58cdd0d7e09de2b491688373040c7bf41b5a1ee008a099c15f0345023e025808e8257125c24d8cd5024f15a42b58f36804303b47e0401582a62ef2002c005002a00841bd400594a200145f880ed022e191431a81a30017059c24a4005802a002c0028021030231540c38c6d024e04ac64a818d198a32a465c863b0b9617543238ccf04f60c0412f82e915461abc01186a90d76336c55383551b2d04ae81980838b9617542b4856d03c23e248838082824f002c002818718da008465480151972157c2ae8cd719b218843428a5a810718ec32381a302b20c0a010c00b000a00845f88187031a2e946364021802a32e42b4856d01de020c18a8c9503fe07840108ccf227e0f040ac8cd70266068a041c00b000a31b48b881890f7a3312010c021002a32e408b8bc719060af4005814d006a15a42b681ff03c20b9489f8c931f321d5c5e04021808e010c17c400b802a32e408b81f703e632a45e38c82800b008466b8015197205340028c4101fa020c5f8812702321bf4005872301c615c46548c95227e29f2093c015197215b415b82bd0576320c662824d0389020e0028c4101fa01140108cd7002a32e40a68117006a15b406e800b02320adc15e8c83178e45440e28ca919ba4614116861f051d002e07e804519ae005465c814d006a15a42b586f70dfa1c0c7cc83b9230a0ef466a83b3092e04ac17282ed0f823252002c02119ae005465c814d022e00d432385690c6a013409382770eae1bf41e0800b1816010c36c87210106320c16f82bd0dea046462a80fb002606d40dc820917e208c46548931000a0c4c59e8c3e841315b42b5803b0f21020e0108cd7078200d40938015197205340058c0b00861b647df82770dfa013408b85cb0baa15b42b5803f178e32a404182b7023203ec00780ff006231540448bf1014208b4104848b19ba325413e861f04c2248a041c015022e2f1c65480431972053401a856d05c645440e28c9519ba08b4145400b8042335c1e082770dfa049c02680151972053401a856d071e32a40058c83007e442c62a80ff02320adc15d82e322a207146628c9519ba08b41268ba717e23efc041400b84ee1bf41c78ca90042335c1e08127009a005465c814d006a0af437a811918aa002c009910b0db200ec3908bf1046206d21c7c04d002a32e40a68117178e320c15e86f50232315407d910b00da0e3c88a81368783005465c80cf01c6035c06e8ca918162fc418a8087192a09c406242778042335c391827701c6035c2b88ca905f3302c64a827983fe09c47c44277806a008466b8127002a32e40a68f99008e32540058015197209dc1718c83057a205a13bc1170c8e15a431a82b705be1dac1728f34824f0ee41e483bd17a23362010c12718aa03fc00a8cb9029a008415b81190dfe1d6408b86470c6a0b7c22b85690ed60b9479a8c952356333a010c12718aa03fc00a8cb9029a008408c86ff0eb2115c63c82791906049c62a80ff002a32e40a6802102321bf43748ca904ee2fc4118808284ef09dc144c407072909de13c8c83024e315407f80151972053401081190dfe1d6437e872308ae15a411681bb0b52325449882770eb6337213bc0151972053413b4279824e315407f80151972053401081190dfe1d6422b915119ba1a0c18b40838106036c0504021824e315400a8cb908ae053408b80350c76191432386410ad215b42b58635057a0aec6418cc5007e2f1c0e1915100420714171824d195201f466e822d192a2fc406d804723321b9c36e90d117aa33548b18fea824f005465c8127056e0af464191510781049e00a81170c8e18d41c08bf1024e320c16f8279198a160c11a890a84f3005408b86470c6a049c16f838104f231b41b88c8317e217542e18ca904aa08c4485412784f231b41c08bf10b02005465c8457029a00d42b4856d024e45440e282e319ba08b464a90c3008e1b644988597125d049e00a8647022e18d416e827918da32e417c8c410512049a17cc0f502b20be22c0c0151972036c0688ca918160c5464a8271224109e600a8cb9029a045c13c80df01b2034c6548bf118162f1c01d87bd00960fec8858cb519b631047a1874484f3005465c814d04f2065222bc56903ce07ec66e83df0b5d0a262b4856d05ca3cd464a82ed1882042c09b807911d109e600a8cb9029a045c01a85690e321c6c38e86f90eaa1cfc05e8c83178e32a40fb8279056e046418b800b0d061b7466e83b91ea109e600a8cb9022e2f1c65481f7029a00d42b4856d0ad645440e282e3038633741168c9500fa43441448cd504c20ec42128c0a817b1c6437c8382802b02f48a7827918da00541e0c99319b909e605e80f5199e3f04099c63b0b96156453a4015802a02f40c3838117e1005613c8c6d002a3efc62a813317e206041e0837319510f0606d8751233109e662a813317e200547df814b0b021cf43a8873b198904ce62a80ff155602f400a86f904f231b48b8814b02320adc4c38c83078204cc0fa914f19b90f0605e85690ad60ee402c914f19ba2f541e0845719aa1c241d886f3082210948518c0a9557011c58f88d7192909e61b98ca904f22b2439ec0ff002a1be40c18119056e0afc4c38c8284f3059405e80f100760054390814f0286336462083dd1e9209e464a820719060dbc662822f0dc504ce62a80ff002a)) (q (ReplayFast.packedGroup 6 0x20a0e8c5cb0ba615a42b5848f079e20040f48438829f020405980030b96174c2b48399029e43ec8a2843719d6020e4b4808312cd06c617b88d6829f020421f85d30732172c0598437029e000c241856b03620f6c1cb8503229225920d8c56912d2259c0418c76829f174c1cc85cb016610fc21b80810006053c076863b0b96102c4ac80b120d625bc0d885530d6a008c35b896c83632594226896a829f000c04085d30732172c059843f086e18ec0a784830362154c27a86af0a6d06c631d86450982115c26c8960829f000c1cc85d30b9602cc21f8437103601047f384910c76191431a86470c823fac0a7891301f6035c021848303622fdc0e884f7098233b44b189610a3a00520e8c1590ada474c2a9903301e607046578231191106c600184830362154c2a389648363244c4b383990c7619142b684c112c2126c61791e103ce06c40e08c8a829f174c2e584371036000c0208fe712ce41ac4b785e70caa053c0e8877910061a7419c81210b0507464b3906b12de19542f3856903a225a20a7c96720d625bc32a85e70ad225a40a783390d3a20147da81d1810615ca0a7c5d50c8e170c31a858304ae0dcc16e40838b2625aa040c0030102020c0e8814e883f0d445bf41d185f2120c24881d10395053e5f18491153d020e0408003029e124404143c1a2a643da041c003016614ec298841f0ba645142e58437008218ec32286470c8215ac31a85810782154c0418feb00d20e5c27f84588783000c8a284830b0a06045fb8bf507822fe22c2c003228a120c6158c2f185a0f0620a83c0810702cc2c2841f06e2056431d8647206604f41b780830601107e2e991450b9614ec21b84830c7619142b584c10aa63e3c1cb82d7083d16162c2818303022fb22c2cbdb030a308a2c0cbf3030230a229dd1450082172c2e986450c8e15a4028848f10023f9c21c849109760452298c003228a3164059856b18ae105429883970a0613fc62b85d3000645142e58437090618ec322853b09821abc20f453b8006451462c848318b60f042998c5c8783126c29d83c08a63315c2e98003228a172c21b848318b618ec322807700f616148e984c118ba126c1e0440589421a9a0a7c0030ad6053c1e7840b072d053e040814f080a000a22cc6af0a61053e001814f0ba60be42e580b3086e191c31a863b0c8a13dc00180ed0b96120c20584c1016241ac35a85810045053e32386350c76191427b82f901da31746718ce90b2e332c2488c2f006a120c20581d119da02c4678814f20d60934124850b191632c429c81f10c3e11622cbc183092230ba2b8c49118551016205856b072e01ec07691d285f315ac1eb8404810302042b882f88b033f947d845718166000c2e585d30ad2451421c848f0ae200160028ce9082a338a2b8c003090615a424786450c76130422b84d9078218ec2e586b500461b045b143c196ba14141e044d989b231221e0c5d50c8e2d9c1e0834506720cbc59344d989b2126c24f8c4289b333842518c4688af056483c43c18ad22d7c5b08b670bce195434e88051f6a06bc2b942f9810202cc001863b0b96174c322856918ea451421c8c71091e105c637848318e645d4260849b0ac62d72145c56b0112102c8128f6a8277013408582088103000c8a280030ad215ac040813b091e0f3c40081e9872e149429781cd8a1216f209dc0b30b96174c21b855302760564085813709ea41dc29b413b8c76191424184c709ea154c29940b981da068a040c003090631c406b81b5183202cc00185cb0ba619142b4856b0c6a31cc0a7813b082210dc1e78801072e125c25d911b186a2f8c07e8081215202e209dcc7118e606d409d80030c7619142b4848f18de10540e682090216131c61a84a116be2d840e8805d18ed0746322856b0c6a0f6c68e41cd98e215a4001848f18de10540da8c190ad62f8c0c681cd23260e5c281914903962dcc5ba85910bce19547ea869c839b0f6c0e5cc7718e602ec63841b58922000a09dcc7118e602cc2e585d3009a014418a8c35086e2294637412da08a131a095c15f1fb101762ca8b64802b1ad40114005882e106466f4003836a000c5288c6c800700146138569090e336400183cd0c19000e0028c27027631542438cd9011e302c00a81b50a72000c66b85510702336c5f8812b0dde1bc43d584d080070014613813b18aa121c00a843f000a309c0478c0b01a633640c881b50ac60174620800305f2337405dc681071d000e0028c27011e302c09687a701761c0c0018128825b33640da853909a102ee02185690ada1e9c3d686ed0e063e64096812903ce0b9400781e1016e072c64a405d800a309c0478c0b008606d429c85690ada01340ab90792266125c25d8bf100ba335401987a7082a1b7c3bd86ed074602ec0f3825d039a077c64a413b802a06d429c8005184e07442a8854f19ae33641e480e105160f0465c8aab02c245f4641918708ae31040818b7f059e1344662849702fe04ec5c282f703d1115e14581b50a721364268868105f233721e0ccd919ae0f240da85390d0a13621c7c61b14b50a2e0da8539051501760da85390ad2017426886850d020ee43938cb8802b001400a8c26862b18ec322804d00a2131a189c04b20910be62b4856b092e12849188cd4851f0f74273428b8f5644aa0f4c1e9192906d616b85690046) (ReplayFast.packedGroup 6 0xb741c1839700f601dc1d180a10102054c14591f9015600940178035074a1b7c62b8497094204e4619402f82a630a460b8bfd005e0f9c3784383874602040a98003228a0f2461580350dbd0b7600191450102126c8fc898a80c3000c8a280810706000c8a290a1001e028408f82dd074602040a9830b07b61354201853b0db201847df879f097615c42488c288ae3451424884111856305c22d84150c3e2ff47d18c1e8a770e8c04081530616100c030879f0a75135600191450922102c6158c29082a47e45fe43db80064514850800f0142047c1d1808102a600d403086dd0f3e1c6c26a853b08161b7c7dc83c908b616641ed453b8006451490b8bf489ab02040cec187033912ee0be9206880700d401b80330caa2f6a1d1c5af0362456a16ec08102a6000c8a282dd07460f24229879907cf1eac1f343c9892e02040a98003228a337c02484a1188a056c83c8c590ae20e960bd84028747000c8a280810707033c24d898b010e3daa16ec15309a21e9c3bd82dd01c2037c24d8cdf195a0e8c13c916c85bb13443d683c90eda337a08fc003228a02042b4856b091e0f3c4008411072e125c24883f70816140c16e898b023d0b76001856b079e0e5c2058491228a02048b98549183a1b2c5fa411f82a613441e487b117ea30ac0198187103e0182050c08102a6000c8a285690ad633ac8bd80e10142123c1e7880108220e5c24b83f7079102860408153000645148bd80a117f633ac07090a119ca012401986d90df2003c24886df1862125c22c86cf02b603ec09c40a199ca01240408003228a33ac070917b02a642842488c31006a0b72007c003228a4284040856b0b2e0284007811f19de33ac5fd917b01c212442058c31072e00d41e78ce500920b7636f86d908b21be409d90e718bd047e00180a1001e02042cb9145214215ac248811f197e32f45f58c210a9203842058035072e0f3c65d80490dbe1b6425086f9187a439c09d8c4e823f000c8a284910706028400780810b2e428416e80030922451404083a519ce30b45fb80e10516047c36c921923710e960018491228a02040c88687074a152460e8bf508160a2c8fc916f2372126c201c0ff23450e960018491228a020408f8a4301c2126c28191f917e90e0e2b48035185a1a1c35d42dd80060284007856900860b7434388cf035e235216ecbf71822102c8fc411f8102000c36c80610df21ec41d28c2d17ee439c1458c5a8143047c0fc81fb03ea327c0508c7c823f33040fb81f319663234050c491178d003e007808101b2000c8a290a10142047c24887891861047e0408003030e43ba050c0810006047c050818709223082050c003228a047c007808101b200cc2cb90a1014232ec0248b84823f003c040859700064514850811f05ba124461642dd8102036401980030ad61a1c52182dd09223ee40248c28823f02040c38992814315ac1e783970a062612007c0810b2e000c8a290a10ad245cc8bd81b5183a135465f81fb001e338440084bb0e1a311a007c1fb0102061c06c80330ada012486886d90dce1be4367811f0706003c15b8c890806028226ac081000645148bd81b5183a061c8b9853901b200cc2cb90a10082152465e868703f614ec27a86cb19be012436c80610df21ec42e585d300be13546228497009a442c21b85328d9702040018569100212ec3868c448a7702040c38003228a45cc06c80990ad246e43658cdf091e10bc29d46cb81fe491235dc8d3035e232a353c1f903e207dc646917d19811a761078f9c8cab2f948be8bea8c1b3e643d683e6837301340dc43c98792114c7db84d08bcf037c06c8be88b63054c0a28c468b5f01240238c968b2f054c2c2c151197d160e0f38f891fad126e07091b488b333bc8e08ce488af32445668cb687b715a45a88b530b3e2d2a0e5c941091225320a7c1010d4d03966358c6104f2318c0d280fb010e039460c863b0c8a17543238635186a045418482ef0f7a43cc63482e1065e1bdc38f82bf0dc604641a08aca81030204001814f228a072a0e8c20f1ea9072e87d84830395053e001814f07b643ec241863b0b9619142b581d101ce115c24d8f8f034610bc1cb815909fe131c357853488af120c0e8863b0b96174c3228457098210cc7c7845887b7000c0a784830b96000c1ed863b0aa61ad401185050ba619142b584f90a060e5c1e784c10b050f6e2b583db222d160e21981e88b03186c89a457381da0c1a298c5471485126e073863b0ad6032c7c7839709fe3ccc29b427784ee290a22cc63b0b961ad4011856b072e3d3427f81e888af039c31d86450ad2200426282f982b2068a16ec3cf222d080e52d86b9171907a62b487ef1fca3ec46768cf10d0206bc5e641d1982a304405d8c0e81071a0452d40818102020c001814f0ad2104424785ab132633ac20a8ce4829f4514001412b882214647b140b3882214645b440a38ab204aa041c0810006053c0418c6f03a215ac1e783970ad2200424780b30b96174c21c84bb186a102c1fb8be30146124437386fb183107462b58c6f079e0e5c1fb82f90d962f8a041c003228a02cc00185cb0ba615a404183db03a2123c40084390a4a40cc2d841d18ba6172c05984370006020c0e8800307b6431a0e8c0b30b96175410682031956325c13e82611241020e05985cb0ba6074421b8ce50ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x319463780a104f20dfc250916708a20e82059c0150a72002c06880dd001e172c2e98c71188a303c673855319d210cc02c80cf02323fd462c40158a72002c06880dd00b2000c1c586450ad215ac31a8127076e31146078ce7085e33a408c814f18b1002e0078be300162fcc00a80b317ea035c07d8bd88167158405940fb80162fcc00a80fb0a7201642b4856b02fe0f4c26d83b282ff000c1c58bf917ba191431a8bf702322f840a7c08f0929046624f814e81f7003c2a98be28167049c030c3d122a900560058bf30ad215ac00a8bf90166049c03083b68167002c5f9801517f2451c0078be30ad215ac7c783b122aa01862178bf501ae2f6200ac00b17e6003c5f180cf0c7619142868015060e131200ac63b0c8e19042b486351f1e0e1a005cbdd000618ec322839906fe00545ed80fd0016143425184cb016603ec08c8bd90832018208cc4a300060dfc0678ff50822018207dc4a30a1a000c1bf863b0c8a191c31a84f700c228a42888a268167003c5f1855d014746c4001400b802a003c5f18bf90016154c051400b80060e2c32286350015028e0078be3019e068a00acbdd002a12842438bf6802b000c1bf8bdd002a2fd406b8bd9011e2f8408080a317f2104c03040a3801e2f8c067805d82be474a00ac00f17c600545ec80d517d201740518bf880bb02845fd8bd9073218ec2e585d30c8a15a42868419099610f45af805d16c100560078be300060dfc1cc8bdd019e18ec2e586450c8e18d40478be10202018402d8bf9099613dc2af80b30029016e0af83d8801f0164067800301b2034c02d800f13162f64050827917f62f9c0da8bf306fe15e407d8bdd02322f84080817f07421d048af417f836a2fcc25184a117f22fdc214855521f1046600181b517e60dfc04783fb17b62fe42518fc5099d03ee06c800f00b6262c0508bfb01a62f6413c8be7036a2fcc2bc81190096442c07d4119800615a401f8119118503ee00780d900b6034c5ec827917ce262c0508bfb036a2fcc2bc85d50c8e15a45f080fb17da0cd44fe832517dd04662b78be481f7003c06c805b01a62f6413c8be7131602845fd81b517e615e4001824517ca15bc2b48a48801f016c07085d50c8e15b431a803b0a86003c24d80a9190e012c0438279198e326407d817f18b20cd408c81b905c230ac66882bf064a274a0bfc56d0a86321c8998c2b0dc608b41cf411981c2003c622805b093609e464c80a9198e18ec2ea864718b20cd40bf8cd106120bbc192893a81f70384007856d00b6150c643849b04f232640d2804b0076021c7bf80fb0152015438f87230dfa0464622810319a10466663803b027606e48c18c2b057e0462081c057019e0bbc879400f8ada016c2a180d3000602840078c15180615bc08181d51822084410e81b118121a1c526421d9822303431d864517fe131c2508a2a8423034c00781d51822040c606800300b6028460a856d0a86300c2b78569180a15e45dc80a10d0230520f3c68717710756069800f02063034001805b014230542b68543180615bc01d80cf0ad20f740ea8bff037630142bc88c502ee44fc60482ed161907561ee800301a6003c0818c0d06fe016c0508c150ada150c601856f00760164067804d02ba05dc03f8c0903fe30142bc81d50eee0e4a0eac1a500b2015c39587250f7e07548e4830d0b4906ee0278a7d02ee44fa030c05500b20182081c00300b60284069800f182a15b42a18c030ade033c028812707a2047c21181e701a6016c0078003014230542b68543180615bc09383d1023e108c2038c13092e015402c80570716191431a869b182214fc24a84d102ae040c09187af072a0adc392822d0375079e01d863b0c8a2ffc2628177227e302453e8c0505da27aa0dac425023d0676001838b112215e4182411f8ad215ac10840a187be38e2030c061025102061bf839c80c31c243bf839c80b7037c07089bf0bce32b4007c0870971000e0018483001d00be07f8770801f43ec040856d005e06d40078cef00c207e40fa8caf0a86047a007c1b5005e079c0078003228a428404085cb0baa170c2b4856d0ad6016c0fa80a108160e5c1e7819103be06c40ce89870382150c1668d42833b306c6438c37190a152407e8404832315b464785431fad028604081b5005e016c0fa800f03ce07e4050811f932645dc12287f7183502862ea85c30ada31ec5c7898680b706d4017805b00ae079c0078003228a02042b6917b186202844c381c1056e0b341168ccd0312047c91c8bfa823f06d46188081001e00bc001914522f602844c382cd199a06242b6856b0816150c1cb8c8f079e235c7e582f708b1028602b808100063f5c2c18c8d11ae09740f882e505ee32cc6258279235a3054384821d0de6317c3e3828b17f5018667781f5191100be0018491005e30b404091a7001e02841d18003228a339c07090a1074a316c030828b17ed01860178081000645148d38c2d19ce0384050803519de3384868871b00c20672050c0610102000c8a2802f19ce0384007830b214215a42b5848f079e10441cb84910a060fdc20591a7185a114c5fb8403030e1e6440f86dc80c3000c8a28819010100be0019145010206448a4800f00064514850811f0142020403083f705ba00bc1d181530616100c306402f80064514850800f023e15ac03083f70922) (q (ReplayFast.packedGroup 6 0x1af435b88d8836f053c87b814f0d7e1af445e414f836e239c46e814f0d921414460414f836e053c46e41d583661ff20ddc2331d2906de0dd8f33008301b401e804100e218c40db41d39b8e34f40c08e42837700f40208f331fe218c431e854f092906de31e867509ce12520dac54f0d6906c60fa83c70e1906960b68838833b341c6e0817d1b61053e0a788ec82ff1eec19d8730829f1b0c473411f854a0c6485d4119809e012c2ec85cf0505040e35e884e81f715bc128839081cb03a47c840bb879e0e1205ac033008645aa04ec61f07963fda02ec1ff05fd016e7e1819480b311fc246864a80af19dc7b94017847e405200ac6c912a1002e87d8017002a002c02b8c4501ae2ffc24e906b189615a4765827680af005c0078015186a002c0678003071618ec32286470c6a0e04203909120d6142c27b830700ba125200bc00f002a30d42af8015001e30d487d8c4b188a157405d8c46802b005400b855f0016005c1448017002a002c06780030716191431a840701560094183849500ae057c1ad812280af002c00b8407019e02ac01286470c6a191402b801500060e2c2b6849502be048c16d854306e9015e00b8015019e157c7e04055865e05d200bc017002a033c001838b0c8a18d424a805382ce04c200bc0150016005c0678053004a02ac2b484870a060b5c01185ab0781014e0af86470ada18d4009812300a6150c1b882da802f0054005801700260dcc029d195180e035c6564017a2fa005400580cf0baa00941b783730fd50056005800f019e000c31d86450baa191c2b6805900aa313400b8c7101ae038c6008c650096021c13c8013093a150c0548c63022a08b46308c69066a00542438c7300a6082c7aa81b718ee0f54635830918de131c19282ef09422bd2029cc69227e2df414c8acb068a249a00bc00f00b201546268101002e016c0054017801e3134005803b019e000c1c5856d0026300406a808518ca150c0508c61037a014c00b8051024e0f440308177227e0a644f540538ada150c001838b014206f453e8997044a27ec47e834518d2092414440178006003c637837f18ee014c02b803918c6459c0d280170d9a1e1439486eb016a074a02ac00f001601541c08c7080ab002c007805500ae15b407240598016003c02a80570ada016404e8c7101cb035c0718c0118ca004c047854301c90276005838100b3002c0078003071615b402c809d0026300406a8c650a8602840de8a4f20d60a22059c423023d0276005805900b7009425c4059801e3134005863b0baa191c63880d701c630046328279093a02a4631906b18d20cd4635830905de0c9457c4015801e318413c8c63034a0adc2d4871f020631aa009c03b0ada15ac189400b8016005404e801301b6003c63280cf0266028a009c00f00b6004c1728a7d06e630d463182ef18d5004e02d800b01a2003c009827906e63002009c05b0166028404e8061024e003c02a805900ae000c07d837318e6318c8b38c6f06fe12841d090c90f06004c8e740fb80b6003c1b98c3480b702cc050809d00c2049c00a800f019e44fc53e80fb00b60464633405ba27e29f40508061024e016c8a98569161e2c4c581819d08b104662b48c7318ee459c3438b1280b72f1c89f80a100c2049c8a98b0300b6136207dd13f14fa02840308127029e03ec39991531486463c83585691d96312a07dc56901f6311c62585750362079a07dc11901f5053e89f8a7d08ad0466001838b05da325c64e830509421a1c5c340618c76191403084c681f732fc1768c9a8167027400a800b01b6034406e800f18e231146078cad04f232641b98cbd227e0bb465e8ce70b8618d41b882d70d46008c34287a91635027600580db01ba003c0598c71195a0dcc07d83d30016037405980db195a034460782791932311465e913f05da38e4675809d0d060c3a07dc00b01ba02cc0078c7101b632b41b9912d0016036c06e8cad01a2303c13c918b013b002c06e80db195a0344607827919323114001838b0ba6170c2078569197a44fc1768afd013a2512059c015019e0f7423580030166002c06d80d1180e06d4655837f1876016420884291962128c1ce8fa50efa027437c805f090e307a059c0b302ce005400580d1019e000c2e185690c6a028408c81b517fe30541b9913f181229f460282ed01f6026c1028c030ade2c1c1b886a31d9503ee001803f01f6222208cc3730232028489f8a7d0aea053c0bf8c15181a15e4602414f94fa191c01f803d2176053c0ce86db11020dc48c6414f8c8e42ec01e803f193a44f466082ed10ed046605083dd0c8e15a408c8373227e053c0bf803f007a230c85d888b110644f40d8c003071615bc182913905da30da0bfc04b07ba18ec3228fbd21aa132c21490d2829f44fc001856917fe30546028c0905da2234586888b0ade3ef41028c028233000c2b482790376305401f88c301f715bc60140b387ba002c06d80d1001e033c001838b0ad23004632804b036a028413c8c6322ce02cc0bb803f037a230a059cc77186a15a4633913f05da1a0c5894015801600542ad80dd001e18ec2e58c710aae33a435a80230d52334200ac00b01ba003c31d8645002a131c2628525023e154c63840158016003c00a80b3023203ec2af8c348233157c63940fb8a72036c068800f00aa0164001855f1802) (ReplayFast.packedGroup 6 0x127c2a48a46825714e4095446188c2117c03f45499f2a28d20ddd123037608bc11a8d52837706ec6a2414f850e053a29fc51d0a3e258229dc5050345145e226844112d5143e4c4895b0886259226ac565023d134611a84cb8ade26d225ec07700fa0a6a25dc9ef06d627220f3c1e7164a2cba0f3c1e71646111c59044b7896e188430e8e6c896f394c30d8e548947187476e44a18546085c1a08402823f0d0408f449f893e28f42878a32893f145c2898a268937291c52f844d1429123e2e485c1151912364e8836b138111fe1b389ce87270da41b289f485a70d5423f412b8256144c50c417985a647d40bc411f842e17bc08f42a98ade0f1c84e41c19d3e3b8c15e8de8836f0aa40e0401b8a0a1f941ab801b15ca2bb43648af083671b24585401b86b214043f28355093e006c5cb8b9f13060d1c2478b9a80371f9400d8bc30fca2efc3f285050935006e250849f056e1f941aa81b30a0a142400d8b5b134a44943fd81c50ff9006e14f830d00362ed4246898e80370c3432c8565053e1b245ab89a1036e0d1c1c98b8b003616442ca874717961e2c8348f2d16f512863f284a309422c42251c49f0fca17ac28284a1163a2c2c2848b0112960fa458c809f0b3e11343dd878d07f9128688985c90e71127e3f28a95093e1414543449f8fca1b24548449b8d922ea2247c59f0f761f2c3a4801b1fa62ada246c59f072511fe7f4911288fb2a443648a9488f301ec81144658d8e2bb222dc4db1485115e16681be88a70b3c5bf44518416081c10f444988620b6c15481dc85170a2c5bf443d8c42038c22d44338ace0e6c3964431854a0b6a04ec1f9013910be1ba820505b510a636090aa882707f478a440b850e05fa202c65b0929100e3ec816d08f90fee3478f8a87eb19b41cd86030a360fac23787930835006600c8dba837300640dc409b8032026a1f9c0191e410f9e00c8ed882ef00640bb422b803208aa1efc0190f010f6e00c909a87b300647f943d180323c7a1e4c0191f7900c600c803080ff006403f43c18d321a5c0ba43a5954a0dac1b48af687471a547c043a18c26182c0ef439da0b24312141c167050503ee0fa80fa87331a3c79743938cb216da017c17b005d05fe10b817e84730cec11c4391887e1602095c6a502550abe2b682ae85bb0d943a542c386760b0a138c0ff05b902061dd808081870fd406140e584e2039208dc67702350e261528f82870f11e41c443858a5a0fca09ac2b102690e0e32f902084d3197c13442db8cbe0b6a170c65f05c1093e345824e870317e43ef437f8bfa1122161c6590585096e2f1825a865700641f0820d1f790ca625b82fc864b0d341a48938821f0c24180810f17650c4e33c8f16861f1af452143058b82171c21b40ad894202b217bce2f082a38c216fc431085a176a16ec183235d065e32f82de82df05ec37a4085810a034c37b86f90dda1c3c38c90a302de14440cb429d895e40da0adc15b096e0bd409b813d097a440a145c2a505150a66208812b1ec6144451e428b8cfa41ba141cf8f09cd00be069802e817b05340c380bd1ec109de1e1803901c2054436c426b8d320a9c88e42518cca17f41cd8599047f15ec3e7841a847b0bfc82a8302844b1484513422181b212ea10ec3c307963c2a10cc035006633fa00dc29f061a006a108ca4713d20d9c4fc4037806e420a061c2270186025a0f3c44d08862ca20d2c5f3043e095c0d481c2829f08541a0823b0dae1d82037c67521b10066423801910a61b0c426406d8d8e01ae3618a42807b1b1c81e401980d60064282887f110a1b244434019807a197c00c8f670c7e01c2035c2b7003200f4036806f0cb61a8c2e0806b20ee0c82035c0190cb61a8c2f9806b029e01bc14d837480e33cec351401986ba0062020c18702f6348a01fc56f08c900ee10c826a80371964827401986be0ce401e87e50a0a053c036806b00de01c4280850900322054436887f10f2217443e81e710f608645e24019803600f43f280190a0205e428280410a12203c01d82a1043a084446688a3044222da01dc03b007e225c449889510be06cc04f81a51a3d084601e803b05420874112889f10ca22cc2f7809f02da2f7c1084225843a1a4401e8505029e1594112886f10c622742f581b3047a1cbc35786090c2222d43648b6a844b0874150816d065208843e18860844315942f48210843b053c10c821710b508460b683290ec61d94369862c836f1994389403d807a239c28288c10d92237208fc68f194900f601e8fe5023e236201ec11f007a3c94433403d836e00f446341b78a12228201ec8270bd615942808211042a181c34681b7116a0fa43e287b91d22221401e8898836f142428082150c0e1a340d98a17068e08f41f4872f036e11a41b487e08423053c438411f829e1af4439811f1fca1af4470411f843a08441b0865f0d7a0d7408f803d221e21a47b3888f1136228c14e836b194e20b210ec6c10d7a053c035806f05360d7c2f988cd1486467428384fd0aca177c11088a3105a22dc44d83e902da0caa108c6bd043a084435e8868843b0a1c46688870366087428488a2843b00fc01d8d41013e20b2108c35f1d99079e43d85e9110100f601e803f0cbe0d4479141b7807600fc44e889506aa1ff20a7c1b70422079c0a741b78a0a06da108c1b70a0a053c7f288e083cf))) (q (q (ReplayFast.packedGroup 6 0x3560fc80d48b27173c2e086ca8aab213c361885482bb153c3c887850a9e0764242848702ba067405884d7a0da1bba21bc6210dd510b651186c314410576243815c85f710b450840dd81ba187434d426f8c3a38ca11ed0590479057634a854f03b20bec3c485010d4214cc308815d04de18ec7e4415d8a9e1e24280853305f61df41b88285090a155421b815d06da0d541ae835f1f9a3eb438087910b26113c26b87610ee21db41758e0689af1bd4374818109ad139e034806509cd0bee2a7869503b21d942aa87790f121a8428085330c2239dc3c2879105f61dac164479191f61e3636489028f0b153c7c787848f13153c377442d8d86284a137c42d04dd1e162ab90d48aab0f742aa878388f2139a3c0cfad20060dea36fd0e70baf1b7c30e85d68e3f240c361890487eb23d438f88f911ee0fd447f477d84922c123bdc3dd08d91de62b4902707211dde6c7861d1b25187e36f861f0bad1b8625b82c90dc205ec30e8dfa872344d41c8861d19591b867298dd902f639f2164cf410dc109a616481aa82c709a40b147719bee061c6b2476b80821bdc30f874a8e8f1dac3a3474b8ec21d2c6dc40418ee201040be8d028e97061c69747239cc637c40c08d628e3f23d422188f28def1bdc38d8d0b02fa36d238dc17b030e34aa37bce411a76060437b41b79e9e06dc16c43ff87fe10e2316c6ed0e46110c50d4033807200cc38f43a1834e0e822a2c8fb0d8e24120fbc71b03ee3a3c0fa8ec682bb05743a5419d8c5a06742a28a8b1b511dc60208dac8edb34940c38dae8ed73b0c6b181871be11d9603e90e08ec305ec0be8d0e85972a7c5f18f9717b605ec5f0405980b20b2c0b1475b925a263419f894e8eb3268c4a9833f126910de8a384368eab23cc22688fa8387009c0e142598b86175412c47518b86175412b474b8d2a04e481b867722051d262e08fba8e8f3a0c6e4818d1a7d145e2cf85991695143e2878517088e25623a2cdc91a7e060472347419322266a1dac3d307691cfe0c08d3a82c7058c7fc473d8c26400239dce1f1dc60bbc7584731889e3bd2396c9e114020cec4dd460d8c1a290a36dc14b1f350ef690e86da857f0ef415f8deb057a3a82395cef51d520af46fd459b829a468a1dec2bf05760ae46e742bf9d36378415f8ee485e7012402380431b1506c6179864b0baa0ef206cc0d9036108762cd821d1e260eec78647238dda282a17dc3e10b6a0bec03c858e8e3707dc38d471f8e3e353a06cc0df01b106c606c80e301b634ea05ec1b11bf635bc05e8ea88e0f10d41e987228b4706f45dd89b48b43000c10f8be9194632cc2688c7a889f113c52685991491163e1e98fa0877b09fc7c442c582d21c1c16284ab0b1d08761de821c8b3716842d1859b1771164e4e889ed13ce26b44f5859302fd1ca63948eeb1c520bb475d47298e52388c1748e168e530bac1778eb4889f167c858423d8cee08f2225c44f0896282a393c4bd0b2e139a391c611087210d41f883b28e2700e4070871289a7037c0708ede83f3037c26940d589a6038c06a41f783f207c40fb871d1d391c7e6b4861f1acd1bde2438dc487970f2c37b471b8e361c7617181ea87970f0c1e58eda8e3707cc0fd8e968e270f0c5c2427d83e60af413e41b19c46378477a8ef11d3606c46ad4711809e07fc03f470f8e1a383415f8e1e8e1b0aec15e8e0e8dfb09cc0c946ef80da1bba373c6e714851bee027807e8def3b7c1e38ed68deb34ec30d8d3e88ff11fc55446ef94c21b2452246eb8c36387236ec20504160b6206ecd550c36354206cc0dd01b203846a840dd9a66037473e40d78dba36140688d3281a7034c06b86ea8ddb11342238a0681af037406b8cf28dd734ec0688d8681a7036407080d319f51ba6723861b1c81135e6e2861b1b91134e26b84d31b1d1b9e2cc8ba28dc339f430d8e7e8dbf376c30d8dd88dbb03640698cf6858b0f8427340f981f2239435e88ee81f33f9436188ea8183030407c427d829a0b12113c2271bfe09f206ac0d51b0d0f3e02883cf00fd1b6e0a581948db300d40fc80df029629a236bc23109951b3e06a80db19e51b3612f82631ae909de37c82768d3718846b7419383261a6c18745d78c4237ea02fc4e7092e133c844805e89670f4c259815d09cd10be1b982db0a86091c0139220863f0c7c21745c58d2e175c2e286930a161b2e2419034881f170c2e9840e83d71b2c36681f903d63ada366c6cb1d5607bc76346cb83da07ec0fb8eae8d770aec15f8e988d3714e436081928d1b026c1f0860e8d0f1b04521465983fe077232ac903013e26ea316c19d03161f8a306ca5b089a111c59f460b8cf2131a304c61d1c0d15160c1818519fd067669b819c8a8315042a245eb828a050c6de45e99a9637540c08e4e8bcf380c6cf81811a29178e24489a080e318fc31b835d00e1005600a89528bbf25e436489768bb31b244c042c7858e3d122dbc46f1ffe16b2120c0ef21b906fe2948fec828f051c07e82bb023906a612081a9037d10de2e985cb086d074602883d503a10a2e595828b208916a688191188b4b27bc1868a5a8b2f01e45db459188861c422c0cdb31c7e061c694426584ca1b822a2ce450a9a39aa2a0c5410a8a39022bdca370af305b44ff4575923e28122b8c07d08d900ee143803a8ac306040be8dc28a9323ec80389f8893f) (ReplayFast.packedGroup 6 0x36041308e4a81f71b346e982611aed038600183c70776339206fc30d05b9036600f801d02e60b2c40940d58096014421a40cfa126268205ec9ff06d22722042c513146d01665078441143d0026001838b230a31dc6758bfb18be00246254033806618ec2e586af019d00ce37780330a0214243be805906aa0dc406a848704e605d4042853f09361bda02cc0d901be12ac25684af0dde1a4c06a803306e21a7c740805909ba1424241877d055629b41b6835f01c218b422780bd1d150386102826881bf036437785010a6d036680280330dde14243be8501090e03541b6835f06ba0d5406c8f6f01be121c1b881750c5a1bda06fc5110a1e3a9c7798df91e321a0c13e40d989ba0aaa06bc3a90061035601983dd21be142401983dd0dfa44c201bc5fb0bf22962019c0d5006600dc1c88509010a118c139802281ab00cc31d85cb0d5e064a067c085004500de87d8033806e00cc8199066810f06cc58e40378066433c1bd40338066137c7ec8036810b1af4360845a806f00cc1ee90db006e118c13990690dfa1404243844f0a7e0d540ba84370082037c723403788e6121428484ff006e146433a8192806f142401b84b5095e1ac40c9403780660f7486d848707ee142424180cf01ae125c01b8085010d033e37e86de806f00dc06a4085886e00dc688405f8d92016e3608a628067121c23984850d3600cc25a84af0946016c8fc857300be0f04089405f8bae0b240a584b70c3e17d407f80850eaa1dda02dc4870bae00cc25984af096a120c26f8473090a1a6c06e805b060e033c07385c506de10d488186b105fa07ac2c682f3043a017c28c85010325017e25b862d01fe06042cd873080b7121c2eb803308e6121406c870100b60f047b882f506f5016e1de82c88067121c23984850d3600cc8fc85730592016c1e0817102263a041d184b1094610d409585010ddd00ce34d826f090e120c26f84dd092e037401980450bae050c02f8307019e039c1b784cf0e0a1c2438186f90de60fc415b81f70da20f2c22587770876098c30e8f06814b060425b405f8bae1c0402f40818ece298201bc219008a0b240408e7f1b7a17ac73c84cf078e1c243bf8037019e035c87c8411084a03ea01bce7f006e3e647388e7503de0b341718e728103038430e8dc91d0a133c38480a50efe362436f8411084a020474440fb810239ea070c61d1a7d037e30e8d3f0302372206ace0b0c3a3822043c101044205140ca87170e321c0c7df91f10251016e24b826f0c3e175c267870b0e0a1c943b9805b019e037c07084d301b203548fc849d010e3dac79e83f7045a3b5c07d86ce80b709bc24b805a886f010421b87710c3a1d8221bc18702fa18746dc42218c1210dc11041018eda051439381011a451c9e39387718c3a34ba3b6cd130c3a346a21bc14b1b3a18746d3426f886e09ba02dc0fd0296016a393c1450203040402dc05b02511c7652183e78d7a291a14cc3e7060504ae14c8f6302562892087c649021d17162ae85c488f71a3c23d42258a3e089202ec31b00b9115e0368bb087e3050c8804171822205c21d0c15f01710e1e103845683fb07f41d0423f87e20e1a071c603047d0276071809c8a3314640ba41138c96044c0b847078d82241a37ac50906be02c236fc0eb21f110e62e985cb087107de38e81f68a331a6482640a58e0a1c247df86f3014a0a1c21d45118dbe14444b8851312c51446288851913051b7e4c789650a3e25f231cc2611a9117d636f84b68a7f241c35e89028a2f18ec31c85f51e71128e77084a31e31139627286c70d82269a272c98f0d7226321d7c6151f9e0eba1d2c3a509ca2cec1b28b1c89cb0e9456344d789ae14fc4b1852112e5135e4bd89830a3625c20ecc51703b113362b585690ba6172c84c44078b82172413d41aba25206ac1804283840a0a0a1dacf5706050a0e0db81c685033cac80a8f8483b346245a7415d890e0ed4140815d0e4e03bc8c080b109ca138c1e8415d85020574808869503b22ddc31d90510e0e101c3b841d9876a0a040ae81d9050632841f083f589f205d2141c2810506076437a815d202213342d5861f07e907660ec84d701611bd6203876c88332cc419e8ae287c30d4c2e6428185020ed628485030ddd0a060ae8fed07c21c9c140815d0ef240441da84cd0a0a138c272855507ea10b417d83d108861bd404f8d6d19f610646b5472782ba3fc439384d7890a135a1fac3f509fa1c7a1f0c28307c20a0c0ae84cd0ee21c0480883f50a021c7a141c55d05050a061ee82808ef33fc440443bd877a12da304c6091c011b2e36586b08ee30f742ad87828d971acc31f907481af1b2c06b476d8ab6118a39fc76d02fa05ec682471b8e7e36d438d8e408e7f1cfc38d817d1a151cfe39f8dc48ed7078482c81de8e7b3eb42d547018e020b22137c26f1c351bd64dd86c31379057637a8d9702b91c0606e81870bad1bd62a786f487c33eb41f08d270f011bd63f286ee8dd7186c3108ed485870b0c51f432d90861b1c42a417181120cb40b844159cda360c20a8e688dd3278436189e28dcb3eb482c873c82bb153c0ae46e18d86240a2fac5f50486176a367ce970c363a4a020c0411c6d187e16484b70dc205ec30f42218dca0882365c0df0d9d05760ae869b8a121bba0fccd8303f23992133cdb9031a34ba0fcc2671c99)) (q (ReplayFast.packedGroup 6 0xb403a8b7f00c614dc29a84870b8a43041bd80f501ce0a640f0819b01fe037c2278a43074a3c1c2a38f08806b03c402c81750486073434a837b20663e3c17c83070346050420e846d09fe0d8c16b8fad047a16cc05289ef0746196c01a85a50aee17a42f386a1008a0bbc287861103c61fe416f825d04ea027439441e38aee179c17780450bd23eb411e86e503c61ca407d809d813a3ada287c5330cea11cc83d8fe089ff11b40ba83c70b6a029452d82a90d0a135220ec0f10b1a0dd20e6c24301e2016429b853506f640cc7c782f9060e073423685cf02ea16cc052851c8747029427f417d98e6316c0be8bf681e3016407883a0872b18c420e424382660dea078c35f034a40cc1be40998c2a109c05280bc80b305d42868099072a090c23d849d07460d8c287836f1f5a15c403a900901e21b947e68677218209cc357861f0bee14245078a41139226e451b85ef00b21dd22b8c3a308f6145e37a83628a1f11ec1d183630b3a0dea249c16d147111ee79283a087470dd4010837887431bbc81f42438742090c23d8fa684872dfc1ca850f048615c47fe8fad0056009423b8107241636341d180ab201219dc18443a3814e0e8a200c6ef13910e8e249840103ae14cc7e486110a2d075e33a81d7074515c61d0837a8a1f0e841bc44ff94b60f7e2b886850a1d0e561ca859d0b790e561bc84ff06c611ec2c69181016202bc1ca8027004a022c0ba85370d261a841ef90c10c3e147652d851d148113fe1bc835f0b79043609c813d005604343e443c789fe0f1a2e7c4730b89171e15483dc8b8b0eb430543f380c20fcc10c41eb83d6292a2d2c5a513bd16ee2498f5703620c2225ac0251ffa12d22dbc6eb1e021874767459d8a12196c83690908b3741ac2f982e723d1163628483628b03196c34990310b860fcc190820b06f115fe10785b500f60c822bbcddf1ab2060472c45719bc61a046f342998cfa0a622b0c6bd0d0d129e28f8a4313c21b04253849b08fa12ac5ad45218c1a0afa28fc6c90d7a2ccc5c98a87169240ec11d451994b60aa428e907d1b9513ce279873b1c4e0bb475c443b8d821b2421d849a83a714645cd40df8d92037a0c3c18703a503fe52d80ff0a3b1afc5488b9b166e14662558b5681bf1af406f45118e961d12287c6831bf911ee284847a802f03bc00b44bd88e612f227fc4ff030a06346d744ff9a0a060c692426784ce060c0c28d0e89e71cec17582e91c25005e00b8e7688431984335842089e3367c6e882ef1bbd132e32484c683773c147528eff0376132a25ac0a3092a18cc8f4448982c242fa1d4c5d3075109f6244827d0969106e20d8d3087b7130c02883da884319a45894187830e34340be8db6830f061c0bd8d2c8837106c680817d1b55106e0c3817b1a410ffe17383fe8367108420d81b289cb0afc1a3833d089a29da26ace5f1abe06046f644d398a231a2267c6bb1b9a0ae46ef444195622acc55f8abd0882165439544bd96fe121c26244b589122b6a15ecded057a3a8a259ce611bde06046b044b1892612c200bc0ef002e43f20d6c67705fe0c0c0d6839c8963057c7fc44ad9bae35340c08e5080772ce45498a5b158a2c6c01d8bcc89570d0410b809f0bde3c9a253ca83172a07545a141b3868a06ca24dc5390b7a006c59b86c91675064e0c9834b068a2a62210c41b08422b5220dc347067a0d2c53d432588360c941a58a7088cb11945794497892e147c28e8b62892f2db42908b8088f702bc38a80b088d32bac577444b96aa1af45ac426587360992222cd171ab9106e5798347152d08ee10b823b0e5e1ecc23487f2823f0fa408f83410c4a106a21dcb5b152a2f0c26a8b9e88430cf41a08a6e883b18f424a441b8c52189c315844b09e10e6612a836286ff1adc5b2421b8b5a073c2bf40b78736180c336856708de146c1f5843b0f721edc3ca87d10f42107420d837f0aee12942538619088a1674210839908f61bc410d80b68877146c21d448986960d1456743978a120e5c202448588de199428d839b1e6216dc3dc87d10d0215da23fc1fd032d0c3e4c4830f131d093e2378567049d116e6c6830881c70e6c071444b8d2216ea21dc16d09e510de34086831dd90fc639f83f082c71a640b14425a30631a220ccc75185e061c5fc440f8b02158469c817b1a110fc66df8d35030238ea164c4b7059205f406e43efa0b616f21eece5b1bd206046ae43cba06216f21e3cd571bba060472b400d94861b9c00643c18a0216f2052c5d7014a03721dec33706c50ea634b85c70b9e0fbc73b4369a1d20dda1a4c0030716103a02cc6ed00b10d0e2a5853d1c890cee3ad84190eb60d141a58ad085fb255449b833b12390bd64a8899f06862462179c7071201033e27280ce859b17c44a842a98be229e41a38ad28443088452f427d867a2cb2137c68915ae0d145794269966a24cc4cf833f12a1098603b908a844327bc1b389fe817b02f452f421d88fe270a10cc479201215c419041f7897a437a0f5c1af1e3906ce1a68a6a832b0d0c1a489288327249454e8aae825304a4530417183ea0aa20a2ca5b0d7e2682094ca03091227ca089ca5b12a2178c4a340df96662b945858baf01be2aea080cfad047a442417f40ff976a2cbc2448b0881f703ec07f825f04c633d207fc63919f103ee07d818101fe097c1318d7e81ff) (ReplayFast.packedGroup 6 0x9640f380028423000c5f68c7f0dae333206dc00f18ca036c5f141fd8ada42b2014c029000502be8be80030716172c32285d50b86458407784b50a06094c05741e383c61dbc0f88c7c808f16c4023415582aa161463941f78092010c60641eb80060f0c1e28ce683cf31846348be309a231da0efc1df18e5079619b839882ab05540a98c6683c71dbc64f414999161aa46404005800a0894609404798e6052461a4045808e011461c41e1849a0e1a0efcbf7031633220e8c425230631340c18c18830b31442698be3030a31320e6c341047506c6034806308d906ae7ac843105fe19ec7b2409582ea02547ae418f86820d345014187863210c20c0ca431172165445d415b93de15a42b681e5027a0c420a0ca9516b62cec2558b9e827f005c1ae83a0827b27bc4ce89fe82730d1c4f140b1a12202c458290d6802f005c09ac3a10fca045a05fc39f203202fa08bc5bd022e006c52d86bf1481045e2de81018ac2006a07fc9f113d21b144f940fba2ee2f8c634818d183103d622d830281e3172c31d80eb8d5e16f206fc34b069a26aa06bc2ff1a8e077a060d0e3027e04e41bd90590b2d020e30e8082813b01cc3428ee880e71a0c3408ee6806b00d4080405b8a121dea02cc0df13dd010603d807d064100de0a5915c806b0c6c33b809c802f005c28083a0805b1a043428eee80530eec1e28ce0804f1a14298401980ea01e48ac401782ea0064013837306da082c00b819d1ffa05840148481005a007c01285350b0216f200bc019004e0db40778017006a02c41d08faf215e090201ac019004e0db41259031074100a65bf8ffd02c200ac08380d70641005e00c80ef004e0db429b8029016210342de86931f5e18d400b8615048100a600c802706da092c1e54027803205d4013802920663e3c1b880f305f20c1c01a83c7006e3eb4693823d08f60a6c799863107423ebc7b782d10b4a0104521818107bd010636489e1057e13942a382bc806f00d4014801906e2009c1428175006e16f42848f6f094e146201bc01900520dc41f74035805216741d0403189262802014c027003205d41bb802907e200c41d0835f006a00dc0c384af21020a7201bc1750d0a290c2a3871b0a12118c0fb84790a5e416409e403586ee00c401381750052103c1f881010b4a00d40c3803302b900d60ba86851486152c68882eb13e100c61bb80190b7a0d7c2de82850a1200dc28f805b148500a61bb801901de092428b40278032009c0798132804f2dfc01a810106ee00c41b18339022e142401b80290d92009a01bca4113fe28dc4dc84ab141d00d629a853708e62dfc1bb803106c6121c2e28019050a142428e80370a3e10ec521403186ee0d7c1d040298a9227e44d982c313b9009e0a08a1113e228040c78a38803305d402c8035003201cc1b7840f008200c47d680c10636420433e905904e61abc075835f1f0e3eb40ba840f0e36188452d80f10196033403b90c10052009c288876b1512464c20d90ff04be079c55c8ab509562ac2078c621081e272452082630a9a35ca075c5d10b8205d4020836304aa07f42d5841b0a22097c30e8ecb157103060188059003205d401a807306de010419c83a101821c6c284821881830c2c31089ef0182030c0c385471481030e3b2923481833eb47f780de8063016400c8175006a01cc1b782cb0082103c29b85350b7a1a4c34f815b01320c6c18e867d006203040758423084e11cc06184c703620b12060c04101821c6c31080bc806301040188fa9018741a4288861d03d500c62078099026a16f434980410e36188452d80bd018600c40c386810a8e144445f869d1fc100c62c784a909060ebc157823f009600c204cc22100be0842039c019006a01640ba819d1f8203d480490810cfa01cc7d686af218217043a480a514b60aa4391868109aa164c818850a80e7018c0ba819d01ce03d481985370b7a069413080a50132171a00cc03500b22dfc7fe802d0056007c0128477020e00641b7807300ea4024840867d01ae0c2429b85bd0d26142432d84870b0e0fcc0604073806a00641b783391ffa041c23b802b005a05845bf830b00b205d403986951f5a035c244832100fa0e84284865b0432075c16485331f920ecc4f7863b20721a8407882df042628b452089ff146e100c50740f1875e037a06bc31b210219f404ec39d061101ce01a801906de3ff423b8025003e00b45bf80590a6a16f4349835f0a12196c24383f300e612240e8905c80e705d4164851c803300d47fe8107003e05845bf837920663e3c19090810cfa0c2400c80730d2612c2039cffd00560584190810716fe0c241ce85bc806b01640ba80f1006a01d4039809d06ea0d8c34980d706f603d407382d70dca3eb486080a514b6142432d80ff1f9a08f409a8677035609cc2578329074606042f480fb1536110455c41818d061a1473781811ae103fe7d6833901fd035e02c8035013a018c0ba85370a6a0dec07a80e704c2029404c8a5b0aee1a0c6fb8d650302399204cc0a5013202f411080c304fe0ebc111813501ad027601a807300ea03c402c817516fe048c23b810706ea0ce41b185090cb6027479f90c106f603d407386e5047a03fc25b80dd0a921b240a0c655142103fe4f785a501bf272452982dd13fd027601a807301e20dd41b185090672048c23b80250056)))) (q (q (ReplayFast.packedGroup 6 0x7a2003c02f000a00dc05085510ab6157c29c8339048a0db40aa9153000e2dfc282835b06a22dfc0ab80f70b9618ec35a80230ad22cac11b845f0e220f643ed8fe50075001e0508003007215a40058061227e049c53e81f709b23f5c5c48007213d00de002802f0b9618ec2a886b50046156c2af8539000600e41c585d50b8615a431a85ab006e036c01f86a304ae0df48be85a10b4601547f286a701a602046778bfb078a054c119886b170900fe282855b0b9618ec2a886b50ad216ac011803f09f6117411b81e8807f15a42d5855b0abe154401b85cb0c761ad401f915302aa036c0118539000600e402382d503c63f943f7844b0102238c1c6818e808f172c31d86b500462dfc25e812709b2080a01fc5d50c8e170c0f240378baa170c144803704a645f41be4037851212e401285690b5618ec8f6915314b60d6c5bf84bd024e113c22c8a2e805f00142ad80a2800b0014243802f000a00dc2e5912d0c7606d42a7855d004600fc4c9804599e21aa46694037805e18ec2e58005036a153c2ae80231fca00dc01fc4190d523f7a01bc5690b560e44282899e805f001424380050b8618d401786a30c76172c0da80230c8e15b401b854305c200fc65a8fe508d100fe002863b0b9606d401780370ada150c32382e1225a03bc2a7855d0ba6082c0bb923509c243b431d8569007e08241cf82910fe900fe31d86450c8e18d427b81d11326135c6784037805e00142ae863b0b9606d42e1837d0ad216ac1c886350d46008c2ea8647006e07f4170805504d20cd47c680be806f0014017855d0c76172c0da85c306fa05a42b485ab0722008c2a785d50ada15ac1298987040e0adc18c8f5b007e04ec1048045006e47e485c843900ee136c27c8497076208641108c750312332a01bc5690b9616ac0c8822d0722000c1c591850c7606d4011854f0aba00e42e984fb014e47d404d84e121da2de424b8c75006e32c201fc5d50c8e0cd40e88112805f001424385d50c8e00bc122877d0f7a09241b681970a0e0ef2017c0050aba0dec00290fb0722000c1c591850b9618ec0da855d0a7217542b4856d03c200bc24e827f1b1a160c8bc803f0a06328201fc5d50c8e0cdc05e8c6b184a314c0bd814a805f0d6c1a9802f041200fc8048503217100fe2e5863b0baa15a418d87f504fe47e427d8174805f001487d83910b9618ec0da80230a9e157429c86450c8e18d427b84db0a06133424b91f9044231d462e802f182500660fe8f4e80271adc0114009800600e40078b84800b14142ea80050012006405184f9002641147c6817480272dfc0dc863b0ba617543238097208a0c6404782790601002600480a3002600fc082878f09f2025201fc0090aa6001405180130c8a18ec26285cb0d6a008c2ea86470ad215ac19a803f01961ccc1b9830305b6011c0d987590396454c91884d8808f172c31d86b5008e008a065c5cb0c761ad40118569044a16ac8be85a1072207640a48fe5045e2a3a01fc5d50026191c19a863b0b961ad42b4875104b245f489f82910b56056c8a983a519a6186c66840058012191c00c800501462dfc065842f007d015611187ee808f332c3548cc2800b006400485d50c8e00143a184fb00a9001600485530c8a18ec2628019000a032c0af80468197140c848404780060e2c2b4856b0b5600fc1e8829107c6468421c83b6807f17542e1917f04490066004801386de0dc411240058c8a18ec26285cb0d6a008c2e986470ad215ac5568115002610e41db84d9000a0dfc5b34009807e0024051904500322dfc0478733030d00662b1803f0012006405190450ea209648be80cb025e365a01fc0190692002429c8003014603a40be8733007e43ec4c981d919d62fec646823507f2244201fc0e90e66011c0ef90fb0006079c0ec818b17ea2fec5f281f5007d07661a48003071615a45eb8223199a07645a6417d808e002c0f58003007218ec2ea86470b8615a42b6825922fa3d2c022817d21f6454c0f78993031f3ee4677417d808a011c00581eb000600e40ef90fb22a607bc7dc40e9808e002c0f58003007217542e1856904ae08942d5917d0722079c2d082110d4e034c4148b8481a715a42d581df0316020c5fd40af9fca1af44d140198012028c2b6801916fe41140478543030d023e5bf8319044900660519133001214e42b6800b008e00642a180e90012028c89980af0baa191c19a863b0b960c6435780231fca04a200cc5d50c8e0cd42e18569044a16ac8be839104a600644c982f5199900662b485ab1372292c0c78222801314e42b18019014608ec1b681550012023c069817d083e365a0bec24501d344fc53e804503d6000c01c85690b56454c7eb8a5b1f72339c30d8cee801300642b180a304760db406582450a7215a42d591530011032e2e985d50372411404b80e9222a3f1c06540098ad216ac0aa81eb000600e4005913f14fa01147eb8fb9001205f44c9423b8baa191c2e1822503cb45f416791eb03c900660518503003108962b485ab0722444200cc63b0b96191432085690efa47e42d5839114b6454c167816108a6458400c85bb2011088e0018c7f0ade33320f7c22303f607bc6484223998207b464e414b800600e40a54221983e30c4617861d092d052e007814b170908666788c751962338c36c8c2e83ef07dc13c85ae83cf) (q (ReplayFast.packedGroup 6 0x3fbc05380a90a1a10cc057852d0bb102be364896c815314344c4897512fa10cc2968964814f3fc42868fef09fa43ac4b9897f0866258a051c5ef1fe214347f78217014602a4053846f11ed02a630185f912d606fc4c440a78ace0fec3dc84ea81470fa47f785670d22028c52d89790bf23dd2051c6c9120100563f280150a0a253a00ac7e50029028618c81aa813b1264224404f809e0bf204dc54f0069025e10e83931409024e31b8300807f024c01f40358a0a00d2030c0610c2e073201ac019001f13e401a8097001e004c2a89011013628ec4288a5d1406295c51180b700de28c204dc5510a06026a01ac097001e004c2818551202201bc01a809b8d6218f431887dd208e1b2c6ca8f472286125204bc00f0aa23fb4009408f82da280a001c00302c501f6001822680f7000c2d4407780060a2a039c0031ebd011600190708087000c828403f8006176a014c0030c95003e2818029001e158c48284f90dc2296c022897e8053008c007c013001e149c2b1400f8ac6004c01485290a1a13e47d68a3b14ae29740078a31144629841f582508053004c014852909f23eb401ac0770d8610b4500884b147228bc05b8a548053004c27c8229006a004c0148fad0a52143427c838b00e600fc4f78043141d00fe361803f16de2d0c56f825b1efa402a039c50d2026084c0398077946e296c5168a1f090a294a039c68b0d860bec2168a2f08662952021c50d0bda01cc03b825b146e277c516834b008501de3c3878b0f66201480589db1eee2762039c5290332286450e89d70cda093a030c16d023d016e06f81391379003e0078a5c80ab0d441c1404f832a243c19f890a809300b421b8f08808f01cc04e8f0280733ff40838330805300a452e802914b613e401c897f0046158c022c5290a4e25ac4bb84851f5a266201cc02909f228dc0148a5b0c9e13e40098a0f0072158c28685271eda28b201cc34b068a277c01c89fe805300a438f40378c6e18fc25e8fe0805313e42b18029006e2e740228527008d011627c8037173a2d142b18b83008a011e35e8ba0808b14342948b7108860f941288fad173100de2b180370a4e004a01bc563002614a40098fad14c210b4518848514ad00d609782ad006a41fa009c037002500a601484f9008900d601a810b018101163618a3880531ae42b180290a4e004a021c65720c500a62b1850d09f2004c294804302ea00a47d6803e80530bec3618a2f085a2804014846f0b220d140b68e5d06b626ea021c50d1f5a00e401fc6c314221b0c1f4803f1eee28ba01fc6c30bc21a2c3dc86d3100e402c56c8ae915ba00ee3368264807316e41a880951fa100de7f28a5d0d7a2982017c3e50886038a014ca1108862882011c02314b6268435b899e804702bc87a40199206241436189008027298c4ab8a64801f288c2218a128017092c582400580f60012003c63d021d001603e868c8007000c0318065000e04c400280070006002603280630345001628280f1000e000c31d85cb0aa61ad407c8004800f000c031801d001241ac00384870a023ce406c400780060024003800b0b8618d4351813f001d002600180070012002e89d8051009e013431d86450ad2439427384d9115e229c45488ab0b2a46f48b34009800e004c001801d001212e40054013800620c441786c51041002e003800300ca018c03380690baa191c09f8185065e002a007c315227601440268569103a20bc41188250b2a1162005c4f502f1002600380032276002c09f800f090e00241bc400fa27601440268569062a4524453818108b1001e282800300a2013431d85cb0c8a001c872800f0ab6136435a88af002622c2007c003000e158c24384f90a06460406c40078006153c2aa8005862a44ec028804d0ad222b446488d1035e1162001c007000a000c31d85cb0b8615b400c906b0d6a008c87d9057038a0524022856f1021001e00385c30c6a1a8c00c400b8a8a264c4c4914b18ed0026323856d002e03ec2a182e0800f00241b88009048a001409f90fb000600e41c58569000e0db40058487016605540fb9153148626540de800f0a9633bc644874102e1002e004836d048a001409f90fb0006264c63b8ceb191a33048a5815103e600a2003c0070016002400280f700b6028a005c005027e43ec00480031326002c63b8ceb17f6452c1a483f912b5002e00180a90f7a09144c9836d186231dc6758c5f191a3054660816f008607cc13b40098032002c00285c30c6a43ec00486a28053207c38940098c76170c09f8993001231dc0af8cd306de415c660848716fe454c62583b505d62522004c99319661a9c0178487016633bc0148ce502a6152c0248008805f264c1c8914b1311006600280f0801700142e1863500160064351863b0b9604fc357802320d6170c2b4856d0b56264c1b79057038a44f449986bd1269006600585c30c6a1a8c0058005014604fc8359147000600e42e185690ada16ac4c980e1186232cc63b8ce5001e012482b81c5191a07c436d400b800e028c01780050ad216ac00580190ae61d4200cc6470ada00640e2402f800e0de2005c5d50c8e170c1708253002e264c6598ccd191a4254117890a800f001409f85452051001600280070abe0ddc00285c30c6a001c351802f006e02842e5863b0aa21ad4011855b02c2082c230823709f2) (ReplayFast.packedGroup 6 0x76102801c80670834019401f931201b400f40298cf60ac40144037802a1c1a00fc0bf131900162328ae48007196c00282d30005001628281008007000c00d8421003e141400287e51e3a296c1aa8509006e1ffc8928359038a1afc05880bf168e2a140ea8ae0806f296c00d860113de141425d86ab10161f4442c9064803f006c2828874800b00140428b90800b144c035400386aa196c002804b000608340ff80a88007001402586930cb611cc33c8029056a09ac1aa80450a1214143f2801f0e7217cc0568fe1006e000c1d68536815b19e405d80b7098e165c09b401f8d26196c00284730cf200a4159804b06aa011426e84df20ce007c0ee80a99ea6410a025c6930cb60014239867900520ad41358355008a40c42e083750cf211cc020857f1ffa410c2c48201075648d41cb400586ae0d542828509206217242e0865b008a02a40258ffb0c7e1924056837506ee0a4c14a878f016e125400290d4816f02ec71e860e815b192431f80c30afe0b1c20280bb0b11012e1aa865b224a40c42e08045015a012c31f8f28815b0d5489285050a1240c42e085c90152196c022878f1e5218fc324900d017612541e990d481530d547c2404ba01a0da42c5857f07aa0aac1be40459f1a19ec025804480fb14ac0ba807c81471b244d240919dee3b041768e3480ff18dc318830280e7143424f867d07b501a618c87db05fe19f4595406780de0242032c59f0815018e480853f0033005400c4009801201fa028c00906550136004842a80970024115403380123e7200fc00907b100761e4800980960144065801d086a20f4026867300660024069801f00d613f4424880d107e211442080b70fca20ea00fc04d0012018c28a884902ba007a031c009107d0136032806300ce01a407b40338aaa212200fc01d01960144025804d088e02b4054401d80ca018c00e884900d6019c03480ef00ca018c00e81a3001220fc424806b01960144339815d108a007c41e844707363a1c2a58f0e803f034c00e80cb003e01440258305027e40c200fc849065a007600480cb01a60194031806700d20074424880d107e215c339852301aa2114420883d016e20ec03980df01c50026032806700c601a400480f6803b040c42440098012149c06c400981a601440268009027e028c01991db117e296c33a86bf11bd0026078800901a6018c00e806700d2196c8188faf0b8202ac2da831301b6007c3a3844f1091007e032801f06ae048a06dc01d01a6018c32d8faf0156032c025805120620c14004804d01d2067424084870a02130c06d81d70a6d03a6032806300ce01a42808178819703a4065806300d211ac139806500ce21242b0885681d3032c074855b014503a606580e900c601a4292850708cd032e032806300ce01a406580f79092040c42b40cb81ee032c42040f781d2018c028804b00d213f41c2846a819703a407b850500c601a4065846a81ef20fc07480f70a1206c207bc50d0ce62114424843f0a5220f41f58251109d03a6078855101d2401433980f100c601a47f68ff10812119c27d80e281e30cb442440ef8d82215a074c0f911be3f9407c88da81c720dc422883f107a20d410d884081bf19dc06f40738232123c03940d58a520352070c51b08de129206fc2ad1af9036e028804d0c7e132a056c0ad1e21034e0698831002a20bc41986bd1055036626d80a281a720ac361882e819b429c52e40cb8096014406a83ed0361026e2a9809a81831b24360814080fb142406085010cb601ac03e906d0196283c3648a108197031c3648a3713fe12ac4dc40c79472280425589ba80fb01ac00a82f2805f00bc03e80c681830304153801b002e02fc36089008183196c1aa90848007000c09640bf802a0c3a035ca410e3a1a940358a45017e006c4fc40bf80d6291405f8a4111f6005c28483610a02282c4d98061146902fe05f8a4500d701ac52040bf9482290c1f3865b148223ec83687e5007e14244d989f913d23fc4505814f138d02ce085901e815f068c27d817302ea044480d40a985ee35ea03fc1a1033e01fa027c1b3009d029e00b8014813b07fc04e400f8aa6153c00740a3809a3f8a048c11b0cee41dc3ed82a506322cac23f403f8712005c204402f812200fc06640159f5a23fc4808903002a01bc36488fa802b240c2cc80a3005e005405380a9071241dc82c861111e224ac143817f12cd02a649f86c9037e250a053c0a30bca17e44818015042e00bc2b38691014e250482987cd1e360f94284893c814f104420485050a0214ca051c0a7005e00547928691121a102483b90590a1a1844484891301462454037878d122d028e2198509122100be33780a3015223c47998ff11fde18c4286906d1232246c48a85990a122444057802f122502be0df86c9122d02a6051801505460d940548a5b123641b41b0864d126a1d044ca875d20821fa43e682b91f2502a60e786050cde029c2be87cd0faa1d7c36a874f05e1029e7928918814719bc2b380150d22085c05188f10c0a073c1b28509015217bc05780a7016616fc1f4850112fd02ce36a874f1f560bc2053c1cf014d02be1b2821714b60a1c1c089948153073c4ae895f014f15f439a87d68147028c053850711e5029e284895d12be1b244ad40a39fde3fc400a82170d22028c05380a90bbe005448086911fe2))) (q (q (ReplayFast.packedGroup 6 0x12c817807b00090076008837106e60024019805f00aa009c0348f850c6e449400e908700f500761b882e5003a0dcc27980511c42002407989e100e20c1c024407181fa050c004820d023a1bfc3b4807100460e82038c371224a0c8c0048373052240bc23a80c908ae3a646ac8235069d014615d89e10d061a1404c82ed1c56014471640698c7e18dc2e485d10d4603aa013c3710022002482f8ffb206642f200ec0b301a900460048f8f055603cc004830700220a44149805f06e20dcc0248283036e036a008c009012a01c402f82e506e600740138fad00223acc0e78fad00d200f45e486c9179901a60048bad00da2eaa013c0090b790076038805f05ca00241b88373050a0074048802705460c9c3b18737012601a40e484991ef201ec30385ff15d901a6079806881270b940798fad002201a617c84f2804f0b942de8fad002240ac4fe401d801203cc17c8071003a0b9401380111f5a002419d8269019e1b04137402780e2007401982bb00be009c176809913c1009e15d8e15004e024c716402783da0aec0a680511c561a1418b87530df21c841388e05224235e40138e110dc62b0c11680c91a31009e10690bd045a091c68c818d01a2430a00ec05f00660b94004837106e6027403482d9014638540f681cf003a38b40288e2b004e11c4714401d8576053434183170ea61d5c37c879b04e238148908d79017638ac0b3801d01720ee405a8d1881770f3437785a681470aec0a682ed0132028c75f81fb062e1d4c37c81468147014475e802708e21ca204cc6830d0a3afc0288ebc80e301c40048095a066196c01140718012100202fc05f001204d202fc00900be0b9409e806b0d9228041b289ca80bf01c4004828505220264048806b074210a400d80a3012a017c3648fad149a28044dd844f02fd028e05d89de81230dc4172837300d20244279409985220a4c1b88373036e01c4051809905220024142806b0742006c39686c9017727fc4dc82391495028e004842900d5026600480a280e300cc004837106e601c404c82bb017601548178005817e006c00240bf80d61b044ef40bb86e60dc4038800901763fc4799863f1e9e005c03140bb86e60dc4038803301320aec1488293036e274c1b389e4813301c4172800906e202ec059908f06663fbc04c40bb86e200cc17582e500120dcc279809100961c3c051c06b13be025636489e080e30bac01982e506e20dcc03882bb012a1c3424c84f280e30b94004837300e20154246801b00d6278c36389de80e30b94004837100e20d9403589c10cbe1b7401180a3139901c6172800906e20dcc4e1836b13a601ac5028f4f00e2280c051c6c7027900ce0198095801203cc17c40778ac2028a019c03300c5012e24c8291225100ce1b9837100660b94025807706e6377c00480f3060e37cc3428017148614f46fa404b86e60dc4025803305ca002407980951b3e02441838da505c61a146cc82b913c102561b9803305ca002407982eb01220c1c6f180171bca14f4035409186e20dcc03bc09d05b20a44245404b9bba37a41758da0806713c40198dd305da368a019c2eb05d2366a016c4fd0005008e83690bc8013002439e80b68013012c016878f06e2067c0918107066202ec03b80bf005607745bf800909c614141b980330186025c01140339f5a067c025802d024602fc00484e30f1e0dc4083833109f20dcc07980bb004a031403b802b03ba1414031803314b62cd402340338062113c73181f9032500b605f800909c60dc42828077009602ec0cf80f306e6032c0198091079e0f5c04a81bf00de3eb427c8809211e00440ba8fad005a018c018844f1cc6105413e4095817e002404883d706e600cc06584e306e2141403b804b0176008c04a8097008e3be41c78efc812302fc00484e301360e5406c4033817e00242718505033e03cc019809b072a0242065c3710a0a034a05fc3710a0a01dc025819f06e60a5c0ff820d01961e3c5bf8123020e0cc402784f313de004c03780be81970dc41b980bb009601dc2828297040a07fc10680cb01a7034c00940db80f6278206ac331056a407a069c5530b99032e02780cb00de423c27989ef017f057405f40cb812a01ec7718efd01271a0c4f040778a0a01dc009407b899e070203bc0bb033e0dcc34a806f0cee01dc0ff805d012601ea03bc67700ed024e31880928143026c7ee409784d209bc7f286bd13c20cf459c407780de3eb408681ac80d34114886901e809701a4025806280d30dcc1b880cb01a602ec0cf80f3030e01a410286fb0826069c271867b014201dc5958643074e026c2604095874a025c35b812880970dcc1b880cb01a6048427c80951fa2140c2af80d5208a02ec04e850501e6036c31f8bd3063e0a6c12380131f5a16ac01680df0063012c361803081bf16ac06f402d94b600b44f740df889e0bec7338d2f07f239b206dc09b01b31414048408f8aea023c02540d586e60dc428284e30aae00745e9809081a7197c7a786490aba1252065c3710a0a0dcc2488f4f0c7e026c048c6b1002500b6394802d0c3604f421b402d812200b43428eb705de3892061c4f3017f011c4f840bb816e026c7f840b78a0a004a058c2a9059902b681683250d7a1ae44f08347152502a63ce828c811f1ae42bd4085935e05b44d8404b811e28ea022c55f1fb1) (ReplayFast.packedGroup 6 0x12fc00c84f90061003636186bd000228c40058005001227cc15186670d22143429185291476288c237800d1f5a295a006c5fd0ace16641cd90530f461f3433f87ec80130014348800b0d7a000436184091f5a01bc03380570a46295c51886e9144628ec2b3866320a6194c150846f2195001600586bd00021b0c0378005140627cc20490590a460022002c6c30d7a0004005806f0cce280c51881bf1f5a288c52b85670736414c3e687d30f6a1e94002850d0a4628ec34783eb01c211bc88f867f0fda05ac14f8fd10dd1001635e80010d86002c037815d140606fc5118a311f5a295c8298f7b0fce1f5436a85fd01023fc401a83e10b9a411c4e6800506de26f406686e9039e179410a8623061a3b1413640098cee3eb4156907f04521fc400480f480171af400086ee801341e403c8796800f01ac00086bf000500060318505000e00045da8007000214045c9865b00362ccc004906d00c22a1a003c001000e003c7928a90800f140400d8001045a00241fb80068003006c00090570b8200342ee8505002a01ac004800b0cb641b400e800300221b244dc4011813e0fa400f80110a1a13bc3dc878b07fa11344f789ff094228b2008c01f07d240447f886c913de27fc52989c905460d0457340018a0a005403580090016196c836801d09d20fdc00d8003002e05d48088ff10022027c000801f8d9215e2000c017202200042a0834308c611e41448d2d04e60a3a000c00500023e3c81990911a4a0b442d980dd0b4900462748003002226e44d789b7135212fc4d6401d8a0a140403580030d9228da007c6c90005002600485091419002e01f809b0811002600d80090a1227da004c01b001e142400a8691000619442b2801d0712415c2e085050a020034504806b00160a8c3648b4102da11bc004401d8a0a0054001803f002e40447f889d51e4a007453989ef00ca2a8200ec01d06ca271200ec30d054219745408a7f0e9a299a007c5091429002e3648afe801319c431784ec8007142400185050012290a001c5010006002a006c00d0d59002e282865b20da007c5214009806e296a003c47d093603040e9400182ca0004003836f0642002400b800b005a3e7c83b80128017005c0ba8523016d0026000800906421024003800b02ea13f4009400b801200041908409005a004a004c001064210240038117078205d2003c00f00263eb42d5800f00120004076836f0502008400280450016009400e86951f5a01bc013804301561b94046802308262ab40038320803b06a400e82e30336115413d400f8002003a00ec0ed06de0a0401080250b6e00aa005c36f00120084000804501da0a04002800b003a00942db8027005200ae05e802b1cb500a6002800900020dbc0108045003a03b4140800b004a009c1fb804d077214e412e8029005713e404740299cba392472881f1015210f2013c0ed06de0a04010869509f6010c3728022804b4584013402386de16dc011857b0812394473180830aae397a00ec00901da0084005836f000201140268281000a42448fc80ab05ce0094045827f0246007483b8040803b009c2a983ff0039009e13485d7030612da00ec5b7017a364477c8efb082e287a007c009004203b4283800b038602aa004c00100120c82005c36f000a1a4c00585072122166c0554001801e0c6c81980450a0a0002007c20f20660dbc0028027001e16dc00e8029005a13f40ba402980560fd2007c36f00ea003c002836f04020c6c059802713de00a41038e8d08a2111411889b88057173400940299d9238641778eac804f40cc03a836f001e1144013802d015a474c2e64027804e05d2007c0c90e8602240574001841e40cc103807506de00140008281005e00a402782e7012e003c359402980520ea4556863d216e004a014c023006212da011c13d0af6396a000c321041e40241b7830b000a114402d80331ffa008c000802f00263eb402c86eb0c3a3c02005c009064214148194009800a00a402280390a0a0dbc023831b0016071c7e0801704c200241ee8dcb0966029435482c080133ff45bf8501090e00ac012849100e60022023c0a1007d00e60098409001e005a014c36f09920c6c00280290e92002c83b8096805300e41b784c9000a013c0588693008e3ff408485050a0240c432d8fd9002e00fc1df80290b5604ac2514047808a0dbc264804f0162001405282610a7500e607381a30072416433b8f73211900e607380b7034500ce256805309aa020c391402f800a01d481982010336101c05b86951fe2184c294802e804f140402740239e8a00e200fc0c7142100762ac80168023000c042400d8a4e01f2005c3610349002610f81ba800b002407982f906e200240028011001600341b98032801b03fc0538fdc801700140048049001200441b885bd01e60dcc0d19033060e04cc0ac8ed3004e01fc17f86a31f5e41cc01182e301ca076c0058479003a140400f8a43001a05d41338046803b007400b83bf009614844f0404b8d920aa4023401d803a0512008c00906e203cc1b9801102664182008c0050012004407f404980922c5c584401181e600241b9837102660042024c561010d00ce02e81ac804f449409280d680231b74008400581e600240998004803b01dc00f401186c206da002c371002244941b9805500be0b94004801d0cb2)) (q (ReplayFast.packedGroup 2 0x1b400284f9147100160008003000a00240058a21001a3eb452a400d8a360fac2f0868b00761ee42d6400b800601b40df80048013000c0368005000201bc51740038002000c53040058002000c00940018d7a1b0c0008a6500160014293800c800b002c35e80010d860014191800913e640447f88a57139a) (ReplayFast.packedGroup 1 0x4002806b007a000a002c00501363fb40008a5b000a026c80884f9200a287c5298a2d090a28da001c00314b9001600980038a0a001a000c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27019 : (runProg 6 (evenMask 217) (s27019,get4 s27019 0) p27019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h110 h114 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1004 68),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u110 Z1959 110),Z6042,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2817 53),Z7176,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4290 u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1180 u95 95),(R Z5134 u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6366 u95 95),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u64 Z3069 64),Z7442,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u95 95),Z5453,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6735,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3420,Z7757,Z3420,Z3420⟩⟩,⟨⟨Z657,(R (R Z4880 u78 78) u124 124),Z657,Z657⟩,⟨(R u1 Z1666 1),(R Z5792 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,(R Z6923 u95 95),Z2647,Z2647⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4024 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2007,Z6126,Z2007,Z2007⟩,⟨(R u64 Z2879 64),(R Z7239 u95 95),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z249,(R Z4498 u120 120),Z249,Z249⟩,⟨(R u57 Z1242 57),Z5210,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6453,Z2198,Z2198⟩,⟨(R u110 Z3204 110),Z7525,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4773 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1444 u124 124),Z5521,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2418,Z6766,Z2418,Z2418⟩,Z3489⟩,⟨⟨(R u96 Z804 96),(R (R Z4900 u78 78) u120 120),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1789,Z5837,Z1789,Z1789⟩,⟨Z2678,Z7043,Z2678,Z2678⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4092 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R (R (R Z5038 u15 15) u79 79) u120 120),Z1108,Z1108⟩,⟨Z2032,Z6202,Z2032,Z2032⟩,⟨(R u121 Z2939 121),Z7301,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z317,Z4670,Z317,Z317⟩,⟨Z1310,(R Z5308 u120 120),Z1310,Z1310⟩,⟨Z2236,Z6526,Z2236,Z2236⟩,⟨(R u64 Z3272 64),Z7625,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z546,(R Z4804 u78 78),Z546,Z546⟩,⟨Z1508,(R Z5683 u120 120),Z1508,Z1508⟩,⟨(R u64 Z2462 64),Z6794,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3550⟩,⟨⟨(R Z913 u114 114),(R (R Z4921 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u4 Z1828 4),(R (R Z5860 u114 114) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),Z7072,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4142,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1135,Z1135⟩,⟨Z2065,Z6294,Z2065,Z2065⟩,⟨(R u57 Z3000 57),Z7359,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4722 u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1339,(R Z5399 u120 120),Z1339,Z1339⟩,⟨Z2273,Z6634,Z2273,Z2273⟩,⟨Z3357,Z7685,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z586 68),(R Z4850 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1544,Z5720,Z1544,Z1544⟩,⟨Z2498,Z6845,Z2498,Z2498⟩,Z3593⟩,⟨⟨Z967,(R (R (R Z4949 u15 15) u79 79) u124 124),Z967,Z967⟩,⟨(R u68 Z1864 68),Z5966,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z7122,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R (R Z4993 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z7190,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4346 u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),(R (R Z5179 u114 114) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2176 106),Z6382,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3076,Z7472,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z422 65),(R Z4751 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),(R Z5490 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z6739 u95 95),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3427,(R Z7789 u95 95),Z3427,Z3427⟩⟩,⟨⟨Z664,(R (R Z4885 u78 78) u120 120),Z664,Z664⟩,⟨Z1706,(R Z5808 u124 124),Z1706,Z1706⟩,⟨Z2660,Z6944,Z2660,Z2660⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4035 u78 78) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5022 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,Z6142,Z2012,Z2012⟩,⟨(R u57 Z2926 57),(R Z7259 u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4600 u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),Z5221,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6462,Z2216,Z2216⟩,⟨(R u64 Z3221 64),Z7555,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4785 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1472,Z5535,Z1472,Z1472⟩,⟨Z2435,(R Z6770 u95 95),Z2435,Z2435⟩,Z3500⟩,⟨⟨(R u65 Z843 65),(R (R Z4904 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,(R Z5842 u114 114),Z1802,Z1802⟩,⟨Z2692,Z7053,Z2692,Z2692⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1116,Z1116⟩,⟨Z2040,Z6222,Z2040,Z2040⟩,⟨(R u121 Z2944 121),Z7310,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z330,(R (R Z4680 u114 114) u120 120),Z330,Z330⟩,⟨Z1319,Z5312,Z1319,Z1319⟩,⟨Z2240,Z6550,Z2240,Z2240⟩,⟨(R u64 Z3281 64),(R Z7643 u95 95),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4810 u78 78) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1518,Z5692,Z1518,Z1518⟩,⟨Z2472,(R Z6809 u95 95),Z2472,Z2472⟩,Z3570⟩,⟨⟨Z917,(R (R (R Z4933 u15 15) u79 79) u120 120),Z917,Z917⟩,⟨(R u4 Z1836 4),(R Z5864 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),Z7080,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4178 u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1148,Z5072,Z1148,Z1148⟩,⟨(R Z2080 u120 120),Z6310,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3010 57),Z7381,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4727 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,(R Z5409 u124 124),Z1346,Z1346⟩,⟨Z2295,Z6662,Z2295,Z2295⟩,⟨Z3376,Z7695,Z3376,Z3376⟩⟩,⟨⟨(R u68 Z592 68),(R Z4854 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1568,Z5724,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6861,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3603⟩,⟨⟨(R u4 Z973 4),(R (R Z4959 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z7128 u95 95),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z3975 u15 15) u78 78) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1018,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1018,Z1018⟩,⟨Z1977,Z6082,Z1977,Z1977⟩,⟨(R u117 Z2846 117),(R Z7206 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4368,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1210 96),(R Z5189 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6406,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7502,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4756 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1417 u32 32),(R Z5498 u114 114),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2403,Z6749,Z2403,Z2403⟩,⟨Z3445,Z7820,Z3445,Z3445⟩⟩,⟨⟨Z758,(R (R Z4889 u78 78) u114 114),Z758,Z758⟩,⟨Z1735,(R Z5819 u120 120),Z1735,Z1735⟩,⟨Z2666,(R Z6992 u95 95),Z2666,Z2666⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5027 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2023,Z6162,Z2023,Z2023⟩,⟨(R u121 Z2930 121),Z7280,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z280 u78 78),Z4616,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1277 121),(R Z5254 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,Z6482,Z2223,Z2223⟩,⟨(R (R Z3260 u95 95) u128 128),Z7578,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z522,(R Z4794 u78 78),Z522,Z522⟩,⟨(R Z1496 u95 95),Z5570,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2448,Z6780,Z2448,Z2448⟩,Z3530⟩,⟨⟨Z877,(R (R Z4913 u15 15) u79 79),Z877,Z877⟩,⟨Z1814,(R (R Z5847 u120 120) u124 124),Z1814,Z1814⟩,⟨(R (R Z2716 u114 114) u124 124),Z7058,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4113 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1123,Z1123⟩,⟨Z2051,Z6254,Z2051,Z2051⟩,⟨(R u57 Z2948 57),Z7333,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4696 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,Z5333,Z1328,Z1328⟩,⟨(R Z2264 u42 42),(R Z6578 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3327,Z7647,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4822 u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1527 96),(R Z5698 u120 120),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u110 Z2482 110),Z6823,(R u110 Z2482 110),(R u110 Z2482 110)⟩,Z3581⟩,⟨⟨Z938,(R (R Z4937 u15 15) u79 79),Z938,Z938⟩,⟨(R u68 Z1851 68),Z5868,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z7096,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4238 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1161,Z5087,Z1161,Z1161⟩,⟨(R u57 Z2097 57),Z6326,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3015 57),Z7399,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R Z5416 u124 124),Z1363,Z1363⟩,⟨(R Z2320 u46 46),Z6702,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,Z7706,Z3385,Z3385⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4858 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1646 96),Z5730,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2579,Z6876,Z2579,Z2579⟩,Z3632⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5998,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2787 117),Z7135,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1038 53),(R (R Z5004 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,Z6110,Z1995,Z1995⟩,⟨Z2871,Z7228,Z2871,Z2871⟩⟩,⟨⟨Z228,(R Z4406 u120 120),Z228,Z228⟩,⟨(R u96 Z1222 96),Z5194,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2190,Z6426,Z2190,Z2190⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7513 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z461,(R (R Z4764 u78 78) u120 120),Z461,Z461⟩,⟨(R u96 Z1421 96),(R Z5505 u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2409,(R Z6755 u95 95),Z2409,Z2409⟩,⟨Z3470,Z7840,Z3470,Z3470⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4894 u78 78) u120 120),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨Z2671,Z7039,Z2671,Z2671⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4066 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1098,Z1098⟩,⟨Z2027,Z6182,Z2027,Z2027⟩,⟨(R u121 Z2935 121),Z7295,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4652 u114 114),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1299,(R Z5294 u120 120),Z1299,Z1299⟩,⟨Z2230,Z6502,Z2230,Z2230⟩,⟨(R u64 Z3266 64),(R Z7588 u95 95),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4798 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1500,(R Z5584 u124 124),Z1500,Z1500⟩,⟨Z2454,(R Z6784 u95 95),Z2454,Z2454⟩,Z3543⟩,⟨⟨Z888,(R (R (R Z4917 u15 15) u79 79) u120 120),Z888,Z888⟩,⟨Z1818,(R (R Z5854 u114 114) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z7066,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4120 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R (R Z5050 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2055,Z6270,Z2055,Z2055⟩,⟨(R u57 Z2955 57),(R Z7344 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4714 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,(R Z5370 u124 124),Z1335,Z1335⟩,⟨(R Z2268 u42 42),Z6610,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3351,Z7662,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z577 68),(R Z4838 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1535,(R Z5705 u124 124),Z1535,Z1535⟩,⟨Z2489,(R Z6830 u95 95),Z2489,Z2489⟩,Z3586⟩,⟨⟨Z952,(R (R Z4943 u15 15) u79 79),Z952,Z952⟩,⟨(R u68 Z1859 68),Z5954,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7112,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4258,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1176 u95 95),(R Z5111 u120 120),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),Z7426,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z384,(R (R (R Z4743 u15 15) u78 78) u79 79),Z384,Z384⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6722 u95 95),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3413,(R Z7735 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4873 u78 78) u124 124),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5743 u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2623,(R Z6908 u95 95),Z2623,Z2623⟩,Z3641⟩,⟨⟨(R u4 Z989 4),(R (R Z4972 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z6018,Z1937,Z1937⟩,⟨(R u53 Z2807 53),Z7160,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R Z4977 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u110 Z1961 110),Z6046,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2818 53),Z7177,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4294,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1181 u95 95),(R Z5169 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6370,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u64 Z3070 64),Z7451,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),(R Z5478 u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6736,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3422,Z7761,Z3422,Z3422⟩⟩,⟨⟨Z658,(R Z4882 u78 78),Z658,Z658⟩,⟨Z1680,Z5794,Z1680,Z1680⟩,⟨Z2648,Z6930,Z2648,Z2648⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4028 u78 78) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R (R Z5010 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,Z6130,Z2008,Z2008⟩,⟨Z2882,Z7242,Z2882,Z2882⟩⟩,⟨⟨Z250,(R Z4502 u124 124),Z250,Z250⟩,⟨(R u57 Z1248 57),Z5215,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6454,Z2207,Z2207⟩,⟨(R Z3206 u128 128),Z7526,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4780 u78 78) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,Z5525,Z1447,Z1447⟩,⟨Z2430,Z6767,Z2430,Z2430⟩,Z3493⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4901 u78 78) u124 124),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1790,(R Z5838 u114 114),Z1790,Z1790⟩,⟨Z2683,(R Z7044 u95 95),Z2683,Z2683⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4096 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1110,Z1110⟩,⟨Z2033,Z6206,Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z7302,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z323,(R Z4674 u114 114),Z323,Z323⟩,⟨Z1313,(R Z5309 u120 120),Z1313,Z1313⟩,⟨Z2237,(R Z6534 u95 95),Z2237,Z2237⟩,⟨(R u64 Z3275 64),Z7633,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4806 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1509,(R Z5684 u124 124),Z1509,Z1509⟩,⟨Z2463,Z6796,Z2463,Z2463⟩,Z3563⟩,⟨⟨(R Z914 u114 114),(R (R Z4923 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u4 Z1831 4),(R (R Z5861 u114 114) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z7073 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4158,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1137,Z1137⟩,⟨(R Z2077 u120 120),Z6298,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3001 57),Z7360,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4723 u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,Z5401,Z1340,Z1340⟩,⟨(R u106 Z2279 106),Z6642,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3359,(R Z7688 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z587 68),(R Z4851 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1551 u78 78),(R Z5721 u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2505 u128 128),Z6846,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3594⟩,⟨⟨Z968,(R (R Z4950 u15 15) u79 79),Z968,Z968⟩,⟨Z1865,Z5970,Z1865,Z1865⟩,⟨(R u53 Z2756 53),Z7123,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R (R Z4995 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u110 Z1968 110),Z6070,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2843 117),Z7200,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4350,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1205,(R Z5183 u120 120),Z1205,Z1205⟩,⟨(R u106 Z2177 106),Z6390,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7477,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4752 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,Z5493,Z1394,Z1394⟩,⟨(R u110 (R Z2398 u78 78) 110),Z6742,(R u110 (R Z2398 u78 78) 110),(R u110 (R Z2398 u78 78) 110)⟩,⟨Z3428,Z7801,Z3428,Z3428⟩⟩,⟨⟨Z666,(R (R Z4886 u78 78) u124 124),Z666,Z666⟩,⟨Z1712,(R Z5813 u120 120),Z1712,Z1712⟩,⟨Z2661,Z6964,Z2661,Z2661⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4036 u78 78) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z6146,Z2013,Z2013⟩,⟨(R u57 Z2927 57),(R Z7260 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4604,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5231 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6466,Z2220,Z2220⟩,⟨Z3237,Z7567,Z3237,Z3237⟩⟩,⟨⟨Z517,(R Z4788 u78 78),Z517,Z517⟩,⟨Z1473,(R Z5538 u120 120),Z1473,Z1473⟩,⟨Z2439,Z6773,Z2439,Z2439⟩,Z3505⟩,⟨⟨(R u65 Z845 65),(R (R Z4905 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z5843 u120 120),Z1805,Z1805⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z7055,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R (R (R (R Z5043 u15 15) u79 79) u114 114) u120 120),Z1118,Z1118⟩,⟨Z2042,Z6226,Z2042,Z2042⟩,⟨(R u121 Z2945 121),(R Z7323 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4681 u114 114) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1320,Z5313,Z1320,Z1320⟩,⟨Z2241,Z6558,Z2241,Z2241⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z557 4),(R Z4812 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1519,(R Z5693 u114 114),Z1519,Z1519⟩,⟨(R u64 Z2473 64),Z6818,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3575⟩,⟨⟨Z922,(R (R (R Z4934 u15 15) u79 79) u124 124),Z922,Z922⟩,⟨(R u4 Z1837 4),(R Z5865 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),Z7085,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4183,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,Z5074,Z1151,Z1151⟩,⟨(R Z2081 u120 120),(R Z6314 u95 95),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3012 57),Z7385,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4728 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,(R Z5413 u120 120),Z1347,Z1347⟩,⟨(R Z2316 u46 46),Z6666,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R Z7699 u95 95),Z3380,Z3380⟩⟩,⟨⟨Z599,(R (R Z4855 u78 78) u120 120),Z599,Z599⟩,⟨Z1571,Z5725,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6863,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z7131,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3976 u15 15) u78 78) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5000 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1982,Z6090,Z1982,Z1982⟩,⟨(R u117 Z2847 117),Z7217,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4374,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1213 96),(R Z5190 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6414 u95 95),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7506,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4757 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1418,(R Z5500 u124 124),Z1418,Z1418⟩,⟨Z2404,Z6752,Z2404,Z2404⟩,⟨Z3451,Z7821,Z3451,Z3451⟩⟩,⟨⟨Z773,(R (R (R Z4890 u78 78) u114 114) u120 120),Z773,Z773⟩,⟨(R Z1736 u42 42),Z5822,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2667,Z7025,Z2667,Z2667⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4048 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R (R Z5028 u15 15) u79 79),Z1090,Z1090⟩,⟨Z2024,Z6170,Z2024,Z2024⟩,⟨(R u121 Z2931 121),Z7281,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z281,(R Z4626 u114 114),Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5264 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6486,Z2224,Z2224⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7579 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z523,(R (R Z4795 u78 78) u120 120),Z523,Z523⟩,⟨(R Z1497 u95 95),Z5571,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2449 u79 79),Z6781,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3531⟩,⟨⟨Z882,(R (R Z4914 u15 15) u79 79),Z882,Z882⟩,⟨Z1815,(R Z5848 u120 120),Z1815,Z1815⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7059 u95 95),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4114 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1124,(R (R (R Z5047 u15 15) u79 79) u120 120),Z1124,Z1124⟩,⟨Z2052,(R Z6258 u95 95),Z2052,Z2052⟩,⟨(R u57 Z2950 57),Z7337,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4697 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,(R Z5336 u120 120),Z1329,Z1329⟩,⟨(R Z2265 u42 42),(R Z6594 u95 95),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3337,Z7649,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4823 u78 78) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1528 96),(R Z5699 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u110 Z2484 110),Z6826,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3582⟩,⟨⟨Z940,(R (R Z4938 u15 15) u79 79),Z940,Z940⟩,⟨(R u68 Z1853 68),(R (R Z5870 u120 120) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z7098 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4242 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,Z5090,Z1165,Z1165⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6330,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3036 121),Z7411,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4739 u15 15) u78 78) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1369,Z5417,Z1369,Z1369⟩,⟨Z2321,Z6716,Z2321,Z2321⟩,⟨Z3386,Z7720,Z3386,Z3386⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4868 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1649 96),(R Z5732 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,Z6886,Z2581,Z2581⟩,Z3633⟩,⟨⟨(R u4 Z984 4),(R (R Z4964 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z6002,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),(R Z7140 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4008 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1043 53),(R (R Z5005 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1998,Z6114,Z1998,Z1998⟩,⟨(R u64 Z2876 64),Z7232,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z242,(R Z4410 u124 124),Z242,Z242⟩,⟨(R Z1231 u120 120),(R Z5204 u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2194,Z6430,Z2194,Z2194⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4765 u78 78) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1425 96),(R Z5506 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2412,Z6762,Z2412,Z2412⟩,Z3471⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4895 u78 78) u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1782,(R Z5834 u120 120),Z1782,Z1782⟩,⟨Z2672,Z7040,Z2672,Z2672⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,(R (R Z5034 u15 15) u79 79),Z1100,Z1100⟩,⟨Z2028,Z6186,Z2028,Z2028⟩,⟨(R u121 Z2936 121),Z7296,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z304,Z4656,Z304,Z304⟩,⟨Z1300,Z5297,Z1300,Z1300⟩,⟨Z2233,Z6506,Z2233,Z2233⟩,⟨(R u64 Z3267 64),(R Z7599 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z543,(R Z4799 u78 78),Z543,Z543⟩,⟨Z1505,(R Z5585 u124 124),Z1505,Z1505⟩,⟨Z2459,Z6787,Z2459,Z2459⟩,Z3546⟩,⟨⟨Z890,(R (R (R Z4918 u15 15) u79 79) u124 124),Z890,Z890⟩,⟨(R u4 Z1822 4),(R Z5856 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),Z7069,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4122,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),Z1128,Z1128⟩,⟨Z2056,Z6274,Z2056,Z2056⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7353 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4716 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,Z5371,Z1336,Z1336⟩,⟨(R u106 Z2269 106),Z6618,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3352,Z7665,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z580 68),(R Z4842 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1537 96),(R Z5706 u124 124),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u110 Z2491 110),Z6833,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3587⟩,⟨⟨Z961,(R (R Z4944 u15 15) u79 79),Z961,Z961⟩,⟨(R u68 Z1860 68),Z5958,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z7116,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4266,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1177 u95 95),Z5113,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3040 121),Z7427,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z387,(R (R (R Z4744 u15 15) u78 78) u79 79),Z387,Z387⟩,⟨Z1377,Z5430,Z1377,Z1377⟩,⟨(R u110 Z2376 110),Z6725,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3415,(R Z7738 u95 95),Z3415,Z3415⟩⟩,⟨⟨Z653,(R Z4875 u78 78),Z653,Z653⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5749 u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2634,Z6914,Z2634,Z2634⟩,Z3642⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1945 u46 46),Z6022,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2808 53),Z7161,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1008 68),(R (R Z4978 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R Z7179 u95 95),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4298 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1182,(R Z5174 u120 120),Z1182,Z1182⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6374,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u64 Z3071 64),Z7466,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5487,Z1391,Z1391⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6737,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3424,Z7766,Z3424,Z3424⟩⟩,⟨⟨Z660,(R (R Z4883 u78 78) u114 114),Z660,Z660⟩,⟨(R u65 Z1689 65),Z5801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6934,Z2649,Z2649⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z5011 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R Z6134 u95 95),Z2010,Z2010⟩,⟨(R u57 Z2916 57),Z7246,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z251,Z4520,Z251,Z251⟩,⟨(R u121 Z1265 121),(R Z5219 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6455,Z2210,Z2210⟩,⟨Z3211,Z7528,Z3211,Z3211⟩⟩,⟨⟨Z493,(R Z4782 u78 78),Z493,Z493⟩,⟨Z1450,(R Z5528 u120 120),Z1450,Z1450⟩,⟨Z2432,Z6768,Z2432,Z2432⟩,Z3495⟩,⟨⟨(R u1 Z814 1),(R (R Z4902 u78 78) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,(R (R Z5839 u114 114) u120 120),Z1796,Z1796⟩,⟨Z2690,Z7048,Z2690,Z2690⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4104 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R (R Z5040 u15 15) u79 79),Z1113,Z1113⟩,⟨Z2036,Z6210,Z2036,Z2036⟩,⟨(R u121 Z2942 121),Z7304,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4676 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1316,(R Z5310 u124 124),Z1316,Z1316⟩,⟨Z2238,Z6538,Z2238,Z2238⟩,⟨(R u64 Z3276 64),Z7640,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4808 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1510,Z5685,Z1510,Z1510⟩,⟨(R u64 Z2464 64),Z6803,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3566⟩,⟨⟨(R Z915 u114 114),(R (R Z4925 u15 15) u79 79),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1833 4),(R Z5862 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),Z7076,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4166 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1141,(R (R Z5056 u15 15) u79 79),Z1141,Z1141⟩,⟨Z2078,Z6302,Z2078,Z2078⟩,⟨(R u57 Z3002 57),(R Z7368 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4724 u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5402,Z1341,Z1341⟩,⟨(R u106 Z2281 106),Z6646,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3373,Z7691,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z589 68),(R Z4852 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1564,(R Z5722 u124 124),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6854 u95 95),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3595⟩,⟨⟨Z969,(R (R Z4951 u15 15) u79 79),Z969,Z969⟩,⟨(R u53 Z1874 53),Z5974,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z7125,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3898 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 Z1970 110),Z6074,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u117 Z2844 117),Z7204,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4352,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),Z5186,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2178 106),Z6394,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7491,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4753 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1398,(R Z5494 u114 114),Z1398,Z1398⟩,⟨Z2401,Z6743,Z2401,Z2401⟩,⟨Z3430,Z7806,Z3430,Z3430⟩⟩,⟨⟨Z669,(R Z4887 u78 78),Z669,Z669⟩,⟨Z1724,(R Z5814 u124 124),Z1724,Z1724⟩,⟨Z2663,Z6972,Z2663,Z2663⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4038 u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5025 u15 15) u79 79) u120 120),Z1076,Z1076⟩,⟨Z2018,Z6150,Z2018,Z2018⟩,⟨(R u57 Z2928 57),(R Z7263 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z277,(R Z4608 u120 120),Z277,Z277⟩,⟨(R u121 Z1274 121),(R Z5232 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2221,Z6470,Z2221,Z2221⟩,⟨(R Z3258 u128 128),Z7568,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4792 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1479,Z5540,Z1479,Z1479⟩,⟨Z2441,Z6774,Z2441,Z2441⟩,Z3506⟩,⟨⟨(R u65 Z851 65),(R (R Z4906 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z5845,Z1808,Z1808⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z7056,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),Z1119,Z1119⟩,⟨Z2044,Z6234,Z2044,Z2044⟩,⟨Z2946,Z7330,Z2946,Z2946⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4682 u114 114) u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1325,Z5326,Z1325,Z1325⟩,⟨Z2242,Z6562,Z2242,Z2242⟩,⟨Z3319,Z7645,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z560 4),(R Z4817 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1520,(R (R Z5694 u114 114) u120 120),Z1520,Z1520⟩,⟨(R u64 Z2474 64),Z6819,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3577⟩,⟨⟨Z924,(R (R Z4935 u15 15) u79 79),Z924,Z924⟩,⟨(R u4 Z1838 4),(R Z5866 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z7086 u95 95),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4190,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1152,(R Z5084 u120 120),Z1152,Z1152⟩,⟨(R Z2082 u120 120),Z6318,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3013 57),Z7386,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4730,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1349,(R Z5414 u120 120),Z1349,Z1349⟩,⟨(R Z2318 u46 46),Z6678,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,(R Z7700 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z609,(R (R Z4856 u78 78) u124 124),Z609,Z609⟩,⟨(R u96 Z1643 96),(R Z5728 u120 120),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6871,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R u4 Z978 4),(R (R Z4961 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),Z5990,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),Z7132,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3986 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1027 53),(R (R Z5001 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z6094,Z1984,Z1984⟩,⟨(R u117 Z2848 117),(R Z7218 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4390,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1216 96),(R Z5191 u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2186 106),Z6418,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7509,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z436,(R Z4759 u78 78),Z436,Z436⟩,⟨(R Z1419 u32 32),Z5502,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2406,Z6753,Z2406,Z2406⟩,⟨Z3458,Z7824,Z3458,Z3458⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4891 u78 78) u114 114) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1738 u42 42),(R (R Z5825 u114 114) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,Z7028,Z2668,Z2668⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4056 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,(R (R Z5029 u15 15) u79 79),Z1093,Z1093⟩,⟨Z2025,Z6174,Z2025,Z2025⟩,⟨(R u121 Z2932 121),Z7285,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z291,(R Z4634 u120 120),Z291,Z291⟩,⟨(R u121 Z1280 121),(R Z5288 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6494,Z2225,Z2225⟩,⟨(R Z3263 u95 95),Z7582,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z535,(R (R Z4796 u78 78) u124 124),Z535,Z535⟩,⟨Z1498,(R Z5582 u120 120),Z1498,Z1498⟩,⟨(R Z2450 u79 79),Z6782,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3539⟩,⟨⟨Z885,(R (R (R Z4915 u15 15) u79 79) u114 114),Z885,Z885⟩,⟨Z1816,(R Z5849 u120 120),Z1816,Z1816⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z7062,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4116 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1125,Z1125⟩,⟨Z2053,Z6262,Z2053,Z2053⟩,⟨(R u57 Z2951 57),Z7341,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4699 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,Z5338,Z1331,Z1331⟩,⟨(R Z2266 u42 42),Z6602,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3339,Z7650,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z566 4),(R Z4824 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1530 96),(R Z5703 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2485,Z6827,Z2485,Z2485⟩,Z3583⟩,⟨⟨Z941,(R (R Z4940 u15 15) u79 79),Z941,Z941⟩,⟨(R u68 Z1854 68),(R Z5871 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z7107,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4252,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6338,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3037 121),Z7423,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1370,Z5422,Z1370,Z1370⟩,⟨(R u110 Z2325 110),Z6718,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3390,Z7721,Z3390,Z3390⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4869 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5736,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2582,Z6888,Z2582,Z2582⟩,Z3637⟩,⟨⟨(R u4 Z986 4),(R (R Z4965 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R Z7142 u95 95),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4016 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1053 117),(R (R Z5007 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2003,Z6118,Z2003,Z2003⟩,⟨(R u64 Z2877 64),Z7236,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z243,Z4482,Z243,Z243⟩,⟨Z1235,Z5206,Z1235,Z1235⟩,⟨Z2195,Z6442,Z2195,Z2195⟩,⟨(R Z3183 u46 46),Z7520,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4766 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1426 96),(R Z5507 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2413,Z6764,Z2413,Z2413⟩,Z3472⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4898 u78 78) u120 120) u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1787,(R Z5835 u124 124),Z1787,Z1787⟩,⟨Z2673,Z7041,Z2673,Z2673⟩,Z3694⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4080 u15 15) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,(R (R Z5035 u15 15) u79 79),Z1101,Z1101⟩,⟨Z2029,Z6190,Z2029,Z2029⟩,⟨(R u121 Z2937 121),Z7297,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4658 u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1302,(R (R Z5299 u114 114) u120 120),Z1302,Z1302⟩,⟨Z2234,Z6510,Z2234,Z2234⟩,⟨(R u64 Z3269 64),(R Z7600 u95 95),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4801 u78 78),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1506,Z5586,Z1506,Z1506⟩,⟨(R u64 Z2460 64),Z6788,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3547⟩,⟨⟨Z901,(R (R Z4919 u15 15) u79 79),Z901,Z901⟩,⟨(R u4 Z1825 4),(R (R Z5858 u114 114) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z7070,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4126,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1129,(R (R (R Z5052 u15 15) u79 79) u120 120),Z1129,Z1129⟩,⟨Z2058,Z6282,Z2058,Z2058⟩,⟨(R u121 Z2979 121),Z7356,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4718 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,(R Z5387 u124 124),Z1337,Z1337⟩,⟨(R u106 Z2270 106),Z6622,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3353,Z7675,Z3353,Z3353⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4845 u78 78) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1539 96),Z5718,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u110 Z2493 110),(R Z6839 u95 95),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3589⟩,⟨⟨Z964,(R (R Z4945 u15 15) u79 79),Z964,Z964⟩,⟨(R u68 Z1862 68),Z5962,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7118,Z2753,Z2753⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4282,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1178,Z5114,Z1178,Z1178⟩,⟨(R u106 Z2164 106),Z6358,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3041 121),Z7428,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨(R u110 Z2377 110),Z6732,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3417,(R Z7739 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z654,(R Z4876 u78 78),Z654,Z654⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5751 u124 124),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2635,Z6917,Z2635,Z2635⟩,Z3644⟩,⟨⟨(R u68 Z999 68),(R (R Z4974 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),Z6030,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2809 53),Z7165,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R (R Z4991 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u110 Z1965 110),Z6054,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2821 53),Z7186,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4302 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,Z5177,Z1186,Z1186⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6378,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3072,Z7468,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),(R Z5488 u114 114),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u110 Z2388 110),Z6738,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3425,(R Z7785 u95 95),Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z4884 u78 78),Z663,Z663⟩,⟨(R u65 Z1700 65),(R (R Z5804 u114 114) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6940,Z2659,Z2659⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4034 u78 78) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R (R Z5021 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2011,Z6138,Z2011,Z2011⟩,⟨(R u57 Z2920 57),(R Z7248 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z270,Z4596,Z270,Z270⟩,⟨(R u121 Z1268 121),Z5220,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6456,Z2215,Z2215⟩,⟨(R u64 Z3219 64),Z7554,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4784 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1469,Z5533,Z1469,Z1469⟩,⟨Z2433,Z6769,Z2433,Z2433⟩,Z3498⟩,⟨⟨(R u65 Z840 65),(R Z4903 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R (R Z5840 u114 114) u124 124),Z1799,Z1799⟩,⟨Z2691,Z7051,Z2691,Z2691⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R Z5041 u15 15) u79 79),Z1114,Z1114⟩,⟨Z2038,Z6214,Z2038,Z2038⟩,⟨(R u121 Z2943 121),Z7305,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4678 u114 114) u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1317,(R Z5311 u124 124),Z1317,Z1317⟩,⟨Z2239,Z6546,Z2239,Z2239⟩,⟨(R u64 Z3278 64),Z7641,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4809 u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1517,(R Z5689 u120 120),Z1517,Z1517⟩,⟨(R u64 Z2471 64),Z6808,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3568⟩,⟨⟨(R Z916 u114 114),(R (R Z4930 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1834 4),(R (R Z5863 u120 120) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),Z7077,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4174 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5061,Z1146,Z1146⟩,⟨(R Z2079 u120 120),Z6306,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3003 57),Z7375,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4726 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1343,(R (R Z5405 u114 114) u124 124),Z1343,Z1343⟩,⟨(R Z2293 u124 124),Z6654,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3375,Z7692,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4853 u78 78) u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,Z5723,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6857,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3596⟩,⟨⟨Z970,(R (R Z4952 u15 15) u79 79),Z970,Z970⟩,⟨(R u53 Z1877 53),Z5978,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2758 53),Z7126,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z3974 u15 15) u78 78) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4998 u15 15) u79 79) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,Z6078,Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z7205,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4358 u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R Z5188 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6402,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7501,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4754 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R (R Z5496 u114 114) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2402,Z6746,Z2402,Z2402⟩,⟨Z3441,Z7818,Z3441,Z3441⟩⟩,⟨⟨(R Z676 u46 46),(R Z4888 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1734 u42 42),(R Z5815 u124 124),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4040 u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1087,Z1087⟩,⟨Z2021,Z6158,Z2021,Z2021⟩,⟨(R u57 Z2929 57),Z7275,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4612 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1276 121),Z5233,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,⟨(R (R Z3259 u95 95) u128 128),Z7576,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4793 u78 78) u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1495 u95 95),(R Z5568 u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2444,Z6777,Z2444,Z2444⟩,Z3527⟩,⟨⟨Z864,(R (R Z4907 u15 15) u79 79),Z864,Z864⟩,⟨Z1813,Z5846,Z1813,Z1813⟩,⟨(R (R Z2715 u114 114) u120 120),Z7057,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1121,Z1121⟩,⟨Z2047,Z6250,Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,(R (R Z4683 u114 114) u124 124),Z334,Z334⟩,⟨Z1326,Z5329,Z1326,Z1326⟩,⟨(R Z2263 u42 42),(R Z6570 u95 95),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3323,Z7646,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z561 4),(R Z4819 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1522 u32 32),(R (R Z5695 u114 114) u124 124),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u110 Z2481 110),Z6821,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3579⟩,⟨⟨Z935,(R (R Z4936 u15 15) u79 79),Z935,Z935⟩,⟨(R u68 Z1848 68),(R Z5867 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z7089,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4222,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,Z5086,Z1158,Z1158⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3014 57),Z7390,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R Z5415 u124 124),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z6682,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R Z7703 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R Z621 u15 15),(R Z4857 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u96 Z1644 96),(R Z5729 u124 124),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2576,Z6872,Z2576,Z2576⟩,Z3625⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4962 u15 15) u79 79) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1905 117),(R Z5994 u95 95),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2763 53),Z7134,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3987 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R (R Z5003 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z6106,Z1986,Z1986⟩,⟨(R u64 Z2868 64),Z7221,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z225,(R Z4398 u114 114),Z225,Z225⟩,⟨(R u96 Z1219 96),Z5192,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7510,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z440,(R Z4761 u78 78),Z440,Z440⟩,⟨(R Z1420 u32 32),(R (R Z5503 u120 120) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,Z6754,Z2407,Z2407⟩,⟨Z3469,Z7834,Z3469,Z3469⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4893 u78 78) u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1761 u114 114),(R Z5827 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2669,Z7038,Z2669,Z2669⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4064 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1095,(R (R (R Z5032 u15 15) u79 79) u120 120),Z1095,Z1095⟩,⟨Z2026,Z6178,Z2026,Z2026⟩,⟨(R u121 Z2934 121),Z7294,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4638 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,Z5291,Z1288,Z1288⟩,⟨Z2228,(R Z6498 u95 95),Z2228,Z2228⟩,⟨(R u64 Z3265 64),Z7586,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4797 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1499 u95 95),(R Z5583 u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2451 u79 79),Z6783,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3540⟩,⟨⟨Z887,(R (R Z4916 u15 15) u79 79),Z887,Z887⟩,⟨Z1817,Z5852,Z1817,Z1817⟩,⟨(R u53 Z2725 53),Z7063,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4118 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,(R (R Z5049 u15 15) u79 79),Z1126,Z1126⟩,⟨Z2054,Z6266,Z2054,Z2054⟩,⟨(R u57 Z2953 57),Z7343,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4708,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1334,Z5339,Z1334,Z1334⟩,⟨Z2267,Z6606,Z2267,Z2267⟩,⟨Z3341,Z7661,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z574 68),(R Z4825 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,(R Z5704 u120 120),Z1533,Z1533⟩,⟨Z2487,Z6829,Z2487,Z2487⟩,Z3585⟩,⟨⟨Z942,(R (R Z4941 u15 15) u79 79),Z942,Z942⟩,⟨(R u68 Z1857 68),(R Z5872 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z7108,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4254,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1174,Z5103,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6342,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3038 121),Z7424,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1375,(R Z5428 u124 124),Z1375,Z1375⟩,⟨Z2347,Z6719,Z2347,Z2347⟩,⟨Z3412,Z7725,Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4872 u78 78) u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5737,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2613,(R Z6892 u95 95),Z2613,Z2613⟩,Z3639⟩,⟨⟨(R u4 Z987 4),(R (R Z4967 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨Z2806,(R Z7143 u95 95),Z2806,Z2806⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4023 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2004,Z6122,Z2004,Z2004⟩,⟨Z2878,Z7238,Z2878,Z2878⟩⟩,⟨⟨Z248,(R Z4490 u114 114),Z248,Z248⟩,⟨(R u57 Z1239 57),Z5207,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6450,Z2196,Z2196⟩,⟨(R u110 Z3203 110),(R Z7522 u95 95),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4767 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1431 96),Z5508,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2415,Z6765,Z2415,Z2415⟩,Z3488⟩,⟨⟨(R u96 Z803 96),(R (R Z4899 u78 78) u120 120),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1788,(R Z5836 u124 124),Z1788,Z1788⟩,⟨Z2677,Z7042,Z2677,Z2677⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4088 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1105,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1105,Z1105⟩,⟨Z2030,(R Z6198 u95 95),Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7298 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4660 u120 120),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1305,(R Z5303 u120 120),Z1305,Z1305⟩,⟨Z2235,Z6514,Z2235,Z2235⟩,⟨(R u64 Z3270 64),(R Z7603 u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4802 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1507,(R Z5660 u124 124),Z1507,Z1507⟩,⟨Z2461,Z6791,Z2461,Z2461⟩,Z3548⟩,⟨⟨Z911,(R (R Z4920 u15 15) u79 79),Z911,Z911⟩,⟨(R u4 Z1827 4),(R (R Z5859 u114 114) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2736 53),Z7071,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4134,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R (R (R Z5053 u15 15) u79 79) u120 120),Z1134,Z1134⟩,⟨Z2061,Z6286,Z2061,Z2061⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7357,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4720 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,(R Z5394 u124 124),Z1338,Z1338⟩,⟨(R u106 Z2272 106),Z6630,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3355,Z7676,Z3355,Z3355⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4846 u78 78) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1541 96),(R Z5719 u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u110 Z2495 110),Z6843,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3591⟩,⟨⟨Z966,(R (R (R Z4948 u15 15) u79 79) u120 120),Z966,Z966⟩,⟨(R u68 Z1863 68),Z5965,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R Z7119 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4286,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1179 u95 95),Z5133,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2166 106),Z6362,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u64 Z3064 64),Z7432,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u95 95),(R Z5450 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u110 (R u106 Z2379 106) 110),Z6733,(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3418,Z7745,Z3418,Z3418⟩⟩,⟨⟨Z655,(R (R Z4879 u78 78) u120 120),Z655,Z655⟩,⟨(R u1 Z1663 1),Z5789,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z6919,Z2639,Z2639⟩,Z3645⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u53 Z2810 53),Z7173,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27019 ok27019)
