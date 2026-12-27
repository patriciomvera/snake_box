import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s19843 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 125351036878876) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 1022424879364341808) (lf 7046832169) (lf 7046832169)) (lf 14027448525) (lf 1153061708850118846)) (node (node (lf 10403045515) (lf 1144001175227203614) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 747685509140365334) (lf 11879686289) (lf 11879686289)) (lf 69825498701855) (lf 3457357)) (node (node (lf 10182836929063844724740) (lf 8486430117691059191866) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 35738356244511) (lf 1958091) (lf 9060483100)) (node (node (lf 105014166282395) (lf 1022408384407977998) (lf 105014166282395) (lf 105014166282395)) (lf 7047159881) (lf 8121131109) (lf 927853682484691020))) (node (node (node (lf 1597603) (lf 139646432968732) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 1022431477910601798) (lf 12550774955) (lf 12550774955)) (lf 1761367) (lf 3260681)) (node (node (lf 918813498284261508) (lf 9371909854331165917228) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819308695) (lf 140748495519780) (lf 12819308695) (lf 12819308695)) (lf 53332690051153) (lf 3408225)) (node (node (lf 3825410071) (lf 138546787385408) (lf 3825410071) (lf 3825410071)) (lf 140200551768223) (lf 15906676941) (lf 1134993976576671774)) (node (node (lf 122608365592727) (lf 1022431474555158548) (lf 122608365592727) (lf 122608365592727)) (lf 13758980235) (lf 7986798679) (lf 1035945571099918422))) (node (node (node (lf 1368199) (lf 138546787385372) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 140753059471464) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1777753) (lf 3277077)) (node (node (lf 7600842271574581174406) (lf 102258876825652) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622825) (lf 990899680899203140) (lf 16711622825) (lf 16711622825)) (lf 107598678076771388835266596) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 1135020364117311566) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 13758931139) (lf 16040911055) (lf 102263507337268)) (node (node (lf 11476983971) (lf 140752723329050) (lf 11476983971) (lf 11476983971)) (lf 121510062301325) (lf 141303956300009) (lf 86864908501020))) (node (node (node (lf 1384581) (lf 8412553054010376405022) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 999887087736700942) (lf 105015240155279) (lf 105015240155279)) (lf 14899822746) (lf 3457327)) (node (node (lf 11879587985) (lf 1144027563506122804) (lf 11879587985) (lf 11879587985)) (node (lf 3959857181) (lf 140752253616220) (lf 3959857181) (lf 3959857181)) (lf 13282196222757233557544) (lf 3383707)) (node (node (lf 6241361941) (lf 1022407284762116108) (lf 6241361941) (lf 6241361941)) (lf 127008023109831) (lf 1153052362330144976) (lf 1026922978682372154)) (node (node (lf 10847144907794660253702) (lf 1022418281489170468) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 100949364644900102929432590) (lf 1007675) (lf 94564442800156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646432870428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1044959919931719728) (lf 12416524455) (lf 12416524455)) (lf 14027432081) (lf 17249067257)) (node (node (lf 13624369291) (lf 94562295382060) (lf 13624369291) (lf 13624369291)) (node (lf 1532083) (lf 972865490509299734) (lf 1532083) (lf 1532083)) (lf 14967038159) (lf 3211601)) (node (node (lf 1237015) (lf 9371972912422530613306) (lf 1237015) (lf 1237015)) (lf 69823350956063) (lf 1663147) (lf 139647037456412)) (node (node (lf 122606352326807) (lf 1022431474152505358) (lf 122606352326807) (lf 122606352326807)) (lf 15638012103) (lf 7852564533) (lf 1035940073541779532))) (node (node (node (lf 303109) (lf 1117004865827602460) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 140752723689542) (lf 12550758563) (lf 12550758563)) (lf 52232641372183) (lf 3195149)) (node (node (lf 43433863553039) (lf 9371981911925203976236) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819161239) (lf 855780696961564720) (lf 12819161239) (lf 12819161239)) (lf 1585320401457348696) (lf 3391845)) (node (node (lf 5973155865) (lf 1144050653250650176) (lf 5973155865) (lf 5973155865)) (lf 35738356228145) (lf 15906480301) (lf 837764097616855084)) (node (node (lf 8191210140627843104918) (lf 1022407285433204758) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1663171) (lf 2040055) (lf 138547525812320))) (node (node (node (lf 204817) (lf 1135033558256893980) (lf 204817) (lf 204817)) (node (lf 1062946280693858444) (lf 936836692819181580) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12691900407449987383320) (lf 3227927)) (node (node (lf 3288473615) (lf 112155286831156) (lf 3288473615) (lf 3288473615)) (node (lf 105015911276699) (lf 990900780410830918) (lf 105015911276699) (lf 105015911276699)) (lf 57731273252903) (lf 3424633)) (node (node (lf 10671579275) (lf 9371972927815693402198) (lf 10671579275) (lf 10671579275)) (lf 15369609413) (lf 16040714415) (lf 113258757996596)) (node (node (lf 88253503491431971867082756) (lf 124806919094328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8117504253868195217548) (lf 141303956283609) (lf 963857187447488540))) (node (node (node (lf 1646737) (lf 86867861569566) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 7674728318260832927758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 68725987057693) (lf 3391803)) (node (node (lf 1543675923) (lf 136347495694388) (lf 1543675923) (lf 1543675923)) (node (lf 8389091357) (lf 8560081973902582349860) (lf 8389091357) (lf 8389091357)) (lf 136904835899593) (lf 3506559)) (node (node (lf 34636696870935) (lf 1022421578413490188) (lf 34636696870935) (lf 34636696870935)) (lf 8486466157489772093574) (lf 974965) (lf 1135009369605242938)) (node (node (lf 15503515811) (lf 1022439172210409508) (lf 15503515811) (lf 15503515811)) (lf 122609439662223) (lf 1153060609204256988) (lf 1135001672419213340)))) (node (node (node (node (lf 1204359) (lf 1035930175722176540) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 1022424880303865918) (lf 15637749925) (lf 15637749925)) (lf 16443449541) (lf 3326211)) (node (node (lf 80999653353768227677749252) (lf 1144008871808237612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 140748227002390) (lf 12550824083) (lf 12550824083)) (lf 14966972575) (lf 3342673)) (node (node (lf 14429659287) (lf 9372080998813587701818) (lf 14429659287) (lf 14429659287)) (lf 69823216607263) (lf 7315693613) (lf 86870478815262)) (node (node (lf 87421577519247) (lf 1044959917650018318) (lf 87421577519247) (lf 87421577519247)) (lf 14564335817) (lf 16980549861) (lf 963883579015348302))) (node (node (node (lf 1351813) (lf 1035941170838618140) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 140752723771472) (lf 26941055082509) (lf 26941055082509)) (lf 119311441649815) (lf 3162383)) (node (node (lf 81605370723237347941498886) (lf 7527109347266800336942) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1107986675349635222) (lf 936849888300892216) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 843875) (lf 3408231)) (node (node (lf 14563877015) (lf 9371981929517390020684) (lf 14563877015) (lf 14563877015)) (lf 13356277955) (lf 8523735119) (lf 1144008872278605868)) (node (node (lf 88521290481808) (lf 1022425977131155478) (lf 88521290481808) (lf 88521290481808)) (lf 44535388872717) (lf 16577781975) (lf 1144039658604183652))) (node (node (node (lf 79791760605869320014184452) (lf 774706001621647390) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 720658413281001486) (lf 34637904994319) (lf 34637904994319)) (lf 1117012018962432152) (lf 3490079)) (node (node (lf 5436219409) (lf 125351036977204) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454618) (lf 990906277968969808) (lf 104466155454618) (lf 104466155454618)) (lf 8781695141208057757862) (lf 3219847)) (node (node (lf 837756402512576650) (lf 9298194966416557129828) (lf 837756402512576650) (lf 837756402512576650)) (lf 56630687948871) (lf 16040730801) (lf 139646903238708)) (node (node (lf 774711505958748292) (lf 124808529707088) (lf 774711505958748292) (lf 774711505958748292)) (lf 8707854109071898083468) (lf 141303956054201) (lf 1116979577059786780))) (node (node (node (lf 7379454317793767374980) (lf 1134993975837982750) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 8191327224318187470862) (lf 1450033) (lf 1450033)) (lf 16980353229) (lf 3547567)) (node (node (lf 10403094675) (lf 1135043453861691444) (lf 10403094675) (lf 10403094675)) (node (lf 4362444829) (lf 8560118003799113007142) (lf 4362444829) (lf 4362444829)) (lf 909421) (lf 95666571690012)) (node (node (lf 34636696838159) (lf 1022435872064864268) (lf 34636696838159) (lf 34636696838159)) (lf 5436416071) (lf 2007267) (lf 9060483136)) (node (node (lf 2751782949) (lf 1022418281623388198) (lf 2751782949) (lf 2751782949)) (lf 8781650092566125297806) (lf 14093884496544902529086) (lf 927837185984806940)))) (node (node (node (node (lf 1335435) (lf 117653516058652) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 1022435875822960708) (lf 3154485291) (lf 3154485291)) (lf 120960776175764) (lf 3383707)) (node (node (lf 81000834017453136398098436) (lf 1026915279751872556) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3557072917) (lf 999887088542007322) (lf 3557072917) (lf 3557072917)) (lf 140202699579551) (lf 3277145)) (node (node (lf 14429708439) (lf 1026938369496236096) (lf 14429708439) (lf 14429708439)) (lf 105015911243935) (lf 2072813) (lf 86870479077406)) (node (node (lf 122606218076303) (lf 1022408384810631188) (lf 122606218076303) (lf 122606218076303)) (lf 5302231115) (lf 8121147495) (lf 1117005966346223694))) (node (node (node (lf 319495) (lf 1144031961552699420) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 140752723837016) (lf 95119232770189) (lf 95119232770189)) (lf 999917878962077846) (lf 3293455)) (node (node (lf 113811198828687) (lf 1144009971319963694) (lf 113811198828687) (lf 113811198828687)) (node (lf 66524816023605) (lf 936853186835775550) (lf 66524816023605) (lf 66524816023605)) (lf 1859747) (lf 3309929)) (node (node (lf 12416458905) (lf 8486466157483194499150) (lf 12416458905) (lf 12416458905)) (lf 11953832472922519257092) (lf 2089199) (lf 95666572099630)) (node (node (lf 10805772432) (lf 1022439171270885398) (lf 10805772432) (lf 10805772432)) (lf 100344827939109294114947084) (lf 66527500640313) (lf 1135043454599921784))) (node (node (node (lf 1384583) (lf 86865713987614) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 891800696679612430) (lf 105015240155307) (lf 105015240155307)) (lf 14966939803) (lf 3162407)) (node (node (lf 14026940559) (lf 1144026463994478644) (lf 14026940559) (lf 14026940559)) (node (lf 4362559533) (lf 999917875270238296) (lf 4362559533) (lf 4362559533)) (lf 66527500755045) (lf 3441021)) (node (node (lf 1946378253) (lf 1022398488668962828) (lf 1946378253) (lf 1946378253)) (lf 118211393167559) (lf 17248886993) (lf 918836587625283642)) (node (node (lf 1368103) (lf 127558583844968) (lf 1368103) (lf 1368103)) (lf 52232238784527) (lf 9445854497302812229816) (lf 837764092583575580))) (node (node (node (lf 9597722763) (lf 9371873817837565493278) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 990879888884596756) (lf 11879702701) (lf 11879702701)) (lf 69825498701911) (lf 3260743)) (node (node (lf 801725406134829203) (lf 1135009369000771642) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8389042221) (lf 8191345269503022563398) (lf 8389042221) (lf 8389042221)) (lf 1941731) (lf 9060220956)) (node (node (lf 10551960982613777399830) (lf 1022398488803180558) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 5973286981) (lf 1859763) (lf 139646432968709)) (node (node (lf 3288670245) (lf 1022435873809694758) (lf 3288670245) (lf 3288670245)) (lf 53331750412365) (lf 141304358953183) (lf 112155286732828))))) (node (node (node (node (node (lf 286731) (lf 126450682724380) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 1022425978875985968) (lf 7046897705) (lf 7046897705)) (lf 14027448521) (lf 1148553160883421374)) (node (node (lf 11476787339) (lf 9298185920734395400222) (lf 11476787339) (lf 11476787339)) (node (lf 797232803100295312) (lf 855771900197453846) (lf 797232803100295312) (lf 797232803100295312)) (lf 69825364418639) (lf 3359055)) (node (node (lf 10182836931263069331460) (lf 8486466146488078221370) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 69823350956091) (lf 1958059) (lf 125353386082332)) (node (node (lf 122606352326811) (lf 1022413881966198798) (lf 122606352326811) (lf 122606352326811)) (lf 13490512069) (lf 8121131061) (lf 963882479503720524))) (node (node (node (lf 7158066364012550996100) (lf 927853678659469340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 1022435875957178438) (lf 11745452195) (lf 11745452195)) (lf 52232775721031) (lf 3293449)) (node (node (lf 918828891447050372) (lf 1135001672419639340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454265) (lf 972868789715271718) (lf 16577454265) (lf 16577454265)) (lf 53332690018385) (lf 3440993)) (node (node (lf 5972893719) (lf 139646433230912) (lf 5972893719) (lf 5972893719)) (lf 1144019321196232862) (lf 15906676909) (lf 1144001175697211422)) (node (node (lf 122608365592719) (lf 1022439171136667668) (lf 122608365592719) (lf 122608365592719)) (lf 13893198019) (lf 17114800375) (lf 1135024762902249558))) (node (node (node (lf 1630343) (lf 1035953265466703900) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 720654015100207116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769431) (lf 3293461)) (node (node (lf 7600842271574514024582) (lf 1035930175722176564) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622809) (lf 999906880153960516) (lf 16711622809) (lf 16711622809)) (lf 128108474179749) (lf 3252619)) (node (node (lf 102815008776339) (lf 9371972923417646891086) (lf 102815008776339) (lf 102815008776339)) (lf 15369543875) (lf 16040911023) (lf 102263641554996)) (node (node (lf 1351717) (lf 124805576917028) (lf 1351717) (lf 1351717)) (lf 130306155323533) (lf 141303956299993) (lf 837756396002066460))) (node (node (node (lf 1646725) (lf 918821190502973470) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 1044923084010487822) (lf 131403519221903) (lf 131403519221903)) (lf 1810525) (lf 3309873)) (node (node (lf 14027071633) (lf 1026938369496236084) (lf 14027071633) (lf 14027071633)) (node (lf 8389091381) (lf 1044957170078908510) (lf 8389091381) (lf 8389091381)) (lf 16712016103) (lf 3408255)) (node (node (lf 6241361933) (lf 1022408384273760268) (lf 6241361933) (lf 6241361933)) (lf 7896134315035445444742) (lf 1153052362330144944) (lf 1035930177802911802)) (node (node (lf 11745435815) (lf 1022424878559035428) (lf 11745435815) (lf 11745435815)) (lf 122609573945543) (lf 2072701) (lf 1026915279751708700)))) (node (node (node (node (lf 1138821) (lf 102258876825628) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1022424879901212728) (lf 15637749927) (lf 15637749927)) (lf 941365585509941392) (lf 17249050873)) (node (node (lf 7453250302387237781643) (lf 918828887084269612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466531) (lf 990879889018814486) (lf 1466531) (lf 1466531)) (lf 17114587351) (lf 3244369)) (node (node (lf 10256524826167014998022) (lf 9150620990736868098106) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 34638576082975) (lf 1071986468854513834) (lf 774706006386376734)) (node (node (lf 105014166282383) (lf 1022435872199081998) (lf 105014166282383) (lf 105014166282383)) (lf 14027399365) (lf 16980582645) (lf 1117004866834595916))) (node (node (node (lf 565253) (lf 963883575726948380) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1022435876628267088) (lf 12550758539) (lf 12550758539)) (lf 103367511432038939215151174) (lf 3244301)) (node (node (lf 43433863667727) (lf 9372062976718496792620) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096216887446) (lf 990888685782925360) (lf 855785096216887446) (lf 855785096216887446)) (lf 1585320401457348688) (lf 3424613)) (node (node (lf 10268893333) (lf 1144052852273938496) (lf 10268893333) (lf 10268893333)) (lf 4362543153) (lf 1957999) (lf 94566925991980)) (node (node (lf 8191210140627843072142) (lf 1022408384944848918) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1663115) (lf 17114783975) (lf 139646903238752))) (node (node (node (lf 335889) (lf 1144040757645852700) (lf 335889) (lf 335889)) (node (lf 1433647) (lf 990879888347725836) (lf 1433647) (lf 1433647)) (lf 16711885015) (lf 3277079)) (node (node (lf 5435957263) (lf 113254932676660) (lf 5435957263) (lf 5435957263)) (node (lf 105015911211163) (lf 999907979665588294) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118798918) (lf 3449251)) (node (node (lf 12550660251) (lf 9372081014206750490710) (lf 12550660251) (lf 12550660251)) (lf 8412634141899923931268) (lf 17248936169) (lf 9060483124)) (node (node (lf 88255274378863047984037892) (lf 124807321747518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8707800064226900869260) (lf 141303956283577) (lf 86867861291036))) (node (node (node (lf 1384601) (lf 1026907583170478110) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 8117504219226196017166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 68725718491165) (lf 3522875)) (node (node (lf 1812111379) (lf 138546787385396) (lf 1812111379) (lf 1812111379)) (node (lf 4362510381) (lf 8560118002699601379364) (lf 4362510381) (lf 4362510381)) (lf 16712016073) (lf 3539327)) (node (node (lf 52228882915351) (lf 1022424876948422668) (lf 52228882915351) (lf 52228882915351)) (lf 8486466157489704943750) (lf 958547) (lf 1135009369739460666)) (node (node (lf 15503581351) (lf 1044959919126413348) (lf 15503581351) (lf 15503581351)) (lf 8781650092566125297862) (lf 140754468897004) (lf 1144008871808172060)))) (node (node (node (node (lf 1335431) (lf 1135009369000722460) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 1022431477373730878) (lf 12416589993) (lf 12416589993)) (lf 14564237461) (lf 3416479)) (node (node (lf 81000833945388945089052676) (lf 837764092986343468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825639461) (lf 747685509408800794) (lf 3825639461) (lf 3825639461)) (lf 17114587295) (lf 3424599)) (node (node (lf 10671546515) (lf 1135019264605519936) (lf 10671546515) (lf 10671546515)) (lf 12819325103) (lf 8389501005) (lf 918821194462494750)) (node (node (lf 105014032031895) (lf 140752723230734) (lf 105014032031895) (lf 105014032031895)) (lf 15638077641) (lf 2072821) (lf 113258758144078))) (node (node (node (lf 1613957) (lf 1117005965339246620) (lf 1613957) (lf 1613957)) (node (lf 3288702989) (lf 1022438076188426328) (lf 3288702989) (lf 3288702989)) (lf 135804653068487) (lf 3211535)) (node (node (lf 81605370723245044590043142) (lf 8486340039101441851438) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1107989974287171734) (lf 990893083829436472) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1876195) (lf 3457383)) (node (node (lf 10805780629) (lf 9372062994310682837068) (lf 10805780629) (lf 10805780629)) (lf 13624729795) (lf 8523735087) (lf 1144008872412823596)) (node (node (lf 10805821592) (lf 1022431474689376278) (lf 10805821592) (lf 10805821592)) (lf 51132727140365) (lf 2023655) (lf 1144039658738401380))) (node (node (node (lf 1106053) (lf 774706003769131038) (lf 1106053) (lf 1106053)) (node (lf 34637770743823) (lf 720660612304289806) (lf 34637770743823) (lf 34637770743823)) (lf 14967087307) (lf 3195173)) (node (node (lf 9731956877) (lf 136347495432244) (lf 9731956877) (lf 9731956877)) (node (lf 102816283967642) (lf 999913477223727184) (lf 102816283967642) (lf 102816283967642)) (lf 9076843046387410583718) (lf 3375485)) (node (node (lf 15944730714125) (lf 9371981942711529554020) (lf 15944730714125) (lf 15944730714125)) (lf 98530627489893313900199942) (lf 17248919761) (lf 139647037456436)) (node (node (lf 8412490009117514285188) (lf 124809066578008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1695823) (lf 136904835801273) (lf 1134993975837704220))) (node (node (node (lf 1138699) (lf 1144001175226941470) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 8191345238716696985614) (lf 35737416622125) (lf 35737416622125)) (lf 16980353229) (lf 3195205)) (node (node (lf 12013707411) (lf 1144052852273938484) (lf 12013707411) (lf 12013707411)) (node (lf 8389140525) (lf 8560118009296671146032) (lf 8389140525) (lf 8389140525)) (lf 614443) (lf 8925904924)) (node (node (lf 52228882882575) (lf 1022439170599796748) (lf 52228882882575) (lf 52228882882575)) (lf 5973286983) (lf 2007219) (lf 125353251864640)) (node (node (lf 3288670247) (lf 1022424878693253158) (lf 3288670247) (lf 3288670247)) (lf 8781650092566125265038) (lf 14093884496544902398014) (lf 1135002771930857500)))) (node (node (node (node (lf 1597579) (lf 6442975260) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 1022439174357893188) (lf 3959808043) (lf 3959808043)) (lf 134155184308372) (lf 3178761)) (node (node (lf 95117487743115) (lf 1135001672419377196) (lf 95117487743115) (lf 95117487743115)) (node (lf 12819308723) (lf 1044923084815794202) (lf 12819308723) (lf 12819308723)) (lf 140202699514015) (lf 3293529)) (node (node (lf 7895918115861830975622) (lf 1135024762163740736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226783) (lf 1941709) (lf 1026907585519583262)) (node (node (lf 122608365592731) (lf 1022418280415428628) (lf 122608365592731) (lf 122608365592731)) (lf 13893214411) (lf 8121147479) (lf 1135020364855738446))) (node (node (node (lf 581639) (lf 125351037239324) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1022439175968505948) (lf 97318390243469) (lf 97318390243469)) (lf 1108007568621101206) (lf 3178773)) (node (node (lf 6420178585566483398790) (lf 7896134300734210031662) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279119897) (lf 990896382364319806) (lf 66524279119897) (lf 66524279119897)) (lf 57731139018789) (lf 3359083)) (node (node (lf 14563942553) (lf 9150548944137946316878) (lf 14563942553) (lf 14563942553)) (lf 97926681079912863791333380) (lf 1958095) (lf 1026916381612605486)) (node (node (lf 2617548835) (lf 1044959918186889238) (lf 2617548835) (lf 2617548835)) (lf 114912724082829) (lf 13872496543863466164312) (lf 1144052852877934716))) (node (node (node (lf 1646727) (lf 86867861471262) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 936836692953399310) (lf 97318524510351) (lf 97318524510351)) (lf 14899970250) (lf 3211559)) (node (node (lf 10805715085) (lf 1026933971449659444) (lf 10805715085) (lf 10805715085)) (node (lf 4362559517) (lf 1044953871544025176) (lf 4362559517) (lf 4362559517)) (lf 57731273498665) (lf 3473789)) (node (node (lf 51129237069837) (lf 1022399588180606988) (lf 51129237069837) (lf 51129237069837)) (lf 118211393151171) (lf 17248886961) (lf 927843786880041018)) (node (node (lf 10846892702916925472774) (lf 17181728928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 52232104501263) (lf 9187586568371679461560) (lf 94562295316508))) (node (node (node (lf 10403029131) (lf 963857188119035934) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 999887088139354132) (lf 11879702697) (lf 11879702697)) (lf 53332690001951) (lf 3293511)) (node (node (lf 1220629) (lf 1144016568389730362) (lf 1220629) (lf 1220629)) (node (lf 8389042205) (lf 8191327260602071187536) (lf 8389042205) (lf 8389042205)) (lf 1941707) (lf 112159246352412)) (node (node (lf 10551960982613777399822) (lf 1022399588314824718) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 7047028805) (lf 135256306630834) (lf 139646903238720)) (node (node (lf 3825541157) (lf 1044959919260631078) (lf 3825541157) (lf 3825541157)) (lf 101553310987325458780586000) (lf 141304358953151) (lf 113254932578332))))) (node (node (node (node (node (lf 286739) (lf 136347495333916) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 1022431476434206768) (lf 11342766245) (lf 11342766245)) (lf 14027448465) (lf 141304359002361)) (node (node (lf 13624270987) (lf 9371972897029367824414) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 891800697216483350) (lf 1466419) (lf 1466419)) (lf 69825364418591) (lf 3457359)) (node (node (lf 10268876947) (lf 1035930175722487866) (lf 10268876947) (lf 10268876947)) (lf 35738356146207) (lf 1859787) (lf 126452897726492)) (node (node (lf 88521357582479) (lf 1022424877082640398) (lf 88521357582479) (lf 88521357582479)) (lf 14027399367) (lf 8389566565) (lf 112159246516300))) (node (node (node (lf 106501) (lf 1026932871938015260) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 1022439174492110918) (lf 12550791339) (lf 12550791339)) (lf 52232775720983) (lf 3326217)) (node (node (lf 918828891648401540) (lf 9298185928430976794668) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416508055) (lf 999890387479543846) (lf 12416508055) (lf 12416508055)) (lf 53332555800657) (lf 3490145)) (node (node (lf 3825410069) (lf 1144039658134208576) (lf 3825410069) (lf 3825410069)) (lf 4362592313) (lf 16980484301) (lf 1144001175831429150)) (node (node (lf 7010483411371519295630) (lf 1044959918052671508) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1695947) (lf 16712130791) (lf 1144031962157006934))) (node (node (node (lf 139271) (lf 1135032458745249820) (lf 139271) (lf 139271)) (node (lf 1062946280693907596) (lf 720657313635139596) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12691792317210438467608) (lf 3162391)) (node (node (lf 1187857) (lf 1135009369000722484) (lf 1187857) (lf 1187857)) (node (lf 136351858360472) (lf 936857584882286662) (lf 136351858360472) (lf 136351858360472)) (lf 9003074085041039229124) (lf 3375481)) (node (node (lf 10671579283) (lf 1035945568885276758) (lf 10671579283) (lf 10671579283)) (lf 13758963909) (lf 17114718415) (lf 8926003252)) (node (node (lf 55528357437477) (lf 124805711134758) (lf 55528357437477) (lf 55528357437477)) (lf 121509793800333) (lf 141303956299961) (lf 86865713807388))) (node (node (node (lf 1253521) (lf 927828389891932190) (lf 1253521) (lf 1253521)) (node (lf 105015105904807) (lf 140748226936846) (lf 105015105904807) (lf 105015105904807)) (lf 68725987057741) (lf 3277113)) (node (node (lf 14027202705) (lf 1117010363385823284) (lf 14027202705) (lf 14027202705)) (node (lf 3959791645) (lf 140752387833950) (lf 3959791645) (lf 3959791645)) (lf 15638257833) (lf 3441023)) (node (node (lf 1302559) (lf 1022413881831981068) (lf 1302559) (lf 1302559)) (lf 8486430125394151096454) (lf 1071986469257216176) (lf 1035930177937129530)) (node (node (lf 15503532199) (lf 1022431475628900388) (lf 15503532199) (lf 15503532199)) (lf 114912858267791) (lf 14020088513050675347548) (lf 1035922479140667420)))) (node (node (node (node (lf 1204357) (lf 102261024309276) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 1022431476971077688) (lf 11879653541) (lf 11879653541)) (lf 14832836805) (lf 141304291885304)) (node (node (lf 1155085) (lf 1026915279751774252) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 999887088273571862) (lf 1466515) (lf 1466515)) (lf 14967038111) (lf 3260753)) (node (node (lf 84023517438318590189256710) (lf 9298194943326812946490) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705583) (lf 1941613) (lf 837756401169678366)) (node (node (lf 122606352326799) (lf 1022438071222370318) (lf 122606352326799) (lf 122606352326799)) (lf 14564270277) (lf 16712114405) (lf 1144026464464650316))) (node (node (node (lf 1155205) (lf 113256140750876) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1022439175163199568) (lf 1417261) (lf 1417261)) (lf 122610110881991) (lf 3260685)) (node (node (lf 81604190059559036492267526) (lf 9372080991117006307372) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1107989974287270054) (lf 140749300826160) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1585320401457315920) (lf 3457381)) (node (node (lf 10805780631) (lf 9150512914241415659596) (lf 10805780631) (lf 10805780631)) (lf 1441187619047669808) (lf 8523735143) (lf 1135001673023848492)) (node (node (lf 8191210140077751713934) (lf 1022413882503069718) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1679437) (lf 17114783959) (lf 139647037456480))) (node (node (node (lf 598033) (lf 1144050653250650140) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 999887087602483212) (lf 34637904994343) (lf 34637904994343)) (lf 16711885001) (lf 3326231)) (node (node (lf 3288473613) (lf 117653516058676) (lf 3288473613) (lf 3288473613)) (node (lf 102816351084699) (lf 140750777221190) (lf 102816351084699) (lf 102816351084699)) (lf 9076870068535266394310) (lf 3473785)) (node (node (lf 12550627475) (lf 1144039658134208608) (lf 12550627475) (lf 12550627475)) (lf 1630279) (lf 17248936145) (lf 138547391594548)) (node (node (lf 88255274414891845003001860) (lf 124807724400708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8707854109071898132620) (lf 141303956185305) (lf 1026907583170199580))) (node (node (node (lf 1646745) (lf 1035914782559436830) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 8191291195521168441358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810637) (lf 3350935)) (node (node (lf 1812127763) (lf 139646433230900) (lf 1812127763) (lf 1812127763)) (node (lf 4362510365) (lf 6789194543922755797030) (lf 4362510365) (lf 4362510365)) (lf 16712016041) (lf 86870478536732)) (node (node (lf 34636696870927) (lf 1022425976460066828) (lf 34636696870927) (lf 34636696870927)) (lf 1646665) (lf 974947) (lf 1144016568994218042)) (node (node (lf 8486285992611741450374) (lf 140752723410980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8191291231262545068174) (lf 139104597410012) (lf 95661001654300)))) (node (node (node (node (lf 1597575) (lf 1144016568389681180) (lf 1597575) (lf 1597575)) (node (lf 15637815465) (lf 1022425980218163268) (lf 15637815465) (lf 15637815465)) (lf 14832672917) (lf 3514795)) (node (node (lf 81000834017446539126980612) (lf 9297996777246626889772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639445) (lf 855771900465889306) (lf 3825639445) (lf 3825639445)) (lf 140202699579599) (lf 3178841)) (node (node (lf 118208171532435) (lf 963883575726948416) (lf 118208171532435) (lf 118208171532435)) (lf 12819325087) (lf 8389500973) (lf 927828393717252126)) (node (node (lf 122606218076311) (lf 124805308383252) (lf 122606218076311) (lf 122606218076311)) (lf 15638143177) (lf 2007269) (lf 1026933973798649934))) (node (node (node (lf 122887) (lf 1135020364117164060) (lf 122887) (lf 122887)) (node (lf 3020201997) (lf 1022439175700070488) (lf 3020201997) (lf 3020201997)) (lf 122609976533143) (lf 3244303)) (node (node (lf 81605370723245044522893318) (lf 9297996778346138517550) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989973884518550) (lf 140749837697080) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1892579) (lf 3211625)) (node (node (lf 12416393365) (lf 963883576398102606) (lf 12416393365) (lf 12416393365)) (lf 1017924579749298371) (lf 7449731119) (lf 95666437619758)) (node (node (lf 10805821584) (lf 1022435872735952918) (lf 10805821584) (lf 10805821584)) (lf 51132458639373) (lf 2023639) (lf 1135033558995271782))) (node (node (node (lf 1187975) (lf 783713200876404766) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 747685508603494414) (lf 34637770711055) (lf 34637770711055)) (lf 14967087259) (lf 3260709)) (node (node (lf 10805715087) (lf 138546787123252) (lf 10805715087) (lf 10805715087)) (node (lf 855786745484361882) (lf 140751448309840) (lf 855786745484361882) (lf 855786745484361882)) (lf 9076870067985174806694) (lf 3391869)) (node (node (lf 1946378261) (lf 9372063007504822370404) (lf 1946378261) (lf 1946378261)) (lf 98531217785703672605851654) (lf 17248919729) (lf 102263507386426)) (node (node (lf 1026913085091496068) (lf 124809335013468) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 52232238784583) (lf 9445854497302812360920) (lf 1144001175226662940))) (node (node (node (lf 1006739467) (lf 7896134291938117009438) (lf 1006739467) (lf 1006739467)) (node (lf 11215841098488869093392) (lf 720658413683654676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1826911) (lf 3293509)) (node (node (lf 10403111059) (lf 102261024358458) (lf 10403111059) (lf 10403111059)) (node (lf 8389140509) (lf 8191291226307494019142) (lf 8389140509) (lf 8389140509)) (lf 109412288176133264657432618) (lf 9060122652)) (node (node (lf 52231030431767) (lf 1044959917515800588) (lf 52231030431767) (lf 52231030431767)) (lf 7047028807) (lf 2023651) (lf 138547391594560)) (node (node (lf 3825541159) (lf 1022425978204897318) (lf 3825541159) (lf 3825541159)) (lf 8781650092016033906830) (lf 14093884496544365527102) (lf 102258474123292)))) (node (node (node (node (lf 1335443) (lf 125351036977180) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 1044959921273897028) (lf 11745468587) (lf 11745468587)) (lf 134154915709076) (lf 3211529)) (node (node (lf 112711552835723) (lf 1144008871808335916) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416606359) (lf 140748227035162) (lf 12416606359) (lf 12416606359)) (lf 1144036915261587614) (lf 3318163)) (node (node (lf 1253401) (lf 1144031961552699456) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 1941677) (lf 1035914784774340638)) (node (node (lf 105014031999119) (lf 1022424877485293588) (lf 105014031999119) (lf 105014031999119)) (lf 13758980291) (lf 8523800679) (lf 1144027563976278094))) (node (node (node (lf 1171591) (lf 126450683084828) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 140752723869788) (lf 130304007577741) (lf 130304007577741)) (lf 1108004270018969750) (lf 3195157)) (node (node (lf 7600770206283894702214) (lf 8486430111093989425198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11511056563710483300376) (lf 140750240350270) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 107598678076773038304280644) (lf 3457387)) (node (node (lf 14564139161) (lf 9298122896727891165262) (lf 14564139161) (lf 14564139161)) (lf 11953940561512800755716) (lf 1958063) (lf 1135002772669693998)) (node (node (lf 11208532131) (lf 124805308432410) (lf 11208532131) (lf 11208532131)) (lf 121510062301381) (lf 13872496543863466164280) (lf 774706000279355420))) (node (node (node (lf 1187973) (lf 1134993975837884446) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 972865489972428814) (lf 105015240155303) (lf 105015240155303)) (lf 14899970202) (lf 3227943)) (node (node (lf 11879456909) (lf 1035941170838618164) (lf 11879456909) (lf 11879456909)) (node (lf 8389140539) (lf 140751985180760) (lf 8389140539) (lf 8389140539)) (lf 66527500754985) (lf 3506557)) (node (node (lf 1946329101) (lf 1022401787203895308) (lf 1946329101) (lf 1946329101)) (lf 127007486173379) (lf 15638077617) (lf 963872583899070522)) (node (node (lf 88859811084653856798556166) (lf 1022408385884373028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100949364644900102929465414) (lf 1024123) (lf 918828887084204060))) (node (node (node (lf 11476770955) (lf 9371909846634584522782) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 140748226986004) (lf 11879702673) (lf 11879702673)) (lf 69825498701903) (lf 3342663)) (node (node (lf 83417800140907063963435012) (lf 8486421110491804434490) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8388976669) (lf 8191345275000580702288) (lf 8388976669) (lf 8388976669)) (lf 1941675) (lf 113258757996572)) (node (node (lf 88521357615255) (lf 1022401787338113038) (lf 88521357615255) (lf 88521357615255)) (lf 5973352521) (lf 2007157) (lf 139646432968711)) (node (node (lf 7046766629) (lf 140752723427366) (lf 7046766629) (lf 7046766629)) (lf 12396576851988690042896) (lf 141304358756543) (lf 117653515960348))))) (node (node (node (node (node (lf 548899) (lf 138546787024924) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 1022435874480783408) (lf 11879653543) (lf 11879653543)) (lf 14027432137) (lf 17249067261)) (node (node (lf 11476885643) (lf 837764092583641132) (lf 11476885643) (lf 11476885643)) (node (lf 3959857203) (lf 936836693490270230) (lf 3959857203) (lf 3959857203)) (lf 69825364353055) (lf 3178833)) (node (node (lf 83572884127876) (lf 1135009369001033786) (lf 83572884127876) (lf 83572884127876)) (lf 69823350956079) (lf 1859755) (lf 138547525812252)) (node (node (lf 105014166282391) (lf 1022425976594284558) (lf 105014166282391) (lf 105014166282391)) (lf 14564270279) (lf 8389566517) (lf 1026932874287022156))) (node (node (node (lf 172037) (lf 1035940071326973980) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 1044959921408114758) (lf 11745452171) (lf 11745452171)) (lf 48934106488855) (lf 3178765)) (node (node (lf 1171471) (lf 9371972904725949218860) (lf 1171471) (lf 1171471)) (node (lf 16577405079) (lf 828759099197292592) (lf 16577405079) (lf 16577405079)) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 5972893717) (lf 1144040757645852736) (lf 5972893717) (lf 5972893717)) (lf 4362592305) (lf 16980484269) (lf 94566925893676)) (node (node (lf 8191075032088930599054) (lf 124805308399638) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 13893197963) (lf 16712130775) (lf 126452897726560))) (node (node (node (lf 139269) (lf 1144039658134208540) (lf 139269) (lf 139269)) (node (lf 1062944631225090188) (lf 720660612170072076) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12691900403601495359512) (lf 3211543)) (node (node (lf 1140973581) (lf 1144016568389681204) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 972886381901316166) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1892455) (lf 3408249)) (node (node (lf 102815008776331) (lf 1135024762163822678) (lf 102815008776331) (lf 102815008776331)) (lf 125907840344261) (lf 17114718383) (lf 112159246352436)) (node (node (lf 55528894341157) (lf 124806382223408) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898132676) (lf 141303956283625) (lf 927828389891653660))) (node (node (node (lf 1384593) (lf 963857187447767070) (lf 1384593) (lf 1384593)) (node (lf 105015105904783) (lf 8560145012202737745934) (lf 105015105904783) (lf 105015105904783)) (lf 53332555702301) (lf 3309881)) (node (node (lf 1204243) (lf 1144031961552699444) (lf 1204243) (lf 1204243)) (node (lf 8389091373) (lf 6789194542823244169252) (lf 8389091373) (lf 8389091373)) (lf 16712016101) (lf 3473791)) (node (node (lf 17044242358287) (lf 1022418279878557708) (lf 17044242358287) (lf 17044242358287)) (lf 8486466154191170060422) (lf 1153052362329948336) (lf 1116994971229945914)) (node (node (lf 11745419427) (lf 1022435873675477028) (lf 11745419427) (lf 11745419427)) (lf 122609439695047) (lf 141304224719069) (lf 1116987273641295900)))) (node (node (node (node (lf 1138823) (lf 1026922976333217820) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 140752723574840) (lf 12416524453) (lf 12416524453)) (lf 14832836757) (lf 3195139)) (node (node (lf 42334217805837) (lf 1135001672419278892) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 1044923084547358742) (lf 12550824099) (lf 12550824099)) (lf 17114587343) (lf 3293521)) (node (node (lf 10256777027746147745798) (lf 9371981919621785370682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 69823216705567) (lf 8389501029) (lf 86870344597534)) (node (node (lf 122608365609119) (lf 1022439170734014478) (lf 122608365609119) (lf 122608365609119)) (lf 15638012101) (lf 2040053) (lf 1144026464598868044))) (node (node (node (lf 1220741) (lf 1026933971449659420) (lf 1220741) (lf 1220741)) (node (lf 3288703013) (lf 1044959922079203408) (lf 3288703013) (lf 3288703013)) (lf 122610110881943) (lf 3326221)) (node (node (lf 81605370651179753903570950) (lf 837765192497971246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1107989974287270038) (lf 855785095008075832) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 827491) (lf 3359079)) (node (node (lf 12416393367) (lf 9371972922318135263308) (lf 12416393367) (lf 12416393367)) (lf 4765294659) (lf 7449927759) (lf 1135001673158066220)) (node (node (lf 88521290481808) (lf 1022424877619511318) (lf 88521290481808) (lf 88521290481808)) (lf 51132727140421) (lf 2089207) (lf 1035953267681312868))) (node (node (node (lf 335897) (lf 1144052852273938460) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 140748226920460) (lf 26941189316623) (lf 26941189316623)) (lf 16711884953) (lf 3244315)) (node (node (lf 5435957261) (lf 6442975284) (lf 5435957261) (lf 5435957261)) (node (lf 104466155454634) (lf 972891879459455056) (lf 104466155454634) (lf 104466155454634)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 12550627467) (lf 1144040757645852768) (lf 12550627467) (lf 12550627467)) (lf 56630687899719) (lf 17248936113) (lf 138547525812276)) (node (node (lf 125905692565667) (lf 124807858618438) (lf 125905692565667) (lf 125905692565667)) (lf 8707854107422429315212) (lf 141303956185273) (lf 1035914782559158300))) (node (node (node (lf 1646761) (lf 1116979577060065310) (lf 1646761) (lf 1646761)) (node (lf 8781505959233624260750) (lf 1153035863346249742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2072797) (lf 3522881)) (node (node (lf 10134659219) (lf 1144039658134208564) (lf 10134659219) (lf 10134659219)) (node (lf 8389140533) (lf 8560081975002093977638) (lf 8389140533) (lf 8389140533)) (lf 9150634525732254580904) (lf 94567060045852)) (node (node (lf 52228882915343) (lf 1022431474018287628) (lf 52228882915343) (lf 52228882915343)) (lf 4899528773) (lf 2023669) (lf 112159246352448)) (node (node (lf 1384489) (lf 1022413883576811558) (lf 1384489) (lf 1384489)) (lf 8781587041621250719886) (lf 14093884496544902529118) (lf 95661806960668)))) (node (node (node (node (lf 1204363) (lf 112155286831132) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1022431477776384068) (lf 15637881001) (lf 15637881001)) (lf 134155184308420) (lf 3547567)) (node (node (lf 81000834017453136196747268) (lf 94564442964012) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 891800697484918810) (lf 31339638464533) (lf 31339638464533)) (lf 122609976598687) (lf 3227993)) (node (node (lf 14429642899) (lf 1144027563506122816) (lf 14429642899) (lf 14429642899)) (lf 17114325179) (lf 1941733) (lf 963857190736281630)) (node (node (lf 105014032031887) (lf 1022407285298987028) (lf 105014032031887) (lf 105014032031887)) (lf 8560262142083443769540) (lf 8523817079) (lf 1035941173053407310))) (node (node (node (lf 188423) (lf 1035945568885194780) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1044959922616074328) (lf 97318390292621) (lf 97318390292621)) (lf 1108007568621101254) (lf 3260687)) (node (node (lf 113810124955787) (lf 9371783754641110941742) (lf 113810124955787) (lf 113810124955787)) (node (lf 1515577) (lf 891817190561988670) (lf 1515577) (lf 1515577)) (lf 1859779) (lf 3228009)) (node (node (lf 14563877013) (lf 8412679181188222074958) (lf 14563877013) (lf 14563877013)) (lf 1613893) (lf 1958119) (lf 927837189810274350)) (node (node (lf 88521290481808) (lf 1022438071759241238) (lf 88521290481808) (lf 88521290481808)) (lf 100344827939109294114947140) (lf 2039929) (lf 1144040758250029158))) (node (node (node (lf 1253511) (lf 837756396002246686) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 855771899660582926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14832722075) (lf 3309861)) (node (node (lf 11879456911) (lf 139646432968756) (lf 11879456911) (lf 11879456911)) (node (lf 4362559541) (lf 990910676015480920) (lf 4362559541) (lf 4362559541)) (lf 1908841) (lf 3416479)) (node (node (lf 51129237069845) (lf 1022395190134030348) (lf 51129237069845) (lf 51129237069845)) (lf 98531217821732469624815622) (lf 15906513073) (lf 102263641604154)) (node (node (lf 1026915284114751620) (lf 124809469231198) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535523106831) (lf 9445854497302812360888) (lf 94561490010140))) (node (node (node (lf 1812062219) (lf 927828391100006430) (lf 1812062219) (lf 1812062219)) (node (lf 11215908654132681310224) (lf 720660612706942996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 53332690001999) (lf 3342661)) (node (node (lf 12013756563) (lf 1035930175722225722) (lf 12013756563) (lf 12013756563)) (node (lf 3557138461) (lf 8191327255104513048646) (lf 3557138461) (lf 3557138461)) (lf 1958125) (lf 102263641554972)) (node (node (lf 52231030431759) (lf 140752723214348) (lf 52231030431759) (lf 52231030431759)) (lf 5436416069) (lf 2023603) (lf 138547525812288)) (node (node (lf 7046766631) (lf 1022431475763118118) (lf 7046766631) (lf 7046766631)) (lf 1712209) (lf 115457101795695841518534718) (lf 4295393308)))) (node (node (node (node (lf 1597587) (lf 138546787123228) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 140752723673156) (lf 11611234467) (lf 11611234467)) (lf 134155184144532) (lf 3227913)) (node (node (lf 774698310208405636) (lf 8412679162496524402732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819308711) (lf 747687708834709540) (lf 12819308711) (lf 12819308711)) (lf 53332690051161) (lf 3375457)) (node (node (lf 1677910037) (lf 136347495694400) (lf 1677910037) (lf 1677910037)) (lf 17114325151) (lf 16980484325) (lf 1116979578067157022)) (node (node (lf 122606218043535) (lf 1022425976996937748) (lf 122606218043535) (lf 122606218043535)) (lf 1679563) (lf 8523800663) (lf 1144027564110495822))) (node (node (node (lf 1237127) (lf 136347495694364) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 140752723886174) (lf 792728653582860428) (lf 792728653582860428)) (lf 1108007568553853078) (lf 3227925)) (node (node (lf 7600842263877932630150) (lf 1144009971320225838) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11511308765289616048152) (lf 936856485370658884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 107598678076773038304280612) (lf 3285391)) (node (node (lf 1269787) (lf 9371909873022863589454) (lf 1269787) (lf 1269787)) (lf 13490495683) (lf 17114718439) (lf 1144009971924451374)) (node (node (lf 12013838499) (lf 1022424877887946778) (lf 12013838499) (lf 12013838499)) (lf 114912724033677) (lf 13872496543863466033208) (lf 783713199668314140))) (node (node (node (lf 1253509) (lf 837756396404949022) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 990879888481943566) (lf 97318524477583) (lf 97318524477583)) (lf 14765605018) (lf 3309863)) (node (node (lf 14026940557) (lf 1117005965339246644) (lf 14026940557) (lf 14026940557)) (node (lf 3959857197) (lf 999920074293493852) (lf 3959857197) (lf 3959857197)) (lf 13282196222757367775272) (lf 3359103)) (node (node (lf 51129237020685) (lf 124805308317708) (lf 51129237020685) (lf 51129237020685)) (lf 127008023044291) (lf 17248690353) (lf 102263641866298)) (node (node (lf 10847144904496058220550) (lf 1022413883442593828) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 100949364644900102929465358) (lf 1040507) (lf 927836086473162780))) (node (node (node (lf 13624254603) (lf 1134993975838244894) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 720660612841160726) (lf 11879686313) (lf 11879686313)) (lf 53332689936415) (lf 3375437)) (node (node (lf 10182728842672787832836) (lf 7896134307331279798330) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1564735) (lf 1958115) (lf 117656804573212)) (node (node (lf 88521357615247) (lf 124805308334094) (lf 88521357615247) (lf 88521357615247)) (lf 7047094345) (lf 8389599349) (lf 139647037456448)) (node (node (lf 3825606697) (lf 1022418282294476848) (lf 3825606697) (lf 3825606697)) (lf 12396644407632502259728) (lf 1153061708850118878) (lf 6442876956))))))
set_option maxRecDepth 524288 in
private def p19843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29601680a489a712d426944d1896a1342267c4b5099d133625a84cc83a300c40e841d5806207520ebc03103ad0d2e019834a802700c40094bff8a2e2ffa35dc0410d75306605d8083010b02142854c1786ce12dc2bd4c158af603e4607c5070a0a022c5b84be397c60ab2606c225062609b2605c4b503d6308a5ebc58d09ce17525ddc04308712c7e25c850703aa090a550c39907f20f7a4a3c58f17ad0b0616182c09283250423e8479127925064a08483128d13162c68b1f09891dce2d3843a8e9b04ec0dc4735826204bc2ec41118b522fa415a82ad178a0444160c2c100e1004e02c801303a91cae29d84010acd1b565dd86d48e1f12d461140538e1e014c3a247298b463012029c74d00a6302c39582f305ba1ca2395c74d00a61c3c1128c268e1f014c605874d182a0be439540538e9a014c6128c1700a730a43a28c2900a6018460c86bb0aea1d3402e87730e1e303c610470f8a0e15e416a8575183a1dec39a870f13951dce6068c290e9a00cc5ff877318362a82614cc190a0e1d3460a8c27805a00c417982470e4d30663a68c19184d30966128744984f1d1417a86f2984b0b743a04c2389c616946014c178e9a0bbc60b4c2185f2307a550cc1f038e2a8260fc2ef0e55307618b8c048e1f0c440a5870e8d0b1b043424c1b805a00c4110824698331d346088c15182f0b8c3aa4c1585de1d32608c5a905121da62c7857a8e9b1dd43b4874d1822141c609c02d0062091a608c2eb0e59303e1448221056a0b54156817d165d303602f805d062a06ba605c02d006209e410e8242954300c455047698b1e1d343ba87690b5215ea3b4c28905ae1da2604c29b0af5301e0f889fa97db01445f68098980b14e43004c038a6e133a600c76905ae1d325ffc4b30b1a139c2624bfd889610da356c6c10d5918c601a86cf0c6202ba5fdc52d0995187e361861f00a12f465e8805097f32154186885e97ab01445ea81c897ef2d5415846ab8d561b2c36c425d84ba07b25facbe117be1762322c6cf0c892f7e09c8bde97e70f5c213879097e32fbc44982e311112fbe17382f9118118f6368863c97db18a430e4beb81d204325f4c03f00820ad25f3c2ed05e2223a34bc6c30d2d2f9636786308d131a24314c6d10c512f8e0d082b097c304ec5efc0e100e12f7601f804105612f6e1c885d497b3038c0384bd7889e17625eac6530c392f465e8861e97a704e40dc4bd18d861a2a5e7c28100e12f363d887b300e12f2e06c8070979304f40384bc7889610ea5e2c2b5055a03d4097811a895711a42554bc381c206da349c6cb0d2519c609e821301ca01c2335c6710cd51ace36086b29783060c0d94bbf96e2142a5dec1b313b52eee36b86a097172e2c36a46838dc21a0a5dcc59d0a5a17ba5dbc0d701792ed6282845e97670d442654bb18ae60a3c20b834100452ebe10982c4975b14645824bab88020fba5d4c38f00e12e9e110828905a52e961cf846d08bd2dce5d282d308be0a3c1488b728c4318840284ba58a12117a5d1c14b1705199e34e86668d7b146c2b044f58d7a13d25d0c5390bfd0e9e28e83a5074d2e7e2d685fe973b14242304b9b851e0a445b984609733142422d46138c261b525cbc2250a152e5605c83f097270d241e34b9184422d9a5c7c527160917d62ef85f4971b01a403681b09717184c35084aa97130d840da4b878a6217d25c2c53b168d1a9629c8b028c2b185435248d391a60bd44024b5b862a14245ad4b6f862a2dba5b3c28916cd2e0e144831505a12e062da843e96ff0c5c5814b6d82962db25bec5b502320ad21d3c53b0a150e8e1d383a300452dee2ef85e50dbe17c62ef859d0a5a17c25bcc4b50a820d842d884d496ef0c7430046bb896a12e40f646198c321aec27a4b498a3a2d24120827903d92dce1d58b7296eb02240a68b738752008a1d0c3a1073a008a5b8c4b70972008a5b7c28905a92db6246846096d7167c24185ee8d031b043404b698a522d1a5acc5df0be11b7e5ac86de96b70a245ad4b67862a0b3a5b2c25709e60f7a5b1c5b5091a2d8608c843e8bdf177c2f74b5f887a11042564b5d827a0b125adc14b05a92d6637086d28cc31b0433046218d7e18825abc33106c92d560188205037a07525a9c0e1037103ce079857a96a300bc1468106836b16cc0da4b4f805e04d40384b4d837a074a5a5c041043a087c0f64b49840e0814120433386660f9c1b4836707c60cc41e343e787060e141e3433387ce0cca5a3c2210a152d1609e839516852a7e0fb81fd153d2d0e020820900e12d0622c850a967f03c409a8106967b0e7c2854b3b886615ea59cc043071201c259bc02d166b03c40834b33813e028429482409663036c0d7409f805a027a329c6d10ca52cbe09c81b6965b0e4c0384b2b828a05240114b29963a129a0d6c11903590ee61fc839907712c9e2338b2587f212aa591c4b309892c862da857a8cdf0e7c22f46178c2e19ba58fc38d0ba92c76583869e96370a242bd4b1989122c5e1d2845a961712245854b1585120b3a334c6e30dae19a2589c289044a0b3a588c5930bd52c3e23785ec961b0fe42534b0b874a1182584c4430b3616fe2c182b90b7d2c1e37086de960b164c2f64543827e117a0dac4b50a8607ac26a41b3836601940da433386660daa581c5af0c052c06237845a95ff11dc1cc835107b9) (ReplayFast.packedGroup 6 0xe6c26384210dc211b41e345fb8342063c4e989d1138a27344ec8a9f1386269c4bf8039005612ec09180cb0c3a198c27045e78bce172c306434784260d1a138c4c70736146c200853b04e217ec2b28217071213bc25988e707e2246c285808304ce2476162831f00ca02ea48dc4010a76146c2fd8565098e09c41c4821709de12cc151829b0c1a16442bd491981f2008a473c4b3073617f43068591065b0a8c14d8b3b065917ee13884010a360e6c29d85fb01ae03741f883cd0bfa20e6239860c8bf7131c28d84010a7620e41cd85fd0bf60fc413088e30dc20f2c03c831f01751b861c186e091c7084c021839b18ce0d64038812f087520e61388838913f11cc1f348938376072211dc23b03a520e63068213058a04d42c9847308351f6e4cc8979133a268401c80cb00562f4230bc9a5053227aa172c2d905ca1fda28ac51505ae0b7c17087da8a2b14543ec82ed1125145617b82eb10150d1e11b889e865b010c60b86e10bce0f1a138c043098e100428d839b18ce14ec17f82b70c1618242e785cb0aca09c410983470a2a0b041ac891b129617c43758617065914561cd851b080214ec03480d701ba0a0413e80e107e20f2c1e686e1092e0c8c63284b903a2105463443478586100429d851b0aca084c021839b18ce0d1c1ac807101ae12241f84347898e100429d851b0aca084c021839b18ce0bfc1a3851505020b041f38463107122860cb8460907320e4287891905de238a41cc8a10b0a2dec41c82fb11cd22864a488e30b0e2dea28ac4c707360bfc44f83f10666118c28a434796460d1c370489f84c2035c14145158a2a227c179891d17e2246244fc5151142227c5f8c58516f514562878515113d1ae65f886b905ba0bbc4434c6d85e61fda635c2fb05de1f6a634c9951386257c14c8235111d319e019802d0795067625b8367092e0fc40ce843a98cb0a245904c578512315a631c5a90ed12d265a4826c98c315040f484d498bf18f43234c5d81a6029252bc16714ad316e14482ae98b30a2418b82d098af0c4c11282d498ab188462a45f38b2e17ca62ac699088d1a2629385ea812b1a2404a4c5381ea046a628c5af062e1802627c5410b620d842664589838e162425f4c4d862214cc2fa4b778b5e151c5bb4c4b851607b2624c21d04d9311e10e850a988b0d3421e4c258a823092621c0790045086629a82189883187c31a4c3f815614d45504c3d8afe2fb261dc509048930e6033806b03612efe0a7814d05962efa61bc069069530d603481b69867106c20c8595069530c61a08416985f12045924c2d963a12a2615cba508da053c1484c2984420b3a5e8cbd107f9309e28785850bc9030e04180c2984b0d841f546a1960213ec58844f18d421a7c3098b070bca13c42f74c1983662af25c3c4410b752b6e19883628cdb11b460c8adb06920e542288137083d0ce62328bed07f22e1c36e4051867219b4028469d8a3e16442f445218b0212f2274c69d0d89131627484c4868f14841a38b229847020405d4c218b0213642de4c1d826a041a5efc08101852b6e2908bde95472a8c2648ada84ef187432f8276983311b41a48416972714845c94bfb810202f22ffc5a30bfd0b1e1cf82c697df0e9458042c788da116a143c287058d2fb623285130bc92fae290859517bf0d2459146bf87f21afa5e2c545173d2ece29284730bd12ec607181b0970f18542534b4981aa01c2599c51308ca2dea58fc4430b752bfe10d82c689eb15142ff4219843213d21f6c50107d91b8619883668daf13642dd429185222ec2368c02517d91b3e01e8c188d9712cc58f46c997d22f12361c04116911b060168b32898b12cc26245a18b422eca199c04306651afe2978afe8d730bcc5f746b7806e2faa357c4b117f50976020825c8d53084c5ef44bd895e12f207ec02701f9132e25884ca839700a40e541cd805207320e4c02903910cee015833a867300ac19c4095804a025204bc025012d02460128090812700940494099804a0262087c037021d043601b810c821700dc0854101804e0402056c035015902c601a80b0815f00d405740b5806a02d2059c0350165077601c81dc83bf00e40ef41db8072076a081c02702050cf6015833c83c300e40f040ff804e03fa1aac03b06a90d5e01d835686a700ec1a945f38bbe17ca353c6d70d511a7637086ae8cab1afc32a462d8d7e18b231bc6bf0c6d1a3635f868c8cf31afc33c46918d861ada32ec6c30cb9192636186488c7f1b0c31f46518d4e194227ac6c109e919de36586c88cdb19b433b467d8cda1a42339c66d0cf9198e34e86b88cbf1a7433146598d3a197a32bc69d0cad183e368860e8c4b1b4433946238d9e1962028c62500a1187631180508c37187402846118c360142004c6110011183e30780088bc3177c5c342c78bc20b1a2f2c5dd0bc917de2ef85f6897f12bc25f44c1895e13025dbc03d176d300e25a8c028e57146c3954b17891e2c5a5abc04316ad2dae2988b6a969b08145a64b3f805e2cfa59ac02f16692cde09a8b3683db01040f6436780860d9a1b5c04306d50d96021836486c7010c1b1436980860da20e9c03103a5306e238866e814700b405140a1805a028219ac4b70669041e0178106817f00f405f40c3807a030a26ac4b509a9046e01f811a818300f406040bb807a02ea05ec03d0179)) (q (ReplayFast.packedGroup 6 0x12e464e4cc98ae2105a663c4bb139933160978cc38aea12d425b843d08760f8c1b24a0f948228e42dc8a0e998312cc25c821103a932fe14085668d97017403380df01ca1b2a65ec4b5096e10b41b34cbb81be159a13ac24f04e91bce37986f500e10ef61de838b069532e613f82170ac532de282847508c132d6078841e97bb15d42bc8bdc99671414658c45f192b00bc64a4caf8aea15e425a84b9055e0ac418d81ec995b017402f81b8995700cc017841e995306e44ec45438a0a150a653c9d512be056c0af89bd190e2652652c13d00e2084c10782429947037c2054ca183da0ac25edc5750ae20e4c5ed4483890621da64dc1491935327e2438934993b083c0ea4c9b828a2dc251ac9c913860a5c4ca49b9944a28d421389b8993309e42b14c978ae2106a64ac0f100f62dc2649c1b90266106a648c06701c2036c3654c8f80ce06e2646c5910bd92c8e2a2849b160507465aa81d10a462c8a645c0ef020d07460de81d09767164c5d94c8981ba027a643c13716690f2e06e80e5079532162e285cb0af5320e28d8c81881231fe06d83cc98fb155c2a8850a96ff03843a647ef8a722dfa3f6c7ed0fe61fba634c60718d11fce28c8c6e8d13162c34447ef8fde1fca2d0c41d078a106a258c4b10b4131ee28c8b1098a314e46284c798916180a63bcb7116352e2e5c585e498eb16a458d43dd87320f72639cb6d0296142416a45258a4a11cc5824c718dca19dc2dd44e9960e2ee2265c5bb09d2132a637c46f160931a629c8b9e988f0d445b584830dce1a141ee4bd18c0a2c425d4c34917fd2dee1a0833496c31a9c3634b3b89661da254fc14b17491fbe17787ee946f0e7c1e349fb89da014c038498b84aa076a4a4c2970391184603c80d3013e028405e80bb073615244a443d1931618421e4c3d109f60f2233ac6570ce9264626481dc93171914311810b03b6059432fc24b01750fce339864c87db0fb41f942758c3a197c13a498180d611424a5c069037125262948c46923b04ec22848e780da06e2471c0770c61228606d874c878716d45b043bb87760f0c28542b383f600a401b81210c410aae15985770555227e09380e9084e043a41cc4510b1e16942bd47db81ee15ea35bc0e901fd1a6e07f8c5f0d6d0a9e0df81d4853b0a9c14e857a8d2303ac0a980fe8d1f01ec050468b80ea02bc04986638c5218ca146c28d004517ee0768141021a192432740bd80f2034c05e45e78af215d415844df80fa037c0504433874a12442304347841a0752196c20f03a50a6e0708b2e852300cc5d4425991aa226c16f88f8808f14ec200839b04b20fc428d80470a160a442b282170b9e0cb41a383c70106099c14d43478106099c06980bb0a360f1418f8b050c190cb61338083079a0a6e239891d0c190a4629d8401073609641f880470a36156c2858347079614ec200839b07e2035c1f5851b054610cc47186e084e30bd447b4259808e146c200853b04e2159412c81a311cd0966200853b0a3609c42b2804707360fbc14885cb0b8a10cc02182130736142c12c832d05362cec60b4291880214ec28d82710aca011c148843385460a7c601429184260e6c285825905220cb60348383050608dc1e54291873617f4306850b04b20a442f3832c8523010c2fe839b18ce0ccc1e68433092e01f42c98323052215ea138c2170b9e17f4306859304e2106c09a82c4898f01dc05742718b9e20e20cec1f303c104762d984d4808f0e6c28d84010a7612d425980470b9e085c277838912960faa023c2710802146c1cd853b0aca011c08e81a31141047629d84010a3609c42b28047096a0a7c1098575096612e41cd83ef07e206742fe838307ce0f2c11d811d0b6e20e208ec401073614ec1f784b50aea06741c1836d0bf60fc2023c4b5053e0e6c63383ad07a6131c021894907e217f44c5811d07962a7c37083830c1a108421a86a90b6e269c01b8123008e0e041be8a2e808f111c34d86990cc61a34023804b07fa27dc0fb8a2e808f137c0238a2e823b0f4c1cd829f098e25241f885fd1316084c25984b9075a037411d811d0b6e1a3c59789d900720e040fb84df0d221a2c4e8804787fa01240238a368d1f27744fb89fb130207f41be80cb09be0ff4331868e823b12e42598213047603741cd894907e217f4021829f18ce0eb41e9860d113e1aa4038811d0fb627744fb89fb130200a40fe837d006a28da3edc57104260e6c4a483f10bfa183444f80dd00862d3c20d83c518ce01c408e84b9096608ec1d683d300721f6c4c88a1d145e27ac065802b06f207c45e847db80720e6c6338213008603741f885fd0c1a227c038838103ee1f6a44fc39b113d1f6e14f8571075a0f4c08e81350272106c1e287db004e274451bcbd1019625fa4c5c213096612e41d68a2b13f228dc0fb837f1316032c1fe868b0cba1a4426f85b70c1a2a7c11d89e70376077a54fc473079925262ba84b507360fa406b826111c602ec37080790795131e283857907360fbc1f580d704c217f41918c2305a509c6200851b073614ec263827107de0fac0d189490966252c2b2829f01ae2cbc4d2c9d91333271426489ce929717f42e7821709de0e3c41c83c6929310041cd853b04e20fbc1f581a30a36239c2b282170b9e068c285808304ce02ec48dc0650589239e06b82610d9d09c6200851b04e2) (ReplayFast.packedGroup 6 0xc6c0d6490785ea0b6c48348eb9b0a23ac176884096b30bcc1788840963714ec2008564907714cc5ac44858b66300a241c83b090a120a41dcc9f10f516462598591163506a64208c27107502fe0d581a9010202fa5cbc53d172d358629e8d609b2f053c0a68b7089eb123c27a4b9f89162e7a602c5af063e30126c2c2f505de1ffa681c51b08023612581c31f09322c0a24dc49b1a05291e0ae8a46976f06240d94547827606da266c53f09990c862d6854709320c843014b7580aa008a0f3cbb703ce2dd26cac39f0799364e34083b6926313644984d918aea0a2418a8b6f028e2fa40a18b709b1f14142bd433b89760cea63bc14d18ed16962d284cc8aef15cc2bb85da9b1b010402184d49b171b841f54d6b844235aa6c4c3a51729361e0c081ae863b151c18e8b02803f0b6c16c87e88037006c00f81509b0b0e6c1e64d83864e2aea59ec51b167936060358065050535fe109828295132a240b98a5c9afb297c545817315bd35ee06e80a496270c4c589435f80860d7c0114d7981be29c257bc35115ed0226044807b079931261228c0918912ede1348bb704dd2e562a48b949aef01ec0514d758a3a159a6b9c0ef023512fe2878585097d35c61d580229adf0ea422d4b69873e2da26b0c21d0a3a142a5c2c38906c517de28e83a5170905ee2998487015605ec2fb49fb8032087c67b442d89d627ea139c1fb04e50dbe65e842c80a30dbc028461d83ee187260bc043182d35561c08d609a4b07dc6924d0f80ee343a623c531188d19b62ca866c88930e042244d39824a35525d0c03f1741195e092865686ab0dec1aa46678246199a67dc3a91a7132e60c181b0912707c444949918a3a32e2345c0c70d1525260fb899085cb07ec4a442df85be0b92635c2f918d530862cc8c20987f11fc61f44c3871e130a131c3a504c5324627c8c908d9713e43654199833233ea258c52f096131862d98c608477083411d46af8b3a1aba12ec20704b9341e03c8d0699b3034c66c4b23863e2c8a56dc38315b52d5e1c18b56969b00c45a64d6d8a9202e41374d6b862e2c52367c5a30d9d35a618b87288d13182c3444bc98b5e180233ac21317910cf606f80a483970dec25d80a1013e0eb4116833d0cea072a6b3c5b109a5359601b81230c3d072e0fb84bb010b06ec0e5408381ae02fc04180848873125c21c4d638a920fba6b0c2031abf04a430f4d5d8a3a1592224c1290b7211226adc0dd14e1356606b8c229aaf140c28483f49aab0a5c0814d5381c606e26a8c0df07821a3a6a7c4f70a0609026a6c5a7087d352e071874c965b08545964d498112021c2854d2981be34a26a3c0e50815351629d839b0a36142a5ecc14d00452e860968bd88d9f18245d0425b84b6035c3674d4387320eda6a0c38506c934fe59a8418991b147c64643c987920f1a69dc5b50879130636d86ad098105ee69d817a9a7b122c22d4d3b8ca21ba269cc01b003e2bee0a8845e94e301ec04f452994e22bec1eb8af6879314a404f83c89a6f14dc2664d3588be060c22d4d338d3e2c1c5b54d31891a116a085c0e902151ade08f86b69a5f10d408d48e58b720a5c4724d2d80ea34b2692c2551a49323e0358c8e9a5b031c0494007800e072a1ddc3bb014134ae0c481b09a530efc0504d278b72111a66fc0df19bd349626481e090730f64057442d870e04ec2168838849310241a5423f847e13f4124483990720d9a691c421021d0fce08783f306ad34861c483669a3f0f1405044958b5a12546814c5f81aa06da085c11f18be042a629c17d18a5347627385170ac51ca630487288c2306643084c0980f2034c050472585463022391c7250e4601c268dc39108a1346603d86c0801b003400880709a2f002c00780709a1306546844d158722038c2054d1387220f8c216836281e7041c2c780f280a300ec19780509a23085c277407d80fa01fc2854d09885e3422261c4c30695343e0b3824f0159131e0b384c699e3009c6784d0d804e049c1be8cf086ab0cbc26483549a17065c6114cbf8a3a32fa684c13118a5341e069809e9a0b00b406d8070812b0ddc06583b100ea02541fe4d038a8a180a5e2c4951789098e248845a84b7096c131850a9a0306546294667884e043232bc0eb052e03f215ec131085e046a139c1bb0cb2199c32b81c903b609cc15e461d80720dd4264861d19ff19640ef4cfd893a0e9422f4cfb87d22fea67cc44b0b1e107234dc11f01d205ac0ab869a98bf317c07f40838106096c05f4b2d81ca2cb23dfc7d50f860c343df4cf78482091c06e80a0933702045b842938526278414c899a99eb15c419b841c99e7047c085c0e9021533762ba85790316061415a4c0799ba28741bb8a2e93bb277460389ea91270a644494cf18c42190407f4cef81a601e405d4347896612e41a3494b80da252a676c0d101922622675c473069533a62bc85750559339e0708ce5826606e24cbc12d0bcd0a4e14a8293132d338e0998ce181b606e266fc3c1014127760fe81f713b933761bf837b142d2f560dd8bd4904b209c26c8824961f149c2b88b0e99b7003c02a80a099b301e405f4cbd870e32f266bc9d313ae128c4e8491b80ce246a66ac12d19a7061c0d74c9180ba3242668c50508b5333e0c0817d055d333659a80571929322e0958c8a999712cc25a821709de01b41624c9d8966))) (q (q (ReplayFast.packedGroup 6 0x6ac25885830ed61bdc17d87428b171db42d581e28b0711bc34e44b18ece12c42c187428963015c02d84510ece06ac3af8475088212c43b583390eb22fac26b848b0eda165c63881ac896312c4303876c896306ac3b3875f08ea11042cb81ad0dca1ba433b86150b76135c5f58759161a119c37b41ab88ea010c02084410ec212c40d5876b0b16181c2ac860b0eda13443b381e30b02165c0d684d918e1162e0d5876b07a6016c02a84b11766102a0d5c7610b0a11d402180410882162c3b681ab0d4e1d9c2cb81ad0dca19dc2dd84d709b2359c0f146a78ec2010438788c303c506ae1e9805b0ec21d7c02b804108a2127438788c30355162e02a8057008616ac0f1858b0c12112c3ae8351092606dc566458b80ae016c245845089631d843af84750882162c3b5858509621d9c35386d90da619dc58381ad0eda16ac0f186b18b321b5a0d6c53103591a9e3ab876089631d842c5876b00821c3c0f188c30c1216143af847508820ce43ac86bd0a36135c35386b10962112c3ae46a78a1e16143538613097a309c19b8463146d230e3af84750eda2ee437186130eaf309c23486f68b171d5c3b688c30b1611bc64f48c38c0e16ac1e9805900b613bc5d985190a72230a3abc475088214c463d860b0ece165c2f786e50eae19dc2df87428b5714fc2d58d8c96db2b241eb8ad095c72b8c2648aca96b735bc595845c8b4b138c2d249fb8b1631d2291cb5b16d9073e29181cf13f52c9e01f8043087d05ee188817a8bdb0284052851d00f90cc61cd83bf06620fba293c5270bd92c9648d8bd283270ab40c982b08a8b15141fa4b1f870a0d9a588c60718f5247e6c78460921f12d425984ee921b08440e948e98b26319241fc83f11d20bb448f490b8a4e31ba482c07b0045240e2878bf0902b369c40a82f512211af629c86bc8873143c23283f9087114be26c84b08997166c1a8852f099524061658b9c91fb166c58f48f787120d92461c5611a8e158a459c509078d1aae30686aa895711a425586d5184d1abe26c86ae8997136426548a389023132408c30d0be91d9606e868e8ec70d842d88c2518c2045c1d146c5862e1252352c6e7189919c629e8b3c8b7b146c5cb44738b1a14e42d184728b130fac2a4c38706cd143623f8b2483c71fcc0f144c584ee07fc10085bc88e7145c2738d1d17ae13142b086710bad10e62c28b8a876f0c2424385e085730ae42c185bc835706ac48081e306b70e942488b0083570d6c0d58467102106ae0d5890306b610e4249890f16d61ba430a81e30b2611cc373868107320fe423b84a70882110c20b890b066e0edc286852b8c162c42239c46f03c510e60f1846f06b606ac481847703c6164c58084fb162220442338c9f0c16243c4858b6b088630b21f6c493058d0d6e47b835b160e23f40f181ab1206164c2398c9f121e167c5b588a3120222cc200858886b723dc0f188fd176606ac481835b0886182c48543c38b52176a1adc1e311fa11cc2c9835b193e243a1adc1e311fa2ecc36281ab1206167c305890b0b7e230a0f1c1e312190d66249827b863e1a920d6c5970bdd06ae48281e3121a06b40d5890e835b126463441ab835611f40d6827b1216165c2f786e90c2a078c4868c7311fa2c9c408427b8356078c48683d30896162c2d3848d08de10dc5ab841684e3123416342278a722c0a0f1c271102106ae48084970ec61d9459185b50232243c0d588b311ee24140f188fd0876112c485859711461b8c3098c3d17de24320f1c901092e0b1a0d5c1190b6a125c05c831b035609ec11381e3087604ec038838707220fb2113c31b092e0f0c5be8d6d06b6089c145427b8172152407180e11b3906b629581ad116614cc581890e835b0c84487853112021624190890f0a6224043b28763017206b408c8497063606ac21c83590b6a1014038813b087506b60d68321121e14c4480827b1aae078c6d54d578642243c29889010172125c3b187650446355c1ad8b2a835b0c844878531120202e424b81ac8873125c21c83ed072204ec202807097ab07c45ea40ad80ea02b26e2c58b0bd1370e1c68033007a035c33a4dc18c1a158a6dfc39b08020f1a6dec0a31aee08ac1694dbb802e019408346ab880214ec35e44bf897e1aac6134db981d233c26c8c2e305ba235a4c8c27f13210cee1bd833a803f0b7400f4d0f8192343a6c4c5071b2116262488d888a2314442c443d180720f426a1c51109b216245b08c20899b16ac266494387f2350a497c943125e11fc19c4da785b60b7442745b18b62369a582c4fb160936de35585e49b6b0b6c16b88069b670cc41a54db18c7e1ada64cc51d0a7a32625c3c47d16490f761fc83dc869316545f5834909ae2e1c20b4daf98120fc2624c38d083d087610e8c489b5715246d54dad96ae10f26d5c0b904d536a6237845c961b11f45864da786c210fa6d2c159149d134629b84d0850708841414da388b22efa6a7c213169d26461078d4f132136861c9840a98e70e7c2388d309737052c2468b9b18e5367e6a481509b3b2e54284826c9b3715bc15846198a6a0e6430c4d998a0609126b8cd6f1ae2116a6c2c531090e17ba146c5b50232123421d428b85160a326b9c0a31aee01fc22f4c9f8a32181c2f44c79891a1172601c5ad18f12d660958d7291470c1c41d47e196b2228c17a87e0835b) (ReplayFast.packedGroup 6 0x2f742ba857901c604ec03882050ead1b2e1c885750af212cc25a84b9124e1b2c0e98b4d00ce1eca365c3910aea15e425984b903aa2d5436587b380d60ab4158843119a626623cec50709f209043ce47538aea135c02985710d6a176c20285d70abe2f7442785050a0e13e43a98d4b0f3a090c64a87ab881e117a3cec84717a11d4e3a9857509ae014c2b886b50bb6352c202478d93be12ec50047538aea135c02985710d6a175c202855f0ea6211c46b475380a60a4a3a8c3bf06951cc62b8841e880b213c20286b50aea15c426b80530bb62f7427f85050af212cc27c84b70aca2df4098875308620834398803308260d2c20683cd01ba01c413f8207055a1ec44e18751146a22423a8c1c705e6235a106c4b3097200c41068bcf03a51cc627f84f909ae15945ee8505096a12e43d9820703da09e413e884d00e2358c3a88c670f561cc43ce81c70f1a0fe44f247b396fa15d42bc82ad0f622d22218c4b5096e10c41b347b181c2334a3a9c57509ae014c2b886b5089a176a202c6b50aea15c426b80530bb61134427805309661ad42ba857109ae24942ed84ff09f210142b28b7d02621ecc13f82811799101642784b3124a1ec42028d8905ba2422202c4b30d6a014c42784050b0e23ba202c57509ae15c42ed85d7096624944a6855f110a113c2208405036e211a202c409080a24ba35ac4d7011a014c25986b512aa135c3a9860d141d1d4e25986b509ae014c4928b7d109e04c43a98881179a0a043d9488189fe13e41c8860d0ac11d4e259827f0f651ad63a9884e89c324c449942f9846225aa046c4f909fe3702029c4d709fe13e40298563011a1832160c8ab09b222a2046c4f900a6213c2838c9d011a235c124c2f904822272046c4d709f213fc02985630ba2213c2b2857109c20924046802f083909260198248811b213c270808d09ae13e427f8053193a1ad42b282c101c62d22046c4d709f213fc02985630ba21ad42b2884f071622040468c26910315c4425c463082d023627f84f909ae014c2b2838b00d2327435a808d165e2d22046c6db0d0213fc27c84d700a615942038403193a213c35a8d891096220404682ef11b1220617788e0811b143c28384f90772023412186b890970bbc47646b59756213a124c4b3096e0e2c12482c080a7014c42786b50ea712d404284b3096a0bd435146b589ae13e427f86b50ac2084c42784b3096a12e44a989250ea628a426489fd03da32643d9c2f3114d1d4e25987b30f62039410985750af212d42b88385179a19d46628c168d6b014c3064085924e13644944053909e13e42b886b5010a00cc01780530ba2107235ac77f09c30bbc3a94085993a135c2db8213109e12cc5ce806906da2ecc11682790d762774425892511de138416b86b51212194c6c48b2f138602144e2484b8426213c26b8c9d171617442af8b9d00d22ecc13c86bb096a248c4638d89165e22045eb82f51095220625a894f117e22041828afd1395231e16e82ef118d248e034892317b7364447d4923924612d44938bd78ba20b0c64e85750a0e15e46c48b2f19ae2bf44e282b505aa132407a811b086a273a5d9cbb317a3235c5e5c2f911392ece17782f311212eae2598baa973b135c5c58213109e12cc16086a904fa0a0435d8b9d1757249417788ee973b213c25a8b9d124e0bcc4544b9d8ba2327442785070d722bf458a4b8b89fe13e42b08bdb01ca0b02427c84f11e52df62ba8579096a12e4157825d0bcd2d2666389c2909f24ac176884e96430b5c4884afd896612d425b89c3138a12ec26489cd139e0e0c5ab804706952bee4f5823112e92be605b83f094e736dc25e4a3791ae071c4f549ed84161aea4cdc5750af215c40c38181182923de25a84b711ed230e07189d8909b15d42bc826104be0ab2423c9c90656271a3b6c20d03a51d9e35d81b309fe141c18d8caf030a09b2191c5750af20ab4158812d030e13fc283832318be09aa3b0cd0908bd1d7e154826c8ebb3244597475b838e27b23accd3503651d5e0d782ad030e0ac23a1c5710e1f0e3420d46d981c2276236bc0f513351af627f850716921aea302c4b30c090e4e1c9890e8d4f11b45d2839f0a360f1c1e7840914e11a8e426884709b2212a34fc53d18191a4e54e815b149d18162ca8c648b8703846bf458d87222f2a2c5c2f905fa1bca2c1c28b164115ae27584ed00e115160a880191ae1134e57e8a7307ae2be20d5c75f09a61dac0d5805700b61514228860b0d4115160d585b5164d134e0d58043007e2e042a2876d0356015c02d84410eba114423c82c70eb211942b5875b074a134a2b5cd33161915160d584e88a3f0e942a244e980ae016c3678451096316b459341ab89621dac0d5875b08ea015c02d844109120e9424784510eda10ac269c75f0086010401e875908ca14ec1f783f7094e1c3c34f84e903c512c60d5875b0022003c1d2849108de2bea215c53b008600f41cd8baa835706ac3af8475088212c4269876b0d4e15ac2b4844b0dae1d7428f84a70d461a7c3498b0708562dac1a8858a8a3f1d7c232858289a706ac258858d0ebe11d402180410882147c225875d0dae1af423185e90b9a170c3028beb09a61db43ac81e30732311a35ec6bd094d1b5e1fc85828d7b1a7c5838b6b17a21db2353c4b103561d7c23a84410672160e5d487588963)) (q (ReplayFast.packedGroup 6 0x10d41b540c19316077c0ed89850992092c0cf80c107d22852005c1f10542284409780390cb6085c64e89e30376262c0ed8985049609340cf80bb1402002c03c8d1712d60db435e861a841b07cc0fb8a010b3228720f8c12f007e01a414d81f103e6278c1068a008537031403482a1142200e432d84b3096a186c1918a1d1a2232742e989e3143206ec1be898b142e03644c2419d93e600e432d8647004e15d42bc84b50ae226bc08f80e919e6043c210829b140207cc3ae875b00d203143518c170c36261450a824f069e06723aec11f01d2043c21085750af212d42b8806d027a305c50c889f14291a8e2ba8579096a15c403480c501b2305c351861a8eb705940db89cc8eaf108425a84b7084a10a450c854914290a6e0b2829b13991b66109829f0d760a9412f8a11135e26140b88cf28d8f00e401b89f3054a26ba15bc1d90d8e038415b85750af21d5a363c2b7132d1af606780c7142e261401e8b2c8d47285c1b88a148bcb136450e432386da0c8c1ba85c3886228522ccc55b143d14461b682c3180d138603c8c88898b13fc283875f13d913064d3816712fd10b601784b9096e02040788022880b0f2c51043bd896612dc1de43cb945e13244fb438182722d4a1bdc50f0b0a1304613432386f60e0450c42f9896a12dc1b3848906c9051e5a489d88287050c0a38b708583205420242bb83162cba042c5cf042e15d42b88bf50b85014e042857100a613e430585ea81cb0e5416140858576039411989d9010a039411982c11996211a161c215121d0b0607282bb0466276c2ad89d8857712d425986a3010a014c58782f1096612d416088a6849312cc25c876c84672f4c0dc812d036601ac65741c784662582072c053161e13fc25984f9096a12e4034806703a613bc0e380e50aca037c20480e304921ec44534249896612dc034834b09722c3c03381d3096a0b04270878d0492258404786a2849312ec17c40e580d212d425980670972014c58781d30a0a13e406e80e504920b0413e83cb09c20aec25d823512d50aee4f289610762278a13ec505096613e425b8ceb079a0d2a124c4b300ce037407084b900a62c3c0e987eb114d071e03484b50966019c27786d900d212d4259806709de13fc27c88c30ac902160298b0f096612e449484b5124a0214124827d121a249c2cc8581113a1de43be82c3085a332c46b81c70a22350c4f289df13ce1ab415d80d106fa1b3426289c3049627b4191456b845e271a216c053049212cc25a8925010a09f42ba85050af20e54688890f00d6082c22882b1085e2c02161c053161e12cc25c84b5124a0214124827d121a22742ac875b11ad09f627f84f90aca28240298b0f113a09f425984b9058627ac0e9806b19510b0e587822f113909f625984b900ce037c0e98afa849312d42598925010a023436c808d096a12cc492808513b206e45e9812d16f9023625984b5042a13bc2ad806d16a6276a029c27d0ef624ac3bf8053011a10b4161856b11ae09241408bca849309f404688d7193a24ac28384f9049110b613e892b096624942c2850f096a249c0468053042e0adc2b8892909de0c541ca8c210d8e184c42585e480a709f4495842d04fa023402984b3124a227464e8a36885b09f43bd86bd1b120234029842c8d7b09f45ed442d8eba2762202cbdb125509f613e860d080a014c520440584fa332c046427d880a1eec13e808d09fe13e435e85cf085a037465d46bd880a02344798c9d00a6185c20288f30f7609f464a85070af20b4c5904315896612d410b83148d3f16841a545c389fe13e42b285cf0acd101617782f510110c561c784ee84fb09f418a827d011a13e42838c9d048e1ae44564315845a0bcc35e427d811a014c2ba8579062a0c4c62b8be9167e09f45e9808d00a612cc27c84b50ae2276410b842d080a13ba216c2c30b9e10b213ec4ff096613e425a806904fa1a7c06a80d913b2159c2e78d10862b023402984b3096a12e418a822d0f3a01a403381d30f6634442e785c30fd7257c11a89c28b8713fc27c85c301c6159a3d9c4ff09f227642e180e30ac91e761168d7f0f391ec64af89c70462270a3cec50716ce2cbc4af8233138d1d4e25c84b700ba2dd218ac79d011a141c27c87530fd60c54122475380a6276428384f90fd61d4c122479d85ea1cd617688f2862b04e42ba85070af2084c5e186bb062a2dbc154c17d0569023604682a90e6a1e72202c38f08091e76423879d12551cd6046873516f91d4e2ad89da8e6b322c14988d710120bd447946cb872a243a276c2070d7513ae0be81ae855313ac27684b50972081c0f6827916fa0aa42838b150d721af649588ad05b22442276c4eb16fa04b42ba85790f620ab2191c5750af20c8c15844eb89d615d42bc84ed055e0c8e09681b3195a06e46c4806900ce0c8a276c2a90366323c65744eb8aea15e415682b1030e06ca226c06900ce243a102c1fb03fe277a046c205068e33040464405872a1072102c5750ae2081466085da86472f7419182a90d7908161028bdd09fe13e4202856516fa04c4226820c880b00c45ee857509fe12cc27c84b90ae213ac276890d0b9a32fc2b380710e6a2df2102c6b5040a101235ac5750ae2176c2ac85d8880b014c4ec855913b5014e2ba857109ae014c35a85db0bae10142af87530d96211c102c0310722) (q (ReplayFast.packedGroup 6 0x15c41c7869e8063029c00080330aea13fc28284b309f212dc2b8841301e21054119812b033a097c4e989d513a200c45b88c950112257c1a583b3071e0e0c4ec83ef139e2cfc1eb89c90bb616e4496403193a2274c05384ff0a0a00fc0218031134e0fbc5f989ce84bf105428284b309f212dc099818304be0d2c13acb310799097e0998183186904ae20984b3096a12dc1c5834b077e097c5ab812b035e275a095c4b3097209a44e9895f139e031c1b98b3f139204a459a806b025607544d389c30d6a109c159890f0d32349c4ec42698266060c5d8425f896612dc1c58401069508ce000821788ea0676282841508b505061ec83db144102463318090806315d401f80430879002e01e8c428003002c000899d096a12dc119821708aa26fc4e6819d04be0594248818d03120dac4c289af142a01dc07681410c9e1924333803084bf0674000899d139a04cc005821708aa26fc11984ff0a0a06c45c68b5901c6035417c89af142e0fbc4c2825f14290676000899d139a04cc005821708aa26fc119848d091206c45c680db01c6035417c819d142e261450a89af04bf0f5c0b387c6849b34d40d84233800226744e6813319c2002c10b8455137e05644b54217939a002c2828bc108bd083609b8d1a841313bc2b241f181de2dc20f0c4b3096a20920e6c18d036505d61e0833c8017141422d8175001506be0998d52833300f4216407383860dea017c4b5096e2c7a005c9cd00e6285c50d8001133a15d427f8505096a12dc09981b30372059403480d5001626141f889bf07b20d940178a15087e26bc214893480e7285c50d8001133a128c018402f942e286c000899d005e13fc282803f0dae05f44c283f107b221da005c001133a285c50d802f027e103c50c819900161a545f28645035e26bc01f80ef033a2dc403c8073130a032c41c41af81da1d5c086419d826600bc01f80ef181e061462f4199800226740918c8b135d00c62078a188017285c50d8001133a0df42228757001603bc4d7400b943600044ce802f09fe141425a84b708421d5c21189af142a00fc5ac836b15f22dc2000c9cd000225ac06d8232800300c40008153137e273400581810365002e0058031000206640a989bf139a33a42ba85790ece333c61c4199939a064607082328063002c50581ff03f628041a389e2800305d450b800b1416049400089af01d2064407e803101a22df4500419180160a54505403181d200dc50b800b1416049401384b5096e18ec32086450c420db41b88a151a460d9a000c175142e002c5058125004e12d401f819d0332199432081af0002261401a861b0ca600c44f182970cae03f44df80e7000a07240e680eb12d608c45008803057e16642f240eb897212dc0168904806305d450b81af033a00044c2800b068e280401a8a0b024a009c25984b916aa075c4f9822d04e900060cc8641007e002c50581250002278c01886d7137e03ac14a80fc800306643208191140205d450b81af033a00fc0058a0b024a009c14b865701fa26fc00080050dae186c016865312d608c40e441918016282c1a389e30cae26fc0c8884d1ab106be0058a0b018a034406580cf140226144b589cd056e01e40c289f304be02ea0ccc175142e19540d780d101960664500898513e6077e103825f0d7506be0ba8a17033a002c5058125004e13fc27c8621007600e401a8a1513e626140d7806f07121aec12f8564835f009c0ba8a17033a002c50581250c4200d44c2803b142a1a3425a84b706ca10c41e983e91432286c25183fe833b0db41be83710b8628620bac9cd01c608ca005c9cd001603ee0718bd2809f0984685400b939a2f4c0ce8a0102ea27cc027800b0ca6066431485750af2036c06a896b130a077c03a809102a626fc15481b2809f03ec027805d00aa036c06a899b0365013e09c817513e6067450081f30016194c0cc8039009e009c6c381af137e061c0c589af130a047c6208d0e83bf12cc25c822d04620cb44f1419d870227320ccca17096612e406880cb019e28044c2896b047613844f1822d112505d60278a1704121aec0ba80d10196280412f8984809f0db4027417582ea0a944d7811f04121aec14f8a110d8e009c27f85070c42192c36c819c82eb082435d824b053e284415289af096612e40ba864b0c6e0664500825f130a05c405680b312d60f4c1eb823b142a278c47b81fd1439066625981f916aa278a0bac29f14220a944d782090d7613fc28386d919e62804136817502d207e41008a1b139a26fc4f18a1d01aa06640188a15168a227c50c400b89fe141c323800b04120a9414f86d90d7626bc508819d99e61d74136817502d2286c4e689bf01aa32e2060c2170ba60e4a027c4b3096a285c1be8c071432174c688400b93e6196c0ce82a10016013c50e81f70182077c0ed40c1942215d427f860300a6141c2bc824b04aa09341888307061a261450080d701820b540c88c228183217c0c289cc809f286c508857509fe287c4f985050a0e12cc25a85cf0ab234442ad8a1707120e545008269142a0fac21b8a19049a108c1ea88ba80170a84508865b0af212cc25a84b70016013c09389cd14320dbc0c482bd142a005c0608a1d0ba60e5468840c19a4a13244c281e101aa197a005c2a11422196c01381f1041a002c50e80c103bf06ec64e89e2825f) (ReplayFast.packedGroup 6 0x5940578547083502be0998093096612dc1c5834b075a1a2c0b28bb0812701ec0718035014e25d41ba809312ca032410080af016204b427540b180f6256c0588959023e36e2058c07b12b60e2c1a684ff0a0a104c4b88cc3084e20ac13483f4815f03241c5807b00662574057895b02ce131c31a863f0c92097a057c95d00ee0804064837501c600d4053803f174204b460780e701de2564678812512ce2d0c107896312c2093c0dd80b11292196431c409380f625d41c580a7006602d44ae8077012602cc02480af0c6a18fc324825f12b600fc60786a901de259c0928958816701ec07180330166092c2768963099209544b48cd512ba024c03b80a70aea15e425a857112b603fc4b9818f0e3a2f0c0998c1481ff10a42fd40b580f60d342ba84ff0a0a0db40be818312b610fc1fa8973085220aa059c07b014e00cc4ae809300ee02d431a863f0c92097c4ad803f181e039c07780ff12b1024e071816d02ce25a466a895a81170d3404980c70192022c03d855d12c9024e25984b7071e0d2c1d6834d012618ac31a8d2d01160ef4071807b0aba259419680b306cf05941a7432d8496093c4f68962811712cc25b838f0696029c27f85050115024e25984b7071e0d2c1d6834d014e13fc282809302ca1a2c196808b87de25bc1e2800d0dfa341410a820b0116281412789f6865b01ec2ac897684bf1adc07689590cce0d9a049c34d014e0cb412f809300ea022c1b6c3bd01c60d3a049c0a7069a097c19684b3096e0e3c1a583ad0aea12d405886330c52024c04580e30ab22cbc0db806b128e13ba1b3c41312e10d3e00681b0811712cc25b838f069613fc282850707de25bc1e286fd001a1fc40458d0484bf0e3c019825e865b0e3c019824b13da0cb44fb824f04be2812196c24b13da01ec2ae832d004a258c1278964865b0cb4071824b13da00d44f7834f13e207fc191854713f10d3e0718b2e865b038c01a824f0aba0cb459789fe865b07d41918547140d0c8e1b98d5e84eb12cc25b89d1071601ec1a5895f075a009403a80c7012618ac3138be50162092c13a89ed138a093c15ec55d138d09d631f803513b20dd409589d30826265435b89a704ea272409282030c3d09d615289c504aa0a844e5412b86ea197401a8d55139232744e181fd1aca269c15082a5139634944e24073869a00c405384ff0a0a0fdc1f7812b00e600044ea840d069a12cc25b882f057a09d426b838f19d60be61548834857b274c1a68575134e10f4213882a84eb12d441884b3105e15d42b889d9134a136441982a50bb501ce00080730463085c2828d35001a2cc210bc4b3096e07161e2819d92960d2a039c001006204ac282834d09fe029c1fb83ef00e606742068bc10aea10dc13a829b10550676259850509f212dc1e6800d06960afc0348217197228ea039c505069a13fc05383f707de000437e803309f2303c0ce8073079a0afa039c001069a141427f80a707ee0fbc37e8033181e06742ba85710af2305403987df01ce032c01a840d038a25c448f812d096612e40c48d2b187203840e98a070462279a0e2c001081a2edc3ef84b3105e0d342ba84b9086e20ac21189a31a1a07bc0e281d313d106761a68575082603bc21e882b082a28cc21389b680e7141427f83ef161e20d4259882f0a0e13e4039824682570d341b880310002067409582bc857f12cc25b85710e1e0d2a095c4630a0a0d3427f80a707ee0fbc00084b309f212dc09583cd0696208c1c683b312e21294416412b88c614141fb845f0a0a0d3427f80a707de1bf464a800108c61414095845a857b141427f80a707ee0fbc06584b3096e26f415e80f5134e1bf464a8995057e0e341a583ad0d6e190434683fc857f118c64b42bd88c6032c1fb8505096613e425b83cd12be0d2c03a83b301260e3431789d30cfa12941fd419d88c6150a045c20b04d500c600085050062022c4de819d08bd0ade06580a709fe141425a8b570dc20f4c1f883fb086a1a1c26088e2833b1054089c1551329022e0188001033a2ed420a8001014e1414283808b006615d42bc8571022603e460a87530467015c0dc4113814e00cc01f8c0f022606ca006c4b3096e01b40358065027600341a5419d8062000406d84b3096e2ed41e288e7069500362b88345083604cc006810680f712cc25b838b0ea100c6018819d04660adc000850500f6116a15bc0010a0a12cc27c84b70ae20adc3a1834b0836352c1e642b7814e000427f8505096a0ef41f88b5702860ace0a0829f945a0f5c51241438002103425a8b570aea10dc13a829b077a24d40a1829e855316141544143896a24e425989370002118c01984b7028624ec2c084d9055224f44a58cea8553143c53941438f22182c0d98915127a050c16e88fe853f28c451f84a314710a6e4dc829b084610944d8429b944610a44da4275825a314a119c19d0062029c000857509fe141425a89d7132a057c1f889d116ae0f644e78cd1081a274c66b8437084624d203dc4b3096e01ec1e28c371a3d03d601f80f501d5057e25984b707160ef41a589d5077e057c4af419d97820672095c183096612dc2b88233069604ac28284f9081a04ec13a425f8aea15c410a82c30ab62fd402b8bc2846701a40368cb8833b00c40008995033a10340b089d4833b00c42b8812b88aa106a044c4b3096e))))) (q (q (q (ReplayFast.packedGroup 6 0xf401984b9096e02044af80790046039c07789a702460f42040c9c50072104c4e989d913a20dfc4e181fd0052020431086990132272420a8449094a275204cc9d91386271401480810376084c5a783830c3a273a040c41313a604a44e48213169e0e0c4d28345137a12d420a89d50766056c413403b93b227441bf89950076257c06780af0102049409389c91b86274a040c0971386077c4e281bb007227640fe80290066186c31e80810d2226f2040c1df138a035c01e84b9096e020436b8023134e039c1e8403b932a13fc27c803b024a049c4e489d31b86159201dc03d096e12e401980790046039c069899513a2276404b89c303fa15c401d80d1138e077c4e281bb0132092c13080db0dae26f4081811501fa18ec32086230caa25240e489cf045a0e0c21885a118b904564ca82991385040e0ab8d1f13a9036e0ef85750af20ad204cc1df007a12dc25c803300f2008c06985750af2336405d809901f2342c15a409989fe141425a819f022a362a01dcc0913b2025c4e181fd005227441bf803b0c3618f401e84b7097200cc03c802301ce26541e28c97020228d46e180ae807712cc25b8571007600dc4e789a7070610c434f409793b2025c1a380ae812f327425984b9012e08b40eb40979392080c25a811f139e0dd401d84b3096e0e2c1a583ad00f6257c04b8413132a0d1c0af8125138e03343684097896612dc1c5834b077a15c420d8199174901ce012807313b5000e2098995096612dc1a583ad12be00cc06d86410c5a195404c8097019a000c4e382e51b86272206dc995007a141c27c84b50d6e34e44d389c9086204c46528b43134a1f92060c07b07161574049895f138e033425984b706960eb420980c1132a27240af8125013218ac31f8103198228d2049c4b3097208b448687b080e7000401985750ae2036c0398031071e024a0a0c12b069501ce000807301b615c41de841b00f6264c0cc8a3d12ee056c4e0412b8a0a13e464040ff897212dc01e807901fd01ce000807301b704ec6a980da823f0f945ab40db881a104c15f80330a0a13e406d83cc81ff029c01140db81b604ec25c84b7132600f403c80230362029e2bc818502fe03e2039c001014e047c2b880ff096612dc1c7834b006615d42b880730bb2021421586fc823f00c408f800081ff0ef40d7841a814f029c07f811f81c60ef42b88c9281ff029c1de813b01c602d6282824c814f0f4c01985050af213e425c84b7014e104c20682bf079a264c01e80bd00f206140bf8918814f00cc2ba8571129600c4049c0730bb204e40428055037101ce27f84f90586159a018c4ff09f21582012c001006201cc01280010a0a12cc27c84b70126029c099841512960d2c67083cc814f029c0d940b18aea15e42b8805501b63052053c579096a0f4c5ab8141053e060c0c785750312029c019857101622fa460a40b18ae202c410b841a8163103428284f9096612dc1c6834b11420f32049c001035e0ef4071808b8ae21d3420d403592da0f6c4b94025896a0f4c5ab8575096612dc4e783d707b627444eb838b077a01ec1a5895f075a00940638d2d0c5618fc34b808b0826274c1b98035134e10f42138d65024620dc0f7844709ba16dc48789d8806b19744af80c7004a00d4053812b13b2157426289c7138a093c0f981db064606ec4e48c9d1385022e2828571132a106c35b8761134d01ce018800100e6022c4e78093096612dc1c1834b075a12d43708b570086029c27f85050ae227441f88cbd086a274c4d3837d01620f142d089d5192a129415b89bc81630eb428284f912be0f3469684150c5636c44ca4093896612dc04989ce8117000425984b701160e2c1de80e300f60d2c1d680b112da0d9c34540b1896612dc049c38b069612d42008b568117029c00080330aea13fc2828579096a15c404980b500862d5c370808b07e232f421a8089016102d605384ff0a0a12cc1f7882f0a0a13fc05383ef096612dc0008093071e0d2c05a80ff08da003207fc001071e12cc37e84b70696135c28282911a0a320c13e846305f102d605384ff0a0e08541058a0313ea09ac12787f0812713fc27c8093026602ce5a98564812708c405380b3133e289c25984b7033a25b4013809306fe141427f80a707de032c01a84b309f212d41d683cd1a5a1034418882f0c56288c26d81270c3d02ce019857509fe14142bc84b3096a12dc2b8804316ae0e0c37083f1069632f421a85a101632f0460a4093814e13fc28284b3096a12dc2b88a2116ae0e0c37083f1069632f421a83ad1366022c4d085a10d6e25bc320862d1a59022e27f8505096a2d5c1f886e1092e12cc25b8383069613e420a8c7f069d01ce01880a7000200cc2ba84ff0a0a12cc27c84b50ae20d3403982750116024c1f78a2f0162104c418882f0dfa136441985db0aca252c35440b18116024c282834d09fe029c1f78507096a26840588a13016602d420289f704de095445e40b5854a26cc0b8810a8167284c4d08027145e0dd4282834d09fe029c1f78035141a080c09280b3140a33b4128832904ed02ce50689a1145e00cc2ba84b3096a15c41a389e5052e237446d87490796136410388df0bb60e345f040b18a0a13fc05383ef096a12e4057825d080a20c2057c4ff09f21592049c4b3096e15c41c583bd01c60d2c1d680930d16) (ReplayFast.packedGroup 6 0x32c5024003800a031400085750af212cc25c803b00060014019803b137a03b4004801700f500264de8005005a031425984b9001625fc0648077138e08ec2ae89c3008a0024021802f070a020404b4045897212cc11d8001066e15740a389bd0016130425a84ed04ba315c0d2886105d21f32004c001139e0cbc4ec8045009600ac4e289a50376002430786730cb60d5405481dc807700140008337096612d425c803b13a2013c075800b0082010c4bf80c9138e08ec2ae8147134a1eba027c001000a00ec4e88d5101e20122026c0011aa2012619b8730807703140244033818a00cc01d89d10093032c068897f138e013c06d403b800a03140198a71161e000419b85711aa232d425a80eb0016010402187b512fe269406482bc806700140008337096613e425c857100920134005897f0192271c11d855d028e00cc587833d0782157c2f440338aba26f426084b3110600cc0d383e30075013628280050092005c0394049800a031400085750af212cc25c800393a2032c068897f138e01e40ef800b0476271407c89c30396000c4ec4033937a130425984b50972220c4a881a504ba2692005c02d097212dc00540058066029c00280cd018e260c4e380c50aea15e42b88089013100165be8033018e031400281df17a625fa002cb7d016615740538097005e00cc0638049009a012c0628001016202d44e989c5134a273c197842706ae0fcc33d800519fd02d6597855f19ba264a058cb7d0066031c06285750af2269c058897a812f15d404b843c816700cc06680c7019e03144e88989140a2df40ef85750af202c615d82b4814f00cc05380cf13a203345bf8a04814f03143a68033019a271c049c55f13b500d60008337199100ce019896d12be00d40498cbd031a255c065896f005e025e1c28cc2812700d4019896d12be15d425a84b7016210ec049838706ca025c4ab80c916fe259204bc04312be12e425b80a7016e02e40118061012d02c62ba84ff0a0a15e425a84b70ae200bc1b58c1707e22e5403780978d76337201ac03312da12d425b803512e602c4017809706d502c6019896d006a25cc65e895f096a12dc5c683651986025e1f4896f0196255a01ac03312da257c062857508ea00d42a3843a806b15d42bc84b50ae22e3460b403392b60004197809312b203a404b8429006a32dc058895702e60f6c01940b1885200041978049009a03145fd83d306a619cc326810e806b10a423a8001065e0d344af85750af215c40b28033006a255c0bf891e813333d4000409792e6257c04b81cd12ad025e049895b12be031406580c912de259404b81b90aba25d44ac85750ae201b409c813b19860d1c4b385db12e223944b04097819225944af842716fe25c2049c95f011704cc06281b88113066448f8133031a06c2001c2b5042a01e40168575096a12dc13080bb0006068c6908b39026e10ea019c049009a00ca040c67516f901ee282807399be117a01dc4b5096e3502019c10d0c9619e41a9402980020cdc28285711962107a013c6b5121d009601f81f0801b07bc35d89dc800713fc2828cd90176068c1f540018002000c0128027001a035405a4027800600940138073000215d4206857101aa2f4c2ed84ff096612dc4a58ceb0c1a06cc0c5818d0c05009600080250006009c01d8029096612dc0d981c5004a00040018029077a2624019897909fe141425a895702a625f40c1898f07e2050c5ab83d5130d00ee01483bd006625e40d98165007604b4085897a807713fc27c80b2805300cc014808a8067141420a80291a6a0d3a014c4b3096e01a40a040278006000425984b7071e0d2c013841502563392013c001004a01cc00180270052156c01d80330aea13fc2838579011201ec13689ed055901ee0d981870302266c058823280530e3c01d84b709660d2c25a8413081a173448e897902562634277842104160d3c67481870302063c4bd897d0d36263a013c07300020e3c25984b70696000c019850509f20354013802900f6103409d83cd01fe06da03dc00100e6000c0138029071e12cc25b834b0ae211b420d402981aa00f41c7855b096612dc1a585050a0e13e4099841505220f3468382110481009e2ac8072800701cc01280010ae225fc00180290ab600ec01383bd0182106a01dc5cf0629009e0008073004a25fc01489951392000c1c784d70ae2009c48785cd0c16022420d809308c600ec66089c28077141c25984f903860a5c121888f05522232013c9c9138e27444ca8125096e12cc1c7834b007a00cc28284f90972082c10889c5138628d401389d3081a0f3403c802301ce04041398642804f00e44e380d1132a009c220837d0112024c5ea4029896612dc001838f069600f4019850509f212e4209841513a600ec4e883cd06fa034c03c802301ce03bc08289a70522330409181ef041608544e189c5138e00a40dd80d107a100ee2ac80038076157c1c580d900f60ef404b89c30ae21ec404089950836057c0014081877a14140cc845e807702bc01d89d1007a00cc25c84b70102033c4af8079004603bc5be803b007a12dc25c803313a20204067895f00f2008c07789a70826274c20a89d5094a077c06b8575096a084c5a78383139e269421e84271289020604b89c303be27140dd80d70076104c4e9819913b227441bf81fd0052)) (q (ReplayFast.packedGroup 6 0x2bca0dbc1f5040607fc57741af8a2a1fd43eb82d90fed05b60aa8159148905a6025816d02d2294203bc267018501ce0d7807700e506be5298a7f02e62a620d1c3410045067e19a8022833b2b840b18a4e828318240a041878b0e2cca0c2c573082d04960928a74828701b4083814281af035c038408182ba29ea017ccf9005e02020c1c235097605ba0c0c5a7178d05fe23f847b127d05f6241848108fa11e443a416f8fe605ba0bbc6e90c2a2e1a0b7c8a50fc60bd444c41439892106a08dc0df047201f41dd405d89120172064c4950936046a019c22518ae0c4c01980c8822f0e9458c84891aa236ba07fc1e509ca121202ecc4f16f2082c0f483610b6615046c68143086e16c408b813101fe05bc1fa402580ba00920b7c05d0b19057e02e899a810b0174042415b80ba160a0abc05d0a89054e02e8b5a828701743b1414180ba11ca09dc05d1b4504e602e828a825b0174595412b80ba35c2094c05d1735049e02e8c76823f01741af411580ba326a088c05d1855043e02e8bbe821b017460a410b80ba303a082c05d0221040602e8b7281ff01741d140f980ba0e82011c05d004501c602e8070800f07f400340ed8b02132a05cc08701710026188800881d704b4695408b8626022a074c48f0a3d036e24584b080a300ac02840d9957a2b940bb8a6481a7034c439847f122d034e240847d10c902de05b82fd05ea0bec44440c980ba053c28083a503cd02ee02e8d97176902462348704802b005429d803d008600541d283ee802b00543d6879f01221eec02b805503621c2423480f88123005404885250f1d024600a879f0f5a0fe407f84670e11005607580d3002a016c076847d0192036c389834b020202ec24e80d901d21104048871e82031c4c23386ec81b703ac064871b0a4a1c842878585073e034c076847d0086010428d83c7066e0b1c24e80e90e3e06b437386ad097a135c26c84d10e39032606980ed08fa010c08080db073e117c06480c5093a03e4252810b07ae2b1c4e78104821700f44bf8a5d020b0e7c02a8011001e0f240a8841118c903e601e80f881b7041406980ed00b603ac00a834b0f0e11f402b80550362031406d849c81f303e452f40db8086010407480d90f1611042c080db09ae136426887888203015c02a803f03622a1c02d80eb002a04341a5810b020a034c076847d008605c42f086e90c2a12b422080d9093a04043c1410d873e117c075852501da042c05580d308fa0154008800f0792054419b80010b7a1bc439d84ab0e79042e07680d308fa03ac00a803d00b629b4537849d021629a41a5852501d21832085c055001e0cdc085839f0791042e01e80d301da11f4536849d020a042c3748615008600fc2da8b5e82170edc3b7410581a603b4075801500b60eb41a583f901fe0eb402b805519b604141da81b7157d041602b8055036e292207fc03d01fd03b607580d3002a016c38a879501da1e6c292834b0f02015c02a81b10dfa336c2338a4b15a2040e1d88ac081db04143718613184e11a437e40eb81a603b408187150e92161c08286e30c262fb40758780820b120402188a317721e5c0da87368207040c076810501d61d1a082c0eb05f61bea081c0d301da00f423283f901ff29ac07cc05700aa010c0db8b6c81db034c07680f9191a03fa080c42715e9039e021803f01cd03fe3dc847d00ae01540db80c501fb03a424e40f98f361e64305869c81db03b4646879a81db034c04486e50cee11f42cb8043007e32343a780ed1a7611042df877681db16dc02b8043007a016c24e87a308a2110c29440eb873e2e4a069c7190f26034c24e80e9107e165c6c286e50cee03ac220874b0b7e1dc2075c043007e34ea074c043007e112c073c5a70879036e2cb8c711b090366021803f082e03562b7843c81a71c6424380c901890336021803f1a99032602b8055036d0316021803d15a629841eb8aca8183129456940bb808600f426940b980ba08a45ec40b798d631b43eb40b59a52337c20c40b18b6616d42b786e106d20e1c20b40818b4e2ff203dc2ab18960aba031c58f0835018602e80710cea08542eb405f8a722e7a02ec0b1010202d403d805f00ba018403182f10de502d6175807b816201ec396851d18261dd41108c008167146429540b1816202cc60f87268167017c02e806100c6162a058c0b105c60b743a240b18a3a304c110875505de1d02056c5370b4902a628c803a814f16145f6409781121b7c61e4091961a2c740d6408b844a315c1448b8903d616cc6b686c8811311f40d640818eea01ee2c9846f195501de0b78167151901ce530816b14a1013e16e8db480972a5452b8a82809311dc57b404580ea031c04880ac8077182c6e24033808200f4284850104dd001e25d8007067500be1c18db2805b16a415a4027801222e418088b680130c3c18488ae800b1fd4405859305de204a001c02f0006269c002802d018a15d42b88bd3037206cc3a6806d00d604cc487802701fe17642ad8008805f000c00280c5000212cc25c89bb005e26cc06580d112f626b403c81df047626ac0e589a8805f000c4d38005018a000419b8571007635441e08033005d00ee00189a7018a1d3401a40338276345421981b0805f06bc20e400b80920002001c00b0006031400083370ae21d3420e400b8116000a004cced1306) (q (ReplayFast.packedGroup 6 0x3c4570860d01761554644825b02762e5c28583ef018e2aec6c080b91a5e2b5c5258a5f02062a2c03a868702e218c205dcae1020207f455585cb0b8a02ec6c140f18a762b842af85530276360c55540c1800a02d605b881f11360bdc46a40b1800a020e10181d080c72b5c56f84a315a1007e002801f04b2020c0318b990a9a2cf4060401f800a007c080814b093a14ec0588459016a030428d85bd167a0f1c6ca8cef066202e2060c19f05e2119c176888a816b001400f81010296127429d80b108b205342008d77016a030460e8163033d03060e28ab50aae0c940878abc816b18342af855302d2043c1668c85016902c605886a7068202e459e408384c2030200fc005003e00140e8401f803e08e417884691129001600281010bee052c24e808302ae2b7a041c0050bee04040a5849d04b200142fb8101029612746b7814f029a008c1478c630c19018e16380b0800b001457080f1025600140318adf02a6087c1d382c1128211f423c82f51055018e30680f10256001428e80630a1214041cf83ab075233dc041827906360872041c2c101f22aec0d085a9027215ec59d85cb0b8e020a07cc303060e22d417a87ec81e303c40028ae081e3001407c83a501e203e43068459023503e6095800500c6054c10f83a701e30b0456f847d08f22452031c12b092218342c7845f082e06540cd814915b604b422f806301e2163c07c821f183a2cf42a583c2825b117c2c780630a3a04b4281854b0a9e091459b83c2825b02b422f858f082e018c28e850b043e04b419f8343034a09fc1408b4b169e0aaa0d2c51d0a1606942f684df00ce35745a585cf0555069622f858f00c608fc59f83c30b82091c3b4417f874a055e0bf817d10fa11dc43c412b82ae00140958ae082af33f422e412b8c1a018c28e80f102ae367c29d849c8237117c1d583a90272318a041c5770b522fda016c29d07850016016812b0a3a0b040588083028a001424e8cfb19fa14ec2018d9f01e230ca002c1450a3a12440d2845f0a1214041d58cf702361a4c122828108160e2c20b804f0009069622c819b1ac22af41268303060e119445a40838256147430680630106127467e853b01e2367a041c02d016218342c7841700c604ac28e8491037e117c284850107560ea467b84c3039e322c2b282790106069439283c2839f157c69481ea837f163c20b849115b6018c28e84590336073c6b081dd0a16153c0df41dd815a140c10f81dd025a156c13f8281067e07b45a781f7094a013c5638aa303c507766ae85cf0169073e0cd855f00c606fe59f80b5816a0c9c1928aa6816b2abc1958aa8816302c42348467122502c640b8465103d00b6095802d016a12740588ba4816b10046a28d030a0608dc6ba40b1829204ac0cd8195092200b4058821f167a02d40a2cadd094a2b5205ac21f0a3a15441208245037a02d459f82aa816305240a2812d01f20d040588419030a34fc09a82ae805b0e7c095851d0c1a00b424e853b08023514681845f0c2208dc0ee83ee805b04ac3068ba5032a066c0e7851d043e2cf42a78241037e06f401641cf825a050e2c78c30825735bc12c860d058e11742c78063082e03c40958143039e0d2a060c0c115b1096612c8ae484c3127c2508ace84bf1f84490889705fa206a081c3d315a20df406383ef06ba1b8408183fc83bb0ccc27181dc84b3127c56e422b8f9a1f4426c87ce82d3153412c4129863204a203dc4991606046429f807a813f146c284822b02d20f3c204809e827b04f45d742598aa6142a12ac39507221592128c53b07e901c613f828100e1093e19b8bfe83bb146c58d418b94b22a140b38a9682bf062c0af417f890205fa08bc1171615049e2d781dc804f053c0934009804e0024185830511f5035e28284ff07e1033e06b80ce849b0c1c18188b083df12dc25a850509fe1622081c103149507065a882ae803300640e086c082d72a74548816b15c9074635c825882af07bc0ab416182c229f20b9ca9115ca05cc5324197832e2f7a05dc0bb03a1091e10882a6847b0a4c3fb4239803e1f6417988128463217c114c871042f0b8c42c4203840606ba10ac51505e2221a107ca631536059c54741c5838a2ab2030c0dd00c103ce02d805708a1005e08380f3002e027c0d14207951605c452f420385b60bd41788894840313e428283c6834713e428283ce833f02dc3f482eb100d03e607c81a3033d07f6555832b156506de18e8ca0819f033c0db8ae703fa2bca0ffc2fb05da0b8447c416d82da291c53b406f80de26020fdc2e105f623e20fbcab1064a2ae20fac4f90a0e091a0f9c237047a142a0f8c4f90a0e09120f7c00f02a107ae27d8c3a83cf13dc6cc416383ce29140b18a7883cf05840ae8a4a83cb1f6c6a4849302a1077e6c986da83bb0c5c62d407b863a0c7c03d410b81ba042a0edcad314b60f6c56240cf836e033a0e8c2c90af50736000823f12ca28240c189de8393072452d416989fa22ca03dc5af00f5012e025816914a605c453f41b7840207e40ff80d715d5033e06780d783de07440db40cf83f6080c57440cb807a035a063c0c7019e032c52140c79492031c52d41cb953a29940b38a9083932a1c0b98ad2824b048409241c586562ad20e1c51b1b7d04c60988450837717f430641b7836e06ec10081f315e106ee0db8aed03ee) (ReplayFast.packedGroup 6 0x2740804017806e322c00b805316f900de0008337002e014c1a38293006e00ec2e6804d096601460a388008077014c5ee8037089e005c1a385750ae2014c2eb8037072a13e42f5804d00e201840908293016e201a00bc05300020cdc01d83ad006e12d425b8571002e173406780d11916112c00180bb00a215244e740d5908e08f200bc053108e00ec0008337026208040d180df006e13e402685750a0e15c42eb8cc1048208f409b801681a304c40054053806e17444ed403b806e110402684f913b6174442381310076112c06883f70c12014c40b881f1036119406a4131816600dc4ed8001066e103c67c85d101a20fdc231884708820134304805301ab206440d847901a9043611781c681ab12cc06a84b51772210c41e88371092129c2cf858509e1035637186e90c26185425381a881a313e427f8565006e17344ed40a399162df201bc1310d6a15c42ba81310bb203e42ad80a301a2026409880f9198203542db84b5096e322c4e989a7006e043421084271a42273a09dc9c3028e15ac0b7413181322cfc098407983ea00042598078826332740268001066e141c2bc84b313b6173c0a382d3101e207416e82d9108a2c3c0b7412780b6015420541238a0e13e412081ae81a3274406889c6824307d42838579166a0b4c04140d5824e08140fc89e0814700041bb83791455019e18383110f890136033804d1a96028a033c04d01462dfc27f84f900ce17342b24067809a028c5bf8120809b028c098806702ba013408940678146019c09180d500cf01b4051844b02ba028c09e81ef0276174408980f502a6014c0ac806700fd05662bc8575096a12e40db415382fa275a09dc13d014613fc2ff813b00a504f60058455022504ee0f7817d147d04c606a8123881e329a06ac0a30a0a33343d540a3814602f603681b28147026406a80a3033202f407c86b50aea335c06b88f7086e040c5ac829b126a0acc4bf40bd81322cfc05140799386257c0c189d8804b15d405e802516b201e421b80d711ed02f666b857509fe141425a84b7087634841f5829b017a01cc43d40d581aa028a086c0010056048c62a40a3821a02640988b0f014504c6283857905a602fa04ec5750af215c40d98189013904ae23c847d0f21049e10289fe800f194c31280068247048c4d34039807200dc4d5412189fe13e42b34113822626f2086c95f02b226f204ec1b302fe0634086409b804a026c04e8121024e1834249848b16b1049e27f84f90ac636842b34121892212245ac40d588aa00d2034c4ff09f201a2060c05b00b2243a05dc9c90242269a058c86f10ce110c4344069885e04c200ec0b10182007425a84f9096615e428384ff05a602ec6ad8a711af201a4033820881770074283857901620b3c58781bb0275007605d801d018202c406a8289183636f2051c52501450356058801d174d02ee00e80b118b201b40d9801d018202c409e8ba702c1007622a8bad08aa0304058801d0c1a14e405d8a7100ca246c0a981268177147422c8b46803b02c4628812b00da06cc06080b10176322c59a8b3f08b201ac02b8065000a1a3c53884890b7a2da40888537185231942da80d50562007412e8018825701b40d9812a82a7122c680413b80da2ef2060c163016203040a985fd027503060a9860d02c603020a9c16302a504c612a813082bb257c0ae899482c711545d6806d0366058c59f8c8b0162049c306819c8337329c01a415380da06cc0a940b18162030405f413d8c1a04f2058c0b108aa2e3c05f413d827a29f20cac16d08aa058a0c9c3c1194505de17d82e910ad05865d280a282ab16d4158407b87ce0d9200cc01903d901b60bb807b0d4201b20a9cda5153901b60368160827b055454e40ff8ba204f203dc16100f616d4246828d16c62c646988c791ade2c9c1c383650a0a0eac0a980ff0272056c0f485c916ba064a08ccc8b030101ee03d816102ee11bc08c81810c1905de246816080db148c05f401d804200741b2806d020d02c628a80b082af02d405b8be6803306f400c40bf83fe06540ab40b181620854460407b82c22c8c18f81190642126403d8177017d01ee08c85ad0932019c21d807b0ba22d720bbc1190932323c03d8b250ba21dca0b0cba302ee05843f9819585b60bd4462417f80aa08ca0bbc2ed02c31fcc1ac817f119a05fc46a817f02c2040c0bb846911ae232c5b586e30c26309c4688ba90cd905de0b0810302fe11a446b88cb119205dc5b5417f974607ea0b0c35b0866052c0fd815791820ba446a4149807a010c12840a5829224aa051c0a31b7602920a4c2fb05ea235a0a2c735125502c616d80b0821f19ac375883a8207040c5c1810f0ffe203416b881a82770a2416840638fe6018a081c103021f043c0608062825b0894141410f82961fcc087412b990e02ea063c669018d046e2158cda821f241c49082e911e904062ba81008207206c0a5880d05ae1ffa040c081149901fe163868f014201fc23041018af2045448f40c188de030207cc5710aea176a078c2071575031e1868afe81832c1422f40bb82c22b82002c035175a0012058c51505be222203ac14515c10016002806391d6248440d82fb119d007e1118670800b007c058810102960014570806317322b7c0bf8168800b001400f80b1020203040a6814f0296116424e83d30a76)))) (q (q (ReplayFast.packedGroup 6 0x34437e80af00f21fb40558311013a02941f084f30ab2023412b82cb0992299a068c03b0dde0bcc37c40cf808600f401f818a8183010c02080bf8a6e0472051c0bf04f6028a05fc4930147036c37f805700aa06e438085ab0e0a010c01e803f0dda11ec07486fd06a22a1452c8acd159605c42fe8ab6809f02fc051804f0181032e29c804c8183028c05f8812814702fc05182ef05ba1fd2051c0bf0146030204ec4870a6202ac04e40458a2614c42ee846508fa2fb436d86d30dba1a043428b070c2a0ee455085e1185e17bc02282530ada1862064c55103cd030605f87f68177234c05d40bd89022b9205dc7f311e102d6237845f07520eac2c98b0b174a36a42458069015f049c00a40918122216c3e5890b05f621fa048c853015e21a2019c033012102be175885a814b05fc53240a385c6202a048c51900a500de28d839b0a761cac01b80911911013e027881e813f00fc5dd409d87be1a14352409b8b4e00c204cc12d006900060008b40803f000400f4093800219c2048c00103e502360008168810b00041d34083800227ea03ec00103c901e600085bc80e3000414e406f8002318a034c00102b5018600088e880a700045cb405180023522026c0011679011e0008d60807700042fb40398002351201bc00100f900d60008c7c806300043b4402d800215ea015c001182100a65448ad8804b067c05a40178f821f4c17787c4801b0004016400b85ea0292003c00118c9000e110809e80030004001803a8003000c00b8001066e12cc25a84b9000e01640208043018227544d289d90f4e1ebc5a481d3161e02443da40078006000419b80070052068a003c0030062001c005801700021414006895f076a009400e845a8053000c0144007800e2762006c0031965001e00b80070006002c006820d00c22c646d0400d93b2001c0158211002e000401889d1075e0394001850709f200343d8824303361f72018c00313a900ae00b86ca804b078400b8828801b000c5da8001066e080427f8d730d1e03740308d5c800f00d4001c007000601545e98bdc800f11bc0018007002e03040218041007e15d425a8b2701e60a6c4d287a0800f276c00b80030aea15e40dd8be88007001c0018ce708de276c003855f001a00c466b825f13b600c4003800d00060094015827f0aea00c40018579096a12e464581b68057005c306402599ae005c2ba84ff0c1a180c150825f193a00dc0fa400d881e000a003c46f000e00c42b881010365001e00389db0062005c306850709f209143f78082800f000c6718003081e013427f84f90aca00c466b8003192a040c0124003800606440018507096613e40068245000e01a40e6810d00d202f4046400d89fe13e402680710ac9001e0298003808e000c037815d000e2c3c124800d0526005c25984b51002200c40287d709b20272006c4f90ae202142f5400780060574023806f08c6005c25984b5000e0d1c14981f51002200c40287d7100e136404d84be800f011c00b821316ba0262001c0470006356c08985070af20b4c0d74003808e12cc25c823b00de000419b84ff09f201342b080850526014402384b3097208ec026806f09fe13e42b08279010a003425a85070d86005c00083370a2208b4015811313921d9407a8125075a000c01c89d91386001c30d406f802e039404c40478a0e13e40238079048a01a4037408d896605bc00b84b50fae1f9c3f284d90c2d01e602384ff09f21594026c0df0099011e259850709f212e4038824502ba243402380d480e3005c25984b500e208442778395013101c603080310aea141c2bc85711a32247a030c0170899013603f8031809a00c407080eb07022df2018c09300620134587824900c2023403c403180e201340518061006201c422a804d002e327409a82130376183405d80ef015e353c065810a8177141c2bc82d30aea12d425c82b50d86020a057c001066e15d425a84b7081e03bc064812f072d02764f5809b846a25d2038c0710127024c026408d8a4a35ea038c04d00c20d1c000833700e212cc046829300a10236018808581fe0262038c0170039018602680170119013602684f918dd0136026857500c204cc03880e3176203ac5e9808480e301c40574085831e0702038c06100a7005c029406f8a0e13e41208001066e12cc09d4061802e276c283857903760b3c037808313b6005c0dd804d0aea15e403081f080df15e428382cf09f23274120808280c3026c157404d80c2026427f84f904aa01346a58564809b005c0264069896612e40eb40618132018400b84ff096613e425c82550aca01a40eb81d503e201bc244819280d313e427f85650a0e09040ba807880c3005c04c8395121e082c25a84b300d234442f3405392960136647890e808f005c665403781ba12cc25c823b096a156c2ba843b00020cdc2838579096e353c1cb836b0d86035c15a80471811005e01b817f002d00de00b803700a61ad40264053802e03ec026c05300c2005c5bf8061002e141c25984f9097222840d98c8f048a074c207804c80c315c42ba80610bb203e42ad80610ae215d400b8c8f0ece06cc2bc8be30201018603080170b9e13fc27c83810ac9013600b804d0a0e15e40af82cf024501862ba85710baa005c4a58084806f00dc029c017007714143ac4037914215c420781b3022a) (ReplayFast.packedGroup 6 0x156447e86010d9a0bfc13286610d0a1fb429a806880c311d40d686e50cee1b9c356859708aa146c2be856f073e01c422084110b7601841e384d71006344c69b40718b26201c28d839f00e214dc026803d008501c62c988070a1e0f4c2be856f100601ec29784d90ffa12f421e833719161062013cba5058e30c4011c13f08ea008c01687f5050a009c019808701261fb2036c4d5170a133a034c0ab16c901862c086b080b70e745bd404b80961ffc177881a80b311f423280d50ad20ce202bc443095901566d6841680a701c421e404b8fe62102024c0ab03662992005c00b0289010e2f1804e807f15fc2218477067100c66b7845b075600c2019c0c7006500260048bf910e500ce2998810802f005c01f87d50f82024401987ed00861f1c23e87c500ce0b5c2f087c30dca19dc02487d1161201843e4404980921a243de40498f8a0bac3e040438f82010c3e182d70f89010e02180830fa1010e01f87d500661fb4299804301221f1403385f50dca19dc3e0859705722c2426b87c9189e0122021c091007e1f5423c87c900ba2c2c3e7813f0086012601f87d50f9e167401987ed0f821f1403385f10dca19dc2da80830b221f4411582b8808700fc3ea859d00661fb43e087c30f7e086c087828680671f1401987c305ae1f02020c03d0682000a01fcb11002d003e0078128800b003c002403d801e02e2018c00f00d100a60078140804f003c09c4023801e009a00ac00f0221004e007802280232404026400f82fe003c00a801108c6116c0258013001e0054008846b08d20e7c3c24015808600f429d83a507e90046008800f0092010c01f802917020052014c05500b6003c163840b018a0044025806d0e29005609580408023003c024803100aa00f401f8d7d08ae052400a807f00aa016c0088a4d082a11b420580c500aa016c205804b007a00fc3c0808f14c22b0c04a81c8802b1204243879280230204025400f8052004c025801d001e11a423581030f0a10ac07e400f80960074018845908aa012402b800f00a601b402180ad08ea00a400a871d014a0fdc2ce852d093a035422080e6801f015c021804b003a02b40188459009204fc008800f0f4e040c3c2859d02a2024421580790f2605ec39c4057875a012c036803108aa11640098053009600a4008800f02a202bc01d82fd0e15014e01880290022003c01e803f02ca03c45708151002a0b2c0464049806200a4009804b00aa004400787ad08d20124050878f01ae05440298455015e292c01d808f0e65014e01487ad0096015c02c805500b6035c391803100921e3c0098469008600f401f8d7d08ae0524029879e80930124014842b0f3e012c00987ad08d2010c1cf846d1a621e9423b8adf159200741a880ad0f6d0126014842b0f3e012c00987ad08d200c402b80550022003c01e805900b60544391839f08fe01e439f80ab14c2115452f4031809601b4025803d007e00c403980130092012a018c02b009600f401f8031013201ce00e80728133004c38682e9009500c6009804b007a00fc018807302ed00c602580570022041c0b6811b0052004c24e80e705d206aa014c04b00ae015401e803f005202640b281b1003a18240e5804b005202640b2801d0e52168c008800f02a20b2401840998052004c025801d0c123014024c2f50e2100a602b8055037213a404f86cf0b56010c01e803f0052069c039809d01221c7438f8443009203a438a402989d2027c3678043007a03a4014804104f61c7c38b8715088611dc56c404182060242014c011001e059405f8150802700f401f87f302fe004c06b872100821b3c27480db018200a2020c04b01ae00fc0bf803d00261fcc39080730022003c0a887770f52010c3dd848102e62b2c30682f1015a033439787a30076028a009c04b00da012c0bf801d019e1154008845901ba015c02a8041001e016402d8d69051216a400a81051676041c009809905961b040ca40cf81ba1fcc3908043015a1ed40bf8041007a00fc06780d10992083c14485a90562173c0e540d1808200f401f80d081bb1fcc025877705b61daa06bc06d0095027601e803f0139035659485ee81a32a0452a81671525028e051879a81831ea43d184430f7102fe2d7831705122fa2052c42b0e25028e1a887b4813b069c03987168097015c02a81b9013a012c0598706813b1be404e86ef05d61bd204ec0a30dee0a24025870704420b4c04e8057008200fc02c8527058a366a051c6f905ae1bd204ec04b0e0e0154021803d00b6115c22a847102921c0437d86fd00a7102c1fc81da80971be405187090e02012c2f18043008200f401f817f00a61bb424081730c1a2a345528acb015a033438286ff15c6109c2e6802880a705fc025803d007e069c0a582dd0ded012e025805700aa014c37f848d0361014e025805700aa10840d8849100a61bf2025c04b0dda124437e848d00a71bfc380847501461c24060870517721b9c34286bf0df62a7c068404b8086010402580bf0e09012e05187090e0200f401f809d00960bfc029842b0df6061c37a405385fe1c040518165014a114c02980d18dee0b7437c405381461c2423189030e06145c37e847517721b9c34280530fda30fc5d286fa814b19bc057409d88ea028c3848bb90dce1a14330852d02ca0044007803d02a2116422a801507ee)) (q (ReplayFast.packedGroup 5 0xe40e18341007a085c42f400d8b1e0eb4010800d10cd0086439809108f2167c010886d00221b4c58385ef0a66302c42a402190e602445dc801b8dc6184c008cbed0b0e2162007c7ef0461001e21080b1012221bc2bf859b0041000e0018007001e16dc00d85e30afe012c0088b190ffa008c37286e30cee184c47e8c3d09ae1aac3fc402380062024025800700222c643fe8479001e165c2f98bb90bde200c29987ed04c6005c1878022804311e4010402381161fd2010c4f10951006e3f98806801f02ec008800f0152201a008c46f001e201a006c489089604640c0802f09ce0032007c7f7000e0b743fa803b05e61f5a003c007100e003c05980ba801f003c3fc87fb00062024025847d07f2022437486150022015c3fe401180961fec00787f90006202423e853101121b9c34283dd069a001c403846f0fee164c37486510c2a0fe4008848d002e02d461f8309027e12b40bc87ed088204240da85b500a90046003880708de164c018400f800e149440340078ff600443fe800f04e2008c02580031012006c05d80890dce1acc0038ba5058e1814030814f029a2004010805b023e0d3435788028047000c404801b017616d42368ba5058e33ec03480228037000c40485a70b1e11b42258026801f00443fe87fb000620242ef87f90732144c01480bb0036012c4008465095e161405380450db61b7417382190c2a1fd43f68c2f001e005a014c7f9000620243fd80970095006e2898003101214c42d3858f17fe139c025844b0bb60cdc23e846500a6250c1a6867f0d060f72008c7fb000620240258b6b0dce1b8c340861300221fe401f851308ca029c4a180bb049e2002008c00308420b1c24e8a9f0085000e01480030c1202ea001c0290096181c40380110ffa006c3fd84770afe110c19c87f90a3614e45d282c7000601342fc807d059a00b200dc0290c0e201c05b803b0052181c00d4029980a14e401487f9009a005c5bb8bc90b5e1fb427a87fb00ee0122014c05f01761b3c014804b08ea123c40087fb087231ec403405f80221ff42d784f50ff6012c01f8b11100d004602f804b00da1fec2458227002e181c40386cf017600443fc8465187a1b5428640118a72300c2458011009d01b60368607178901b6362801b8086201a001c593100e14e4247848b09261fec3fe803f0ff22e94236804d00c20d04001801a80d319bc030c5951002115423a8069101206b437386b300c101a62c988070a1e0f4c28d857d073e14e41f68d3d009a005c3fe804b088603b44018069078e0cdc56d84cd09ae23f45b0852080d314e41e9856f00da0764025857d07ee101c1b184cd09ae) (q (ReplayFast.packedGroup 4 0x1e003800d0025005e00b801e801305940048bdf02e60a8455a4007800e0bd41778002804300845ef82d480430894061401f8fe6009200dc7f3009d002e3f9800a802f1fcc0ab40158fe61832009c7f310b9001609980048023005c18287ec801f019c410400d800e0bb400b4009956a0a840b54005826e0012003c00910be001c58882288013001c006848b10ce0244588887100122c5c432800f0e5221bc01f8863174a0104065400f862e001a006c0071622003a004c46f10e2005c17d8858800f001c3f98870800f00342f1800710c600244378873058e11d443281ad0dc6184c2bf859708da1b9433b834910d6309c0488469002d00262368d030c1a00da003c00d10de15fc2f18873075a004429d83a501221834232800710ce017408b886d1666005c0d98a4f011e214401d804700110046006886f10e6219404b8090801b21cc0598871001a2194298801308da024443180d30042006c43385a70022005436d83370d0a33e41ee8c8b1889006e00d8b6a802702cc438800d10ca21cc00988630042007c03740218a62110404883f900b1007e0c28337012200561cc851307f211940ef8010802702cc438800d10e60b1c5d2851b08ea127409f844b0136050c00a828501ee217c0198855003e14f40288012801b0034431846d174a) (ReplayFast.packedGroup 3 0x10056006a000c01b002e0a2411082d300022e440d94001801e00ec18981971ad6002c5c880070006322c6438b3f166a005428e8313044205cc22a800108b214dc032806b05120884025800500ea055406480350031000e007803b0626002c6b580030a3a2e440038221001a004400480010a6e004c151849d08aa0a844c88b5d087a2d5c20c400b9ad62e4400381b3002a007403180bd0015004e55a8011852a29f2007c00f003a2e441448b13044235ac0428021000e06cc00a80d8801f35ac5c8800d16261fb460c824b0022003a006cd6b0029))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19843 : (runProg 6 (evenMask 217) (s19843,get4 s19843 0) p19843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h16 h30 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s19843 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4793 u78 78) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z6462,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u120 Z2059 120),(R Z3259 u125 125)⟩,⟨⟨(R u65 Z212 65),(R Z5041 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1224 120),(R Z7189 u16 16),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2411,Z3675⟩,⟨⟨(R Z464 u42 42),Z5537,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1556,(R u117 Z2744 117),(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z734,Z6050,Z734,Z734⟩,(R u4 Z1838 4),(R u57 Z2948 57),Z4472⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4837 u78 78) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),Z6630,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2189,Z3355⟩,⟨⟨(R Z276 u78 78),Z5164,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1373 91),(R (R Z7410 u16 16) u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2456,Z3759⟩,⟨⟨(R u4 Z554 4),(R (R Z5636 u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1599,(R u117 Z2785 117),Z4116⟩,⟨⟨Z750,Z6146,Z750,Z750⟩,(R u117 Z1907 117),(R u57 Z3013 57),Z4604⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4887 u78 78) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1124 u94 94),(R Z6710 u64 64),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2242,Z3417⟩,⟨⟨Z332,(R (R Z5327 u90 90) u96 96),Z332,Z332⟩,⟨(R u91 Z1429 91),(R Z7464 u16 16),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2585,Z3830⟩,⟨⟨(R Z621 u45 45),(R Z5736 u112 112),(R Z621 u45 45),(R Z621 u45 45)⟩,(R u106 Z1743 106),(R u117 Z2844 117),(R Z4258 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z6290 u64 64),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1965,Z3083,(R (R Z4735 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4973,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,(R Z6943 u16 16),Z1163,Z1163⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3540⟩,⟨⟨(R u68 Z377 68),(R Z5372 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u30 Z1506 30),(R (R Z7485 u16 16) u64 64),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R Z2692 u56 56),Z3881⟩,⟨⟨(R u30 Z671 30),Z5974,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1808,(R u120 Z2906 120),Z4400⟩,⟨⟨(R Z942 u27 27),Z6358,(R Z942 u27 27),(R Z942 u27 27)⟩,Z2002,(R u57 (R u53 Z3123 53) 57),(R (R Z4761 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4798 u78 78) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z6486,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u120 Z2072 120),(R u120 Z3295 120)⟩,⟨⟨(R u65 Z219 65),(R (R Z5075 u90 90) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7197 u16 16),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u109 Z2438 109),Z3690⟩,⟨⟨Z493,Z5576,Z493,Z493⟩,Z1563,(R u117 Z2751 117),(R Z4048 u78 78)⟩,⟨⟨Z738,Z6078,Z738,Z738⟩,(R u68 Z1854 68),(R u57 Z2955 57),Z4496⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4846 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z6650 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2207,Z3373⟩,⟨⟨Z291,Z5186,Z291,Z291⟩,⟨(R u91 Z1384 91),(R Z7425 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2477 u16 16) u64 64),Z3776⟩,⟨⟨(R u4 Z566 4),(R Z5651 u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1611,(R u117 Z2789 117),Z4134⟩,⟨⟨Z754,Z6178,Z754,Z754⟩,(R u117 (R u109 Z1914 109) 117),(R u121 (R u91 Z3029 91) 121),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4896 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1128 u94 94),(R Z6787 u16 16),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2268 u42 42),Z3425⟩,⟨⟨(R u4 Z340 4),(R (R Z5340 u90 90) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1485,(R Z7470 u16 16),Z1485,Z1485⟩,Z2623,Z3860⟩,⟨⟨(R u109 Z640 109),Z5806,(R u109 Z640 109),(R u109 Z640 109)⟩,(R u106 Z1755 106),(R u117 Z2848 117),(R Z4272 u90 90)⟩,⟨⟨Z885,(R Z6306 u16 16),Z885,Z885⟩,Z1972,Z3090,(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4984 u96 96) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,Z7010,Z1177,Z1177⟩,Z2364,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R Z5400 u90 90) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1510 30),Z7510,(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2706,Z3885⟩,⟨⟨Z717,Z5994,Z717,Z717⟩,Z1816,(R u57 Z2914 57),Z4414⟩,⟨⟨(R u91 Z958 91),Z6390,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2021,(R Z3205 u125 125),(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4821 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),Z6570,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u106 Z2176 106),Z3327⟩,⟨⟨Z249,(R Z5087 u90 90),Z249,Z249⟩,⟨(R u121 Z1280 121),(R (R Z7201 u16 16) u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u109 Z2442 109),Z3696⟩,⟨⟨(R u91 Z529 91),Z5586,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1573,(R u53 Z2760 53),(R Z4072 u96 96)⟩,⟨⟨Z742,Z6094,Z742,Z742⟩,(R u68 Z1862 68),(R u121 Z2977 121),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4854 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z6670 u64 64),Z1088,Z1088⟩,Z2224,Z3382⟩,⟨⟨Z304,Z5223,Z304,Z304⟩,⟨(R u91 Z1391 91),(R Z7438 u16 16),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3786⟩,⟨⟨(R u68 Z581 68),Z5701,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u65 Z1689 65),(R u53 Z2820 53),Z4186⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z6206,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z1937,(R u121 Z3039 121),Z4690⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4908 u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,(R Z6902 u16 16),Z1137,Z1137⟩,(R Z2293 u112 112),Z3465⟩,⟨⟨(R u4 Z353 4),(R (R Z5346 u90 90) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7475 u16 16),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2662,Z3868⟩,⟨⟨(R Z646 u78 78),Z5855,(R Z646 u78 78),(R Z646 u78 78)⟩,Z1782,(R u120 Z2895 120),(R Z4310 u90 90)⟩,⟨⟨(R Z911 u90 90),(R Z6326 u16 16),(R Z911 u90 90),(R Z911 u90 90)⟩,Z1976,Z3097,(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4989 u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z7028,Z1182,Z1182⟩,(R u109 Z2382 109),Z3620⟩,⟨⟨(R u65 Z418 65),(R Z5415 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1514 30),Z7586,(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R u53 Z2721 53),(R Z3984 u78 78)⟩,⟨⟨Z722,Z6010,Z722,Z722⟩,(R u4 Z1825 4),(R u121 Z2932 121),(R (R Z4444 u96 96) u112 112)⟩,⟨⟨(R u4 Z973 4),Z6406,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2027,(R Z3233 u64 64),(R Z4773 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4829 u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z6610,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u106 (R Z2184 u105 105) 106),Z3341⟩,⟨⟨Z254,(R Z5121 u96 96),Z254,Z254⟩,⟨(R u30 Z1305 30),(R Z7304 u16 16),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2446,Z3729⟩,⟨⟨(R u91 Z538 91),(R Z5619 u96 96),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1593,(R u120 (R u117 Z2781 117) 120),(R Z4096 u112 112)⟩,⟨⟨Z746,Z6118,Z746,Z746⟩,(R u53 Z1874 53),(R u57 Z3001 57),Z4544⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4875 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z6686 u64 64),Z1108,Z1108⟩,(R Z2237 u105 105),Z3388⟩,⟨⟨Z327,(R Z5246 u96 96),Z327,Z327⟩,⟨Z1407,(R Z7455 u16 16),Z1407,Z1407⟩,(R u121 (R u117 Z2551 117) 121),Z3799⟩,⟨⟨(R u68 Z589 68),Z5720,(R u68 Z589 68),(R u68 Z589 68)⟩,(R Z1734 u42 42),(R u120 (R u117 Z2834 117) 120),(R Z4228 u112 112)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z6222,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z1948,Z3072,Z4724⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4939 u90 90) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,(R Z6939 u16 16),Z1157,Z1157⟩,(R u109 Z2336 109),Z3498⟩,⟨⟨(R u68 Z367 68),(R Z5362 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u30 Z1502 30),(R Z7480 u16 16),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2668,Z3876⟩,⟨⟨(R u30 Z660 30),Z5958,(R u30 Z660 30),(R u30 Z660 30)⟩,Z1796,(R u120 Z2902 120),Z4376⟩,⟨⟨Z917,(R Z6342 u16 16),Z917,Z917⟩,Z1986,Z3101,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5011,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1212 120),(R Z7078 u16 16),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2407,Z3647⟩,⟨⟨(R Z436 u105 105),(R Z5519 u96 96),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u30 Z1518 30),Z7827,(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u117 Z2738 117),(R (R Z4000 u78 78) u96 96)⟩,⟨⟨(R Z728 u16 16),Z6030,(R Z728 u16 16),(R Z728 u16 16)⟩,(R u4 Z1833 4),(R u121 Z2943 121),(R Z4465 u96 96)⟩,⟨⟨(R u4 Z982 4),Z6430,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2032,Z3243,(R (R Z4787 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4794 u78 78) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),Z6466,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u120 Z2062 120),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z213 65),Z5045,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1229 u96 96),(R Z7193 u16 16),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2418,Z3680⟩,⟨⟨(R Z466 u42 42),Z5554,(R Z466 u42 42),(R Z466 u42 42)⟩,Z1557,(R u117 Z2745 117),(R Z4028 u78 78)⟩,⟨⟨Z735,Z6054,Z735,Z735⟩,(R u68 Z1848 68),(R u57 Z2950 57),Z4480⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4838 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),Z6634,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2194,Z3357⟩,⟨⟨(R Z279 u78 78),(R Z5176 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1374 91),(R Z7418 u16 16),(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z2459,Z3760⟩,⟨⟨(R u4 Z555 4),(R (R Z5637 u96 96) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,(R Z1603 u96 96),(R u117 Z2786 117),Z4118⟩,⟨⟨Z751,Z6158,Z751,Z751⟩,(R u117 Z1909 117),(R u121 Z3026 121),Z4616⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4889 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R Z6716 u16 16),Z1125,Z1125⟩,Z2248,Z3418⟩,⟨⟨Z333,(R Z5335 u90 90),Z333,Z333⟩,⟨(R u91 Z1430 91),(R Z7465 u16 16),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2602,Z3854⟩,⟨⟨Z637,Z5742,Z637,Z637⟩,(R u106 Z1746 106),(R u117 Z2845 117),(R Z4260 u90 90)⟩,⟨⟨Z864,(R Z6294 u16 16),Z864,Z864⟩,Z1966,Z3084,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4979 u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z6944 u16 16),Z1165,Z1165⟩,Z2348,Z3550⟩,⟨⟨(R u68 Z378 68),(R Z5384 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1507 30),(R Z7486 u16 16),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u120 Z2697 120),Z3882⟩,⟨⟨(R u30 Z672 30),Z5978,(R u30 Z672 30),(R u30 Z672 30)⟩,Z1813,(R u120 Z2907 120),Z4402⟩,⟨⟨(R u91 Z948 91),Z6370,(R u91 Z948 91),(R u91 Z948 91)⟩,Z2008,Z3158,(R Z4762 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4813 u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z6502,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2078 u112 112),(R u120 Z3301 120)⟩,⟨⟨Z225,(R Z5076 u90 90),Z225,Z225⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z7198 u16 16),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u109 Z2439 109),Z3691⟩,⟨⟨(R Z514 u27 27),Z5578,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1567,(R (R u117 Z2752 117) u125 125),Z4052⟩,⟨⟨Z739,Z6082,Z739,Z739⟩,(R u68 Z1857 68),(R u121 Z2973 121),Z4504⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4850 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z6654,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2210,Z3375⟩,⟨⟨Z301,Z5191,Z301,Z301⟩,⟨(R u91 Z1388 91),(R Z7430 u16 16),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2478 u16 16) u64 64),Z3778⟩,⟨⟨(R u68 Z574 68),(R Z5652 u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u30 Z1617 30),Z2806,(R Z4138 u96 96)⟩,⟨⟨Z756,Z6182,Z756,Z756⟩,(R u117 (R u109 Z1917 109) 117),(R u121 Z3036 121),(R Z4670 u112 112)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4897 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R Z6789 u16 16),Z1129,Z1129⟩,(R u106 Z2271 106),Z3427⟩,⟨⟨(R u4 Z341 4),(R (R Z5341 u90 90) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1487,(R Z7471 u16 16),Z1487,Z1487⟩,Z2634,Z3861⟩,⟨⟨(R u109 Z641 109),Z5816,(R u109 Z641 109),(R u109 Z641 109)⟩,Z1761,(R u120 Z2890 120),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨Z887,(R Z6314 u16 16),Z887,Z887⟩,Z1973,Z3091,(R (R Z4744 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4985 u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,Z7023,Z1178,Z1178⟩,Z2368,Z3596⟩,⟨⟨(R u1 Z392 1),(R (R Z5401 u90 90) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1511 30),Z7520,(R u30 Z1511 30),(R u30 Z1511 30)⟩,(R u120 Z2709 120),Z3886⟩,⟨⟨Z718,Z5998,Z718,Z718⟩,Z1817,(R u57 Z2917 57),Z4416⟩,⟨⟨(R u91 Z961 91),Z6394,(R u91 Z961 91),(R u91 Z961 91)⟩,Z2024,(R (R Z3206 u94 94) u125 125),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4824 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),Z6578,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u106 Z2177 106),Z3331⟩,⟨⟨Z250,(R Z5102 u96 96),Z250,Z250⟩,⟨(R u30 Z1299 30),(R Z7294 u16 16),(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u109 Z2443 109),Z3719⟩,⟨⟨(R u91 Z531 91),(R Z5596 u96 96),(R u91 Z531 91),(R u91 Z531 91)⟩,(R u91 Z1590 91),(R u53 Z2761 53),Z4076⟩,⟨⟨Z743,(R Z6098 u64 64),Z743,Z743⟩,(R u68 Z1863 68),(R u121 (R u106 Z2978 106) 121),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4856 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u30 Z1090 30),Z6674,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2232,Z3384⟩,⟨⟨Z306,Z5230,Z306,Z306⟩,⟨(R u91 Z1392 91),(R Z7440 u16 16),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 (R u117 Z2538 117) 121),Z3789⟩,⟨⟨(R u68 Z583 68),Z5706,(R u68 Z583 68),(R u68 Z583 68)⟩,(R u65 Z1698 65),(R u53 Z2821 53),Z4188⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z6210,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,Z1939,(R u121 (R u91 Z3040 91) 121),Z4692⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4914 u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1143,(R Z6917 u16 16),Z1143,Z1143⟩,(R u109 Z2323 109),Z3489⟩,⟨⟨(R u68 Z361 68),(R (R Z5349 u90 90) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7476 u16 16),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2663,Z3873⟩,⟨⟨Z657,Z5856,Z657,Z657⟩,Z1787,(R u120 Z2899 120),(R Z4312 u90 90)⟩,⟨⟨Z913,(R Z6330 u16 16),Z913,Z913⟩,Z1977,Z3098,(R Z4749 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4990 u96 96),Z175,Z175⟩,⟨Z1184,Z7031,Z1184,Z1184⟩,(R u106 Z2391 106),Z3633⟩,⟨⟨(R u65 Z421 65),(R Z5417 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1515 30),Z7641,(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R u53 Z2735 53),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨Z723,Z6018,Z723,Z723⟩,(R u4 Z1827 4),(R u121 Z2934 121),(R Z4446 u96 96)⟩,⟨⟨(R u4 Z976 4),Z6418,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2028,(R Z3234 u64 64),(R Z4782 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),Z6618,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 (R Z2185 u105 105) 106),Z3351⟩,⟨⟨Z257,(R Z5125 u96 96),Z257,Z257⟩,⟨(R u91 Z1368 91),(R Z7305 u16 16),(R u91 Z1368 91),(R u91 Z1368 91)⟩,Z2447,Z3730⟩,⟨⟨Z541,(R Z5623 u96 96),Z541,Z541⟩,(R u91 Z1596 91),(R u120 (R u117 Z2782 117) 120),Z4100⟩,⟨⟨Z747,Z6126,Z747,Z747⟩,(R u117 Z1900 117),(R u57 Z3002 57),Z4548⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4883 u78 78) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,Z6690,Z1114,Z1114⟩,(R Z2238 u105 105),Z3412⟩,⟨⟨Z328,Z5259,Z328,Z328⟩,⟨Z1410,(R Z7457 u16 16),Z1410,Z1410⟩,Z2576,Z3801⟩,⟨⟨(R u68 Z590 68),Z5722,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1735,(R u120 (R u117 Z2835 117) 120),Z4232⟩,⟨⟨(R u1 Z814 1),Z6226,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1954,(R Z3073 u64 64),Z4732⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4945 u90 90) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R Z6940 u16 16),Z1158,Z1158⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3500⟩,⟨⟨(R u68 Z371 68),(R Z5367 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u30 Z1503 30),(R Z7481 u16 16),(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2670,Z3877⟩,⟨⟨Z661,Z5962,Z661,Z661⟩,Z1802,(R u120 Z2903 120),Z4380⟩,⟨⟨(R Z938 u27 27),(R (R Z6346 u16 16) u64 64),(R Z938 u27 27),(R Z938 u27 27)⟩,Z1995,Z3102,(R (R Z4755 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5022 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 Z1215 120),(R Z7079 u16 16),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2408,Z3649⟩,⟨⟨Z440,(R Z5520 u96 96),Z440,Z440⟩,⟨(R u30 Z1519 30),Z7834,(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u117 Z2740 117),(R Z4004 u78 78)⟩,⟨⟨(R Z729 u16 16),Z6034,(R Z729 u16 16),(R Z729 u16 16)⟩,(R u4 Z1834 4),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4466 u96 96)⟩,⟨⟨(R u4 Z984 4),Z6442,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2052,Z3244,(R (R Z4788 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4796 u78 78) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),Z6470,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u120 Z2066 120),Z3291⟩,⟨⟨(R u65 Z214 65),Z5046,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z7195 u16 16),Z1235,Z1235⟩,Z2420,Z3684⟩,⟨⟨(R u106 Z470 106),(R Z5567 u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,Z1561,(R u117 Z2747 117),(R Z4032 u78 78)⟩,⟨⟨Z736,Z6070,Z736,Z736⟩,(R u68 Z1851 68),(R u57 Z2951 57),(R Z4488 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4843 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z6642,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2196,Z3359⟩,⟨⟨(R Z280 u78 78),Z5181,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1375 91),(R Z7420 u16 16),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2465,Z3762⟩,⟨⟨(R u4 Z560 4),(R Z5642 u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u30 Z1607 30),(R u117 Z2787 117),Z4120⟩,⟨⟨Z752,Z6162,Z752,Z752⟩,(R u117 (R u109 Z1911 109) 117),(R u121 Z3027 121),Z4620⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4892 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1126 u94 94),(R Z6733 u16 16),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2264 u42 42),Z3422⟩,⟨⟨Z334,(R Z5338 u90 90),Z334,Z334⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z7468 u16 16),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,Z2607,Z3858⟩,⟨⟨(R u109 Z638 109),(R Z5797 u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,(R u106 Z1749 106),(R u117 Z2846 117),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z877,(R Z6298 u16 16),Z877,Z877⟩,Z1968,Z3085,(R (R Z4738 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4980 u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1166,(R (R Z6945 u16 16) u64 64),Z1166,Z1166⟩,Z2362,Z3585⟩,⟨⟨(R u68 Z379 68),(R Z5387 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1508 30),(R (R Z7487 u16 16) u64 64),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u120 Z2699 120),Z3883⟩,⟨⟨Z705,Z5982,Z705,Z705⟩,Z1814,(R u120 Z2908 120),Z4404⟩,⟨⟨(R u91 Z952 91),Z6378,(R u91 Z952 91),(R u91 Z952 91)⟩,Z2010,(R Z3179 u64 64),(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4819 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z6510,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u106 Z2173 106),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z228,(R Z5082 u90 90),Z228,Z228⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7199 u16 16),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u109 Z2440 109),Z3692⟩,⟨⟨Z515,Z5579,Z515,Z515⟩,Z1568,Z2753,Z4068⟩,⟨⟨Z740,Z6086,Z740,Z740⟩,(R u68 Z1859 68),(R u121 Z2974 121),Z4510⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4852 u78 78) u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z6662,Z1076,Z1076⟩,Z2220,Z3376⟩,⟨⟨Z302,Z5192,Z302,Z302⟩,⟨(R u91 Z1389 91),(R (R Z7433 u16 16) u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2479 u16 16) u64 64),Z3780⟩,⟨⟨(R u68 Z577 68),Z5660,(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R Z1631 u16 16) u64 64),(R u53 Z2817 53),Z4182⟩,⟨⟨Z757,Z6186,Z757,Z757⟩,Z1924,(R u121 Z3037 121),(R Z4672 u112 112)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4902 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,(R Z6790 u16 16),Z1134,Z1134⟩,(R u106 Z2282 106),Z3430⟩,⟨⟨(R u4 Z346 4),(R (R Z5343 u90 90) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1490,(R (R Z7473 u16 16) u64 64),Z1490,Z1490⟩,Z2660,Z3862⟩,⟨⟨(R u109 Z644 109),(R Z5842 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1765,(R u120 Z2893 120),(R Z4306 u90 90)⟩,⟨⟨Z888,(R Z6318 u16 16),Z888,Z888⟩,Z1974,Z3095,(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4986 u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,Z7024,Z1179,Z1179⟩,(R u109 (R u106 Z2379 106) 109),Z3613⟩,⟨⟨(R u1 Z398 1),(R (R Z5402 u90 90) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1512 30),Z7567,(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u120 Z2710 120),(R Z3976 u78 78)⟩,⟨⟨Z719,Z6002,Z719,Z719⟩,Z1818,(R u57 Z2920 57),Z4420⟩,⟨⟨Z966,(R Z6398 u64 64),Z966,Z966⟩,Z2025,(R (R Z3209 u94 94) u125 125),(R (R Z4768 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4825 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1015 68),Z6602,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u106 Z2180 106),Z3337⟩,⟨⟨Z251,Z5113,Z251,Z251⟩,⟨(R u30 Z1300 30),(R Z7298 u16 16),(R u30 Z1300 30),(R u30 Z1300 30)⟩,Z2444,Z3725⟩,⟨⟨Z532,(R Z5599 u96 96),Z532,Z532⟩,(R u91 Z1591 91),(R u53 Z2762 53),Z4080⟩,⟨⟨Z744,(R Z6110 u16 16),Z744,Z744⟩,(R u68 Z1864 68),(R u121 (R u106 Z2980 106) 121),Z4532⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4857 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u30 Z1093 30),Z6678,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2233,Z3385⟩,⟨⟨Z307,Z5233,Z307,Z307⟩,⟨(R u91 Z1393 91),(R (R Z7443 u16 16) u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3794⟩,⟨⟨(R u68 Z586 68),(R Z5718 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,(R Z1706 u105 105),(R u53 Z2822 53),(R Z4202 u96 96)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z6214,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,Z1942,(R u121 (R u91 Z3041 91) 121),Z4704⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4924 u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R Z6933 u16 16),Z1146,Z1146⟩,(R u109 Z2325 109),Z3493⟩,⟨⟨(R u68 Z365 68),(R (R Z5350 u90 90) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1499 u125 125),(R (R Z7478 u16 16) u64 64),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2665,Z3874⟩,⟨⟨(R u30 Z658 30),Z5861,(R u30 Z658 30),(R u30 Z658 30)⟩,Z1788,(R u120 Z2900 120),(R Z4370 u96 96)⟩,⟨⟨(R Z914 u90 90),(R Z6334 u16 16),(R Z914 u90 90),(R Z914 u90 90)⟩,Z1982,Z3099,(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5003,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1205 u56 56),(R Z7038 u16 16),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2401,Z3639⟩,⟨⟨(R u65 Z424 65),(R (R Z5514 u96 96) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1516 30),Z7820,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u53 Z2736 53),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨Z724,Z6022,Z724,Z724⟩,(R u4 Z1828 4),(R u121 Z2936 121),(R Z4462 u96 96)⟩,⟨⟨(R u4 Z978 4),Z6422,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2029,(R Z3235 u64 64),(R (R Z4785 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4832 u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),Z6622,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 (R Z2186 u105 105) 106),Z3352⟩,⟨⟨Z264,(R Z5126 u96 96),Z264,Z264⟩,⟨(R u91 Z1370 91),(R (R Z7306 u16 16) u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2452 u112 112),Z3756⟩,⟨⟨Z546,(R Z5624 u96 96),Z546,Z546⟩,(R u91 Z1597 91),(R u120 (R u117 Z2783 117) 120),Z4104⟩,⟨⟨Z748,Z6138,Z748,Z748⟩,(R u117 Z1903 117),(R u57 Z3010 57),Z4550⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4884 u78 78) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R Z6698 u64 64),Z1118,Z1118⟩,(R Z2239 u105 105),Z3413⟩,⟨⟨Z329,Z5263,Z329,Z329⟩,⟨(R Z1415 u27 27),(R (R Z7460 u16 16) u64 64),(R Z1415 u27 27),(R Z1415 u27 27)⟩,Z2581,Z3806⟩,⟨⟨(R u68 Z592 68),Z5723,(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z1738 u42 42),(R u120 (R u117 Z2836 117) 120),Z4248⟩,⟨⟨(R u65 Z840 65),(R Z6234 u16 16),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1961,(R Z3074 u64 64),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4950 u90 90),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,(R Z6941 u16 16),Z1160,Z1160⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3501⟩,⟨⟨(R u68 Z372 68),(R Z5368 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u30 Z1504 30),(R (R Z7482 u16 16) u64 64),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2675,Z3878⟩,⟨⟨(R u30 Z669 30),Z5966,(R u30 Z669 30),(R u30 Z669 30)⟩,Z1803,(R u120 Z2904 120),Z4388⟩,⟨⟨Z940,Z6350,Z940,Z940⟩,Z1998,(R u57 (R u53 Z3110 53) 57),(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5028,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 Z1218 120),(R (R Z7081 u16 16) u64 64),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2409,Z3651⟩,⟨⟨Z461,Z5527,Z461,Z461⟩,⟨(R u30 Z1520 30),Z7837,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u117 Z2741 117),(R Z4008 u78 78)⟩,⟨⟨Z732,Z6038,Z732,Z732⟩,(R u4 Z1836 4),Z2946,(R Z4467 u96 96)⟩,⟨⟨(R u4 Z986 4),(R Z6446 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2053 u56 56),Z3247,(R (R Z4790 u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4797 u78 78) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),Z6474,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u120 Z2068 120),(R u120 Z3292 120)⟩,⟨⟨(R u65 Z218 65),(R Z5074 u90 90),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1242 57),(R Z7196 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2421,Z3689⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5570 u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1562,(R u117 Z2748 117),(R Z4044 u78 78)⟩,⟨⟨Z737,Z6074,Z737,Z737⟩,(R u68 Z1853 68),(R u57 Z2953 57),Z4492⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4844 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z6646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2198,Z3372⟩,⟨⟨Z281,Z5182,Z281,Z281⟩,⟨(R u91 Z1377 91),(R Z7423 u16 16),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2475 u64 64),Z3763⟩,⟨⟨(R u4 Z561 4),(R Z5646 u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u30 Z1608 30),(R u117 Z2788 117),(R Z4126 u90 90)⟩,⟨⟨Z753,(R Z6174 u16 16),Z753,Z753⟩,(R u117 Z1913 117),(R u121 Z3028 121),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4893 u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1127 u94 94),(R Z6764 u16 16),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2266 u42 42),Z3424⟩,⟨⟨(R u4 Z335 4),(R Z5339 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,(R Z7469 u16 16),Z1473,Z1473⟩,Z2613,Z3859⟩,⟨⟨Z639,(R Z5800 u112 112),Z639,Z639⟩,Z1750,(R u117 Z2847 117),(R Z4268 u90 90)⟩,⟨⟨Z882,(R Z6302 u16 16),Z882,Z882⟩,Z1971,Z3089,(R Z4740 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4982 u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1169,Z7007,Z1169,Z1169⟩,Z2363,Z3586⟩,⟨⟨Z387,(R Z5389 u90 90),Z387,Z387⟩,⟨(R u30 Z1509 30),Z7501,(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u120 Z2703 120),Z3884⟩,⟨⟨Z716,Z5986,Z716,Z716⟩,Z1815,(R u120 Z2909 120),Z4412⟩,⟨⟨(R u91 Z954 91),Z6382,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2014,Z3196,(R Z4765 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4820 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R Z6530 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u106 Z2175 106),Z3319⟩,⟨⟨Z248,(R Z5086 u90 90),Z248,Z248⟩,⟨(R u121 Z1279 121),(R Z7200 u16 16),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u109 Z2441 109),Z3694⟩,⟨⟨(R Z517 u27 27),Z5580,(R Z517 u27 27),(R Z517 u27 27)⟩,Z1569,(R u53 Z2758 53),(R Z4070 u96 96)⟩,⟨⟨Z741,Z6090,Z741,Z741⟩,(R u68 Z1860 68),(R u121 (R u106 Z2975 106) 121),Z4512⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4853 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u30 Z1087 30),Z6666,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2222,Z3380⟩,⟨⟨Z303,(R Z5222 u96 96),Z303,Z303⟩,⟨(R u91 Z1390 91),(R Z7435 u16 16),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3784⟩,⟨⟨(R u68 Z580 68),Z5697,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u1 Z1663 1),(R u53 Z2818 53),Z4184⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6202,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,Z1935,(R u121 (R u91 Z3038 91) 121),Z4676⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4903 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,(R (R Z6792 u16 16) u64 64),Z1135,Z1135⟩,(R u106 Z2284 106),Z3445⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7474 u16 16),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2661,Z3866⟩,⟨⟨(R u109 Z645 109),(R Z5846 u112 112),(R u109 Z645 109),(R u109 Z645 109)⟩,Z1773,(R u120 Z2894 120),(R Z4308 u90 90)⟩,⟨⟨Z897,(R Z6322 u16 16),Z897,Z897⟩,Z1975,Z3096,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4988 u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1181,(R Z7026 u64 64),Z1181,Z1181⟩,(R u109 (R u106 Z2380 106) 109),Z3619⟩,⟨⟨(R u65 Z415 65),(R Z5407 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1513 30),Z7576,(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2716,(R Z3980 u78 78)⟩,⟨⟨Z720,Z6006,Z720,Z720⟩,(R u4 Z1822 4),(R u121 Z2930 121),(R Z4424 u96 96)⟩,⟨⟨Z970,Z6402,Z970,Z970⟩,Z2026,(R Z3232 u64 64),(R (R Z4771 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4826 u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),Z6606,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u106 (R Z2183 u105 105) 106),Z3339⟩,⟨⟨Z253,(R (R Z5120 u96 96) u112 112),Z253,Z253⟩,⟨Z1302,(R Z7300 u16 16),Z1302,Z1302⟩,Z2445,Z3727⟩,⟨⟨(R u91 Z535 91),(R Z5607 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u91 Z1592 91),(R u120 (R u117 Z2780 117) 120),Z4088⟩,⟨⟨Z745,Z6114,Z745,Z745⟩,Z1865,(R u57 Z3000 57),Z4536⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4871 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,Z6682,Z1105,Z1105⟩,(R Z2236 u105 105),Z3386⟩,⟨⟨Z322,Z5234,Z322,Z322⟩,⟨Z1394,(R Z7454 u16 16),Z1394,Z1394⟩,(R u121 (R u117 Z2550 117) 121),Z3795⟩,⟨⟨(R u68 Z587 68),Z5719,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1712,(R u120 (R u117 Z2833 117) 120),Z4212⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6218,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1945,Z3052,Z4708⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4938 u90 90),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,(R Z6937 u16 16),Z1155,Z1155⟩,(R u109 Z2330 109),Z3495⟩,⟨⟨(R u68 Z366 68),(R (R Z5351 u90 90) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u30 Z1501 30),(R Z7479 u16 16),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2666,Z3875⟩,⟨⟨Z659,Z5954,Z659,Z659⟩,Z1789,(R u120 Z2901 120),(R Z4372 u96 96)⟩,⟨⟨(R Z915 u90 90),(R Z6338 u16 16),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1984,Z3100,(R (R Z4752 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5005 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u56 56),(R Z7053 u16 16),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2406,Z3641⟩,⟨⟨(R u65 Z430 65),(R Z5516 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1517 30),Z7824,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u117 Z2737 117),(R Z3996 u78 78)⟩,⟨⟨Z725,(R Z6026 u64 64),Z725,Z725⟩,(R u4 Z1831 4),(R u121 Z2938 121),(R Z4464 u96 96)⟩,⟨⟨(R u4 Z980 4),Z6426,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2030,Z3237,(R (R (R Z4786 u78 78) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4836 u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z6626 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u106 (R Z2187 u105 105) 106),Z3353⟩,⟨⟨(R Z275 u78 78),Z5159,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1372 91),(R Z7398 u16 16),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2455,Z3758⟩,⟨⟨(R u4 Z548 4),(R (R Z5635 u96 96) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u91 Z1598 91),(R u117 Z2784 117),Z4112⟩,⟨⟨Z749,Z6142,Z749,Z749⟩,(R u117 (R u109 Z1905 109) 117),(R u57 Z3011 57),Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4886 u78 78) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1123 u94 94),(R Z6706 u64 64),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2241 u105 105),Z3415⟩,⟨⟨Z330,(R Z5297 u112 112),Z330,Z330⟩,⟨(R Z1418 u27 27),(R Z7462 u16 16),(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2582,Z3823⟩,⟨⟨Z599,Z5724,Z599,Z599⟩,(R u106 Z1740 106),(R u117 Z2843 117),Z4252⟩,⟨⟨(R u65 Z845 65),Z6262,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1963,(R Z3075 u64 64),(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4966 u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R Z6942 u16 16),Z1161,Z1161⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3505⟩,⟨⟨(R u68 Z373 68),(R Z5370 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u30 Z1505 30),(R Z7483 u16 16),(R u30 Z1505 30),(R u30 Z1505 30)⟩,(R Z2691 u56 56),Z3880⟩,⟨⟨Z670,(R Z5970 u16 16),Z670,Z670⟩,Z1805,(R u120 Z2905 120),(R Z4396 u112 112)⟩,⟨⟨(R Z941 u27 27),Z6354,(R Z941 u27 27),(R Z941 u27 27)⟩,Z2001,(R u57 (R u53 Z3116 53) 57),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5040 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1221 120),(R Z7173 u16 16),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2410,Z3671⟩,⟨⟨(R Z462 u42 42),Z5533,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1553,(R u117 Z2742 117),(R Z4016 u78 78)⟩,⟨⟨Z733,(R Z6042 u16 16),Z733,Z733⟩,(R u4 Z1837 4),(R u57 Z2947 57),(R Z4468 u96 96)⟩,⟨⟨(R u4 Z987 4),Z6450,(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2055 u56 56),(R Z3258 u125 125),(R (R (R Z4792 u78 78) u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19843 ok19843)
